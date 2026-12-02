"""Pole-annihilating Weil matrices in rescaled angular prolate modes."""
from fractions import Fraction
import math
import mpmath as mp
import numpy as np
from numpy.polynomial.legendre import legvander, leggauss
from scipy.linalg import eigh_tridiagonal, null_space
from scipy.special import digamma
from verify_spectrum import legendre_block


def matrices(lam, size, parity, order):
    L = np.log(lam)
    ell = np.arange(parity, 2*size+parity, 2)
    ix, iw = leggauss(2*size+5)
    scale = np.sqrt((2*ell+1)/2)
    def evaluate(t):
        return legvander(t,ell[-1])[:,ell]*scale
    def corr(v):
        # t=u/L ranges from -1+v/L to 1 in the overlap.
        shift = v/L
        r = 1-shift/2
        mid = r*ix
        raw = r*(evaluate(mid+shift/2).T*iw)@evaluate(mid-shift/2)
        return (raw+raw.T)/2
    eye = np.eye(size)
    def kval(v):
        return 2*np.exp(-v/2)/(-np.expm1(-2*v))
    z = np.exp(-L)
    arch = eye*(digamma(.25)-np.log(np.pi)+2*(np.arctanh(z)+np.arctan(z)))
    vx, vw = leggauss(order)
    for v, wt in zip(L*(vx+1),L*vw):
        arch += wt*kval(v)*(eye-corr(v))
    cut, full = arch.copy(), arch.copy()
    for p in range(2,math.ceil(lam*lam)+1):
        if any(p%d==0 for d in range(2, math.isqrt(p)+1)):
            continue
        q = p
        while q < lam*lam:
            term = 2*np.log(p)/np.sqrt(q)*corr(np.log(q))
            if p==2:
                cut -= term
            full -= term
            q *= p
    # Pole constraints reduce to one on each parity.
    factor = np.cosh(L*ix/2) if parity==0 else np.sinh(L*ix/2)
    moment = (iw*factor)@evaluate(ix)
    d,e = legendre_block(2*np.pi*lam**2,size,parity)
    _, U = eigh_tridiagonal(d,e)
    return (arch,cut,full), moment, U


def restricted(matrix, moment, basis):
    K = basis@null_space((moment@basis)[None,:])
    D, V = np.linalg.eigh(K.T@matrix@K)
    return D, K@V[:,0]


def compact_checks():
    for lam in (1.5,1.8,2.,2.1):
        for parity in (0,1):
            data = []
            for size,order in ((26,52),(34,74)):
                As,mom,U = matrices(lam,size,parity,order)
                vals = {}
                for k in (4,8,12,18):
                    spectra = [restricted(A,mom,U[:,:k])[0] for A in As]
                    vals[k] = np.array([s[0] for s in spectra])
                    if size==34:
                        print('window',lam,'parity',parity,'modes',k,'min(infty,2,all)',
                              ' '.join(f'{x:.11g}' for x in vals[k]))
                        if lam==1.8 and k==8:
                            print('full lowest three',spectra[-1][:3])
                changed = np.max(np.abs(restricted(As[-1],mom,U)[0]-
                                         restricted(As[-1],mom,np.eye(size))[0]))
                assert changed<3e-12 and all(np.all(vals[k]>=vals[k2]-2e-12)
                                               for k,k2 in ((4,8),(8,12),(12,18)))
                data.append(vals)
                if size==34 and lam==1.8 and parity==0:
                    V = U[:,:3].copy()
                    # Fix arbitrary eigenvector signs via the largest Legendre component.
                    V *= np.sign(V[np.argmax(abs(V),axis=0),np.arange(3)])
                    print('full raw 3x3 before constraint',V.T@As[-1]@V, 'basis eigen sign largest positive')
                    _, vec = restricted(As[-1],mom,U[:,:4])
                    mp_rayleigh(lam, vec, restricted(As[-1],mom,U[:,:4])[0][0])
            err=max(np.max(abs(data[0][k]-data[1][k])) for k in data[0])
            print('size/order refinement',lam,parity,'max delta',f'{err:.3g}','unitary error',f'{changed:.3g}')
            assert err<2e-8
            if lam==2.1 and parity==0:
                assert vals[12][1]<0


def mp_rayleigh(lam, vec, reference):
    # Independently evaluate the optimized trial, with its actual polynomial
    # norm, infer no lower bound on the continuum or Ritz eigenvalue.
    L=mp.log(mp.mpf(str(lam)))
    n=len(vec)
    scaled=[mp.mpf(float(v))*mp.sqrt(mp.mpf(4*i+1)/2) for i,v in enumerate(vec)]
    deg=2*(n-1)
    coeff=[mp.mpf(0)]*(deg+1)
    prev,cur=[mp.mpf(1)],[mp.mpf(0),mp.mpf(1)]
    coeff[0]=scaled[0]
    for j in range(1,deg):
        nxt=[mp.mpf(0)]*(j+2)
        for i,x in enumerate(cur):
            nxt[i+1]+=(2*j+1)*x/(j+1)
        for i,x in enumerate(prev):
            nxt[i]-=j*x/(j+1)
        if (j+1)%2==0:
            for i,x in enumerate(nxt):
                coeff[i]+=scaled[(j+1)//2]*x
        prev,cur=cur,nxt
    # Correlation is an exact polynomial of the dimensionless shift on [0,2].
    # Gauss interior integral is exact in exact arithmetic. Numerical outer
    # Gauss is repeated with two orders; no Fourier or prime rounding.
    gx,gw=mp.gauss_quadrature(deg+1,'legendre')
    def value(t):
        return mp.polyval(coeff[::-2],t*t)
    def C(v):
        s=v/(2*L)
        return (1-s)*mp.fsum(w*value((1-s)*x+s)*value((1-s)*x-s) for x,w in zip(gx,gw))
    norm=C(0)
    prime=mp.fsum(2*mp.log(p)/mp.sqrt(p)*C(mp.log(p)) for p in [2,3])
    pole=mp.fsum(w*mp.cosh(L*x/2)*value(x) for x,w in zip(gx,gw))
    for order in (32,50):
        vx,vw=mp.gauss_quadrature(order,'legendre')
        arch=mp.mpf(0)
        for x,w in zip(vx,vw):
            v=(1+x)*L
            arch+=L*w*2*mp.exp(-v/2)/(-mp.expm1(-2*v))*(norm-C(v))
        z=mp.exp(-L)
        q=(mp.digamma(mp.mpf(1)/4)-mp.log(mp.pi)+2*(mp.atanh(z)+mp.atan(z))
           +(arch-prime)/norm)
        print('mp trial order',order,'quotient',mp.nstr(q,35),'pole residual',mp.nstr(abs(pole),4),
              'distance to double Ritz',mp.nstr(abs(q-reference),4))
        assert abs(q-reference)<mp.mpf('1e-10') and abs(pole)<mp.mpf('1e-12')


def fixed_places():
    L=20
    phi=[1,0,-3,0,3,0,-1]
    def deriv(a):
        return [i*a[i] for i in range(1,len(a))]
    d2=deriv(deriv(phi))
    g=[x-Fraction(4,L**2)*(d2[i] if i<len(d2) else 0) for i,x in enumerate(phi)]
    def norm(a):
        return sum(x*y*Fraction(2,i+j+1) for i,x in enumerate(a)
                   for j,y in enumerate(a) if (i+j)%2==0)
    ratio=norm(deriv(g))/norm(g)/L**2
    assert ratio<Fraction(1,80)
    r=1/mp.sqrt(2)
    b=mp.digamma(mp.mpf(1)/4)-mp.log(mp.pi)-2*mp.log(2)*r/(1-r)
    C=mp.zeta(3,mp.mpf(1)/4)/4+mp.log(2)**3*r*(1+r)/(1-r)**3
    upper=b+C*ratio.numerator/ratio.denominator
    print('fixed {2} L=20 rational derivative ratio',ratio,'b,C,upper',*[mp.nstr(y,30) for y in (b,C,upper)])
    assert upper < -8


if __name__=='__main__':
    mp.mp.dps=55
    np.set_printoptions(precision=10)
    fixed_places()
    compact_checks()
    print('PASS')
