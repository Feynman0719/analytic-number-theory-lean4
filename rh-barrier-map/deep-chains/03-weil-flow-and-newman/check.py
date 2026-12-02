"""Weil forms on [-L,L]. Run with Python + numpy, scipy, mpmath."""
import math
from functools import lru_cache

import mpmath as mp
import numpy as np
import scipy
from scipy import fft, integrate, linalg, optimize, special
from scipy.sparse.linalg import LinearOperator, eigsh


@lru_cache(None)
def atoms(family, bound):
    values = np.zeros(bound + 1)
    if family == "zeta":
        for p in range(2, bound + 1):
            if any(p % d == 0 for d in range(2, math.isqrt(p) + 1)):
                continue
            n = p
            while n <= bound:
                values[n] = math.log(p)
                n *= p
    else:
        phi = (1 + math.sqrt(5)) / 2
        kappa = -phi - math.hypot(1, phi)
        coeff = [0, 1, kappa, -kappa, -1]
        for n in range(2, bound + 1):
            values[n] += coeff[n % 5] * math.log(n)
            for m in range(2, bound // n + 1):
                values[m*n] -= values[n] * coeff[m % 5]
    return [(math.log(n), values[n] / math.sqrt(n))
            for n in range(2, bound + 1) if values[n]]


@lru_cache(None)
def quadrature(order):
    nodes, weights = special.roots_legendre(order)
    return (1 + nodes) / 2, weights / 2


def parameters(family):
    return (0.25, 1) if family == "zeta" else (0.75, 5)


def matrix_row(family, L, size, order=16):
    a, q = parameters(family)
    step = 2 * L / size
    nodes, weights = quadrature(order)
    def kernel(v):
        return 2 * np.exp(-2*a*v) / (-np.expm1(-2*v))
    v = step * nodes
    correction = 2 * np.exp(-2*a*v) * (-np.expm1(-(2-2*a)*v)) / (-np.expm1(-2*v))
    diag = math.log(q/math.pi) - np.euler_gamma - math.log(-math.expm1(-2*step))
    diag += step * np.dot(weights, kernel(v)*nodes - correction)
    j = np.arange(size)
    row = np.empty(size)
    row[0] = diag
    # On the two halves of the triangular cell correlation.
    for start in range(1, size, 512):
        i = j[start:start+512,None]
        left = kernel(step*(i-1+nodes))*nodes
        right = kernel(step*(i+nodes))*(1-nodes)
        row[start:start+len(i)] = -step/2 * ((left+right) @ weights)
    for dist, weight in atoms(family, math.floor(math.exp(2*L)*(1+1e-15))):
        index = dist/step
        for k in {int(index), int(index)+1, 0}:
            if k < size:
                row[k] -= weight * (max(0, 1-abs(k-index)) + max(0, 1-abs(k+index)))
    return row


def constraint(L, size, parity):
    mid = (np.arange(size//2)+0.5)*2*L/size
    v = np.cosh(mid/2) if parity == 1 else np.sinh(mid/2)
    return v / linalg.norm(v)


def ground(family, L, size, only=None, order=16):
    row = matrix_row(family, L, size, order)
    spectrum = fft.rfft(np.r_[row, 0., row[:0:-1]])
    best = None
    for parity in ([only] if only else [1, -1]):
        v = constraint(L, size, parity)
        def multiply(x):
            coeff = np.dot(x, v)
            w = x-coeff*v
            full = np.r_[parity*w[::-1], w]
            y = fft.irfft(fft.rfft(full, 2*size)*spectrum, 2*size)[size//2:size]
            return y + (100*coeff - np.dot(y,v))*v
        op = LinearOperator((size//2, size//2), matvec=multiply, dtype=float)
        x0 = np.random.default_rng(722).normal(size=size//2)
        vals, vecs = eigsh(op, k=1, which="SA", tol=5e-13, v0=x0)
        val, vector = vals[0], vecs[:,0]
        full = np.r_[parity*vector[::-1], vector]/math.sqrt(2)
        assert abs(np.dot(v,vector)) < 1e-10
        assert linalg.norm(multiply(vector)-val*vector) < 1e-9
        if best is None or val < best[0]:
            best = val, parity, full
    return best


def edge_mass(full, fraction):
    # Both endpoint strips, each of width fraction * L.
    n = len(full)
    cells = fraction*n/2
    q = int(cells)
    return (2*sum(full[n-q:]**2) if q else 0.) + 2*(cells-q)*full[n-q-1]**2


def b2(L):
    L = mp.mpf(L)
    def inner(a,b):
        def term(t):
            return mp.sinh(t*L)/t if t else L
        return term(a+b)-term(a-b)
    a, b = mp.mpf(1)/4, mp.mpf(1)/2
    coeff = inner(a,b)/inner(b,b)
    norm2 = inner(a,a)-coeff*inner(a,b)
    edge = mp.sinh(a*L)-coeff*mp.sinh(b*L)
    return -norm2, edge**2/norm2


def basic_checks():
    mp.mp.dps = 55
    for L in [mp.mpf('.35'), mp.mpf('1')]:
        val, trace = b2(L)
        assert abs(mp.diff(lambda x:b2(x)[0], L)-2*val*trace) < mp.mpf('1e-48')
        print("B2",float(L),mp.nstr(val,15),mp.nstr(trace,12))
    for family in ["zeta","DH"]:
        L, n = .81, 64
        a,q = parameters(family)
        D = 2*L/n
        row = matrix_row(family,L,n)
        k = lambda v: 2*math.exp(-2*a*v)/(-math.expm1(-2*v))
        diag = special.digamma(a)+math.log(q/math.pi)
        diag += integrate.quad(lambda v: k(v)*v/D,0,D)[0]+integrate.quad(k,D,np.inf)[0]
        assert abs(diag-row[0]) < 1e-11
        assert max(abs(row-matrix_row(family,L,n,32))) < 1e-12
        mids = (np.arange(n)+.5)*D-L
        basis = linalg.null_space(np.array([np.exp(mids/2),np.exp(-mids/2)]))
        exact = linalg.eigvalsh(basis.T @ linalg.toeplitz(row) @ basis)[0]
        assert abs(exact-ground(family,L,n)[0]) < 1e-11


def flow():
    print("L | zeta 512/2048/8192 (L>=.9: 256/512/1024); parity; edge mass 1/16,1/64 | DH 2048; parity | polynomial zeta d=32")
    for L in [.25]+[math.log(n)/2+offset for n in [2,3,4,5,7,8,9,11,13]
                    for offset in [-.001,.001]]+[1.5]:
        resolutions = [512,2048,8192] if L < .9 else [256,512,1024]
        z = [ground("zeta",L,n) for n in resolutions]
        d = ground("DH",L,2048)
        val, parity, v = z[-1]
        print(f"{L:.8f}", *(f"{r[0]:.10g}" for r in z), parity,
              *(f"{edge_mass(v,h):.8g}" for h in [1/16,1/64]),f"{d[0]:.9g}", d[1], f"{polynomial('zeta',L,32)[0]:.4g}", flush=True)
        assert z[0][0]+1e-12 >= z[1][0] >= z[2][0]-1e-12


def iv_sinh(x):
    return (mp.iv.exp(x)-mp.iv.exp(-x))/2


def iv_cosh(x):
    return (mp.iv.exp(x)+mp.iv.exp(-x))/2


def enclosed_float(value, error=5e-16):
    x=float(value.mid)
    assert abs(value-x)<error
    return x


def certify_positive(family, lower_width, odd_width, target, ceiling, period, count, keeps):
    iv=mp.iv
    iv.dps=36
    a0,q=parameters(family)
    a=iv.mpf(a0)
    omega=2*iv.pi/period
    weight_atoms=[]
    for width in [lower_width,odd_width]:
        cutoff=iv.exp(2*iv.mpf(width))
        max_n=math.floor(math.exp(2*float(lower_width)))
        assert cutoff>max_n and cutoff<max_n+1
        assert period>2*iv.mpf(width)+iv.log(max_n)
    if family=="DH":
        assert max_n==3
        phi=(1+iv.sqrt(5))/2
        k=-phi-iv.sqrt(1+phi**2)
        weight_atoms=[(2,k*iv.log(2)/iv.sqrt(2)),(3,-k*iv.log(3)/iv.sqrt(3))]
    else:
        for n in range(2,math.floor(math.exp(2*float(lower_width)))+1):
            p=next(d for d in range(2,n+1) if n%d==0)
            m=n
            while m%p==0:
                m//=p
            if m==1:
                weight_atoms.append((n,iv.log(p)/iv.sqrt(n)))
    # Expand Binet through z^-4. The remainder is <= 1/(252 Re(z)^6).
    def arch_lower(t):
        x=a+32
        y2=(t/2)**2
        den=x*x+y2
        re2=(x*x-y2)/den**2
        re4=(x**4-6*x*x*y2+y2**2)/den**4
        result=iv.log(den*q**2/iv.pi**2)/2-x/(2*den)-re2/12+re4/120-1/(252*x**6)
        for i in range(32):
            h=a+i
            result-=h/(h*h+y2)
        return result
    assert arch_lower(omega*count)-2*sum(abs(v) for _,v in weight_atoms)>ceiling
    lo=[]
    for j in range(count):
        t=j*omega
        m=arch_lower(t)-2*sum(b*iv.cos(t*iv.log(n)) for n,b in weight_atoms)
        val=math.floor(float(m.a)*2**40-1)/2**40
        assert m>val
        lo.append(val)
    lo=np.array(lo)
    j=np.arange(count)
    neg=j[lo<ceiling]
    maxind=2*max(neg[-1],max(keeps))
    for parity,width,keep in zip([1,-1],[lower_width,odd_width],keeps):
        L=iv.mpf(width)
        sinc=np.array([enclosed_float(L if i==0 else iv.sin(i*omega*L)/(i*omega))
                       for i in range(maxind+1)])
        # The zeta image with exponent 1/2 vanishes on the constraints.
        nu=iv.mpf('1.5') if family=='DH' else iv.mpf('2.5')
        image_cap=L*iv.exp(-(period-2*L)*nu)/(
            (1-iv.exp(-period*nu))*(1-iv.exp(-2*(period-2*L))))
        available=ceiling-iv.mpf(target)-(image_cap if parity==-1 else 0)
        b=math.floor(float(available.a)*2**40-1)/2**40
        assert available>b
        pos=j[(lo>ceiling)&(j<=keep)]
        ix=neg if parity==1 else neg[neg>0]
        if parity==-1:
            pos=pos[pos>0]
        norm=iv.sqrt(L+iv_sinh(L) if parity==1 else iv_sinh(L)-L)
        mom=np.zeros(count)
        scale=np.zeros(count)
        for h in np.r_[ix,pos].tolist():
            t=h*omega
            cc=iv.cos(t*L)
            ss=iv.sin(t*L)
            ch,sh=iv_cosh(L/2),iv_sinh(L/2)
            moment=(sh*cc+2*t*ch*ss if parity==1 else ch*ss-2*t*sh*cc)
            mom[h]=enclosed_float(moment/((iv.mpf('.25')+t*t)*norm))
            scale[h]=enclosed_float(iv.sqrt(iv.mpf(1 if h==0 else 2)/period*abs(float(lo[h])-ceiling)))
        def gram(r,c):
            return (sinc[abs(r[:,None]-c)]+parity*sinc[r[:,None]+c]
                    -mom[r,None]*mom[c])*scale[r,None]*scale[c]
        nn,pn,pp=gram(ix,ix),gram(pos,ix),gram(pos,pos)
        if parity==1 and family=="DH":
            # Retain the first positive image in the even sector.
            nu=iv.mpf('1.5')
            weight=iv.sqrt(2/iv.expm1(period*nu))
            boost=(iv_sinh((nu+.5)*L)/(nu+.5)+iv_sinh((nu-.5)*L)/(nu-.5))/norm
            def image_cross(indices):
                values=[]
                for h in indices.tolist():
                    t=h*omega
                    value=2*(nu*iv_sinh(nu*L)*iv.cos(t*L)
                             +t*iv_cosh(nu*L)*iv.sin(t*L))/(nu**2+t**2)
                    values.append(enclosed_float(weight*(value-boost*mom[h]))*scale[h])
                return np.array(values)
            c=image_cross(pos)
            diagonal=enclosed_float(weight**2*(L+iv_sinh(2*nu*L)/(2*nu)-boost**2))
            pp=np.block([[pp,c[:,None]],[c[None,:],np.array([[diagonal]])]])
            pn=np.vstack([pn,image_cross(ix)])
        pp.flat[::len(pp)+1]+=b
        y=linalg.solve(pp,pn,assume_a='pos')
        # Complete the square for the Schur term, using the returned Y as exact data.
        joint=pn.T@y
        s=b*np.eye(len(ix))-nn+joint+joint.T-y.T@(pp@y)
        shift=.00002 if family=="DH" else (.000015 if float(width)<.6 else 2.5e-8)
        r=linalg.cholesky((s+s.T)/2-shift*np.eye(len(s)))
        residual=linalg.norm(s-shift*np.eye(len(s))-r.T@r)
        yn=linalg.norm(y)
        dim=max(len(pp),len(ix))
        # Frobenius estimates for entry uncertainty and matrix product rounding.
        # Each dot product has absolute error <= gamma_dim * |A| |B|.
        gamma=8*dim*2**-52
        budget=1e-13*(dim+len(ix))*(1+yn)**2+gamma*(
            10+5*linalg.norm(nn)+8*linalg.norm(pn)*yn
            +8*linalg.norm(pp)*yn**2+4*linalg.norm(r)**2)
        assert residual+budget < shift
        print("positive",family,width,target,parity,len(pos),len(ix),residual,budget,flush=True)


def certify_dh_negative(size=8192, width=561885):
    iv=mp.iv
    iv.dps=62
    L=iv.mpf(width)/1000000
    D=2*L/size
    _,_,vec=ground("DH",width/1000000,size,1)
    print("DH negative certificate width", width/1000000, "cells", size)
    denom=2**28
    x=np.rint(vec*denom).astype(np.int64)
    exact_norm_sq = sum(int(entry)**2 for entry in x)
    assert exact_norm_sq < 2**58 and 4*exact_norm_sq < 9*denom**2
    # Exact integer correlations, with sum of absolute products bounded by ||x||^2.
    corr=[int(x[:size-i]@x[i:]) for i in range(size)]
    row=[iv.mpf(0) for _ in range(size)]
    order=18
    mp.mp.dps=70
    ns,ws=mp.gauss_quadrature(order,"legendre")
    def legendre(z,n):
        p,q=iv.mpf(1),z
        for k in range(2,n+1):
            p,q=q,((2*k-1)*z*q-(k-1)*p)/k
        return q,p
    # Accumulate both halves of each triangular correlation in one pass.
    last=iv.mpf(-1)
    for node in ns:
        center=iv.mpf(mp.nstr(node,62))
        rad=iv.mpf('1e-33')
        assert last < center-rad and center+rad < 1
        last=center+rad
        assert legendre(center-rad,order)[0]*legendre(center+rad,order)[0]<0
        z=center+iv.mpf([-1,1])*rad
        _,prev=legendre(z,order)
        w=(1-z*z)/(order*prev)**2
        t=(1+z)/2
        A=iv.exp(-iv.mpf('1.5')*D*t)
        B=iv.exp(-2*D*t)
        Astep=iv.exp(-iv.mpf('1.5')*D)
        Bstep=iv.exp(-2*D)
        for j in range(size):
            kernel=2*A/(1-B)
            if j==0:
                row[0]+=D*w*(kernel*t-2*(A-B)/(1-B))
            else:
                row[j]-=D*w*kernel*(1-t)/2
            if j+1<size:
                row[j+1]-=D*w*kernel*t/2
            A*=Astep
            B*=Bstep
    row[0]+=iv.log(5/iv.pi)-iv.euler-iv.log(1-iv.exp(-2*D))
    phi=(1+iv.sqrt(5))/2
    kap=-phi-iv.sqrt(1+phi**2)
    for n,b in [(2,kap),(3,-kap)]:
        loc=iv.log(n)/D
        j=int(float(loc.mid))
        assert loc>j and loc<j+1
        weight=b*iv.log(n)/iv.sqrt(n)
        row[j]-=weight*(j+1-loc)
        row[j+1]-=weight*(loc-j)
    # Cauchy and Gauss exactness, error per row entry (see report).
    er=iv.mpf(256)*iv.mpf(2)**(-2*order)
    ray=(row[0]*corr[0]+2*sum(row[j]*corr[j] for j in range(1,size)))/denom**2
    error=er*(corr[0]+2*sum(abs(c) for c in corr[1:]))/denom**2
    norm_bound=abs(row[0])+2*sum(abs(v) for v in row[1:])+2*size*er
    f=[iv_cosh((j+iv.mpf('.5'))*D/2) for j in range(size//2)]
    defect=abs(2*sum(int(a)*b for a,b in zip(x[size//2:],f)))/(denom*iv.sqrt(2*sum(v*v for v in f)))
    total=ray+error+norm_bound*(3*defect+defect**2)
    assert total<0
    print("DH negative",ray,"quadrature budget",error,"projected numerator <=",total,flush=True)

def polynomial(family,L,degree):
    """Continuous Legendre Ritz compression and shape derivative in scaled coordinates."""
    a,q=parameters(family)
    j=np.arange(degree+1)
    scale=np.sqrt((2*j+1)/2)
    eye=np.eye(len(j))
    nodes,weights=special.roots_legendre(degree+2)
    def basis(u,grad=False):
        val=np.polynomial.legendre.legvander(u,degree)
        if grad:
            old=np.column_stack([np.zeros(len(u)),val[:,:-1]])
            return (old-u[:,None]*val)*(j*scale)/(1-u[:,None]**2)
        return val*scale
    def corr(h,grad=False):
        half=1-h/2
        u=half*nodes+h/2
        v=half*nodes-h/2
        b,c=basis(u),basis(v)
        mat=b.T@(weights[:,None]*c)
        if grad:
            mat=-mat/2+half/2*(basis(u,True).T@((weights*(1-nodes))[:,None]*c)
                -b.T@((weights*(1+nodes))[:,None]*basis(v,True)))
        else:
            mat*=half
        return (mat+mat.T)/2
    kernel=lambda v: 2*np.exp(-2*a*v)/(-np.expm1(-2*v))
    tail=integrate.quad(kernel,2*L,np.inf,epsabs=2e-14)[0]
    A=(special.digamma(a)+math.log(q/np.pi)+tail)*eye
    dA=-2*kernel(2*L)*eye
    us,ws=quadrature(max(degree+12,48))
    for x,w in zip(2*us,2*ws):
        v=L*x
        diff=eye-corr(x)
        A+=w*L*kernel(v)*diff
        dA+=w*kernel(v)*(1+v*(-2*a-2/np.expm1(2*v)))*diff
    for dist,weight in atoms(family,int(np.exp(2*L))):
        A-=2*weight*corr(dist/L)
        dA+=2*weight*dist/L**2*corr(dist/L,True)
    best=None
    for offset in [0,1]:
        ix=j[offset::2]
        v=2*scale[ix]*special.spherical_in(ix,L/2)
        dv=scale[ix]*special.spherical_in(ix,L/2,derivative=True)
        sub=linalg.null_space(v[None,:])
        mat=A[np.ix_(ix,ix)]
        val,vec=linalg.eigh(sub.T@mat@sub,subset_by_index=[0,0])
        f=sub@vec[:,0]
        nu=(v@(mat@f))/(v@v)
        slope=f@dA[np.ix_(ix,ix)]@f-2*nu*(dv@f)
        if best is None or val[0]<best[0]:
            best=val[0],slope,1-2*offset
    return best


def shell_check():
    for family,L in [('zeta',.5485),('DH',.5616)]:
        n=512
        D=2*L/n
        size=n+4
        wide=size*D/2
        v1,p,g1=ground(family,L,n)
        v2,_,g2=ground(family,wide,size,p)
        zero=np.pad(g1,2)
        row=matrix_row(family,wide,size)
        residual=linalg.matmul_toeplitz((row,row),zero)-v1*zero
        u=(np.arange(size)+.5)*D-wide
        v=np.cosh(u/2) if p==1 else np.sinh(u/2)
        nu=(v[2:-2]@residual[2:-2])/(v[2:-2]@v[2:-2])
        residual-=nu*v
        assert max(abs(residual[2:-2]))<2e-11
        shell=np.r_[0,1,size-2,size-1]
        difference=(g2[shell]@residual[shell])/(g2@zero)
        assert abs(difference-(v2-v1)) < 2e-11
        value,slope,parity=polynomial(family,L,24)
        delta=2e-6
        sec=(polynomial(family,L+delta,24)[0]-polynomial(family,L-delta,24)[0])/(2*delta)
        assert abs(sec-slope)<2e-5
        print("shell, polynomial slope, central difference",family,difference,slope,sec)


def heat_coefficient():
    mp.mp.dps=63
    l=mp.log(2)
    def logp(s):
        return mp.log(s)+mp.log(s-1)-s*mp.log(mp.pi)/2+mp.loggamma(s/2)-mp.log(2)
    pts,weights=mp.gauss_quadrature(56,'hermite')
    for eps,T in [(mp.mpf('.125'),300),(mp.mpf('.125'),10000),(mp.mpf('1e-20'),10000)]:
        s=2+mp.j*T
        def average(base,ell):
            return sum(w*mp.exp(logp(base+mp.j*mp.sqrt(eps)*x)-logp(s)
                                -mp.j*ell*mp.sqrt(eps)*x) for x,w in zip(pts,weights))
        ref=average(s,0)
        direct=average(s,l)/ref
        shifted=mp.exp(-eps*l*l/4)*average(s+eps*l/2,0)/ref
        predicted=mp.exp(-eps*l*l/4)*(s/(2*mp.pi))**(eps*l/4)
        assert abs(direct-shifted)<mp.mpf('1e-47')
        print("B5",float(eps),T,"d2-1",mp.nstr(direct-1,10),"ratio to leading",mp.nstr(direct/predicted,11))


@lru_cache(None)
def mp_rule(order, digits):
    with mp.workdps(digits):
        pts, weights = mp.gauss_quadrature(order, "legendre")
        return list(zip(pts,weights))


def high_ritz(L,degree,order=64):
    # Endpoint Taylor coefficients of the Legendre polynomials produce a
    # Hankel matrix of autocorrelation moments. Only even/odd blocks survive.
    with mp.workdps(110):
        L=mp.mpf(L)
        a=mp.mpf(1)/4
        h0=mp.digamma(a)-mp.log(mp.pi)
        tail=mp.exp(-4*a*L)*mp.lerchphi(mp.exp(-4*L),1,a)
        count=2*degree+2
        moments=[mp.mpf(0)]*count
        for panel in range(8):
            for node,weight in mp_rule(order,110):
                z=(2*panel+1+node)/16
                v=2*L*z
                wt=weight*L/8*2*mp.exp(-2*a*v)/(-mp.expm1(-2*v))
                r=1-z
                power=mp.mpf(1)
                for k in range(1,count):
                    power*=r
                    moments[k]+=wt*(1-power)
        weights=[]
        for n in range(2,int(mp.exp(2*L))+1):
            p=next(d for d in range(2,n+1) if n%d==0)
            m=n
            while m%p==0:
                m//=p
            if m==1:
                weights.append((mp.log(p)/mp.sqrt(n),1-mp.log(n)/(2*L)))
        entries=[mp.mpf(0)]+[(h0+tail+moments[k]-2*sum(w*r**k for w,r in weights))
                               /mp.factorial(k) for k in range(1,count)]
        H=mp.matrix(degree+1)
        for i in range(degree+1):
            for j in range(degree+1):
                H[i,j]=entries[i+j+1]
        best=None
        for offset in [0,1]:
            ix=list(range(offset,degree+1,2))
            q=mp.matrix(len(ix),degree+1)
            for row,i in enumerate(ix):
                for k in range(i+1):
                    q[row,k]=(-1)**k*math.factorial(i+k)//(math.factorial(i-k)*math.factorial(k))
            # Scaled interval [0,1]. Projection by exact exponential moments.
            B=mp.matrix(len(ix),len(ix)-1)
            for j in range(1,len(ix)):
                B[j,j-1]=1
                B[0,j-1]=-mp.besseli(ix[j]+mp.mpf('.5'),L/2)/mp.besseli(offset+mp.mpf('.5'),L/2)
            mass=B.T*mp.diag([1/mp.mpf(2*i+1) for i in ix])*B
            R=mp.cholesky(mass)**-1
            basis=R*B.T*q
            mat=(-1)**offset*basis*H*basis.T
            vals,vecs=mp.eigsy((mat+mat.T)/2)
            if best is None or vals[0]<best[0]:
                coeff=B*R.T*vecs[:,0]
                def mass_edge(frac):
                    ans=mp.mpf(0)
                    for x,w in mp_rule(40,110):
                        y=1-frac*(1+x)/2
                        ans+=w*sum(c*mp.legendre(i,y) for i,c in zip(ix,coeff))**2
                    return ans*frac/2
                # A physical density normalized on [0,1] is integrated at both ends.
                best=vals[0],1-2*offset,mass_edge(mp.mpf(1)/16)
        return best


def theta_tail_check():
    # C2 cutoff for this finite comparison. The proof uses a smooth cutoff.
    with mp.workdps(85):
        gamma=mp.im(mp.zetazero(1))
        def theta(u):
            return 2*mp.exp(u/2)*sum(z*(2*z-3)*mp.exp(-z) for z in
                (mp.pi*n*n*mp.exp(2*u) for n in range(1,11)))
        for L in map(mp.mpf,['.8','1','1.2']):
            delta=mp.exp(-2*L)
            def chi(u):
                if u<=L-delta:
                    return mp.mpf(1)
                if u>=L:
                    return mp.mpf(0)
                x=(L-u)/delta
                return x**3*(10-15*x+6*x*x)
            def wave(u):
                return 2*theta(u)*mp.cos(gamma*u)*(-gamma**2-mp.mpf('.25'))
            inside=mp.quad(lambda u:chi(u)*wave(u),[0,L-delta,L])
            outside=mp.quad(lambda u:(1-chi(u))*wave(u),[L-delta,L,2,3])
            assert abs(inside+outside)<mp.mpf('1e-70')
            print("theta cutoff",float(L),mp.nstr(inside,11),mp.nstr(inside+outside,4))


def main():
    import platform
    print(platform.python_version(),np.__version__,scipy.__version__,mp.__version__)
    basic_checks()
    shell_check()
    heat_coefficient()
    theta_tail_check()
    certify_positive('DH','.56175','.562','0',1,3,6400,(2700,600))
    for width, floor in [('.25','.872'),('.34558','.548'),('.34758','.541'),
                         ('.54831','.00085'),('.55031','.00075')]:
        certify_positive('zeta',width,width,floor,2,6,1100,(1200,600))
    certify_positive('zeta','.69415','.69415','0.00000001',2,6,1800,(1500,900))
    certify_dh_negative()
    for n in [128,512,2048,8192,32768]:
        root=optimize.brentq(lambda L: ground('DH',L,n,1)[0],.558,.568,xtol=3e-13)
        g=ground('DH',root,n,1)[2]
        print("DH root",n,root,ground('DH',root,n,-1)[0],edge_mass(g,1/16),edge_mass(g,1/64),flush=True)
    flow()
    for width in [mp.log(n)/2 for n in [2,3,4,5,7,8,9,11,13]]:
        b2_value, b2_density = b2(width)
        dh_value, dh_parity, dh_vector = ground("DH",float(width),2048)
        print("controls at threshold",float(width),mp.nstr(b2_value,10),mp.nstr(b2_density,10),
              dh_value,dh_parity,edge_mass(dh_vector,1/16))
        runs=[high_ritz(str(float(width)),d) for d in [24,40,56]]
        print("high precision",float(width),*[mp.nstr(t[0],11) for t in runs],
              runs[-1][1],mp.nstr(runs[-1][2],8),flush=True)
    twice=high_ritz(".805",40,76)[0]
    assert abs(twice-high_ritz(".805",40)[0])<mp.mpf('1e-45')


if __name__=="__main__":
    main()
