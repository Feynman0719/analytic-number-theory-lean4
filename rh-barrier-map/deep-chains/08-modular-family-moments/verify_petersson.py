"""Independent Petersson kernels, divisor-Gram tests and weighted family means."""
import json
import math
from pathlib import Path
from functools import lru_cache
import mpmath as mp
import numpy as np
import scipy
from scipy import fft, special
from sympy import divisors, factorint, mobius

mp.mp.dps = 65
ROOT = Path(__file__).resolve().parent
forms = json.loads((ROOT/'values.json').read_text())
points = (mp.zetazero(1), mp.mpc('.75',2))


@lru_cache(None)
def ds(n):
    return list(divisors(n))


def amp(n, s, kind):
    if kind == 'mu':
        weight = int(mobius(n))
    else:
        factors = factorint(n)
        weight = mp.log(next(iter(factors))) if len(factors)==1 else 0
    return weight * mp.exp(-s*mp.log(n))


def scalar_trace(k,m,n,C):
    nu = k-1
    out = mp.mpf(int(m==n))
    for c in range(1,C+1):
        klo = sum(mp.cospi(mp.mpf(2)*((m*x+n*pow(x,-1,c))%c)/c)
                  for x in range(c) if math.gcd(x,c)==1)
        out += 2*mp.pi*klo/c*mp.besselj(nu,4*mp.pi*mp.sqrt(m*n)/c)
    bound = 2*mp.pi*(2*mp.pi*mp.sqrt(m*n))**nu/(mp.factorial(nu)*(nu-1)*mp.mpf(C)**(nu-1))
    return out,bound


def geo_twists(k, indices):
    nu = k-1
    rlast = 1
    while special.gammaincc(k//2,2*np.pi*rlast)>1e-34:
        rlast += 1
    r = np.arange(1,rlast+1)
    ell = np.array(indices)
    weights = 2*special.gammaincc(k//2,2*np.pi*r)/np.sqrt(r)
    diagonal = 2*special.gammaincc(k//2,2*np.pi*ell)/np.sqrt(ell)
    off = np.zeros(len(ell))
    lognum = (np.log(2*np.pi) + nu*np.log(2*np.pi*np.sqrt(ell.max()))
              + special.logsumexp(np.log(weights) + nu/2*np.log(r)) - special.gammaln(nu+1)-np.log(nu-1))
    cmax = max(1, int(np.ceil(np.exp((lognum-np.log(3e-13))/(nu-1)))))
    arg = 4*np.pi*np.sqrt(np.outer(r,ell))
    for c in range(1,cmax+1):
        units = np.array([a for a in range(c) if math.gcd(a,c)==1], dtype=int)
        inv = np.array([pow(int(a),-1,c) for a in units])
        residues = np.zeros((len(r),c), dtype=complex)
        residues[:,units] = np.exp((2j*np.pi/c)*(np.outer(r,inv)%c))
        klo_over_c = fft.ifft(residues,axis=1).real[:,ell%c]
        off += (2*np.pi)*((weights[:,None]*klo_over_c*special.jv(nu,arg/c)).sum(axis=0))
    # Ratio bound for the finite Poisson sum at r and r+1, then Deligne on Delta.
    ratio = np.exp(-2*np.pi + (k//2-1)*np.log1p(1/rlast))
    assert ratio < 1
    mass = 1 + np.exp(np.log(2*np.pi*special.zeta(nu,1)) + nu*np.log(2*np.pi) - special.gammaln(nu+1))
    rtail = 2*(1+4*np.sqrt(ell.max())*mass)*special.gammaincc(k//2,2*np.pi*rlast)*ratio/(1-ratio)
    print('geom k',k,'r <=',rlast,'c <=',cmax,'max twist c-tail bound',format(np.exp(lognum-(nu-1)*np.log(cmax)),'.2g'),
          'r-tail bound',format(rtail,'.2g'))
    return dict(zip(indices,diagonal)),dict(zip(indices,off))


def realq(v,mat):
    return np.vdot(v, mat@v).real


def run():
    print('mpmath',mp.__version__,'dps',mp.mp.dps,'numpy',np.__version__,'scipy',scipy.__version__)
    for k in (12,16,20,24,28,32,36,96,192):
        group = [f for f in forms if f['k']==k]
        lengths = sorted({int(k**t) for t in (.35,.65,.78)})
        limit = max(lengths)
        pairs = {(m,n):[m*n//(d*d) for d in ds(math.gcd(m,n))]
                 for m in range(1,limit+1) for n in range(1,limit+1)}
        diagonal,off = geo_twists(k, sorted({l for ls in pairs.values() for l in ls}))
        D = np.array([[sum(diagonal[l] for l in pairs[m,n]) for n in range(1,limit+1)] for m in range(1,limit+1)])
        O = np.array([[sum(off[l] for l in pairs[m,n]) for n in range(1,limit+1)] for m in range(1,limit+1)])
        B = np.array([[math.sqrt(d/n) if n%d==0 else 0 for n in range(1,limit+1)] for d in range(1,limit+1)])
        K = np.array([[sum(ds(math.gcd(m,n)))/math.sqrt(m*n) for n in range(1,limit+1)] for m in range(1,limit+1)])
        assert np.max(abs(B.T@B-K)) < 1e-14 and np.linalg.eigvalsh(K)[0] >= 1/(4*limit)
        print('  eigen-min K,D,Q',*(format(np.linalg.eigvalsh(A)[0],'.9g') for A in (K,D,D+O)))
        if group:
            for m,n in ((1,1),(1,2),(2,3)):
                spec = sum(mp.mpf(f['omega'])*mp.mpf(f['lambda'][m])*mp.mpf(f['lambda'][n]) for f in group)
                geo,err = scalar_trace(k,m,n,84)
                print('  scalar check',m,n,'discrepancy',mp.nstr(abs(spec-geo),6),'c-tail <=',mp.nstr(err,6))
                assert abs(spec-geo) < err + mp.mpf('1e-37')
            spectral_matrix = sum(float(f['omega'])*float(f['central'])*np.outer(
                np.array(f['lambda'][1:limit+1],float),np.array(f['lambda'][1:limit+1],float)) for f in group)
            discrepancy = np.max(abs(spectral_matrix-D-O))
            print('  max entry spectral-vs-geometric',format(discrepancy,'.4g'))
            assert discrepancy < 8e-11
            s = points[1]
            for kind in ('one','lambda2sq','central'):
                weights = [mp.mpf(f['omega'])*{'one':1,'lambda2sq':mp.mpf(f['lambda'][2])**2,
                           'central':mp.mpf(f['central'])}[kind] for f in group]
                R = sum(w*mp.mpc(*f['rs'][1]) for w,f in zip(weights,group))
                limit_R = mp.zeta(s)*mp.zeta(2*s)*(1+2**(-s) if kind=='lambda2sq' else 1)
                print('  R(model)',kind,mp.nstr(R,15),'E(model)' if kind=='one' else '',
                      mp.nstr((R-limit_R)/mp.zeta(2*s),14) if kind=='one' else '')
            res = 12*len(group)/(k-1)-1
            assert abs(sum(float(f['omega'])*float(f['sym1']) for f in group)/float(mp.zeta(2))-1-res) < 1e-14
        for N in lengths:
            for j,s in enumerate(points):
                for kind in ('mu','Lambda'):
                    v = np.array([complex(amp(n,s,kind)) for n in range(1,N+1)])
                    d,o = realq(v,D[:N,:N]),realq(v,O[:N,:N])
                    assert d+o >= -1e-12
                    print('  k N s amp D O Q 2K',k,N,('rho1','model')[j],kind,
                          *(format(a,'.10g') for a in (d,o,d+o,2*realq(v,K[:N,:N]))))
    print('PASS all tests')


if __name__ == '__main__':
    run()
