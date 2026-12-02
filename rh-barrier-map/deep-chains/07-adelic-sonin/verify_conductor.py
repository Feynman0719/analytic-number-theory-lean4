"""Gaussian shell lift, phase derivative, and signed small-gap certificates."""
from itertools import combinations
from math import prod
import mpmath as mp

def divisors(P):
    return [(prod(ds),(-1)**k) for k in range(len(P)+1) for ds in combinations(P,k)]

def packet(ctx,ds):
    norm=q=ctx.mpf(0)
    for d,s in ds:
        for e,t in ds:
            rate=ctx.pi*(ctx.mpf(1)/d**2+ctx.mpf(1)/e**2)
            a=s*t*ctx.sqrt(ctx.pi/rate)/(2*d*e)
            norm+=a
            q+=a*(-ctx.euler-2*ctx.log(2)-ctx.log(rate))
    return norm,q

def b(t,P):
    total=mp.re(mp.digamma(mp.mpf(1)/4+.5j*t))-mp.log(mp.pi)
    for p in P:
        z=mp.exp(1j*t*mp.log(p))/mp.sqrt(p)
        total-=2*mp.log(p)*mp.re(z/(1-z))
    return total

def phase(t,P):
    L=lambda z: mp.pi**(-z/2)*mp.gamma(z/2)*mp.fprod(1/(1-p**(-z)) for p in P)
    return L(mp.mpf('.5')-1j*t)/L(mp.mpf('.5')+1j*t)

def main():
    mp.mp.dps=55
    mp.iv.dps=50
    iv=mp.iv
    for P in ((2,),(2,3)):
        ds=divisors(P)
        norm,q=packet(mp,ds)
        def density(t):
            z=mp.mpf(1)/2-1j*t
            H=mp.gamma(z/2)*mp.pi**(-z/2)/2
            A=mp.fprod(1-mp.exp(-1j*t*mp.log(p))/mp.sqrt(p) for p in P)
            return abs(H*A)**2*b(t,P)/mp.pi
        qp=mp.quad(density,[0,1,3,8,15,30,55,95])
        t=mp.mpf('2.25')
        residual=abs(1j*mp.diff(lambda v:phase(v,P),t)/phase(t,P)-b(t,P))
        assert abs(q-qp)<mp.mpf('1e-48') and residual<mp.mpf('1e-50')
        delta=iv.mpf('1e-14')
        weight=sum(iv.sqrt((1+iv.log(d))/d) for d,s in ds)
        error=7*weight*iv.sqrt(delta*(2-iv.log(delta)))
        # ||exp(-pi x^2)||_weighted <= 2; corrected dual-gap perturbation.
        n0,q0=packet(iv,ds)
        top=q0+2*error*(4*weight+error)
        print('S',P,'symbol bottom (support only)',mp.nstr(b(0,P),29),
              'Gaussian norm and Q',mp.nstr(norm,20),mp.nstr(q,25),
              'phase/Mellin errors',mp.nstr(residual,3),mp.nstr(abs(q-qp),3))
        print('small gap lambda=1e-14 corrected Q upper',top.b)
        assert top.b<0
    print('PASS')

if __name__=='__main__': main()
