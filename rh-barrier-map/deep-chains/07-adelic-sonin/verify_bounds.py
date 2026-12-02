"""Outward bounds for the genuine quotient lowest eigenvalue at log(lambda)=3/4."""
from fractions import Fraction as F
from itertools import product
import mpmath as mp

iv=mp.iv

def en(q):
    return iv.mpf(q.numerator)/q.denominator

def first_energy(c):
    # Imaginary-axis Dirichlet odd sector, finite trial and derivative-tail bound.
    # The first member lies in residue 1: the other sector >=7c by its oscillator.
    def negative(E,lower):
        old=None
        n=0
        for idx in range(45):
            j=4*idx+1
            diag=c*(2*j+1)+iv.mpf(2*j*j+2*j+3)/4-en(E)
            if idx==44 and lower:
                diag-=iv.mpf((j+2)*(j+1))/4
            if old is not None:
                diag-=iv.mpf(j*(j-1)*(j-2)*(j-3))/(16*old)
            assert diag.a>0 or diag.b<0
            n+=int(diag.b<0)
            old=diag
        return n
    lo,hi=F(85),F(88)
    assert c*7>en(hi) and negative(lo,True)==0 and negative(hi,False)==1
    for _ in range(145):
        mid=(lo+hi)/2
        a,b=negative(mid,False),negative(mid,True)
        assert a==b
        if a: hi=mid
        else: lo=mid
    return iv.mpf([en(lo).a,en(hi).b])

def norm_lower(c,E):
    # Interval Taylor at 1, at cell midpoints on [1, 7/4].
    K=168
    B=[iv.mpf(1)]
    for j in range(K):
        v=(j*(j+1)+c*c+E)*B[j]
        if j: v+=2*c*c*B[j-1]
        if j>=2: v+=c*c*B[j-2]
        B.append(-v/(2*(j+1)**2))
    C=max(abs(v).b for v in B[-3:])
    assert ((K*(K+1)+4*c*c+E)/(2*(K+1)**2)).b<1
    # same coefficient-sum bound holds for all j>=K since
    # (j+1)(j+2)>4c^2+E.
    err=C*(iv.mpf(3)/4)**(K+1)*4
    N=768
    width=iv.mpf(3)/(4*N)
    mass=iv.mpf(0)
    for k in range(N):
        t=1+(k+iv.mpf('.5'))*width
        f=iv.mpf(0)
        for coef in reversed(B):
            f=f*(t-1)+coef
        left=1+k*width
        right=left+width
        q=c*c*right**2+E
        speed=(q/(left+1)).b
        if k: speed=min(speed,iv.sqrt(q/(left**2-1)).b)
        mag=max(iv.mpf(0),abs(f).a-err-speed*width/2)
        mass+=width*mag**2
    return mass.a

def local_bound(P,ell,d):
    # Expand A(t)/A(-t) in log-shifts and bound the localized cosine transform.
    J=44
    data=[]
    tail=iv.mpf(0)
    for p in P:
        r=1/iv.sqrt(p)
        data.append([(-1,r)]+[(k,(1-r*r)*r**k) for k in range(J+1)])
        tail+=(1+r)*r**(J+1)*mp.iv.fprod(1+2/iv.sqrt(q) for q in P if q!=p)
    cap=iv.mpf(0)
    for items in product(*data):
        root=iv.mpf(1)
        coef=iv.mpf(1)
        for p,(k,a) in zip(P,items):
            root*=iv.sqrt(p)**k
            coef*=a
        cap+=coef*min(iv.mpf(1), (2*d*iv.exp(ell+d)*root).b)
    return (cap+tail).b

if __name__=='__main__':
    iv.dps=64
    ell=iv.mpf(3)/4
    lam=iv.exp(ell)
    c=2*iv.pi*lam**2
    E=first_energy(c)
    N=norm_lower(c,E)
    print('first seed energy',E,'mass [1,1.75] lower',N)
    for P,delta,R in [((2,),'0.015',12),((2,3),'0.0025',32)]:
        d=iv.mpf(delta)
        cap=local_bound(P,ell,d)
        lo=2*ell+d*(1-cap)
        C=2**len(P)/(iv.pi*lam)
        dmax=1
        for p in P: dmax*=p
        hi=2*iv.log(lam*R)+2*C*C/(R*(1-(iv.mpf(dmax)/R)**2)*N)
        print('S',P,'local norm bound',cap,'rigorous bracket',lo.a,hi.b)
        assert cap<1 and N>0 and lo.a>1.5
    print('PASS')
