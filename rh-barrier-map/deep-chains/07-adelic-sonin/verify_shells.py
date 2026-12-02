"""p-adic shells, infinite tails, two-place tensor test and additive Poisson."""
from fractions import Fraction as F
from itertools import product
import mpmath as mp


def ball(p,n):
    return F(p)**(-n)


def measure(p,n):
    return ball(p,n)*(1-F(1,p))


def K(p,m,n):
    return ball(p,n)*int(m>=-n)-ball(p,n+1)*int(m>=-n-1)


def inner_fourier(p,n,j):
    low=min(-n-1,-j-1)
    high=max(-n,-j)
    return (sum(measure(p,m)*K(p,m,n)*K(p,m,j) for m in range(low,high))
            +ball(p,high)*K(p,high,n)*K(p,high,j))


def check(p):
    for n,j in product(range(-5,6),repeat=2):
        assert inner_fourier(p,n,j)==(measure(p,n) if n==j else 0)
        assert measure(p,j)*K(p,j,n)==measure(p,n)*K(p,n,j)
    for m in range(-6,7):
        assert K(p,m,0)-K(p,m,-1)/p == (int(m==0)-F(int(m==-1),p))
    # Independent character sum on p^-A Z_p / p^B Z_p.
    A,B=2,3
    N=p**(A+B)
    for n in range(-A,B):
        residues=[j for j in range(N) if j and j%p**(A+n)==0 and j%p**(A+n+1)!=0]
        for m in range(-B,A):
            k=p**(B+m)
            num=mp.fsum(mp.exp(2j*mp.pi*j*k/N) for j in residues)/p**B
            exact=K(p,m,n)
            assert abs(num-mp.mpf(exact.numerator)/exact.denominator)<mp.mpf('1e-48')
    # Transform of f(p x) on each p-adic test shell. Across the real
    # coordinate the Gaussian contributes the reciprocal Jacobian 1/p.
    for n,m in product(range(-4,5),repeat=2):
        assert K(p,m,n-1)==p*K(p,m-1,n)
    print('shell p',p,'Gram/symmetry 121 rational pairs; character grid',N,'PASS')


def unit_smooth(n, primes):
    for p in primes:
        while n%p==0:
            n//=p
    return n==1


def poisson():
    # f=Gaussian times indicators Z_p; the additive lattice sum runs over Z.
    u=mp.mpf(2)
    def theta(x,primes):
        return (int(primes is None)+2*mp.fsum(mp.exp(-mp.pi*(n*x)**2)
                 for n in range(1,25) if primes is None or unit_smooth(n,primes)))
    residual=theta(u,None)-theta(1/u,None)/u
    assert abs(residual)<mp.mpf('1e-53')
    print('full additive Poisson u=2, residual',mp.nstr(residual,5))
    for S in ((2,),(2,3)):
        dif=theta(u,S)-theta(1/u,S)/u
        print('unit sum',S,'lhs minus additive zero-term correction',mp.nstr(dif-(1/u-1),32))
        assert abs(dif-(1/u-1))>mp.mpf('1e-10')
    # Rational Plancherel for a nonseparable shell tensor.
    coeff={(-2,1):F(2,3),(0,0):F(-3,4),(1,-1):F(5,7)}
    norm=sum(v*v*measure(2,i)*measure(3,j) for (i,j),v in coeff.items())
    image=sum(v*w*inner_fourier(2,i,k)*inner_fourier(3,j,l)
              for (i,j),v in coeff.items() for (k,l),w in coeff.items())
    print('tensor norm squared',norm,'Fourier norm squared',image)
    assert norm==image


if __name__=='__main__':
    mp.mp.dps=60
    for p in (2,3): check(p)
    poisson()
    print('PASS')
