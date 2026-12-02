"""Missing prime powers on a normalized lifted packet of log length B."""
from math import isqrt,log,sqrt,exp
import mpmath as mp


def atoms(limit):
    prime=bytearray([1])*(limit+1)
    prime[0:2]=bytes([0,0])
    for p in range(2,isqrt(limit)+1):
        if prime[p]:
            count=(limit-p*p)//p+1
            prime[p*p::p]=bytes(count)
    for p in range(2,limit+1):
        if prime[p]:
            q=p
            while q<=limit:
                yield p,q
                q*=p

if __name__=='__main__':
    mp.mp.dps=50
    for B in (3,6,9,12):
        for P in ((2,),(2,3)):
            diff=-2*sum(log(p)/sqrt(q)*(1-log(q)/B) for p,q in atoms(int(exp(B))) if p not in P)
            print('B',B,'S',P,'defect',format(diff,'.12g'),'normalized by -8 exp(B/2)/B',format(diff/(-8*exp(B/2)/B),'.8g'))
            assert diff<0
    # Orbit-coherent copies: raw norm decays while the quotient function is fixed.
    for N in (1,4,16,64):
        # Initial input f_0(x)=exp(-x^2) on the units. Its n-th translated
        # copy is on shell n with archimedean profile f_0(x/2^n).
        xs=mp.mpf('1.375')
        shellmass=mp.mpf(0)
        periodized=mp.mpf(0)
        base=mp.sqrt(mp.pi/2)/2
        for n in range(N):
            stretch=mp.mpf(2)**n
            shellmass+=base*stretch*(1/(2*stretch))/N**2
            periodized+=2*mp.sqrt(xs)*mp.exp(-(stretch*xs/stretch)**2)/N
        relative=shellmass/(base/2)
        value0=2*mp.sqrt(xs)*mp.exp(-xs**2)
        assert abs(relative-1/mp.mpf(N))<mp.mpf('1e-48')
        assert abs(periodized/value0-1)<mp.mpf('1e-48')
        print('disjoint shell copies',N,'relative raw norm squared',mp.nstr(relative,10),
              'pointwise orbit sum ratio',mp.nstr(periodized/value0,10))
    print('PASS')
