"""Directed interval arithmetic for one compact, exactly admissible witness."""
from fractions import Fraction as F
from math import comb
import mpmath as mp


def mul(a,b):
    z=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j]+=x*y
    return z


def polyval(a,x):
    y=0
    for c in reversed(a):
        y=y*x+c
    return y


def autocorrelation(g):
    # Integral from -1+2s to 1 of g(t)g(t-2s) dt, 0<=s<=1.
    n=len(g)
    a=[F(0)]*(2*n)
    for i,gi in enumerate(g):
        for j,gj in enumerate(g):
            for k in range(j+1):
                r=i+k+1
                v=gi*gj*comb(j,k)*(-2)**(j-k)/r
                a[j-k]+=v
                for l in range(r+1):
                    a[j-k+l]-=v*comb(r,l)*(-1)**(r-l)*2**l
    return [v/a[0] for v in a]


def main():
    iv=mp.iv
    iv.dps=50
    enc=lambda q: iv.mpf(q.numerator)/q.denominator
    L=F(3,4)
    # -1-P2/2+P4 = (-3 -36 t^2 +35 t^4)/8 (P4(0)=3/8).
    h=mul([1,0,-2,0,1],[F(-3,8),0,F(-36,8),0,F(35,8)])
    g=[h[j]-(4/L**2)*(j+1)*(j+2)*h[j+2] if j+2<len(h) else h[j] for j in range(len(h))]
    g=list(map(F,g))
    corr=autocorrelation(g)
    assert corr[0]==1 and sum(corr)==0
    # Antiderivative of (1-C(s))/s vanishing at zero.
    primitive=[F(0)]+[-corr[j]/j for j in range(1,len(corr))]
    h0=-iv.euler-iv.pi/2-3*iv.log(2)-iv.log(iv.pi)
    z=iv.exp(-enc(L))
    tail=iv.log((1+z)/(1-z))+2*iv.atan2(z,1)
    prime=lambda p,m: 2*iv.log(p)/iv.sqrt(p**m)*polyval(
        [enc(v) for v in corr],iv.log(p**m)/(2*enc(L)))
    for count in (32,128,512):
        area=iv.mpf(0)
        old=F(0)
        for j in range(count):
            a,b=F(j,count),F(j+1,count)
            end=polyval(primitive,b)
            weight=end-old
            assert weight>=0
            old=end
            va,vb=enc(2*L*a),enc(2*L*b)
            def ratio(x):
                return 2*x/(iv.exp(x)-iv.exp(-x))
            lo=iv.exp(va/2)*ratio(vb)
            hi=iv.exp(vb/2)*(ratio(va) if j else 1)
            area+=enc(weight)*iv.mpf([lo.a,hi.b])
        q2=h0+tail+area-prime(2,1)-prime(2,2)
        full=q2-prime(3,1)
        print('N',count,'Q_{2}/norm^2',q2,'Q_full(same trial)/norm^2',full)
        assert q2.b<0 and full.a>0
    print('PASS')


if __name__=='__main__':
    main()
