"""CM energy and principal-height split, odd primitive quadratic characters."""
import mpmath as m
from verify_flux import E,A,N,reduced,check,out,p,refine

def odd_L(v,d):
    k,k1=(v+1)/2,(2-v)/2
    h=m.mpf(d)/p
    def term(n):
        a=n*n/h
        chi=pow(n,(d-1)//2,d)
        sign=0 if chi==0 else (1 if chi==1 else -1)
        return n*sign*(a**(-k)*m.gammainc(k,a,m.inf)+a**(-k1)*m.gammainc(k1,a,m.inf))
    end=int(m.ceil(m.sqrt(h*(m.mp.dps+8)*m.log(10))))
    return m.fsum(term(n) for n in range(1,end+1))/(h**k*m.gamma(k))

v=m.mpf('1.5')
s=v/2+2*m.j
out('dps',m.mp.dps)
for d in (23,47,163,2039,10007):
    H=m.sqrt(d)/2
    lv=odd_L(v,d)
    if d<=163:
        char=[0]+[1 if pow(n,(d-1)//2,d)==1 else -1 for n in range(1,d)]
        check(lv-m.dirichlet(v,char),'1e-44')
    packet=list(reduced(-d))
    mainP=H**v*m.zeta(v)*lv/m.zeta(2*v)
    values=[E(s,-m.mpf(b)/(2*a),H/a,N+4) for a,b,c in packet]
    energy=m.fsum(abs(z)**2 for z in values)
    main=abs(A(s))**2*mainP
    err=abs(energy-main)/(m.sqrt(d)*(1+m.log(d))**2)
    out('d,h, energy, leading prediction, ratio, |remainder|/sqrt(d)/(1+log d)^2, principal energy share',
        d,len(values),energy,main,energy/main,err,abs(values[0])**2/energy)
print('PASS (finite samples, no asymptotic extrapolation)')

# The extremal truncated eigenvalues on the full conjugate pair.
from verify_flux import ms,oscill,data,quad,geodesic
a=2*s.real-1
for yy in ('1e8','1e16'):
    Y=m.mpf(yy)
    n=ms(s,m.conj(s),Y).real
    k=oscill(s,Y)+data(s)[2]
    lo=(n-abs(k))/Y**a
    hi=(n+abs(k))/Y**a
    pred=abs(A(s))**2*(1/a-1/abs(2*s-1))
    out('Y, scaled min, scaled max, predicted min, relative min error',Y,lo,hi,pred,abs(lo/pred-1))
    assert lo>0
# D=12 has no norm -1 unit. Two narrow classes, same unoriented geodesic.
# Its positive-norm fundamental unit is 2+sqrt(3).
def d12(t):
    r=m.sqrt(3)
    length=2*m.log(2+r)
    def value(x):
        return E(t,r*m.tanh(x),r/m.cosh(x),N+10)
    got=4*quad(value,0,length/2,54)
    char=[0,1,0,0,0,-1,0,-1,0,0,0,1]
    pred=12**(t/2)*p**(-t)*m.gamma(t/2)**2*m.zeta(t)*m.dirichlet(t,char)
    out('D=12 parameter, sum of two lengths, |period|, Hecke absolute error',t,2*length,abs(got),abs(got-pred))
    check(got-pred,'1e-32')
d12(s)
d12(v)
print('PASS (pair and real packet)')
