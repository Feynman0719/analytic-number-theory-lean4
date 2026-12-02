"""Direct Fourier/Green, resonant finite part and quadratic packet checks."""
import sys
import platform
from functools import lru_cache
from math import gcd, isqrt
import mpmath as m

m.mp.dps = int(sys.argv[1]) if len(sys.argv)>1 else 54
refine = (m.mp.dps >= 60)
N = 16 if refine else 13
j,p=m.j,m.pi

def out(name,*args):
    print(name,*(m.nstr(a,17) for a in args),flush=True)
def check(err,limit):
    assert abs(err)<m.mpf(limit),(err,limit)
def L(s):
    return p**(-s/2)*m.gamma(s/2)*m.zeta(s)
def A(s): return L(2*s)
def B(s): return L(2*s-1)
@lru_cache(None)
def data(s):
    return A(s),B(s),m.diff(A,s)*B(s)-m.diff(B,s)*A(s)
@lru_cache(None)
def divisor_coeff(s,n):
    return sum((m.mpf(n)/d**2)**(s-m.mpf('.5')) for d in range(1,n+1) if n%d==0)
def const(s,y):
    a,b,_=data(s)
    return a*y**s+b*y**(1-s)
def modes(s,y,nmax):
    return [2*m.sqrt(y)*divisor_coeff(s,n)*m.besselk(s-m.mpf('.5'),2*p*n*y)
            for n in range(1,nmax+1)]
def E(s,x,y,nmax):
    return const(s,y)+2*sum(v*m.cos(2*p*n*x) for n,v in enumerate(modes(s,y,nmax),1))
@lru_cache(None)
def nodes(n):
    return list(zip(*m.gauss_quadrature(n+(8 if refine else 0),'legendre')))
def quad(f,a,b,n):
    return (b-a)/2*sum(w*f((a+b)/2+(b-a)*x/2) for x,w in nodes(n))

# Direct integral of |T E|² and (T E)² over the circular-bottom fundamental domain.
# Pack two integrals separately in a 2-vector so Bessel evaluations are shared.
def volbase(s):
    def curved(theta):
        x,y=m.sin(theta),m.cos(theta)
        c=[const(s,y)]+[2*v for v in modes(s,y,N)]
        mom=[1-2*x]+[-m.sin(2*p*k*x)/(p*k) for k in range(1,2*N+1)]
        f,g=0,0
        for k,u in enumerate(c):
            for l,v in enumerate(c):
                h=(mom[k+l]+mom[abs(k-l)])/2
                f+=h*u*m.conj(v)
                g+=h*u*v
        return m.matrix([f.real,g])*m.sin(theta)/y**2
    def above(y):
        c=modes(s,y,N)
        return m.matrix([2*sum(abs(v)**2 for v in c),2*sum(v*v for v in c)])/y**2
    # mpmath vector summation with an explicitly typed additive identity
    def vquad(f,a,b,n):
        return (b-a)/2*sum((w*f((a+b)/2+(b-a)*x/2) for x,w in nodes(n)),m.matrix([0,0]))
    return vquad(curved,0,p/6,32)+sum((vquad(above,m.mpf(lo),m.mpf(hi),28)
        for lo,hi in [(1,2),(2,4),(4,8),(8,14)]),m.matrix([0,0]))

def ms(s,t,y):  # bilinear continuation, conjugation applied by caller
    return sum(u*v*y**(a+b-1)/(a+b-1) for a,u in [(s,A(s)),(1-s,B(s))]
               for b,v in [(t,A(t)),(1-t,B(t))])
def boundary(s,y):
    a,b,_=data(s)
    derivative=s*a*y**(s-1)+(1-s)*b*y**(-s)
    return derivative*m.conj(const(s,y))-const(s,y)*m.conj(derivative)
def oscill(s,y):
    a,b,_=data(s)
    return (a*a*y**(2*s-1)-b*b*y**(1-2*s))/(2*s-1)+2*a*b*m.log(y)

def reduced(D):
    for a in range(1,isqrt(abs(D)//3)+1):
        for b in range(-a,a+1):
            c,r=divmod(b*b-D,4*a)
            if not r and a<=c and not ((abs(b)==a or a==c) and b<0) and gcd(a,gcd(abs(b),c))==1:
                yield a,b,c
def packet(s,d):
    H=m.sqrt(d)/2
    vals=[]
    for a,b,c in reduced(-d):
        vals.append(E(s,-m.mpf(b)/(2*a),H/a,N+7))
    h=len(vals)
    # All tested d are primes congruent to 3 mod 4 and d>4.
    chars=[0]+[1 if pow(n,(d-1)//2,d)==1 else -1 for n in range(1,d)]
    expected=m.gamma(s)*(H/p)**s*m.zeta(s)*m.dirichlet(s,chars)
    out('CM d,h, |principal|, |other sum|, |packet|, Hecke error, second mean',
        d,h,abs(vals[0]),abs(sum(vals[1:])),abs(sum(vals)),abs(sum(vals)-expected),sum(abs(v)**2 for v in vals)/h)
    check(sum(vals)-expected,'1e-40')
    return vals

def geodesic(s):
    r=m.sqrt(5)/2
    length=4*m.log((1+m.sqrt(5))/2)
    def v(u):
        return E(s,m.mpf('.5')+r*m.tanh(u),r/m.cosh(u),N+9)
    # Reflection about x=1/2 implies equal halves.
    actual=2*quad(v,0,length/2,38)
    expected=5**(s/2)*p**(-s)*m.gamma(s/2)**2*m.zeta(s)*m.dirichlet(s,[0,1,-1,-1,1])
    out('real D=5 length, |period|, Hecke error',length,abs(actual),abs(actual-expected))
    check(actual-expected,'1e-32')

def run(s):
    a,b,c=data(s)
    lam=s*(1-s)
    out('s, |zeta|, Im lambda, |A|, |B|, finite part C',s,abs(m.zeta(s)),lam.imag,abs(a),abs(b),c)
    base=volbase(s)
    for y in map(m.mpf,[1,2,8]):
        # Add the ordinary cusp strip from 1 to Y by scalar quadrature.
        vol=base[0]+quad(lambda t: abs(const(s,m.exp(t)))**2*m.exp(-t),0,m.log(y),56)
        bil=base[1]+quad(lambda t: const(s,m.exp(t))**2*m.exp(-t),0,m.log(y),56)
        cross_res=bil-oscill(s,y)
        closed=(oscill(s,y)+c).real if s.real==m.mpf('.5') else ms(s,m.conj(s),y).real
        flux=-boundary(s,y)
        out('Y, direct norm, -W/i, relative norm discrepancy, normalized flux defect, relative C discrepancy',
            y,vol,(flux/j).real,abs(vol/closed-1),abs(flux-2*j*lam.imag*vol)/vol,abs(cross_res/c-1))
        check(vol/closed-1,'1e-18');check(cross_res/c-1,'1e-17')
        check((flux-2*j*lam.imag*vol)/vol,'1e-17')
    h=m.mpf('1e-14')
    sym=(ms(s,s+h,2)+ms(s,s-h,2))/2-oscill(s,2)
    out('resonance symmetric difference rel error',abs(sym/c-1))
    check(sym/c-1,'1e-24')
    for d in [23,47,163]: packet(s,d)
    geodesic(s)

if __name__=='__main__':
    print('Python',platform.python_version(),'mpmath',m.__version__,'dps',m.mp.dps,'base Fourier N',N,flush=True)
    rho=m.zetazero(1)
    run(rho)
    run(m.mpf('.75')+2*j)
    print('PASS')
