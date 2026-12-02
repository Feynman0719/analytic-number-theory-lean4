"""Level-one weight-zero Eisenstein checks. Run with Python 3 and mpmath 1.3."""
import sys
from functools import lru_cache
from math import isqrt
from platform import python_version
import mpmath as mp

mp.mp.dps = int(sys.argv[1]) if len(sys.argv) > 1 else 46
extra_nodes = int(sys.argv[2]) if len(sys.argv) > 2 else 0
p, j = mp.pi, mp.j
def show(name, *values):
    print(name, *(mp.nstr(x, 18) for x in values), flush=True)
def close(a, b, tol):
    assert abs(a-b) <= mp.mpf(tol), (a,b,tol)
def L(s):
    return mp.pi**(-s/2)*mp.gamma(s/2)*mp.zeta(s)
def Mell(b,g,w):
    return L(w+b-1)*L(w+1-b)*L(w+j*g)*L(w-j*g)/L(2*w)

@lru_cache(None)
def coeff(s,n):
    nu = s-mp.mpf('.5')
    return sum((mp.mpf(n)/(d*d))**nu for d in range(1,isqrt(n)+1) if n%d==0) + sum(
        (mp.mpf(n)/((n//d)**2))**nu for d in range(1,isqrt(n)+1) if n%d==0 and d*d!=n)

def modes(s,y,N):
    return [2*mp.sqrt(y)*coeff(s,n)*mp.besselk(s-mp.mpf('.5'),2*p*n*y) for n in range(1,N+1)]
def residual(s,y,N):
    return 2*sum(abs(a)**2 for a in modes(s,y,N))
def tail(q,N):
    return q**(N+1)*((N+1)-N*q)/(1-q)**2

@lru_cache(None)
def nodes(n):
    xs,ws=mp.gauss_quadrature(n+extra_nodes,'legendre')
    return list(zip(xs,ws))
def quad(f,a,b,n):
    return (b-a)/2*sum(w*f((a+b)/2+(b-a)*x/2) for x,w in nodes(n))

print('Python',python_version(),'mpmath',mp.__version__,'dps',mp.mp.dps,'extra_nodes',extra_nodes,flush=True)
rho=mp.zetazero(1)
s=rho/2
b,g=rho.real,rho.imag
B=L(rho-1)
def torus_i(s,N):
    return L(2*s)+L(2*s-1)+2*sum(modes(s,1,N))
def hecke_i(s):
    return 2*p**(-s)*mp.gamma(s)*mp.zeta(s)*mp.dirichlet(s,[0,1,0,-1])
for t in (s,rho):
    a,h=torus_i(t,18),hecke_i(t)
    show('CM at s, |Fourier|, |Hecke|, error',t,abs(a),abs(h),abs(a-h))
    close(a,h,'1e-40')
assert abs(hecke_i(s))>4*tail(mp.exp(-2*p),18)+mp.mpf('1e-40')
show('CM Fourier truncation error upper bound',4*tail(mp.exp(-2*p),18))

# Sampled x-integral against independent coefficient-square sum. Trapezoidal
# rule is exact for the finite trigonometric polynomial with this grid.
y=mp.mpf('.83')
a=modes(s,y,19)
c=L(2*s)*y**s+B*y**(1-s)
P=lambda x: c+2*sum(v*mp.cos(2*p*n*x) for n,v in enumerate(a,1))
I=sum(abs(P(mp.mpf(k)/47))**2 for k in range(47))/47
Q=abs(c)**2+2*sum(abs(v)**2 for v in a)
show('Parseval x mean, residual, discrepancy',I,Q-abs(c)**2,abs(I-Q))
close(I,Q,'1e-38')

# Direct K-product quadrature and an independently truncated positive n-series.
smod=(mp.mpf('.75')+2*j)/2
beta,gamma=2*smod.real,2*smod.imag
w=mp.mpf(18)
nu=smod-mp.mpf('.5')
f=lambda x: x**(w-1)*abs(mp.besselk(nu,x))**2
J=sum(quad(f,a,b,44) for a,b in [(0,1),(1,5),(5,15),(15,35),(35,85)])
D=mp.fsum(abs(coeff(smod,n))**2/mp.mpf(n)**w for n in range(1,151))
lhs=8*J*D/(2*p)**w
rhs=Mell(beta,gamma,w)
show('Mellin quadrature times D_150, quotient, relative discrepancy',lhs,rhs,abs(lhs/rhs-1))
assert abs(lhs/rhs-1)<mp.mpf('1e-28')

# Small-y leading coefficient at an actual zero, and large-y coefficient.
C=L(3-2*b)*abs(L(2-b+j*g))**2/L(4-2*b)
show('small y leading residue',C)
for y in map(mp.mpf,['.08','.04','.02','.01']):
    N=int(mp.ceil(4/y))
    R=residual(s,y,N)
    show('small y, y^(1-beta) R/C, absolute tail bound',y,y**(1-b)*R/C,8*tail(mp.exp(-4*p*y),N))
for y in map(mp.mpf,['4','12','40','400']):
    show('large y, R exp(4 pi y)/2',y,residual(s,y,3)*mp.exp(4*p*y)/2)

# Probe genuine removable points versus the generic beta=.75 Fourier model.
for bb,gg in [(b,g),(beta,gamma)]:
    for pole in [2-bb,bb,1+j*gg]:
        for h in map(mp.mpf,['1e-5','1e-10']):
            show('b, pole, h, |h M(pole+h)|',bb,pole,h,abs(h*Mell(bb,gg,pole+h)))

# A genuine denominator resonance (no assumption on other zeros).
w0=rho/2
num=L(w0+b-1)*L(w0+1-b)*L(w0+j*g)*L(w0-j*g)
res=num/(2*mp.diff(L,rho))
for h in map(mp.mpf,['1e-6','1e-12']):
    probe=h*Mell(b,g,w0+h)
    show('denominator zero w0, h, residue, relative error',w0,h,res,abs(probe/res-1))
    assert abs(probe/res-1)<100*h

# Show explicitly which automorphy is lost when the growing seed is deleted.
def forced(y):
    return L(2*smod-1)*y**(1-smod)+2*sum(modes(smod,y,35))
gap=forced(mp.mpf(2))-forced(mp.mpf('.5'))
expected=-L(2*smod)*(2**smod-2**(-smod))
show('artificial inversion defect |F(2i)-F(i/2)|, discrepancy',abs(gap),abs(gap-expected))
close(gap,expected,'1e-40')

# A full modular fundamental-domain check of the single-series truncated norm.
# Below y=1 integrate the two arcs |x| >= sin(theta), y=cos(theta).
def curved(theta):
    y=mp.cos(theta)
    x=mp.sin(theta)
    a=modes(s,y,10)
    c=L(2*s)*y**s+B*y**(1-s)
    amplitudes=[c]+[2*v for v in a]
    def moment(n):
        return 1-2*x if n==0 else -mp.sin(2*p*n*x)/(p*n)
    q=sum(mp.re(v*mp.conj(u))*(moment(k-l)+moment(k+l))/2
          for k,v in enumerate(amplitudes) for l,u in enumerate(amplitudes))
    return q*mp.sin(theta)/y**2
low=quad(curved,0,p/6,26)
upper=sum(quad(lambda y: residual(s,y,7)/y**2,mp.mpf(a),mp.mpf(bb),24)
          for a,bb in [(1,2),(2,4),(4,8)])
for Y in map(mp.mpf,['1','2','8']):
    norm=low+upper+abs(B)**2*(Y**(1-b)-1)/(1-b)
    exact=abs(B)**2*Y**(1-b)/(1-b)
    show('Maass-Selberg Y, domain norm, boundary norm, relative error',Y,norm,exact,abs(norm/exact-1))
    assert abs(norm/exact-1)<mp.mpf('1e-17')

# Genuine and synthetic tests on compact positive seeds, and a finite-part Gram.
def bump(y):
    u=(y-mp.mpf('1.5'))*4
    return mp.exp(-1/(1-u*u)) if abs(u)<1 else mp.mpf(0)
def pair(t,power,n,model=False):
    bb=2*t.real
    def v(y):
        const=L(2*t-1)*y**(1-t)
        if not model: const+=L(2*t)*y**t
        return bump(y)**power*(abs(const)**2+residual(t,y,6))/y**2
    return quad(v,mp.mpf('1.25'),mp.mpf('1.75'),n)
u=pair(s,1,44)
v=pair(s,2,44)
eig=[(v+sign*mp.sqrt(v*v+4*u*u))/2 for sign in [-1,1]]
show('genuine bump I, I_psi^2, Gram eigenvalues',u,v,*eig)
assert eig[0]<0<eig[1]
iv=pair(smod,1,44,True)
show('artificial A=0 beta=.75 bump I, genuine |A|',iv,abs(L(2*smod)))
assert iv>0 and abs(L(2*smod))>0
# Finite part for the product F itself, at the genuine critical-line control.
# Compute Fourier coefficients of |E*|² by convolution, then integrate |F|².
def product_modes(y,N):
    tail_modes=modes(s,y,N)
    c=B*y**(1-s)
    aa=tail_modes[::-1]+[c]+tail_modes
    return [sum(aa[i+k]*mp.conj(aa[i]) for i in range(len(aa)-k)).real
            for k in range(2*N+1)]
def quartic_low(theta):
    y,x=mp.cos(theta),mp.sin(theta)
    d=product_modes(y,10)
    d=[d[0]]+[2*a for a in d[1:]]
    mom=[1-2*x]+[-mp.sin(2*p*k*x)/(p*k) for k in range(1,2*len(d)-1)]
    return sum(v*u*(mom[abs(k-l)]+mom[k+l])/2 for k,v in enumerate(d)
               for l,u in enumerate(d))*mp.sin(theta)/y**2
def quartic_tail(y):
    d=product_modes(y,8)
    P=abs(B)**2*y**(2-b)
    return ((d[0]-P)*(d[0]+P)+2*sum(a*a for a in d[1:]))/y**2
q=quad(quartic_low,0,p/6,24)+sum(quad(quartic_tail,mp.mpf(x),mp.mpf(y),24)
                                  for x,y in [(1,2),(2,4),(4,8)])-abs(B)**4/(3-2*b)
show('control quartic finite part',q)
show('actual toroidal s=rho1, bump integral',pair(rho,1,44))
print('PASS: finite numerical cross-checks')
