"""Check the two limiting divisor-Gram formulae on finite sets of primes."""
import itertools
import mpmath as mp
from sympy import divisors
mp.mp.dps = 75
primes = (2,3,5,7,11,13)


def divisor_norm(coeff):
    inner = {}
    for n,c in coeff.items():
        for d in divisors(n):
            inner[d] = inner.get(d,0)+c
    return sum(d*abs(z)**2 for d,z in inner.items())


for rho in (mp.mpc('.75',2),mp.mpc('.58','14.13472514173469379')):
    z = rho+mp.mpf('.5')
    squarefree = {}
    for size in range(len(primes)+1):
        for subset in itertools.combinations(primes,size):
            n = int(mp.fprod(subset))
            squarefree[n] = (-1)**size * n**(-z)
    closed = mp.fprod(abs(1-p**(-z))**2+p**(-2*rho.real) for p in primes)
    err_mu = abs(divisor_norm(squarefree)-closed)
    # Powers through J, including the geometric cutoff in each inner row.
    J = 8
    pp = {p**a:mp.log(p)*p**(-a*z) for p in primes for a in range(1,J+1)}
    closed_pp = abs(sum(pp.values()))**2
    for p in primes:
        for a in range(1,J+1):
            closed_pp += p**a*abs(mp.log(p)*p**(-a*z)*(1-p**(-(J-a+1)*z))/(1-p**(-z)))**2
    err_pp = abs(divisor_norm(pp)-closed_pp)
    print(mp.nstr(rho,15),'finite mu K',mp.nstr(closed,25),'difference',mp.nstr(err_mu,6),
          'finite Lambda K',mp.nstr(closed_pp,25),'difference',mp.nstr(err_pp,6))
    assert max(err_mu,err_pp) < mp.mpf('1e-65')
beta = mp.mpf('.75')
model_zero = beta+mp.j*mp.pi/mp.log(2)
landau_example = mp.zeta(model_zero)*(1+2**(beta-model_zero))
print('positive-coefficient model at beta+i*pi/log(2)',mp.nstr(abs(landau_example),10))
assert abs(landau_example) < mp.mpf('1e-70')

# Enclose the gamma-weighted diagonal for a sparse integer vector.
# For integral shape 18 the finite Poisson sum is exact.
import math
import json
from pathlib import Path
iv = mp.iv
iv.dps = 55
test = {1:2,2:-3,4:3,8:-3,16:2}
diag = iv.mpf(0)
for m,x in test.items():
    for n,y in test.items():
        for d in divisors(math.gcd(m,n)):
            ell = m*n//(d*d)
            a = 2*iv.pi*ell
            v = iv.exp(-a)*sum(a**j/math.factorial(j) for j in range(18))
            diag += 2*x*y*v/iv.sqrt(ell)
assert diag < iv.mpf('-3.25') and diag > iv.mpf('-3.26')
spec = 0
for f in json.loads((Path(__file__).resolve().parent/'values.json').read_text()):
    if f['k']==36:
        spec += mp.mpf(f['omega'])*mp.mpf(f['central'])*sum(x*mp.mpf(f['lambda'][n]) for n,x in test.items())**2
print('k=36 gamma-weighted diagonal enclosure',diag)
print('same sparse vector spectral Q',mp.nstr(spec,30),'off-diagonal',mp.nstr(spec-mp.mpf(diag.mid),30))

# Explicit operator-norm majorants for N=floor(k^(1/4)); no Bessel underflow.
for k in (4096,16384,65536):
    N = math.isqrt(math.isqrt(k))
    R, nu, shape = k//6, k-1, k//2
    x = 2*mp.pi*N**2
    assert x < shape
    total_weight_error = 2*N**2*mp.exp(shape-x+shape*mp.log(x/shape))
    mass_error = 2*mp.pi*mp.zeta(nu)*(2*mp.pi)**nu/mp.factorial(nu)
    assert mass_error < 1
    first = 8*mp.pi*mp.sqrt(R)*mp.zeta(nu)*(2*mp.pi*N*mp.sqrt(R))**nu/mp.factorial(nu)
    tail = 2*(1+8*N)*mp.mpf(2)**shape*mp.exp(-mp.pi*(R+1))/(1-mp.exp(-mp.pi))
    log_d = mp.log10(total_weight_error)
    log_o = mp.log10(N**2*(first+tail))
    print('short bound k,N',k,N,'log10 ||D-2K|| <=',mp.nstr(log_d,12),'log10 ||O|| <=',mp.nstr(log_o,12))
    assert log_o < -100 and log_d < -100
