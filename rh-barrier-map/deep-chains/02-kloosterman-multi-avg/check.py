"""Finite checks for the level-one cusp-annihilating Kuznetsov chain. No writes."""
import cmath
from fractions import Fraction
from functools import lru_cache
from math import cos, exp, gcd, isqrt, pi
from platform import python_version

from mpmath import mp
import mpmath


@lru_cache(maxsize=None)
def divisors(n):
    small = [i for i in range(1, isqrt(n)+1) if n % i == 0]
    return sorted(set(small + [n//i for i in small]))


def totient(n):
    return sum(gcd(j, n) == 1 for j in range(1, n+1))


def kl(m, n, c):
    return sum(cos(2*pi*((m*x+n*pow(x, -1, c)) % c)/c)
               for x in range(1, c+1) if gcd(x, c) == 1)


def arith_checks():
    count = 0
    for c in range(1, 46):
        for m, n in ((1, 256), (6, 12), (12, 18), (9, 81), (30, 45)):
            common = gcd(gcd(m, n), c)
            lhs = kl(m, n, c)
            rhs = sum(d*kl(1, m*n//(d*d), c//d) for d in divisors(common))
            assert abs(lhs-rhs) < 5e-12
            assert abs(lhs) <= len(divisors(c))*(c*common)**0.5 + 5e-12
            count += 1
    print("Selberg and Weil finite cases", count)


def local_density(r, p):
    e, v = 0, r
    while v % p == 0:
        e, v = e+1, v//p
    u = Fraction(p-1, p)
    return Fraction(totient(v), v*v*p**e)*(u+e*u*u)


def density_checks():
    checked = 0
    for p in (2, 3, 5):
        q = p**8
        for r in range(1, 37):
            mod = p*r
            expected = local_density(r, p)
            congruence = coprime = 0
            for h in range(mod):
                for l in range(mod):
                    delta = h*l-q
                    if delta % r == 0:
                        congruence += (l % p != 0 or delta % mod != 0)
                        coprime += gcd(l, abs(delta//r)) == 1
            assert congruence == coprime
            assert Fraction(coprime, mod*mod) == expected, (p,r)
            a = r*expected
            if r % p == 0:
                a -= r//p*local_density(r//p,p)
            assert a == Fraction(p-1,p)*Fraction(totient(r),r)
            checked += 1
    print("dual local densities and Euler coefficient identities", checked)


def gaussian_poisson():
    # Fourier transform of exp(-pi*((x-center)/width)^2); the two sums are
    # independently truncated deep in the Gaussian tails.
    width, L, p, M = 0.34, 7, 2, 4
    points = range(-12, 33)
    def f(x, a):
        return exp(-pi*((x-a)/width)**2)
    def fhat(t, a):
        return width*exp(-pi*(width*t)**2)*cmath.exp(-2j*pi*a*t)
    for c in (9, 14, 23, 31):
        lhs = sum(f(i/L,1.2)*f(j/L,1.5)*kl(M*M*i,j,c)
                  for i in points if i%p for j in points)/L**2
        rhs = 0j
        for s, sign in ((1,1),(p,-1)):
            for l in range(-60,61):
                if gcd(l,c) != 1:
                    continue
                h0 = s*M*M*pow(l,-1,c) % c
                rhs += sign/s * fhat(L*l/c,1.5)*sum(
                    fhat(L*h/(s*c),1.2) for h in range(h0-9*c,h0+10*c,c))
        assert abs(rhs-lhs) < 2e-13
    print("direct arithmetic vs two-dimensional Poisson, c=9,14,23,31")


def exponent_checks():
    for beta in (Fraction(3,5), Fraction(3,4), Fraction(9,10), Fraction(99,100)):
        y = (1-beta)/2
        for b in (2,6):
            cut_lo = beta-Fraction(1,2)
            cut_hi = 1+(Fraction(3,2)-beta)/(b-Fraction(1,2))
            assert cut_lo-Fraction(1,2) == beta-1
            assert b+(Fraction(1,2)-b)*cut_hi == beta-1
        sigma = Fraction(3,2)-beta
        assert Fraction(1,2)-sigma == -2*y and sigma>Fraction(1,2)
        print("beta", beta, "required c saving at equality", sigma,
              "Weil tails b=6 exponents", cut_lo, cut_hi)
        for s in (Fraction(1,2), Fraction(9,10), Fraction(1), Fraction(5,4)):
            eta = (y+Fraction(1,4))/2
            shift = -2*eta+2*s*(eta-y)
            assert (shift < -2*y) == (s<1)
            assert (-2*y*s < -2*y) == (s>1)
            assert -2*y*s+(s-1)*2*y == -2*y


def smooth(x):
    if 1 < x < 2:
        return mp.exp(4-1/((x-1)*(2-x)))
    return mp.mpf(0)


def dense_multiplier():
    p, z = 2, mp.mpc("1.2","0.125")
    def W(s):
        return mp.quad(lambda x: smooth(x)*x**(s-1), [1,1.25,1.5,1.75,2])
    def zp(s):
        return (1-p**(-s))*mp.zeta(s)
    cp = (1-mp.mpf(1)/p)*zp(1+2j*z)*W(1+1j*z)
    cm = (1-mp.mpf(1)/p)*zp(1-2j*z)*W(1-1j*z)
    for L in (64,256):
        coeff = mp.fsum(smooth(mp.mpf(n)/L)*sum(
            mp.exp(1j*z*mp.log(mp.mpf(d*d)/n)) for d in divisors(n))
            for n in range(L,2*L+1) if n%p)/L
        err = abs(coeff-cp*L**(1j*z)-cm*L**(-1j*z))
        print("dense Mellin multiplier: L",L,"absolute error",mp.nstr(err,7))
        assert err < (mp.mpf("0.01") if L==64 else mp.mpf("0.001"))


def contour_check(order):
    # Model meromorphic continuous density. z0 is not asserted to be a zeta zero.
    x,y,eta = map(mp.mpf,("1.2","0.125","0.22"))
    z0 = x+1j*y
    res = mp.exp(-z0**2)/(2j)
    def F(t):
        return mp.exp(-t*t)*y*(1/((t-x)**2+y*y)+1/((t+x)**2+y*y))
    nodes,weights = mp.gauss_quadrature(order,"legendre")
    lines = [[],[]]
    for cell in range(-50,50):
        for node,wt in zip(nodes,weights):
            t = (2*cell+1+node)/10
            for line,b in zip(lines,(0,eta)):
                z = t+1j*b
                line.append((z,F(z)*wt/10))
    N = 2**9
    output = []
    for L in (9,729,6561):
        def H(z):
            return 2*mp.cos(z*mp.log(L))
        def G(z):
            return mp.exp(2j*z*mp.log(N))*H(z)**2/L**(2*y)
        ray,shift = [mp.fsum(w*G(z) for z,w in line) for line in lines]
        residue = -4*mp.pi*mp.im(res*G(z0))
        freq = sum(a*mp.fsum(w*mp.cos(2*z*mp.log(v)) for z,w in lines[0])
                   for a,v in ((1,N*L),(2,N),(1,mp.mpf(N)/L)))/L**(2*y)
        assert abs(ray-freq)<mp.mpf('1e-37')
        assert abs(ray-shift-residue)<mp.mpf('1e-15')
        # Remove the conjugate pole with a bounded analytic selector.
        def selector(z):
            return (z+z0.conjugate())/(z+1j)*(z0+1j)/(2*x)
        bot,top = [mp.fsum(w*G(z)*selector(z) for z,w in line) for line in lines]
        assert abs(bot-top-2j*mp.pi*res*G(z0))<mp.mpf('1e-15')
        output.append((L,ray.real,shift.real,residue))
    return output


def compact(x, lo=0.5, hi=1.6):
    if not lo < x < hi:
        return 0.0
    t = (x-lo)/(hi-lo)
    return exp(4-1/(t*(1-t)))


def switched_model():
    # A compactly supported dual Fourier test (not the Bessel transform).
    # Evaluate the paired integer sum and its zero Fourier coefficient
    # independently; the latter is written in terms of phi(n)/n.
    p = 2
    def raw(M,L,s):
        total = 0.0
        for h in range(int(0.5*s*M),int(1.6*s*M)+1):
            f = compact(h/(s*M))
            if not f:
                continue
            for l in range(int(0.5*M),int(1.6*M)+1):
                delta = h*l-s*M*M
                cs = divisors(abs(delta)) if delta else range(M*L,2*M*L+1)
                fixed = f*compact(l/M)/s
                total += fixed*sum(compact(c/(M*L),1,2)/c for c in cs
                                   if M*L < c < 2*M*L and gcd(c,l)==1)
        return total
    from numpy.polynomial.legendre import leggauss
    import numpy as np
    def major(R,nodes):
        xx,ww=leggauss(nodes)
        def grid(lo,hi):
            return (lo+hi)/2+(hi-lo)*xx/2,ww*(hi-lo)/2
        x,wx=grid(0.5,1.6)
        v,wv=grid(1,2)
        bump=np.vectorize(compact,otypes=[float])
        def H(w):
            kx = (wx*bump(x)/x)[:,None]
            kv = wv*bump(v,1,2)/v
            return np.sum(kx*kv*(bump((1+w*v)/x[:,None])+bump((1-w*v)/x[:,None])))
        return (1-1/p)*sum(totient(r)/r*(H(r/R)-H(r/(p*R))/p)
                            for r in range(1,int(3*p*R)+2))
    for N,L in ((64,16),(128,32),(256,64)):
        a=raw(N,L,1)-raw(N,L,p)-raw(N//p,L,1)+raw(N//p,L,p)
        b=major(N/L,96)
        assert abs(b-major(N/L,128))<2e-10
        print("switched block N,L",N,L,"integer sum",f"{a:.10g}",
              "totient main",f"{b:.10g}","difference",f"{a-b:.4g}")
        if N==256:
            assert abs(a-b)<2e-5


def bessel_checks():
    # Fixed, admissible Gaussian test, independent of any putative zero.
    with mp.workdps(35):
        nodes,weights = mp.gauss_quadrature(18,"legendre")
        grid = []
        for cell in range(12):
            for node,wt in zip(nodes,weights):
                t=(2*cell+1+node)*mp.mpf("0.375")
                h=(t*t+mp.mpf(1)/4)**2*mp.exp(-t*t)
                grid.append((t,wt*mp.mpf("0.375")*t*h))
        moment=2*mp.fsum(w*mp.tanh(mp.pi*t) for t,w in grid)
        leading=-2*mp.sqrt(2/mp.pi)*moment
        for k in (16,64):
            v=2*mp.pi*k+3*mp.pi/4
            value=-4*mp.sqrt(v)*mp.fsum(w*mp.im(mp.besselj(2j*t,v))/mp.cosh(mp.pi*t)
                                       for t,w in grid)
            print("Gaussian sqrt(v)g(v), leading coefficient",mp.nstr(value,10),mp.nstr(leading,10))
            assert abs(value/leading-1) < mp.mpf("0.015")
        # Regularized oscillatory positive/negative half-line integral in (10).
        order=mp.mpc("-0.25","1.2")
        v=mp.mpf("3.1")
        for sign in (-1,1):
            z=mp.mpf("0.7")+sign*1j*v
            I=mp.quad(lambda x: mp.exp(order*x-z*mp.cosh(x)), list(range(-7,8)))
            assert abs(I-2*mp.besselk(order,z))<mp.mpf("1e-26")



def inversion_check():
    w=mp.mpc("-0.25","1.2")
    def h(t):
        return (t*t+mp.mpf(1)/4)**2*mp.exp(-t*t)
    def integrand(x):
        t=x-mp.j/3
        orders=2j*t
        def weber(nu):
            return 2/mp.pi*mp.sin(mp.pi*(orders-nu)/2)/(orders**2-nu**2)
        return (2j*t*h(t)/mp.cosh(mp.pi*t))*(weber(-w)-weber(w))
    numerical=mp.quad(integrand, list(range(-12,13)))*mp.pi/(2*mp.sin(mp.pi*w/2))
    error=abs(numerical-mp.pi*h(w/(2j)))
    assert error<mp.mpf("1e-39")
    chi=2*(2*mp.pi)**(-w)*mp.gamma(w)*mp.cos(mp.pi*w/2)
    assert abs(chi*mp.zeta(w)/mp.zeta(1-w)-1)<mp.mpf("1e-40")
    # Separate elementary half-order check of the Weber integral, with an
    # explicit nonoscillating tail and oscillatory quadrature beyond v=1.
    def product(v):
        if v==0:
            return 0
        return 2/mp.pi*(mp.sin(v)**2/v**3-mp.sin(v)*mp.cos(v)/v**2)
    def osc(v):
        return -(mp.cos(2*v)/v**3+mp.sin(2*v)/v**2)/mp.pi
    half=mp.quad(product,[0,1])+1/(2*mp.pi)+mp.quadosc(osc,[1,mp.inf],omega=2)
    assert abs(half-1/mp.pi)<mp.mpf("1e-38")
    print("summed Bessel multiplier, error",mp.nstr(error,4))


def mellin_fourier_slice():
    # Independent two-sided test of the Fourier kernel in (13), at v=1,
    # w=1/2. The physical test f has Fourier transform (1+i*x)^(-3).
    # On the Fourier side put x*z=1 +/- s^2 to remove the radical.
    with mp.workdps(32):
        def physical(t):
            z=4*mp.pi*t
            pair=mp.sqrt(2*mp.pi/z)*mp.cos(z+mp.pi/4)
            return t**mp.mpf("4.5")*mp.besselk(0,z)*pair
        fscale=(2*mp.pi)**3/2
        rhs=8*fscale**2*mp.quad(physical,[0,.125,.25,.5,1,2,4,8,mp.inf])
        def dual(x):
            return mp.re((1+1j*x)**(-3)*(1+1j/x)**mp.mpf("-2.5"))/mp.sqrt(x)
        lhs=3*mp.pi*mp.sqrt(2)/4*mp.quad(dual,[0,.25,1,4,mp.inf])
        assert abs(rhs-lhs)<mp.mpf("1e-24"), (lhs,rhs)
        print("Mellin-Fourier slice, two evaluations",mp.nstr(lhs,12),mp.nstr(rhs,12))

def main():
    import numpy
    print("Python",python_version(),"mpmath",mpmath.__version__,"numpy",numpy.__version__)
    arith_checks()
    density_checks()
    gaussian_poisson()
    exponent_checks()
    mp.dps=48
    dense_multiplier()
    bessel_checks()
    inversion_check()
    mellin_fourier_slice()
    a,b=contour_check(28),contour_check(38)
    for pair1,pair2 in zip(a,b):
        assert max(abs(i-j) for i,j in zip(pair1,pair2))<mp.mpf('2e-15')
        print("rational-Gaussian pole model L, real-axis, shifted, residue",
              *[mp.nstr(z,10) for z in pair2])
    switched_model()
    print("OK")


if __name__ == "__main__":
    main()

