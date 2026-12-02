"""Finite theta sections. Interval composite Gauss and integer Bernstein subdivision.

Run with python -B modes.py. No file is written. The coefficients use the
Cross-F convention: J_d(X) = sum binom(d,k) k! M_k X^k/(2k)!.
"""
from math import comb, factorial
from fractions import Fraction
import mpmath as m

iv = m.iv
BITS = 1024
ONE = 1 << BITS
DEGREE = 100
MODES = 13
ORDER = 112
CELLS = 64
SCALE = 512


def legendre(n, x):
    p, q = 1, x
    for j in range(2, n + 1):
        p, q = q, ((2*j-1)*x*q-(j-1)*p)/j
    return p, q


def rule(n):
    # Newton gives candidate brackets; endpoint signs prove every bracket.
    intervals = []
    for j in range(1,n+1):
        z = m.cos(m.pi*(4*j-1)/(4*n+2))
        for _ in range(10):
            p, q = legendre(n,z)
            z -= q*(1-z*z)/(n*(p-z*q))
        lo, hi = [iv.mpf(m.nstr(z+s*m.mpf('1e-279'),290)) for s in (-1,1)]
        assert legendre(n,lo)[1]*legendre(n,hi)[1] < 0
        x = iv.mpf([lo.a,hi.b])
        if intervals:
            assert x < intervals[-1][0]
        p,q = legendre(n,x)
        slope = n*(p-x*q)/(1-x*x)
        intervals.append((x,2/((1-x*x)*slope**2)))
    return intervals


def bounds(x):
    assert x >= 0
    return int((x*ONE).a), int((x*ONE).b)+1


def moments():
    m.mp.dps = 315
    iv.dps = 355
    assert MODES <= 13 and DEGREE <= 100 and ORDER == 112 and CELLS == 64
    nodes = rule(ORDER)
    lower = [[0]*(DEGREE+1) for _ in range(MODES)]
    upper = [[0]*(DEGREE+1) for _ in range(MODES)]
    for cell in range(CELLS):
        for x,w in nodes:
            u = (2*cell+1+x)/CELLS
            yl, yh = bounds(u*u)
            a = iv.pi*iv.exp(4*u)
            base = w*iv.exp(u)/CELLS
            q = iv.exp(-a)
            for n in range(1, MODES+1):
                v = a*n*n
                tl, th = bounds(base*v*(2*v-3)*q**(n*n))
                lo, hi = lower[n-1], upper[n-1]
                for k in range(DEGREE+1):
                    lo[k] += tl
                    hi[k] += th
                    tl = (tl*yl) >> BITS
                    th = ((th*yh) >> BITS)+1
    # In the disk of radius 1/4, |u|<=2.25 and cos(4 Im u)>=cos(1)>1/2.
    # |v(2v-3)e^-v|<= max_{r>=0}(2r^2+3r)e^(-r/2)<10.
    # Each positive quadrature has an error <= 4 sup (1/16)^(2*ORDER)/(1-1/16).
    analytic = 4*iv.exp(iv.mpf('2.25'))*10*iv.mpf('2.25')**(2*DEGREE)
    analytic *= (iv.mpf(1)/16)**(2*ORDER)/(1-iv.mpf(1)/16)
    assert analytic < iv.mpf('1e-195')
    # Beyond u=2 use u^(2k)<=2^(2k) exp(k(u-2)), exp(4u)>=exp(8)(1+4(u-2)).
    for n in range(1,MODES+1):
        a = iv.pi*n*n
        tail = 2*a*a*iv.exp(18-a*iv.exp(8))*2**(2*DEGREE)/(4*a*iv.exp(8)-9-DEGREE)
        assert tail < iv.mpf('1e-2000')
    budget = ONE//10**194+1
    for n in range(MODES):
        for k in range(DEGREE+1):
            lower[n][k] -= budget
            upper[n][k] += budget
    return lower, upper


def root_count(lo, hi, d, capture=False, shift=0):
    # X = -SCALE*t/(1-t) maps (0,1) onto the negative axis.
    # Multiplication by (1-t)^d gives Bernstein coefficients with binomial
    # factors cancelled. All coefficients share the omitted positive factor.
    left, right = [], []
    denominator = factorial(2*(d+shift))
    for k in range(d+1):
        j = k+shift
        assert lo[j] > 0
        mul = (-SCALE)**k * factorial(j)*(denominator//factorial(2*j))
        v = [mul*lo[j],mul*hi[j]]
        left.append(min(v))
        right.append(max(v))
    stack = [(left,right,Fraction(0),Fraction(1))]
    count = 0
    intervals = []
    while stack:
        a,b,ta,tb = stack.pop()
        signs = [1 if u>0 else -1 if v<0 else 0 for u,v in zip(a,b)]
        if 0 in signs:
            raise ArithmeticError('unresolved Bernstein coefficient')
        variations = sum(s!=r for s,r in zip(signs,signs[1:]))
        if variations <= 1:
            count += variations
            if variations and capture:
                intervals.append((ta,tb))
            continue
        al,ah,bl,bh = [],[],[],[]
        for j in range(d,-1,-1):
            al.append(a[0]<<j)
            ah.append(b[0]<<j)
            bl.append(a[-1]<<j)
            bh.append(b[-1]<<j)
            a = [s+t for s,t in zip(a,a[1:])]
            b = [s+t for s,t in zip(b,b[1:])]
        mid=(ta+tb)/2
        stack.extend([(al,ah,ta,mid),(bl[::-1],bh[::-1],mid,tb)])
    return count, intervals


def collect(lower,upper):
    sums = []
    lo, hi = [0]*(DEGREE+1), [0]*(DEGREE+1)
    for a,b in zip(lower,upper):
        lo=[i+j for i,j in zip(lo,a)]
        hi=[i+j for i,j in zip(hi,b)]
        sums.append((lo,hi))
    # For all n>13 and all j<=100 integrate u^(2j)<=exp(200u),
    # and v(2v-3)exp(u)<=2(pi*n^2)^2 exp(9u).
    a = iv.pi*(MODES+1)**2
    first = 2*a*a*iv.exp(-a)/(4*a-9-2*DEGREE)
    ratio = (iv.mpf(MODES+2)/(MODES+1))**4*iv.exp(-iv.pi*(2*MODES+3))
    assert ratio<iv.mpf('0.5') and 2*first<iv.mpf('1e-260')
    sums.append((lo,[v+1+ONE//10**260 for v in hi]))
    return sums


def check_gamma_identity():
    # Compare the two Taylor series of exp(t^2/(4d)) E cos(tV), using
    # V^(2k) expectation (d+1/2)_k/d^k. Coefficients beyond d vanish.
    for d in (2,10,50):
        ex = [Fraction(1)]
        cosine = [Fraction(1)]
        for k in range(1,d+6):
            ex.append(ex[-1]/(4*d*k))
            cosine.append(-cosine[-1]*Fraction(2*d+2*k-1,2*d*(2*k-1)*(2*k)))
        for k in range(d+6):
            val = sum(ex[k-j]*cosine[j] for j in range(k+1))
            direct = Fraction((-1)**k*comb(d,k)*factorial(k),d**k*factorial(2*k))
            assert val == direct


def laguerre_witness(data, d):
    # On the real axis L[P]=P'^2-P P'' is necessary for real-rooted P.
    # P(x)=J_d(-x^2/d). Quantities below are all multiplied by a common
    # positive integer scale. A strict upper bound proves each negative sign.
    lo,hi = data
    factor = factorial(2*d)*d**d
    coeff = []
    for k in range(d+1):
        c = (-1)**k*factor*comb(d,k)*factorial(k)//(factorial(2*k)*d**k)
        coeff.append((min(c*lo[k],c*hi[k]),max(c*lo[k],c*hi[k])))
    deriv = [[((2*k)*(2*k-1) if j==2 else 2*k if j==1 else 1, c) for k,c in enumerate(coeff)] for j in range(3)]
    for x in range(5,2001):
        xx = x*x
        vals = []
        for terms in deriv:
            a=b=0
            for f,(l,h) in reversed(terms):
                a,b=a*xx+f*l,b*xx+f*h
            vals.append((a,b))
        # The factors x^j introduced by evaluating at xx cancel in x²L.
        p,pd,pdd=vals
        if max(abs(pd[0]),abs(pd[1]))**2 < min(l*h for l in p for h in pdd):
            return x
    return None


def extrema_test(sums, d, M):
    """Enclose every reference extremum and its absolute relative residual."""
    count,roots = root_count(*sums[M-1], d-1, True, shift=1)
    assert count == d-1
    polynomials = []
    for basis in (sums[M-1],sums[M-2],sums[-1]):
        coeff = []
        for k,(l,h) in enumerate(zip(*basis)):
            if k>d:
                break
            mass = iv.mpf([int(l),int(h)])/ONE
            coeff.append((-1)**k*comb(d,k)*factorial(k)*mass/factorial(2*k))
        polynomials.append(coeff[::-1])
    ref,bad,full = polynomials
    deriv = [v*(d-i) for i,v in enumerate(ref[:-1])]
    mid = [m.mpf(v.mid) for v in deriv]

    def physical(t):
        return SCALE*t/(1-t)

    def value(t):
        if t==1:
            return mid[0]
        return m.polyval(mid,physical(t))

    maxima = []
    for left,right in sorted(roots):
        a = m.mpf(left.numerator)/left.denominator
        b = m.mpf(right.numerator)/right.denominator
        sign = m.sign(value(a))
        assert sign == -m.sign(value(b))
        # Arithmetic Newton accelerates candidate location. The two endpoint
        # signs below, plus the exact derivative count, certify each bracket.
        for _ in range(20):
            t = (a+b)/2
            if m.sign(value(t))==sign:
                a=t
            else:
                b=t
        y = physical((a+b)/2)
        for _ in range(12):
            val,der = m.polyval(mid,y,derivative=True)
            y -= val/der
        for exponent in (103,90,80,70,60,52,45,40,35,30):
            radius = m.mpf(10)**(-exponent)
            bound = iv.mpf([m.nstr(y-radius,123),m.nstr(y+radius,123)])
            fl, fr = iv.polyval(deriv,bound.a), iv.polyval(deriv,bound.b)
            if (fl.b<0 and fr.a>0) or (fl.a>0 and fr.b<0):
                break
        else:
            raise ArithmeticError(f"unresolved critical-point bracket, degree {d}, location {y}")
        assert bound.a > SCALE*iv.mpf(left.numerator)/(left.denominator-left.numerator)
        if right<1:
            assert bound.b < SCALE*iv.mpf(right.numerator)/(right.denominator-right.numerator)
        p = iv.polyval(ref,bound)
        assert p>0 or p<0
        pb,pf = iv.polyval(bad,bound),iv.polyval(full,bound)
        maxima.append((bound,abs((pb-p)/p),abs((pf-p)/p),p*pb<0))
    failing = max((row for row in maxima if row[3]),key=lambda row:float(row[1].a))
    limits = {10: ("1.261", "7.274e-7"), 50: ("67.72", "5.786e-8"),
              100: ("1.385", "1.655e-12")}
    bad_lower, full_upper = limits[d]
    assert failing[1].a > iv.mpf(bad_lower)
    assert max(row[2].b for row in maxima) < iv.mpf(full_upper)
    all_lo = max(float(row[2].a) for row in maxima)
    all_hi = max(float(row[2].b) for row in maxima)
    print(f'd={d} M={M} certified extrema={count}; opposite sign at X approx {-float(failing[0].mid):.13g}; '
          f'bad relative residual approx {float(failing[1].mid):.11g}; '
          f'max full/reference relative residual approx {(all_lo+all_hi)/2:.11g}',flush=True)
    return maxima


def main():
    check_gamma_identity()
    sums=collect(*moments())
    for d in (10,15,20,30,50,75,100):
        counts=[]
        for lo,hi in sums[:-1]:
            cnt,_=root_count(lo,hi,d)
            counts.append(cnt)
            if cnt==d:
                break
        full_count,_=root_count(*sums[-1],d)
        print(f'd={d} real roots of sections M=1 upwards {counts}, full={full_count}',flush=True)
    for M,data in enumerate(sums[:4],1):
        # Reversing J_d transforms degree lowering to differentiation
        # (up to a positive factor), hence a failed degree persists.
        a,b=1,DEGREE+1
        while b-a>1:
            mid=(a+b)//2
            if root_count(*data,mid)[0]==mid:
                a=mid
            else:
                b=mid
        print(f'M={M} last hyperbolic degree through {DEGREE}: {a}', flush=True)
        assert a == (9,39,98,100)[M-1]
        if b<=DEGREE:
            x=laguerre_witness(data,DEGREE)
            assert x == (38,82,192)[M-1]
            print(f'M={M} d={DEGREE} negative Laguerre integer witness x={x} (x<=2000)',flush=True)
    for d,M in ((10,2),(50,3),(100,4)):
        extrema_test(sums,d,M)
    return sums


if __name__=='__main__':
    main()
