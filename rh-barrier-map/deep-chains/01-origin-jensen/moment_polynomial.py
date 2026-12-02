"""Insert the actual saddle expansions into the polynomial and test its extrema."""
from math import comb, factorial
from mpmath import mp
import sympy as sp

from saddle import ladder


def reference_moments(d, order, cells, modes=12):
    roots, weights = mp.gauss_quadrature(order, "legendre")
    out = [mp.mpf(0)]*(d+1)
    for i in range(cells):
        for z,w in zip(roots,weights):
            u = (2*i+1+z)/cells
            v = mp.pi*mp.exp(4*u)
            term = w*mp.exp(u)/cells*mp.fsum(v*n*n*(2*v*n*n-3)*mp.exp(-v*n*n) for n in range(1,modes+1))
            for k in range(d+1):
                out[k] += term
                term *= u*u
    return out


def critical_test(d, exact, approx):
    # X=256 t conditions the coefficients. All extrema of the rounded candidate
    # are isolated over the rationals, then compared to the full moments.
    x = sp.Symbol("t")
    factors = [256**k*comb(d,k)*factorial(k)/mp.mpf(factorial(2*k)) for k in range(d+1)]
    target = [f*v for f,v in zip(factors,exact)]
    coefficients = [f*v for f,v in zip(factors,approx)]
    poly = sp.Poly.from_list([sp.Rational(mp.nstr(v,70)) for v in reversed(coefficients)], x)
    crit = poly.diff().intervals(eps=sp.Rational(1,10**25))
    nreal = int(poly.count_roots(-sp.oo,sp.oo)) if not crit else None
    # Monotone intervals bordered by distinct simple critical points: infer the
    # number of crossings from their signed critical values and the signs at infinity.
    sign = (-1)**d*mp.sign(coefficients[-1])
    crossings = 0
    max_ratio = mp.mpf(0)
    arg = None
    for (lohi, mult) in crit:
        lo,hi = lohi
        z = mp.mpf(str(((lo+hi)/2).evalf(72)))
        val = mp.polyval(coefficients[::-1],z)
        actual = mp.polyval(target[::-1],z)
        cond = mp.polyval([abs(v) for v in coefficients[::-1]],abs(z))/abs(val)
        assert cond*mp.mpf('1e-69') < mp.mpf('1e-10') and mult==1
        crossings += sign*val < 0
        sign = mp.sign(val)
        ratio = abs(actual/val-1)
        if ratio > max_ratio:
            max_ratio,arg = ratio,256*z
    crossings += sign*coefficients[-1] < 0
    return (int(crossings) if nreal is None else nreal), max_ratio, arg


def main():
    mp.dps = 92
    dmax=50
    moments=reference_moments(dmax,32,24)
    other=reference_moments(dmax,40,28)
    assert max(abs(v/w-1) for v,w in zip(moments,other)) < mp.mpf('1e-55')
    rows={n: {k: ladder(k,50,n) for k in range(10,dmax+1)} for n in (1,2,3)}
    sections={}
    for n in (2,3):
        section=reference_moments(dmax,40,28,n)
        independent=reference_moments(dmax,32,24,n)
        assert max(abs(v/w-1) for v,w in zip(section,independent)) < mp.mpf('1e-55')
        sections[n]=section
    for d in (30,50):
        target=other[:d+1]
        def evaluate(label, low, high, split):
            approx=low[:split]+high[split:d+1]
            nr,rat,x=critical_test(d,target,approx)
            print(label, "real zeros",nr, "max critical relative error",mp.nstr(rat,9),
                  "X",mp.nstr(x,9),flush=True)
            if label=="direct saddle polynomial 50 3 50":
                factors=[comb(d,k)*factorial(k)*x**k/factorial(2*k) for k in range(d+1)]
                actual=mp.fdot(target,factors)
                contributions=[(approx[k]-target[k])*factors[k]/actual for k in range(d+1)]
                assert abs(mp.fsum(contributions)/(1+mp.fsum(contributions))) > 3
                print("individual (approx-target) terms / target, at limiting extremum",
                      [(k,mp.nstr(contributions[k],8)) for k in range(10,17)],flush=True)
            return nr,rat
        for n,depth in [(1,j) for j in (0,1,2,3,10,20,50)]+[(2,50),(3,50)]:
            high=[None]*10+[mp.fsum(rows[m][k][depth] for m in range(1,n+1)) for k in range(10,d+1)]
            nr,rat=evaluate(f"direct saddle polynomial {d} {n} {depth}",target,high,10)
            if n in sections:
                section=sections[n]
                print("factorial comparison", d, n, "full-low/asympt-high",nr,mp.nstr(rat,9),flush=True)
                for tag,low,hi in (("full-low/section-high",target,section),
                                   ("section-low/asympt-high",section,high),
                                   ("section-low/section-high",section,section)):
                    evaluate(f"factorial comparison {d} {n} {tag}",low,hi,10)
            if d==50 and n==3:
                # Increment K individually until strict recovery, then check the specified
                # larger cutoffs; no monotonicity of hyperbolicity in K is assumed.
                first_all=10 if nr==d else None
                first_margin=10 if nr==d and rat<1 else None
                for split in range(11,d+1):
                    if first_margin is not None and split not in (16,20,25,30,40,50):
                        continue
                    nr,rat=evaluate(f"full-low repair d=50 M=3 K={split}",target,high,split)
                    if first_all is None and nr==d:
                        first_all=split
                    if first_margin is None and nr==d and rat<1:
                        first_margin=split
                print("first tested K>=10 with all real; with all real and extremum ratio<1",
                      first_all,first_margin,flush=True)
                assert (first_all,first_margin)==(11,12)


if __name__=="__main__":
    main()
