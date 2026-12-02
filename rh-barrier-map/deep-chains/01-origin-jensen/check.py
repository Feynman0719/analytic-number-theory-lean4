"""Reproduce the Jensen section counts, saddle ladder, and signed error tests."""
import argparse
from math import comb, factorial
from pathlib import Path
import subprocess
import sys

from mpmath import iv, mp

import modes
import near_exact

HERE = Path(__file__).resolve().parent
EXPECTED = {10: [8, 10], 15: [7, 15], 20: [6, 20], 30: [8, 30],
            50: [12, 30, 50], 75: [19, 35, 75], 100: [26, 40, 92, 100]}


def section_test():
    sums = modes.main()
    for degree, expected in EXPECTED.items():
        counts = [modes.root_count(*section, degree)[0] for section in sums[:len(expected)]]
        full = modes.root_count(*sums[-1], degree)[0]
        assert counts == expected and full == degree
        print("degree", degree, "real zeros by section", counts, "full", full, flush=True)
    return sums[-1]


def leading_obstruction(full):
    """An upper bound for the ratio of leading coefficients, with interval endpoints."""
    lower, upper = full
    for degree in (30, 50, 100):
        degree_in_u = 2*degree
        ratio = iv.mpf(lower[degree])/upper[0]
        x = iv.mpf(1)/(8*iv.exp(iv.log(ratio)/degree_in_u))
        for depth in (4, 10, 20, 50):
            upper_ratio = sum(comb(degree_in_u,j)*x**(degree_in_u-j)*(1+x)**j
                              for j in range(depth+1))
            if upper_ratio.b < 1:
                min_error = (1/upper_ratio-1)/(degree-1)
                print("degree",degree,"depth",depth,"leading ratio upper",
                      mp.nstr(mp.mpf(upper_ratio.b),8),"extremal ratio lower if simple hyperbolic",
                      mp.nstr(mp.mpf(min_error.a),8), flush=True)
                if degree == 100:
                    assert min_error.a > 1


def algebra_check():
    # Known 3-root polynomial and a residual vanishing to order two at zero.
    # Verify the leading coefficient identity independently of positive moment quadrature.
    from fractions import Fraction as F
    # Reference P=(x+4)(x+2)(x+1); roots of P' evaluated in high precision.
    with mp.workdps(65):
        crit = [(-7+s*mp.sqrt(7))/3 for s in (-1,1)]
        p = lambda x: (x+4)*(x+2)*(x+1)
        r = lambda x: x*x*(2*x-1)
        assert abs(3*sum(r(t)/(t*t*(6*t+14)) for t in crit)-2)<mp.mpf('1e-58')
        b = F(1)-F(8*14,14**2)-F(1,3)
        assert abs(sum(-p(t)/(t*t*(6*t+14)) for t in crit)-mp.mpf(b.numerator)/b.denominator)<mp.mpf('1e-58')



def terminal_algebra_check():
    from fractions import Fraction as F
    # Check both parities of the first incomplete degree on exact point masses.
    a = F(1,8)
    for d in (3,8,16):
        m = 2*d
        for u in (F(1,16),F(1,3),F(7,4)):
            terms = [comb(m,j)*a**(m-j)*(u-a)**j for j in range(m+1)]
            assert u**m-sum(terms[:-1]) == (u-a)**m
            assert u**m-sum(terms[:-2]) == (u-a)**m+m*a*(u-a)**(m-1)
        # Physicists' Hermite coefficient ratio H_{2d}(sqrt(z))/H_{2d}(0)
        for k in range(d+1):
            H = F((-4)**k*factorial(d),factorial(d-k)*factorial(2*k))
            K = F((-4)**k*comb(d,k)*factorial(k),factorial(2*k))
            assert H == K
    assert F(9,8)*(F(1,3)-F(1,5))**2 == F(1,50)
    with mp.workdps(45):
        assert 1+mp.log(mp.mpf(3)/4)-mp.mpf(3)/8 > mp.mpf("0.337")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("part", nargs="?", choices=("all","sections","saddle","extrema","moment-polynomial","penultimate"), default="all")
    args = parser.parse_args()
    algebra_check()
    terminal_algebra_check()
    if args.part in ("all","sections"):
        full = section_test()
        leading_obstruction(full)
        if args.part == "all":
            near_exact.main(full)
    if args.part == "penultimate":
        near_exact.main()
    if args.part in ("all","saddle"):
        subprocess.run([sys.executable, "-B", str(HERE/"saddle.py")], check=True)
    if args.part in ("all","extrema"):
        subprocess.run([sys.executable, "-B", str(HERE/"chain_aux.py"), "--certify-extrema"], check=True)
    if args.part in ("all","moment-polynomial"):
        subprocess.run([sys.executable, "-B", str(HERE/"moment_polynomial.py")], check=True)
    print("OK", args.part, flush=True)


if __name__ == "__main__":
    main()
