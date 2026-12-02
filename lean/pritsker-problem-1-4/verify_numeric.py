#!/usr/bin/env python3
"""
Certified rational interval-arithmetic verification for Pritsker (2005) Problem 1.4:
  0.391911620 < u_* < 0.391911621
  0.9903591821 < B_jac(u_*) < 0.9903591823
  L_jac(u_*) < B_jac(u_*) < 1
Uses only Python's standard library `fractions.Fraction` (zero external dependencies).
"""

from fractions import Fraction


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    ps = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (min(ps), max(ps))


def iv_scale(c: Fraction, a):
    if c >= 0:
        return (c * a[0], c * a[1])
    return (c * a[1], c * a[0])


def check(cond: bool, msg: str) -> None:
    """Active even under `python -O` (never stripped like `assert`)."""
    if not cond:
        raise AssertionError(msg)


def iv_log_rat(x: Fraction, terms: int = 35):
    """Rigorous rational interval [lo, hi] containing log(x) for x > 0.
    Reduces x = 2^k * m with m in [3/4, 3/2], then uses
    log(m) = 2 * sum_{j=0}^{terms-1} y^(2j+1)/(2j+1) + R, where y = (m-1)/(m+1).
    """
    check(x > 0, f"log argument must be positive, got {x}")
    k = 0
    m = x
    while m > Fraction(3, 2):
        m /= 2
        k += 1
    while m < Fraction(3, 4):
        m *= 2
        k -= 1
    iv_m = _iv_log_near_one(m, terms)
    if k == 0:
        return iv_m
    iv_2 = _iv_log_near_one(Fraction(2, 1), terms + 10)
    return iv_add(iv_m, iv_scale(Fraction(k), iv_2))


def _iv_log_near_one(m: Fraction, terms: int):
    y = (m - 1) / (m + 1)
    y2 = y * y
    s = Fraction(0)
    yp = y
    for j in range(terms):
        s += yp / (2 * j + 1)
        yp *= y2
    # |R| <= 2 * |y|^(2*terms+1) / ((2*terms+1) * (1 - y^2))
    rem = 2 * abs(yp) / ((2 * terms + 1) * (1 - y2))
    val = 2 * s
    return (val - rem, val + rem)


def iv_J(t: Fraction):
    l1 = iv_log_rat(t + 1)
    l0 = iv_log_rat(t)
    c1 = (t + 1) * (t + 1) / 2
    c0 = t * t / 2
    const = -(t / 2 + Fraction(1, 4))
    res = iv_sub(iv_scale(c1, l1), iv_scale(c0, l0))
    return (res[0] + const, res[1] + const)


def iv_J_prime(t: Fraction):
    l1 = iv_log_rat(t + 1)
    l0 = iv_log_rat(t)
    return iv_sub(iv_scale(t + 1, l1), iv_scale(t, l0))


def iv_V(u: Fraction):
    # V(u) = J(2u+1) - 2 J(u) - J(0), with J(0) = -1/4
    j2 = iv_J(2 * u + 1)
    j0 = iv_J(u)
    res = iv_sub(j2, iv_scale(Fraction(2), j0))
    return (res[0] + Fraction(1, 4), res[1] + Fraction(1, 4))


def iv_V_prime(u: Fraction):
    # V'(u) = 2 J'(2u+1) - 2 J'(u)
    jp2 = iv_J_prime(2 * u + 1)
    jp0 = iv_J_prime(u)
    return iv_sub(iv_scale(Fraction(2), jp2), iv_scale(Fraction(2), jp0))


def iv_g_opt(u: Fraction):
    # g_opt(u) = (4u + 3) V'(u) - 4 V(u)
    return iv_sub(iv_scale(4 * u + 3, iv_V_prime(u)), iv_scale(Fraction(4), iv_V(u)))


def iv_B_jac(u: Fraction):
    return iv_scale(Fraction(2) / (4 * u + 3), iv_V(u))


def iv_L_jac(u: Fraction):
    # L_jac(u) = V(u) - (u / 2) * V'(u) - (1 + u) * log(2)
    return iv_sub(iv_sub(iv_V(u), iv_scale(u / 2, iv_V_prime(u))), iv_scale(1 + u, iv_log_rat(Fraction(2))))


def fmt_floor(x: Fraction, digits: int = 12) -> str:
    """Format a guaranteed decimal LOWER bound (floor at `10^-digits`)."""
    scale = 10**digits
    n = (x.numerator * scale) // x.denominator
    sign = "-" if n < 0 else ""
    n = abs(n)
    return f"{sign}{n // scale}.{n % scale:0{digits}d}"


def fmt_ceil(x: Fraction, digits: int = 12) -> str:
    """Format a guaranteed decimal UPPER bound (ceil at `10^-digits`)."""
    scale = 10**digits
    n = -((-x.numerator * scale) // x.denominator)
    sign = "-" if n < 0 else ""
    n = abs(n)
    return f"{sign}{n // scale}.{n % scale:0{digits}d}"


def main():
    u_lo = Fraction(3919116205, 10**10)
    u_hi = Fraction(3919116206, 10**10)
    u_iv = (u_lo, u_hi)

    g_lo = iv_g_opt(u_lo)
    g_hi = iv_g_opt(u_hi)
    check(g_lo[0] > 0, f"Expected g_opt(u_lo) > 0, got {fmt_floor(g_lo[0], 15)}")
    check(g_hi[1] < 0, f"Expected g_opt(u_hi) < 0, got {fmt_ceil(g_hi[1], 15)}")
    check(Fraction(391911620, 10**9) < u_lo and u_hi < Fraction(391911621, 10**9),
          "Interval endpoints outside (0.391911620, 0.391911621)")

    # Since B_jac'(u) = 2 * g_opt(u) / (4u+3)^2, B_jac attains its maximum at u_* in (u_lo, u_hi).
    # Lower bound: B_jac(u_*) >= B_jac(u_lo).
    # Upper bound: since V''(u) < 0 and B_jac(u_*) = e_jac(u_*) = V'(u_*)/2 <= V'(u_lo)/2.
    B_lo_iv = iv_B_jac(u_lo)
    e_lo_iv = iv_scale(Fraction(1, 2), iv_V_prime(u_lo))
    B_iv = (B_lo_iv[0], e_lo_iv[1])

    # Stationary identity at g_opt(u_*) = 0:
    #   V(u_*) = ((4 u_* + 3) / 2) B(u_*),  V'(u_*) = 2 B(u_*)
    #   => F(u_*) = V(u_*) - (u_*/2) V'(u_*) = (u_* + 3/2) B(u_*)
    #   => L(u_*) = (u_* + 3/2) B(u_*) - (1 + u_*) log 2.
    log2_iv = iv_log_rat(Fraction(2))
    u_plus_32 = (u_lo + Fraction(3, 2), u_hi + Fraction(3, 2))
    one_plus_u = (1 + u_lo, 1 + u_hi)
    L_star_iv = iv_sub(iv_mul(u_plus_32, B_iv), iv_mul(one_plus_u, log2_iv))

    check(B_iv[0] > Fraction(9903591821, 10**10), f"Lower bound failed: {fmt_floor(B_iv[0])}")
    check(B_iv[1] < Fraction(9903591823, 10**10), f"Upper bound failed: {fmt_ceil(B_iv[1])}")
    check(L_star_iv[0] > 0 and L_star_iv[1] < B_iv[0], "L_jac(u_*) interval check failed")

    print("CERTIFIED RATIONAL INTERVAL CHECK PASSED — exact rational arithmetic (outward-rounded printing):")
    print(f"  g_opt({float(u_lo):.10f}) in [{fmt_floor(g_lo[0], 15)}, {fmt_ceil(g_lo[1], 15)}] > 0")
    print(f"  g_opt({float(u_hi):.10f}) in [{fmt_floor(g_hi[0], 15)}, {fmt_ceil(g_hi[1], 15)}] < 0")
    print(f"  => 0.391911620 < u_* < 0.391911621")
    print(f"  B_jac(u_*) in [{fmt_floor(B_iv[0])}, {fmt_ceil(B_iv[1])}]")
    print(f"  => 0.9903591821 < max_w B(w) < 0.9903591823")
    print(f"  L_jac(u_*) in [{fmt_floor(L_star_iv[0])}, {fmt_ceil(L_star_iv[1])}] < B_jac(u_*)")


if __name__ == "__main__":
    main()
