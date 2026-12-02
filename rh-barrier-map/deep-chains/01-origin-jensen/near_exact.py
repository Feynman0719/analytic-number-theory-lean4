"""Penultimate centred-moment correction P_{d,2d-1} at c=1/8, actual theta kernel."""
from math import comb, factorial
import mpmath as m
import modes

iv = m.iv
DEGREES = (10,30,50,100)


def centered_moments():
    """Absolute enclosures of the even central moments in modes.ONE units."""
    totals = {d: iv.mpf(0) for d in DEGREES}
    nodes = modes.rule(modes.ORDER)
    for j in range(modes.CELLS):
        for z, w in nodes:
            u = (2*j+1+z)/modes.CELLS
            v = iv.pi*iv.exp(4*u)
            q = iv.exp(-v)
            mass = (w*iv.exp(u)/modes.CELLS *
                    sum(v*n*n*(2*v*n*n-3)*q**(n*n) for n in range(1,14)))
            for d in DEGREES:
                totals[d] += mass*(u-iv.mpf(1)/8)**(2*d)
    # Same budgets as modes.py: |u-c| < 2.25 on each complex disk,
    # |u-c| <= u for u>2, and |u-c|^(2d) <= exp(200u) on u>=0.
    # Each finite mode costs <1e-194, and the n>13 tail <1e-260.
    return {d: value+iv.mpf(["-2e-193","2e-193"]) for d,value in totals.items()}


def test(d, full, mu):
    lo,hi = full
    assert mu>0
    low, high = lo.copy(),hi.copy()
    low[d] -= int((mu*modes.ONE).b)+1
    high[d] -= int((mu*modes.ONE).a)
    assert low[d]>0
    nreal,_ = modes.root_count(low,high,d)
    full_count,_=modes.root_count(lo,hi,d)
    assert full_count==d
    ncrit,roots = modes.root_count(lo,hi,d-1,True,shift=1)
    assert ncrit == d-1
    coeff=[]
    for k in range(d+1):
        mom=iv.mpf([lo[k],hi[k]])/modes.ONE
        coeff.append((-1)**k*comb(d,k)*factorial(k)*mom/factorial(2*k))
    coeff.reverse()
    deriv=[v*(d-k) for k,v in enumerate(coeff[:-1])]
    centers=[m.mpf(v.mid) for v in deriv]
    rem=(-1)**d*factorial(d)*mu/factorial(2*d)
    def physical(t):
        return modes.SCALE*t/(1-t)
    def sign_of_deriv(t):
        return m.sign(centers[0] if t==1 else m.polyval(centers,physical(t)))
    rows=[]
    for left,right in sorted(roots):
        a,b = [m.mpf(v.numerator)/v.denominator for v in (left,right)]
        sign=sign_of_deriv(a)
        assert sign==-sign_of_deriv(b)
        for _ in range(20):
            t=(a+b)/2
            if sign_of_deriv(t)==sign:
                a=t
            else:
                b=t
        y=physical((a+b)/2)
        for _ in range(12):
            val,slope=m.polyval(centers,y,derivative=True)
            y-=val/slope
        for mag in (105,90,80,70,60,50,40,30):
            radius=m.mpf(10)**(-mag)
            box=iv.mpf([m.nstr(y-radius,126),m.nstr(y+radius,126)])
            dl,dh=iv.polyval(deriv,box.a),iv.polyval(deriv,box.b)
            if (dl.b<0 and dh.a>0) or (dl.a>0 and dh.b<0):
                break
        else:
            raise ArithmeticError((d,y))
        assert box.a>modes.SCALE*iv.mpf(left.numerator)/(left.denominator-left.numerator)
        if right<1:
            assert box.b<modes.SCALE*iv.mpf(right.numerator)/(right.denominator-right.numerator)
        p=iv.polyval(coeff,box)
        assert p>0 or p<0
        ratio=rem*box**d/p
        assert ratio>1 or ratio<1
        rows.append((box,ratio))
    peak=max(rows,key=lambda pair:float(abs(pair[1]).a))
    flips=[(j+1,v) for j,(box,v) in enumerate(rows) if v>1]
    expected = {10:(4,3),30:(12,9),50:(20,16),100:(38,31)}
    assert (nreal,len(flips)) == expected[d]
    signed_peak=max(rows,key=lambda pair:float(pair[1].a))
    if d == 100:
        assert signed_peak[1].a > iv.mpf('4.98e27')
    rel_coeff=mu/(iv.mpf([lo[d],hi[d]])/modes.ONE)
    bounds=(max(abs(r).a for _,r in rows),max(abs(r).b for _,r in rows))
    print(f'd={d}, P real={nreal}, actual critical points={ncrit}, max |R/J| '
          f'in [{float(bounds[0]):.10g},{float(bounds[1]):.10g}], X≈{-float(peak[0].mid):.14g}, '
          f'signed ratio≈{float(peak[1].mid):.12g}, flips={len(flips)}, '
          f'max signed≈{float(signed_peak[1].mid):.12g} at X≈{-float(signed_peak[0].mid):.12g}; '
          f'coefficient relative loss≈{float(rel_coeff.mid):.12g}; indices={[j for j,r in flips]}',flush=True)
    return nreal,rows


def main(full=None):
    m.mp.dps=315
    iv.dps=355
    if full is None:
        full=modes.collect(*modes.moments())[-1]
    center=centered_moments()
    for d in DEGREES:
        test(d,full,center[d])


if __name__=='__main__':
    main()
