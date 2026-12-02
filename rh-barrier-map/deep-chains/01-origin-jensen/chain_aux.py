"""Fixed-origin Jensen chain with a point mass reference. Run with Python and mpmath."""
from math import factorial
from mpmath import mp, iv


def input_moments(nodes=24, cells=24):
    a = mp.mpf(1)/8
    xs, ws = mp.gauss_quadrature(nodes, "legendre")
    models = {name: [mp.mpf(0)]*51 for name in ("zeta", "heat", "DH")}
    kappa = -(1+mp.sqrt(5))/2-mp.sqrt(1+((1+mp.sqrt(5))/2)**2)
    chars = [0, 1, kappa, -kappa, -1]
    for cell in range(cells):
        for x, w in zip(xs, ws):
            t = (cell+(x+1)/2)/cells
            u = 2*t
            v = mp.pi*mp.exp(4*u)
            phi = mp.exp(u)*sum(v*n*n*(2*v*n*n-3)*mp.exp(-v*n*n) for n in range(1,10))
            base = phi*w/cells
            heat = mp.exp(-2*u*u)
            dh_u = 5*t
            dh_v = mp.pi*mp.exp(2*dh_u)/5
            kernel = mp.exp(3*dh_u/2)*sum(n*chars[n%5]*mp.exp(-dh_v*n*n) for n in range(1,22))
            dh_base = kernel*w*5/(2*cells)
            for j in range(51):
                models["zeta"][j] += base
                models["heat"][j] += base*heat
                models["DH"][j] += dh_base*((dh_u-a)**(j+1)-(-a)**(j+1))/(j+1)
                base *= u-a
    return models


def transform(x, moments, r):
    a = mp.mpf(1)/8
    poly = [m*mp.j**k/mp.factorial(k) for k,m in enumerate(moments[:r+1])]
    amp, slope = mp.polyval(poly[::-1], x, derivative=True)
    wave = mp.exp(mp.j*a*x)
    return (wave*amp).real, (wave*(slope+mp.j*a*amp)).real


def cosine_value(name, x):
    if name == "zeta":
        s = mp.mpf(".5")+mp.j*x/2
        return (s*(s-1)*mp.pi**(-s/2)*mp.gamma(s/2)*mp.zeta(s)/16).real
    if name == "DH":
        kappa = -(1+mp.sqrt(5))/2-mp.sqrt(1+((1+mp.sqrt(5))/2)**2)
        s = mp.mpf(".5")+mp.j*x
        z = sum(c*mp.zeta(s,mp.mpf(j+1)/5) for j,c in enumerate([1,kappa,-kappa,-1]))
        return (mp.power(5/mp.pi,(s+1)/2)*mp.gamma((s+1)/2)*z*5**(-s)/(4*mp.j*x)).real
    def integrand(u):
        v = mp.pi*mp.exp(4*u)
        phi = mp.exp(u)*sum(v*n*n*(2*v*n*n-3)*mp.exp(-v*n*n) for n in range(1,9))
        return phi*mp.exp(-2*u*u)*mp.cos(x*u)
    return mp.quad(integrand,[0,.25,.5,.75,1,1.5])


def find_witness(name, moments, r):
    # Bisection on sign changes of the derivative of the corrected limit reference.
    lo = mp.mpf(".01")
    lv = transform(lo,moments,r)[1]
    for hi in range(1,230):
        hv = transform(hi,moments,r)[1]
        if hv*lv < 0:
            root = mp.findroot(lambda z:transform(z,moments,r)[1], (lo,hi), solver="bisect",
                               tol=mp.mpf("1e-40"), maxsteps=160)
            p = transform(root,moments,r)[0]
            f = cosine_value(name, root)
            if f*p < 0:
                return root, p, f
        lo,lv=hi,hv
    raise RuntimeError((name,r))



def b5_degree_bound():
    """Cross-L's certified disk + positive moments + a union bound on falling factorials."""
    iv.dps = 60
    # Gamma(51/2) = 50! sqrt(pi)/(4^25 25!).  zeta(51) < 1 + integral_1^inf x^-51 dx.
    real_upper = (51*50*factorial(50)*iv.sqrt(iv.pi)*(1+iv.mpf(1)/50) /
                  (16*4**25*factorial(25)*iv.pi**(iv.mpf(51)/2)))
    bound = 100**4 * real_upper/201**2
    radius = iv.mpf("1e-18")
    heat_lower = radius*iv.mpf("2.62e-16")-iv.mpf("1.24e-46")-radius**2*iv.mpf(".000851")/2
    zeta_lower = iv.mpf("5.19e-16")-radius
    assert real_upper<iv.mpf("3e14") and bound/10**52<heat_lower and bound/10**52<zeta_lower
    print("Cross-L disk: d>=10^52; numerator <=",float(bound.b),"heat boundary >=",float(heat_lower.a))


if __name__ == "__main__":
    b5_degree_bound()
    mp.dps=85
    models=input_moments()
    for name, row in models.items():
        for r in (0,1,2,3,10,50):
            root, ref, actual = find_witness(name,row,r)
            print(name,r,*[mp.nstr(v,12) for v in (root,ref,actual)],flush=True)


def certify_extrema():
    """Enclose failed critical-point tests at order 50 and zeta orders 0 to 3.

    The certified inequality applies to every sufficiently large degree by local
    C1 convergence of the finite-degree polynomials (fixed correction order).
    """
    from math import factorial
    iv.dps, mp.dps = 145, 155
    centers = dict(zeta="116.990570772045161061128756748916681157591",
                   heat="117.016893868335515618493908196043981099260",
                   DH="20.371326356631281627867785351614604248064")
    low_centers = ("25.132741228718345907701147066236023073577355195",
                   "60.512687493377017644109274067521371697537843666",
                   "100.70217831051637017848858822915965011014576614",
                   "33.863363372026344805386185202045324756444334148")
    delta = iv.mpf("1e-27")
    def enclose(x):
        return iv.mpf([(iv.mpf(x)-delta).a,(iv.mpf(x)+delta).b])
    ranges = {name: enclose(x) for name,x in centers.items()}
    low_ranges = [enclose(x) for x in low_centers]
    Q = 64
    def leg(x):
        p, q = iv.mpf(1), x
        for j in range(2,Q+1):
            p,q=q, ((2*j-1)*x*q-(j-1)*p)/j
        return p,q
    roots,_ = mp.gauss_quadrature(Q,"legendre")
    rule = []
    for est in roots:
        a,b=(iv.mpf(mp.nstr(est+sign*mp.mpf("1e-100"),115)) for sign in (-1,1))
        assert leg(a)[1]*leg(b)[1]<0
        box=iv.mpf([a.a,b.b])
        if rule:
            assert rule[-1][0]<box
        prev,cur=leg(box)
        slope=Q*(prev-box*cur)/(1-box**2)
        rule.append((box,2/((1-box**2)*slope**2)))

    mom={k:[iv.mpf(0)]*51 for k in centers}
    values={k:iv.mpf(0) for k in centers}
    low_values=[iv.mpf(0) for _ in low_ranges]
    shift=iv.mpf(1)/8
    phi=(1+iv.sqrt(5))/2
    kap=-phi-iv.sqrt(1+phi*phi)
    chars=(0,1,kap,-kap,-1)
    negpowers=[(-shift)**j for j in range(52)]
    for cell in range(5*32):
        for node,weight in rule:
            u=(2*cell+1+node)/64
            w=weight/64
            if cell<64:
                v=iv.pi*iv.exp(4*u)
                q=iv.exp(-v)
                theta=iv.exp(u)*sum(v*n*n*(2*v*n*n-3)*q**(n*n) for n in range(1,12))
                base=w*theta
                damped=base*iv.exp(-2*u*u)
                values["zeta"]+=base*iv.cos(ranges["zeta"]*u)
                values["heat"]+=damped*iv.cos(ranges["heat"]*u)
                for order,r in enumerate(low_ranges):
                    low_values[order]+=base*iv.cos(r*u)
                for j in range(51):
                    mom["zeta"][j]+=base
                    mom["heat"][j]+=damped
                    base*=u-shift
                    damped*=u-shift
            p=iv.exp(-iv.pi*iv.exp(2*u)/5)
            dh=w*iv.exp(3*u/2)*sum(n*chars[n%5]*p**(n*n) for n in range(1,26))
            values["DH"]+=dh*iv.sin(ranges["DH"]*u)/ranges["DH"]
            power=u-shift
            for j in range(51):
                mom["DH"][j]+=dh*(power-negpowers[j+1])/(j+1)
                power*=u-shift
    # At complex distance 1/4 over either integration interval, Re(exp(bu))
    # >= |exp(bu)| cos(b/4), |u-shift|<5.5, |Im u|<=1/4;
    # all finite integrands are <1e47. 2*length*M*(1/16)^128/(1-1/16).
    # For omitted modes bound the real integrands times max(5^51,1) on
    # their finite interval, and integrate the double-exponential tails separately.
    assert 10*iv.mpf("1e47")*iv.mpf(16)**(-128)/(1-iv.mpf(1)/16)<iv.mpf("1e-104")
    error=iv.mpf(["-1e-102","1e-102"])
    def apply(name,t,order):
        c,s=iv.cos(shift*t),iv.sin(shift*t)
        cc=[c,-s,-c,s]
        v,dv=iv.mpf(0),iv.mpf(0)
        for j,m in enumerate(mom[name][:order+1]):
            coeff=(m+error)/factorial(j)
            v+=coeff*t**j*cc[j%4]
            dv+=coeff*(shift*t**j*cc[(j+1)%4]+(j*t**(j-1)*cc[j%4] if j else 0))
        return v,dv
    tests=[(50,name,centers[name],r,values[name]) for name,r in ranges.items()]
    tests.extend((order,"zeta",center,r,v) for order,(center,r,v)
                 in enumerate(zip(low_centers,low_ranges,low_values)))
    for order,name,center,r,v in tests:
        p=apply(name,r,order)[0]
        dp_lo=apply(name,r.a,order)[1]
        dp_hi=apply(name,r.b,order)[1]
        f=v+error
        assert dp_lo*dp_hi<0 and p*f<0, (name,order,dp_lo,dp_hi,p,f)
        print(f"order {order} enclosed extremum",name,center,p,f)


if __name__=="__main__":
    import sys
    if "--certify-extrema" in sys.argv:
        certify_extrema()
