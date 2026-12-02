"""Saddle-coordinate moment expansions and independent direct positive-mode integrals."""
from functools import lru_cache
from mpmath import mp


def parameters(k, mode, family):
    if k < 1 or mode < 1 or family not in ("zeta", "dh"):
        raise ValueError("k and mode must be positive, family must be zeta or dh")
    dh = family == "dh"
    L = 2*k+int(dh)
    b = 2 if dh else 4
    q = mp.pi*mode**2/(5 if dh else 1)
    w = mp.lambertw(L/q)
    T = L/w
    return L, b, q, w, T


def dh_weight(n):
    phi = (1+mp.sqrt(5))/2
    kap = -mp.sqrt(1+phi**2)-phi
    return n*(0,1,kap,-kap,-1)[n%5]


def true_peak(k, mode=1, family="zeta", eps=0):
    """Positive maximizer for the absolute one-mode integrand in original u."""
    L,b,q,w,T = parameters(k,mode,family)
    def slope(x):
        v = q*mp.exp(x)
        log_amplitude_slope = mp.mpf(3)/4 if family=="dh" else mp.mpf(9)/4+3/(2*v-3)
        return L/x-v+log_amplitude_slope-2*mp.mpf(eps)*x/b**2
    return mp.findroot(slope, (w,w+mp.mpf("0.1")))/b


def full_stationary(k, eps=0):
    """Stationary point for the zeta integrand, summing modes n<=11."""
    def slope(u):
        v = mp.pi*mp.exp(4*u)
        masses = [n*n*(2*n*n*v-3)*mp.exp(-(n*n-1)*v) for n in range(1,12)]
        slopes = [9+12/(2*n*n*v-3)-4*n*n*v for n in range(1,12)]
        return 2*k/u-2*eps*u+mp.fdot(masses,slopes)/mp.fsum(masses)
    u = true_peak(k,eps=eps)
    return mp.findroot(slope,(u,u+mp.mpf("0.01")))


def saddle_scale(k, mode=1, family="zeta", eps=0):
    """Moment = scale times an O(1) integral in Gaussian units."""
    L,b,q,w,T = parameters(k, mode, family)
    sigma = 1/mp.sqrt(T*(1+1/w))
    if family == "dh":
        amp = dh_weight(mode)*mp.exp(3*w/4)
    else:
        amp = mp.exp(w/4)*T*(2*T-3)
    amp *= mp.exp(-mp.mpf(eps)*(w/b)**2)
    return amp * mp.exp(L*mp.log(w)-T) * sigma / b**(L+1)


def exponential_series(length, a, quadratic):
    values = [mp.mpf(1)]
    for j in range(1,length+1):
        prev2 = values[j-2] if j>=2 else 0
        values.append((a*values[-1]+2*quadratic*prev2)/j)
    return values


def power_series(base, exponent, length):
    """Coefficients of B(z)^exponent from B C' = exponent B' C."""
    ans = [base[0]**exponent]
    for n in range(1,length+1):
        ans.append(mp.fsum(((exponent+1)*i-n)*base[i]*ans[n-i]
                           for i in range(1,n+1))/(n*base[0]))
    return ans


def ladder(k, depth=50, mode=1, family="zeta", eps=0):
    """Return moments at inclusive correction orders 0..depth for one mode."""
    L,b,q,w,T = parameters(k,mode,family)
    h = 1+1/w
    A = [2*(1/mp.factorial(j+2)+(-1)**j/((j+2)*w**(j+1)))
         for j in range(2*depth+1)]
    heat = mp.mpf(eps)/b**2
    if family == "dh":
        g = exponential_series(2*depth, mp.mpf(3)/4-2*heat*w, -heat)
    else:
        g1 = exponential_series(2*depth, mp.mpf(9)/4-2*heat*w, -heat)
        g2 = exponential_series(2*depth, mp.mpf(5)/4-2*heat*w, -heat)
        g = [(2*T*a-3*b0)/(2*T-3) for a,b0 in zip(g1,g2)]
    scale = saddle_scale(k,mode,family,eps)*mp.sqrt(2*mp.pi*h)
    total = mp.mpf(0)
    terms = []
    gaussian = mp.mpf(1)
    for r in range(depth+1):
        n = 2*r
        coeff = power_series(A,-mp.mpf(n+1)/2,n)
        total += gaussian*mp.fdot(g[:n+1],coeff[::-1])
        terms.append(scale*total)
        gaussian *= (2*r+1)/T
    return terms


@lru_cache(maxsize=8)
def gauss_nodes(order,digits):
    with mp.workdps(digits):
        x,y = mp.gauss_quadrature(order,"legendre")
        return list(zip(x,y))


def direct(k, mode=1, family="zeta", eps=0, order=48, tail=False, cutoff=None):
    """Composite Gauss integration in Gaussian units, or all modes >=mode summed there."""
    L,b,q,w,T = parameters(k,mode,family)
    h = 1+1/w
    sigma = 1/mp.sqrt(T*h)
    heat = mp.mpf(eps)/b**2
    start = -w/sigma
    # Positive right tail decreases super-exponentially. Keep its truncation below
    # current precision even for k=1000. Integrate the entire finite left interval.
    stop = mp.mpf(3)
    while T*(mp.expm1(stop*sigma)-w*mp.log1p(stop*sigma/w))-3*stop*sigma < (mp.dps+12)*mp.log(10):
        stop += 2
    nmax = (24 if family=="dh" else 11) if cutoff is None else cutoff
    def ratio(z):
        v = T*mp.exp(z)
        if family == "dh":
            pref = mp.exp(mp.mpf(3)*z/4)
        else:
            pref = mp.exp(mp.mpf(9)*z/4)*(1-3/(2*v))/(1-3/(2*T))
        if not tail:
            return pref
        decay = mp.exp(-v/mode**2)
        # The base-mode formula above already supplies its absolute weight.
        addition = mp.mpf(1)
        for n in range(mode+1,nmax+1):
            t = decay**(n*n-mode*mode)
            if family=="dh":
                addition += dh_weight(n)/dh_weight(mode)*t
            else:
                a = mp.mpf(n*n)/(mode*mode)
                addition += a*(2*a*v-3)/(2*v-3)*t
        return pref*addition
    nodes = gauss_nodes(order,mp.dps)
    count = int(mp.ceil((stop-start)/mp.mpf("1.75")))
    halfwidth = (stop-start)/(2*count)
    integrals = []
    for panel in range(count):
        mid = start+(2*panel+1)*halfwidth
        for t, wt in nodes:
            z = (mid+t*halfwidth)*sigma
            phase = T*(mp.expm1(z)-w*mp.log1p(z/w))
            integrals.append(wt*mp.exp(-phase-heat*z*(2*w+z))*ratio(z))
    return saddle_scale(k,mode,family,eps)*halfwidth*mp.fsum(integrals)


def main():
    # At high k the mode tail may be far below the error of total-minus-first:
    # integrate it at its own saddle instead.
    with mp.workdps(112):
        # Independent scale and quadrature check against O'Sullivan, Table 1.
        k = 1000
        whole = direct(k,1,order=42)+direct(k,2,order=42,tail=True)
        gamma_ref = mp.mpf("4.8450426112725879772e-2568")
        gamma = 8*4**k*mp.factorial(k)*whole/mp.factorial(2*k)
        assert abs(gamma/gamma_ref-1) < mp.mpf("1.1e-20")
        print("O'Sullivan Table 1 gamma(1000)",mp.nstr(gamma,25))
        for family,eps,ks in (("zeta",0,(10,15,20,30,50,100,200,500)),
                              ("zeta",2,(30,100)),("dh",0,(30,100))):
            for k in ks:
                one = direct(k,1,family,eps,42)
                tail = direct(k,2,family,eps,42,True)
                alt = direct(k,1,family,eps,54)
                tail_alt = direct(k,2,family,eps,54,True)
                assert max(abs(one/alt-1),abs(tail/tail_alt-1)) < mp.mpf("1e-78")
                # Use the higher quadrature throughout, including tiny 50-term residuals.
                discrepancy = abs(one/alt-1)
                one, tail = alt, tail_alt
                values = ladder(k,50,1,family,eps)
                ratio = tail/one
                errors = [(v-one)/one for v in values]
                full_errors = [(e-ratio)/(1+ratio) for e in errors]
                nums = lambda xs: " ".join(mp.nstr(x,7) for x in xs)
                w = parameters(k,1,family)[3]
                b = 2 if family=="dh" else 4
                print(f"{family} eps={eps} k={k} phase u={mp.nstr(w/b,8)} "
                      f"integrand peak={mp.nstr(true_peak(k,1,family,eps),8)} "
                      f"tail/one={mp.nstr(ratio,8)}")
                orders=(0,1,2,3,10,20,50)
                if family=="zeta":
                    all_peak = full_stationary(k,eps)
                    shift = all_peak-true_peak(k,eps=eps)
                    shift_text = mp.nstr(shift,5) if abs(shift)>100*mp.eps else "below precision"
                    print("theta stationary, shift from single peak",mp.nstr(all_peak,13),shift_text)
                print("single rel. residual",nums(errors[j] for j in orders))
                print("full rel. residual  ",nums(full_errors[j] for j in orders),flush=True)
                print("first order below omitted-sector size", next(
                    (r for r,e in enumerate(errors) if abs(e)<abs(ratio)),None),
                    "direct quadrature change",mp.nstr(discrepancy,4))
                if family=="zeta" and eps==0 and k in (10,30,50,100):
                    exact_tail = tail
                    combined = errors[50]
                    for mode in (2,3):
                        m = direct(k,mode,family,eps,54)
                        after = direct(k,mode+1,family,eps,54,True)
                        # Verify the direct full-sector integrations overlap in precision.
                        assert abs((m+after)/exact_tail-1) < mp.mpf("1e-78")
                        combined += (ladder(k,50,mode,family,eps)[50]-m)/one
                        print("50 corrections per included mode", mode,
                              "full relative residual",
                              mp.nstr((combined-after/one)/(1+ratio),8))
                        exact_tail = after


if __name__=="__main__":
    main()
