"""CM even boundary problem at lambda=sqrt(2). T=2 sqrt(-mu)."""
import platform
import mpmath as mp
import numpy as np
import scipy
from scipy.linalg import eigh_tridiagonal
from scipy.special import pro_cv


def legendre_block(c, size, parity=0):
    ell = np.arange(parity, 2*size + parity, 2, dtype=float)
    def a(j):
        return (j+1)/np.sqrt(np.abs((2*j+1)*(2*j+3)))
    return (ell*(ell+1) + c*c*(a(ell)**2 + a(ell-1)**2),
            c*c*a(ell[:-1])*a(ell[:-1]+1))


def polynomial_pair(coeff, h):
    val = coeff[-1]
    deriv = 0
    for b in reversed(coeff[:-1]):
        deriv, val = h*deriv + val, h*val + b
    return val, deriv


def endpoint(c, mu, delta, order):
    # Taylor in t-1; store scaled coefficients to avoid overflow.
    b, old, older = 1, 0, 0
    values = [b]
    for k in range(order):
        new = -delta*((k*(k+1)+c*c-mu)*b + 2*c*c*delta*old
                      + c*c*delta**2*older)/(2*(k+1)**2)
        older, old, b = old, b, new
        values.append(b)
    val, scaled_deriv = polynomial_pair(values, 1)
    return val, scaled_deriv/delta


def advance(t, h, c, mu, val, deriv, order):
    # Taylor at a regular point; coefficients include h^k.
    b, nxt, old, older = val, h*deriv, 0, 0
    values = [b, nxt]
    d = c*c*t*t-mu
    for k in range(order-1):
        new = -(2*t*(k+1)**2*h*nxt + (k*(k+1)+d)*h**2*b
                + 2*c*c*t*h**3*old + c*c*h**4*older)/((t*t-1)*(k+2)*(k+1))
        older, old, b, nxt = old, b, nxt, new
        values.append(nxt)
    val, scaled_deriv = polynomial_pair(values, 1)
    return val, scaled_deriv/h


def boundary(c, mu, R, order, exp):
    # Im(e^(ict) q(t)/t) selects the even sine phase.
    b, old, older = 1, 0, 0
    q, dq = b, 0
    for k in range(order):
        new = ((k*(k+1)+c*c-mu)*b/R + 2j*c*k*old/R**2
               - k*(k-1)*older/R**3)/(2j*c*(k+1))
        older, old, b = old, b, new
        q, dq = q+new, dq-(k+1)*new/R
    phase = exp(1j*c*R)
    return (phase*q/R).imag, (phase*((1j*c-1/R)*q+dq)/R).imag


def mismatch(T, R=25, high=False):
    c = 4*(mp.pi if high else np.pi)
    delta = mp.mpf('0.005') if high else .005
    frac = mp.mpf('0.24') if high else .20
    cap = mp.mpf('0.55') if high else .34
    order = 83 if high else 58
    t = 1+delta
    mu = -(T/2)**2
    val, deriv = endpoint(c, mu, delta, order)
    while t<R:
        h = min(frac*(t-1), cap, R-t)
        val, deriv = advance(t, h, c, mu, val, deriv, order)
        t += h
    v, w = boundary(c, mu, R, 98 if high else 48, mp.exp if high else np.exp)
    return (R*R-1)*(val*w-deriv*v)


def roots():
    mesh = np.arange(0, 100.001, .25)
    det = mismatch(mesh, 38)
    mask = np.signbit(det[:-1]) != np.signbit(det[1:])
    lo, hi = mesh[:-1][mask], mesh[1:][mask]
    coarse = mismatch(mesh[::2], 32)
    assert np.count_nonzero(np.diff(np.signbit(coarse))) == len(lo)
    left = np.signbit(mismatch(lo, 38))
    for _ in range(37):
        mid = (lo+hi)/2
        same = np.signbit(mismatch(mid, 38)) == left
        lo, hi = np.where(same, mid, lo), np.where(same, hi, mid)
    return (lo+hi)/2


def interior():
    c = 4*mp.pi
    ref = []
    for size in (18, 26):
        M = mp.matrix(size)
        def a(l):
            return (l+1)/mp.sqrt(abs((2*l+1)*(2*l+3)))
        for i in range(size):
            l = 2*i
            M[i,i] = l*(l+1)+c*c*(a(l)**2+a(l-1)**2)
            if i+1<size:
                M[i,i+1] = M[i+1,i] = c*c*a(l)*a(l+1)
        E = mp.eigsy(M, eigvals_only=True)
        ref.append(list(E[:5]))
    d, e = legendre_block(float(c), 42)
    values = eigh_tridiagonal(d, e, eigvals_only=True)[:5]
    for i, v in enumerate(ref[-1]):
        alt = pro_cv(0,2*i,float(c))
        print('IR',2*i,mp.nstr(v,40),'N18-N26',mp.nstr(abs(ref[0][i]-v),3),
              'scipy errors',format(float(abs(v-alt)),'.2e'),
              format(float(abs(values[i]-v)),'.2e'))
        assert abs(v-alt)<1e-11 and abs(v-values[i])<1e-11


if __name__ == '__main__':
    mp.mp.dps = 55
    print('Python',platform.python_version(),'scipy',scipy.__version__,'numpy',np.__version__,'mpmath',mp.__version__)
    interior()
    ts = roots()
    print('even UV T mesh roots',np.array2string(ts,precision=9,max_line_width=95))
    for cutoff in (20,40,60,80,100):
        main = cutoff/(2*np.pi)*(np.log(cutoff/(2*np.pi))-1)
        print('count',cutoff,int(sum(ts<=cutoff)),'smooth',format(main,'.9f'))
    for guess in ts[:2]:
        seed = mp.mpf(float(guess))
        root = mp.findroot(lambda T:mismatch(T,mp.mpf(22),True),(seed,seed+mp.mpf('0.0001')),tol=mp.mpf('1e-43'),verify=False)
        err = abs(mismatch(root,mp.mpf(29),True))
        print('UV high T',mp.nstr(root,40),'mu',mp.nstr(-(root/2)**2,40),'R29 residual',mp.nstr(err,4))
        assert err < mp.mpf('1e-36') and abs(root-seed)<1e-9
    # Independently differentiate a Schwartz function and a dilated copy.
    f = lambda x: mp.exp(-x*x)
    W = lambda g,x: (x*x-2)*mp.diff(g,x,2)+2*x*mp.diff(g,x)+8*mp.pi**2*x*x*g(x)
    p, x = 3, mp.mpf('1.2')
    T = lambda g: lambda v: g(v/p)/mp.sqrt(p)
    lhs = W(T(f),p*x)-T(lambda v:W(f,v))(p*x)
    rhs = (2*(1-mp.mpf(1)/p**2)*mp.diff(f,x,2)+8*mp.pi**2*(p*p-1)*x*x*f(x))/mp.sqrt(p)
    print('commutator value',mp.nstr(lhs,27),'direct residual',mp.nstr(abs(lhs-rhs),4))
    assert abs(lhs-rhs)<mp.mpf('1e-48')
    print('PASS')
