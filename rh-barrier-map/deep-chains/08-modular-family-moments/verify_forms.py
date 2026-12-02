"""Level-one eigenforms, central values and two separately continued Dirichlet series."""
import itertools
import json
import math
import platform
from pathlib import Path
import mpmath as mp
import sympy as sp

mp.mp.dps = 90
WEIGHTS = (12, 16, 20, 24, 28, 32, 36)
POINTS = (mp.zetazero(1), mp.mpc('0.75', 2))
ROOT = Path(__file__).resolve().parent


def convolution(a, b):
    """Integer convolution modulo q^(N+1), via carry-free packing and offsets."""
    length = len(a)
    shift_a, shift_b = max(0, -min(a)), max(0, -min(b))
    bound = length * (max(a) + shift_a) * (max(b) + shift_b)
    width = max(1, (bound.bit_length() + 7) // 8)

    def pack(seq, shift):
        return int.from_bytes(b''.join((v + shift).to_bytes(width, 'little') for v in seq), 'little')

    size = width * length
    raw = ((pack(a, shift_a) * pack(b, shift_b)) % (1 << (8 * size))).to_bytes(size, 'little')
    total_a = total_b = 0
    result = []
    for i, (v, w) in enumerate(zip(a, b)):
        total_a += v
        total_b += w
        product = int.from_bytes(raw[i * width:(i + 1) * width], 'little')
        result.append(product - shift_b * total_a - shift_a * total_b - (i + 1) * shift_a * shift_b)
    return result


def forms(limit):
    e4 = [1] + [0] * limit
    e6 = e4.copy()
    for d in range(1, limit + 1):
        for n in range(d, limit + 1, d):
            e4[n] += 240 * d**3
            e6[n] -= 504 * d**5
    powers = [[1] + [0] * limit, e4]
    for _ in range(2, 7):
        powers.append(convolution(powers[-1], e4))
    delta = [(a - b) // 1728 for a, b in zip(powers[3], convolution(e6, e6))]
    assert delta[1:5] == [1, -24, 252, -1472]
    deltas = [powers[0], delta, convolution(delta, delta)]
    deltas.append(convolution(deltas[-1], delta))
    result = []
    for k in WEIGHTS:
        dim = k // 12
        basis = [convolution(deltas[j], powers[k//4 - 3*j]) for j in range(1, dim + 1)]
        coeff = sp.Matrix([[v[n] for v in basis] for n in range(1, dim + 1)])
        hecke2 = coeff.inv() * sp.Matrix([[v[2*n] + (2**(k-1)*v[n//2] if n%2 == 0 else 0)
                                            for v in basis] for n in range(1, dim+1)])
        eig = sorted(mp.mpf(str(z.evalf(85))) for z in hecke2.charpoly().as_poly().all_roots())
        for alpha in eig:
            mat = mp.matrix(hecke2.tolist()) - alpha * mp.eye(dim)
            for rows in itertools.combinations(range(dim), dim-1):
                eq = mp.matrix([[1] + [0]*(dim-1)] + [[mat[i,j] for j in range(dim)] for i in rows])
                if abs(mp.det(eq)) > mp.mpf('1e-35'):
                    vec = mp.lu_solve(eq, mp.matrix([1]+[0]*(dim-1)))
                    break
            assert mp.norm(mat*vec) < mp.mpf('1e-46')
            lam = [mp.mpf(0)] + [mp.fdot(vec, [v[n] for v in basis]) /
                    (mp.sqrt(n)*n**((k-2)//2)) for n in range(1, limit+1)]
            assert abs(lam[2]**2 - 1 - lam[4]) < mp.mpf('1e-60')
            assert abs(lam[2]*lam[3] - lam[6]) < mp.mpf('1e-60')
            result.append((k, lam))
    return result


def dirichlet_coeff(lam):
    nmax = len(lam)-1
    # Rankin-Selberg uses squared Fourier coefficients and square divisors.
    rs = [mp.mpf(0)] * (nmax+1)
    for d in range(1, math.isqrt(nmax)+1):
        for n in range(1, nmax//(d*d)+1):
            rs[d*d*n] += lam[n]**2
    # Symmetric-square Euler factor at p has denominator 1-hX+hX^2-X^3.
    sy = [mp.mpf(1)] * (nmax+1)
    for p in sp.primerange(2, nmax+1):
        h = lam[p]**2-1
        past = [0, 0, 1]
        power = p
        while power <= nmax:
            value = h*(past[-1]-past[-2]) + past[-3]
            for n in range(power,nmax+1,power):
                if (n//power)%p:
                    sy[n] *= value
            past.append(value)
            power *= p
    for n in (2, 4, 12, 30, 96):
        assert abs(rs[n]-sum(sy[d] for d in sp.divisors(n))) < mp.mpf('1e-55')
    return sy, rs


def central(k, lam, cut):
    result = 0
    for n in range(1, min(240,len(lam))):
        def kernel(scale):
            return mp.gammainc(k//2, 2*mp.pi*n*scale, mp.inf, regularized=True)
        result += lam[n]/mp.sqrt(n)*(kernel(cut)+kernel(1/cut))
    return result


def gamma_r(z):
    return mp.exp(mp.loggamma(z/2) - z/2*mp.log(mp.pi))


def continuation(family, all_coeff, nmax, abscissa, step, extent, smooth):
    """Two vertical contour halves. Integer phases avoid binary64 dot products."""
    frac, rot, amp = 470, 247, 212
    scale = mp.mpf(2)**(frac+amp)
    step, smooth = mp.mpf(step), mp.mpf(smooth)
    coeff = [[int(mp.nint(v*2**amp)) for v in seq[1:nmax+1]]
             for pair in all_coeff for seq in pair]
    ur = [2**frac // n**abscissa for n in range(1,nmax+1)]
    ui = [0]*nmax
    cr, ci = [], []
    for n in range(1,nmax+1):
        phase = mp.exp(-mp.j*step*mp.log(n))
        cr.append(int(mp.nint(phase.real * 2**rot)))
        ci.append(int(mp.nint(phase.imag * 2**rot)))
    sums = {}
    totals = {}
    for j in range(int(mp.ceil(extent/step))+1):
        w = abscissa + mp.j*j*step
        gr = gamma_r(w)
        for k in WEIGHTS:
            symgamma = gamma_r(w+1)*gamma_r(w+k-1)*gamma_r(w+k)
            for typ in (0,1):
                gw = symgamma * (gr*w*(w-1) if typ else 1)
                for index,s in enumerate((*POINTS, mp.mpf(1)) if typ==0 else POINTS):
                    def kernel(z):
                        return sum(mp.exp(((z-a)/smooth)**2)/(z-a) for a in (s,1-s))
                    key = (k,typ,index)
                    sums[key] = (gw*kernel(w), gw.conjugate()*kernel(w.conjugate()) if j else 0)
        for idx,(k,_) in enumerate(family):
            for typ in (0,1):
                seq = coeff[2*idx+typ]
                z = mp.mpc(sum(v*u for v,u in zip(seq,ur)),sum(v*u for v,u in zip(seq,ui))) / scale
                for index in range(2 if typ else 3):
                    key = (idx,typ,index)
                    direct, reflected = sums[k,typ,index]
                    totals[key] = totals.get(key,0) + direct*z + reflected*z.conjugate()
        ur,ui = ([(u*c-v*s)>>rot for u,v,c,s in zip(ur,ui,cr,ci)],
                 [(v*c+u*s)>>rot for u,v,c,s in zip(ur,ui,cr,ci)])
    out = {}
    for (idx,typ,index), value in totals.items():
        k = family[idx][0]
        s = (*POINTS, mp.mpf(1))[index]
        gs = gamma_r(s+1)*gamma_r(s+k-1)*gamma_r(s+k)
        if typ:
            gs *= gamma_r(s)*s*(s-1)
        out[idx,typ,index] = value * step/(2*mp.pi*gs)
    return out


def short(z, digits=19):
    return mp.nstr(z, digits)


if __name__ == '__main__':
    print('Python',platform.python_version(),'mpmath',mp.__version__,'sympy',sp.__version__,'mp.dps',mp.mp.dps,flush=True)
    family = forms(1600)
    coeffs = [dirichlet_coeff(lam) for _,lam in family]
    vals = []
    for params in [(1050,16,'0.51',76,'5.2'),(1600,19,'0.39',82,'5.6')]:
        print('separate contour run',params,flush=True)
        vals.append(continuation(family, coeffs, *params))
    diff = max(abs(vals[0][key]-v) for key,v in vals[1].items())
    print('max absolute change in any continued value',short(diff),flush=True)
    v = vals[-1]
    data = []
    for idx,(k,lam) in enumerate(family):
        lc = central(k,lam,mp.mpf(1))
        delta = abs(lc-central(k,lam,mp.mpf('1.23')))
        om = 2*mp.pi**2/((k-1)*v[idx,0,2].real)
        print('k',k,'lambda2',short(lam[2]),'Lhalf',short(lc),'omega',short(om),'central split error',short(delta))
        assert delta < mp.mpf('1e-64') and lc > 0 and om > 0
        for j,s in enumerate(POINTS):
            sy,rs = v[idx,0,j],v[idx,1,j]
            err = abs(rs - mp.zeta(s)*sy)
            print('  s',short(s,14),'sym2',short(sy),'direct RS',short(rs),'product residual',short(err))
            assert err < mp.mpf('1e-43')
        data.append({'k':k,'lambda':[short(z,65) for z in lam[:128]],'omega':short(om,65),'central':short(lc,65),
                     'sym1':short(v[idx,0,2].real,65), 'symmetric':[[short(v[idx,0,j].real,55),short(v[idx,0,j].imag,55)] for j in range(2)],
                     'rs':[[short(v[idx,1,j].real,55),short(v[idx,1,j].imag,55)] for j in range(2)]})
    assert diff < mp.mpf('1e-31')
    (ROOT/'values.json').write_text(json.dumps(data,indent=1)+'\n')
    print('independent contours / two central splits / Euler coefficients OK')
