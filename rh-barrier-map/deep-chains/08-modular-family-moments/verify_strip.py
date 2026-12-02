"""Fixed-height symmetric-square mean by Petersson and a smoothed functional equation."""
import json
import math
from pathlib import Path
import mpmath as mp
import numpy as np
from scipy import fft, special
mp.mp.dps = 55
s = mp.mpc('.75',2)
ROOT = Path(__file__).resolve().parent


def log_gamma(k,z):
    def lr(u):
        return mp.loggamma(u/2)-u*mp.log(mp.pi)/2
    return lr(z+1)+lr(z+k-1)+lr(z+k)


def afe(k,length,h,smooth):
    m = np.arange(1,length+1)
    log_m = np.log(m)
    out = np.zeros(len(m),complex)
    for v,factor in ((s,1),(1-s,mp.exp(log_gamma(k,1-s)-log_gamma(k,s)))):
        weights = np.zeros(len(m),complex)
        base = log_gamma(k,v)
        for j in range(-math.ceil(19/h),math.ceil(19/h)+1):
            u = 2+mp.j*mp.mpf(str(h))*j
            constant = mp.exp((u/smooth)**2+log_gamma(k,v+u)-base)/u
            weights += complex(constant)*np.exp((-1j*j*h)*log_m)
        out += complex(factor)*h/(2*np.pi)*weights*np.exp((-2-complex(v))*log_m)
    return out


def peter(k,a,length):
    nu = k-1
    n = np.arange(1,length+1)
    x = 4*np.pi*math.sqrt(a)*n
    # Per entry absolute tail, using the integral bound for the Bessel function.
    lognum = np.log(2*np.pi) + nu*np.log(x[-1]/2) - special.gammaln(nu+1) - np.log(nu-1)
    cmax = max(1,math.ceil(np.exp((lognum-np.log(1e-13))/(nu-1))))
    traces = np.asarray(n*n==a,dtype=float)
    for c in range(1,cmax+1):
        units = [j for j in range(c) if math.gcd(j,c)==1]
        v = np.zeros(c,complex)
        v[units] = np.exp(2j*np.pi/c*np.array([(a*pow(j,-1,c))%c for j in units]))
        traces += 2*np.pi*fft.ifft(v).real[(n*n)%c]*special.jv(nu,x/c)
    coeff = traces.copy()
    for d in range(2,math.isqrt(length)+1):
        coeff[d*d-1::d*d] += traces[:length//(d*d)]
    return coeff


def cfmt(z):
    return f'{z.real:.11f}{z.imag:+.11f}i'


forms = json.loads((ROOT/'values.json').read_text())
z, z2 = complex(mp.zeta(s)), complex(mp.zeta(2*s))
for k in (12,36,96,192,384,768):
    length = 8*k
    c1,c4 = (peter(k,a,length) for a in (1,4))
    approx = []
    for count,h,width in ((4*k,.44,2.7),(length,.32,3)):
        v = afe(k,count,h,width)
        approx.append((v@c1[:count], v@(c1[:count]+c4[:count])))
    dif = max(abs(x-y) for x,y in zip(*approx))
    b1,bw = approx[-1]
    print('k',k,'B_one',cfmt(b1),'B_lam2sq',cfmt(bw),'|E|',f'{abs(z*(b1/z2-1)):.8g}',
          'errors from two respective limiting B',f'{abs(b1-z2):.8g}',f'{abs(bw-z2*(1+2**(-complex(s)))):.8g}',
          'change under AFE cut/width/mesh',f'{dif:.3g}',flush=True)
    if k in (12,36):
        low = [f for f in forms if f['k']==k]
        for twist,ans in enumerate((b1,bw)):
            comp = sum(float(f['omega'])*float(f['lambda'][2])**(2*twist)*
                       complex(*map(float,f['symmetric'][1])) for f in low)
            print('  independent q expansion difference',f'{abs(ans-comp):.3g}')
            assert abs(ans-comp)<1e-7
    assert dif < 1e-5
print('PASS strip AFE / Petersson checks')
