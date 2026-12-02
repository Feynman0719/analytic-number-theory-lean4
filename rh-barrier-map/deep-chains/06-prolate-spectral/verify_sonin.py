"""Shell mass for the first even UV state and a Hermite matrix check."""
import mpmath as mp
import numpy as np
from scipy.integrate import solve_ivp, quad
from verify_spectrum import endpoint, advance, mismatch


def regular_at(mu, end):
    c = 4*mp.pi
    delta = mp.mpf('0.01')
    t = 1+delta
    v,dv = endpoint(c,mu,delta,85)
    while t<end:
        h = min((t-1)/5, mp.mpf('0.3'), end-t)
        v,dv = advance(t,h,c,mu,v,dv,85)
        t += h
    return v,dv


def shell():
    T = mp.mpf('12.55120975432432799499277112106992426684')
    assert abs(mismatch(T,mp.mpf(24),True)) < mp.mpf('1e-36')
    mu = -(T/2)**2
    p = 2
    f,fp = regular_at(mu,p)
    fm = mp.diff(lambda m:regular_at(m,p)[0],mu)
    fpm = mp.diff(lambda m:regular_at(m,p)[1],mu)
    mass = 2*mp.sqrt(2)*(p*p-1)*(f*fpm-fp*fm)
    c = 4*np.pi
    delta = 0.00001
    def rhs(t,v):
        f,fp=v
        return [fp,((float(mu)-c*c*t*t)*f-2*t*fp)/(t*t-1)]
    sol=solve_ivp(rhs,(1+delta,p),endpoint(c,float(mu),delta,18),
                  method='DOP853',dense_output=True,rtol=2e-13,atol=3e-15)
    assert sol.success
    short = quad(lambda u:endpoint(c,float(mu),u,16)[0]**2 if u else 1,
                 0,delta)[0]
    direct=2*np.sqrt(2)*(short+quad(lambda t:sol.sol(t)[0]**2,1+delta,p,
                                    epsabs=1e-14)[0])
    print('p=2 shell mass, f(1+)=1:',mp.nstr(mass,38))
    print('independent DOP853/integral',format(direct,'.16g'),'difference',mp.nstr(abs(direct-mass),4))
    assert mass>0 and abs(direct-mass)<1e-12


def hermite():
    c=4*mp.pi
    def h(k,x):
        return 2**mp.mpf('.25')*mp.hermite(k,mp.sqrt(2*mp.pi)*x)*mp.exp(-mp.pi*x*x)/mp.sqrt(2**k*mp.factorial(k))
    # W h_0 uses the Gaussian's explicit second derivative.
    def Wh0(x):
        return ((x*x-2)*(4*mp.pi**2*x*x-2*mp.pi)-4*mp.pi*x*x+8*mp.pi**2*x*x)*h(0,x)
    for k,ref in ((0,c-mp.mpf('0.75')),(2,0),(4,mp.sqrt(24)/4)):
        q=2*mp.quad(lambda x:h(k,x)*Wh0(x),[0,1,mp.inf])
        print('Hermite <h_%d,W h_0>'%k,mp.nstr(q,35),'error',mp.nstr(abs(q-ref),3))
        assert abs(q-ref)<mp.mpf('1e-48')


if __name__=='__main__':
    mp.mp.dps=55
    shell()
    hermite()
    print('PASS')
