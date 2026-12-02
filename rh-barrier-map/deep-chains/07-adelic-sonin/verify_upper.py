"""Validated single-vector upper bounds for the quotient Sonin eigenvalue."""
from math import ceil
import numpy as np
import mpmath as mp
from verify_bounds import first_energy

iv=mp.iv

def exact_poly(t,h,v,dv,c2,E,n):
    b=[v]
    if t==1:
        for j in range(n):
            r=(j*(j+1)+c2+E)*b[j]
            if j: r+=2*c2*h*b[j-1]
            if j>=2: r+=c2*h*h*b[j-2]
            b.append(-h*r/(2*(j+1)**2))
    else:
        b.append(h*dv)
        for j in range(n-1):
            r=2*t*(j+1)**2/h*b[j+1]+(j*(j+1)+c2*t*t+E)*b[j]
            if j: r+=2*c2*t*h*b[j-1]
            if j>=2: r+=c2*h*h*b[j-2]
            b.append(-h*h*r/((t*t-1)*(j+1)*(j+2)))
    return b

def validated_polys(R,c,E):
    c2=mp.mpf((c*c).mid)
    energy=mp.mpf(E.mid)
    v,dv=mp.mpf(1),mp.mpf(0)
    err=iv.mpf(0)
    segments={}
    for j in range(8,8*R):
        t=mp.mpf(j)/8
        h=mp.mpf(1)/8
        deg=72 if j<13 else 42
        b=exact_poly(t,h,v,dv,c2,energy,deg)
        # A nonasymptotic energy error integrates the polynomial ODE residual.
        u=[iv.mpf(x) for x in b]+[iv.mpf(0)]*5
        z=iv.mpf(t); step=iv.mpf(h); cc=c*c
        res=iv.mpf(0)
        for k in range(deg+3):
            coeff=((z*z-1)*(k+2)*(k+1)/step**2*u[k+2]
                   +2*z*(k+1)**2/step*u[k+1]+(k*(k+1)+cc*z*z+E)*u[k])
            if k: coeff+=2*cc*z*step*u[k-1]
            if k>=2: coeff+=cc*step**2*u[k-2]
            res+=abs(coeff)
        q=cc*z*z+E
        integ=iv.sqrt(2*step/q) if j==8 else step/iv.sqrt((z*z-1)*q)
        err+=res.b*integ
        # Argument is a single division of exact small integers, in [0,1].
        # Horner error including argument and coefficient conversion in binary64
        # is < 5e-12 sum |b_j| for degree <=72.
        fp_noise=iv.mpf('5e-12')*sum(abs(w) for w in u)
        Emax=float((err+fp_noise).b)*1.000000001+1e-18
        segments[j]=(np.array(b,dtype=float),Emax)
        new_v=mp.fsum(b)
        new_d=mp.fsum(k*b[k] for k in range(1,len(b)))/h
        jump=abs(sum(u)-iv.mpf(new_v))
        jump+=abs(sum(k*u[k] for k in range(1,len(b)))/step-iv.mpf(new_d))/c
        err+=jump.b
        v,dv=new_v,new_d
    print('uniform energy error at R',R,err.b,flush=True)
    assert err.b<iv.mpf('1e-7')
    return segments

def calc(P,R,polys,c,lam,E):
    ds=[(1,1),(2,-1)]+([(3,-1),(6,1)] if P==(2,3) else [])
    N=4096
    idx=np.arange(N//8)
    mass=iv.mpf(0)
    qv=iv.mpf(0)
    for j in range(8,8*R):
        xleft=iv.mpf(j)/8; xright=xleft+iv.mpf(1)/8
        value=np.zeros_like(idx,dtype=float)
        errors=iv.mpf(0)
        for d,s in ds:
            if j<8*d: continue
            origin=j//d
            coeff,delta=polys[origin]
            arg=((j-origin*d)*(N//4)+2*idx+1)/(2*d*(N//8))
            value+=s/d*np.polynomial.polynomial.polyval(arg,coeff)
            left=xleft/d; right=xright/d
            q=c*c*right**2+E
            speed=(q/(left+1)).b
            if j>8*d:
                p=left**2-1
                speed=min(speed,iv.sqrt(q/p).b)
                omega=iv.sqrt(c*c+(E+c*c)/p+1/p**2)
                speed=min(speed,((omega+left/p)/(iv.pi*lam*iv.sqrt(p))).b)
            errors+=iv.mpf(delta)/d+speed/(2*N*d*d)
        # Cover the <=4 float additions and all remaining per-entry binary64
        # operations; |F|<=1 and coefficients were validated above.
        er=float(errors.b)*1.0000000001+2e-13
        # Positive sums of at most 512 terms: relative error < 2e-12.
        l=float(np.sum(np.maximum(abs(value)-er,0)**2)/N)
        h=float(np.sum((abs(value)+er)**2)/N)
        mass+=iv.mpf(l)*(1-iv.mpf('2e-12'))
        qv+=iv.mpf(h)*(1+iv.mpf('2e-12'))*2*iv.log(lam*xright)
    C=len(ds)/(iv.pi*lam); dmax=ds[-1][0]
    tail=2*C**2*(1+iv.log(lam*R))/(R*(1-(iv.mpf(dmax)/R)**2))
    upper=(qv+tail)/mass
    print('S',P,'R',R,'mass lower',mass.a,'finite energy upper',qv.b,
          'tail upper',tail.b,'Rayleigh upper',upper.b,flush=True)
    return upper.b

if __name__=='__main__':
    iv.dps=58; mp.mp.dps=55
    lam=iv.exp(iv.mpf(3)/4); c=2*iv.pi*lam**2
    E=first_energy(c)
    R=128
    polys=validated_polys(R,c,E)
    assert calc((2,),R,polys,c,lam,E)<5
    assert calc((2,3),R,polys,c,lam,E)<7
    print('PASS')
