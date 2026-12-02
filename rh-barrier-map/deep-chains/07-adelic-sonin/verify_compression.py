"""Quotient Sonin Ritz tests: exact shell lift, CM seed ODE, tail-cancelled trials."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigh_tridiagonal, null_space, eigh
from scipy.special import roots_legendre
from itertools import combinations
from math import prod


def energies(c, count):
    # RRT imaginary-axis characterization: physical even states use odd j.
    eig=[]
    for residue in (1,3):
        j=np.arange(residue,4*180,4,dtype=float)
        diag=c*(2*j+1)+(2*j*j+2*j+3)/4
        j=j[:-1]
        off=-np.sqrt((j+1)*(j+2)*(j+3)*(j+4))/4
        eig.extend(eigh_tridiagonal(diag,off,eigvals_only=True)[:count])
    return np.sort(eig)[:count]


def seeds(c, e, radius):
    # y=(F_1,...,F_n,F'_1,...,F'_n), F(1+)=1.
    delta=1e-5
    b=np.ones_like(e)
    old=older=np.zeros_like(e)
    value=b.copy()
    deriv=np.zeros_like(e)
    for k in range(15):
        new=-((k*(k+1)+c*c+e)*b+2*c*c*old+c*c*older)/(2*(k+1)**2)
        value+=new*delta**(k+1)
        deriv+=(k+1)*new*delta**k
        older,old,b=old,b,new
    def rhs(t,y):
        f,fp=np.split(y,2)
        return np.r_[fp, (-(c*c*t*t+e)*f-2*t*fp)/((t-1)*(t+1))]
    sol=solve_ivp(rhs,(1+delta,radius),np.r_[value,deriv],method='DOP853',
                  rtol=1e-11,atol=1e-13,dense_output=True)
    if not sol.success:
        raise RuntimeError(sol.message)
    return sol.sol


def check(lam, radius, count=24):
    c=2*np.pi*lam*lam
    e=energies(c,count)
    sol=seeds(c,e,radius)
    # The normalized regular solution has tail -epsilon sin(ct)/(pi lambda t).
    # Determine Fourier parity from the phase-corrected complex Jost solution.
    from cmath import exp
    a=np.ones(count,dtype=complex)
    b=d=np.zeros_like(a)
    q=a.copy()
    dq=np.zeros_like(a)
    for k in range(45):
        v=((k*(k+1)+c*c+e)*a/radius+2j*c*k*b/radius**2
           -k*(k-1)*d/radius**3)/(2j*c*(k+1))
        d,b,a=b,a,v
        q+=v
        dq-=(k+1)*v/radius
    wave=np.imag(exp(1j*c*radius)*q/radius)
    derivative=np.imag(exp(1j*c*radius)*((1j*c-1/radius)*q+dq)/radius)
    f,fp=np.split(sol(radius),2)
    amplitude=(f*wave+fp*derivative/c**2)/(wave**2+(derivative/c)**2)
    ep=-np.sign(amplitude)
    assert np.max(abs(abs(amplitude)*np.pi*lam-1))<3e-7
    for primes in ((2,),(2,3)):
        divisors=[(prod(ds),(-1)**k) for k in range(len(primes)+1)
                  for ds in combinations(primes,k)]
        ds=sorted(d for d,_ in divisors)
        special=sorted(set([1.,*ds,radius]))
        M=np.zeros((count,count))
        B=np.zeros_like(M)
        gx,gw=roots_legendre(8)
        for left,right in zip(special,special[1:]):
            n=int(np.ceil((right-left)*c/1.5))
            edges=np.linspace(left,right,n+1)
            t=(edges[:-1,None]+(gx+1)*(edges[1]-edges[0])/2).ravel()
            w=np.tile(gw,n)*(edges[1]-edges[0])/2
            H=np.zeros((count,len(t)))
            for d,sign in divisors:
                if d<=left:
                    H+=sign/d*sol(t/d)[:count]
            M+=(H*w)@H.T
            B+=(H*(2*w*np.log(lam*t)))@H.T
        for n in sorted({8,16,24,count}):
            row=[]
            for eps in (1,-1):
                ix=np.nonzero(ep[:n]==eps)[0]
                # Cancel common leading 1/t tail: this subspace consists of true
                # quotient Sonin vectors. Its quotients need an infinite integral.
                Z=null_space(np.ones((1,len(ix))))
                def block(A): return Z.T@A[np.ix_(ix,ix)]@Z
                row.append(eigh(block(B),block(M),eigvals_only=True)[0])
            print('lambda %.10g S %s R %g n %d Ritz(+,-)'%(lam,str(primes),radius,n),
                  *(format(x,'.10f') for x in row),flush=True)
            assert min(row)>2*np.log(lam)
    return e


if __name__=='__main__':
    for R,n in ((48.,24),(96.,24),(192.,36)):
        check(np.exp(.75),R,n)
    print("PASS")
