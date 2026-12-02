"""Ranks of jet tables, explicit height/growth budgets, and Beukers integrals."""
from fractions import Fraction as F
from math import comb, factorial, lcm, prod, isqrt
import mpmath as mp
import sympy as sp
mp.mp.dps=75

def mfrac(v):
    v=F(v)
    return mp.mpf(v.numerator)/v.denominator


def rank_mod(A,p):
    A=[[x%p for x in row] for row in A]
    pivot=0
    for j in range(len(A[0])):
        ix=next((i for i in range(pivot,len(A)) if A[i][j]),None)
        if ix is None:
            continue
        A[pivot],A[ix]=A[ix],A[pivot]
        row=A[pivot]
        inv=pow(row[j],-1,p)
        for i in range(pivot+1,len(A)):
            factor=A[i][j]*inv%p
            if factor:
                A[i]=[(a-factor*b)%p for a,b in zip(A[i],row)]
        pivot+=1
        if pivot==len(A):
            break
    return pivot

for p in (17,37,101):
    I=J=isqrt(p); m=I//3
    exps=[i+p*j for i in range(I) for j in range(J)]
    finite=[[comb(i,h) if i>=h and i-h+j==k else 0 for i in range(I) for j in range(J)]
            for h in range(m) for k in range(I+J-1-h)]
    # Direct point table in F_p at all p points. Compare with coefficient constraints.
    modpts=[[comb(e,h)*pow(x,e-h,p) if e>=h else 0 for e in exps] for h in range(m) for x in range(p)]
    rf=rank_mod(finite,p)
    assert rank_mod(modpts,p)==rf
    prime=1000003
    sample=[[comb(e,h)*pow(x,e-h,prime) if e>=h else 0 for e in exps]
            for h in range(m) for x in range(1,p+1)]
    rq=rank_mod(sample,prime)
    assert rf<len(exps) and rq==len(exps)
    print('p I J m | cols finite eqs finite rank | char-zero rows rank certificate',p,I,J,m,len(exps),len(finite),rf,m*p,rq)
for N in (16,32,64):
    fac={n:sp.factorint(n) for n in range(1,N+1)}
    for m in range(1,N.bit_length()+1):
        rows=[d for d in fac if sum(fac[d].values())<m]
        A=[[prod(comb(fac[n].get(p,0),e) for p,e in fac[d].items()) for n in fac] for d in rows]
        assert rank_mod(A,1009)==len(rows)
        print('Dirichlet formal jets: N order rank nullity',N,m,len(rows),N-len(rows))
    j=N.bit_length()-1
    assert all(sum((-1)**i*comb(j,i)*i**h for i in range(j+1))==0 for h in range(j))
    assert sum((-1)**i*comb(j,i)*i**j for i in range(j+1))!=0
for h,m in ((4,2),(8,2),(16,2)):
    z=sp.symbols('z')
    P=sp.Poly(prod((z-2**j)**m for j in range(h)),z)
    H=max(abs(int(c)) for c in P.all_coeffs())
    anchor=F(P.eval(sp.Rational(1,2)))
    lower=mp.log(abs(mfrac(P.eval(2**(2*h-1)))/mfrac(anchor)))
    forced=m*sum(mp.log(mp.mpf(2*h)/j) for j in range(1,h+1))
    bonus=mp.log(2*h/abs(mp.mpc('.75',2)-1))
    assert H>=2**(m*h*(h-1)//2) and lower>forced+bonus
    print('Dirichlet geometric h,m,logH,forced,Jensen budget lower,extra model',
          h,m,*[mp.nstr(v,14) for v in (mp.log(H),forced,lower,bonus)])
phi=(1+mp.sqrt(5))/2
H=lambda r,k:sum((F(1,j**k) for j in range(1,r+1)),F(0))
for n in (1,2,4,8,12):
    A=0
    rational=F(0)
    for i in range(n+1):
        for j in range(n+1):
            c=(-1)**(i+j)*comb(n,i)*comb(n+i,i)*comb(n,j)
            if i==j:
                A+=c
                rational-=c*H(i,2)
            else:
                rational+=c*(H(j,1)-H(i,1))/(j-i)
    B=-rational
    assert A==sum(comb(n,j)**2*comb(n+j,j) for j in range(n+1)) and B>0
    L=lcm(*range(1,n+1))
    assert (L*L*B).denominator==1
    positive=(-1)**n*(A*mp.zeta(2)-mfrac(B))
    cut=1500
    terms=[mp.mpf(comb(n+j,n))/( (n+1+j)*comb(2*n+1+j,n) )**2 for j in range(cut+1)]
    # B(n+j+1,n+1) = 1/((n+j+1)*binom(2n+j+1,n)).
    direct=mp.fsum(terms)
    tail=mp.mpf(factorial(n))/(n+1)/(cut+n+1)**(n+1)
    assert 0 < positive-direct < tail and 0<positive<mp.zeta(2)*phi**(-5*n)
    print('Beukers n,A,B,I_n,positive-series residual,bound, exact Psi(rho)',n,A,B,
          *[mp.nstr(v,12) for v in (positive,positive-direct,tail)],-L*L*B)
print('all tests passed')
