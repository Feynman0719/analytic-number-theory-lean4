"""Exact lattices, cyclotomic obstruction, Hilbert determinants and cubical denominators."""
from itertools import product
from fractions import Fraction as F
from math import comb, factorial, lcm, prod
import mpmath as mp
import sympy as s

mp.mp.dps=75
L=lambda n:lcm(*range(1,n+1))
def bezout(lst):
    co=[]
    g=0
    for a in lst:
        u,v,h=map(int,s.gcdex(g,a))
        co=[u*b for b in co]+[v]
        g=h
    assert sum(a*b for a,b in zip(lst,co))==g==1
    return co

for d in range(1,41):
    den=L(d+1)
    coeff=bezout([den//j for j in range(1,d+2)])
    assert sum(F(c,j) for j,c in enumerate(coeff,1))==F(1,den)
    crt=[0]*(d+1)
    for p,e in s.factorint(den).items():
        q=p**e
        c=pow(den//q,-1,q)
        crt[q-1]=c-q if 2*c>q else c
    residue=1-sum(c*(den//j) for j,c in enumerate(crt,1))
    assert residue%den==0
    crt[0]=residue//den
    assert sum(F(c,j) for j,c in enumerate(crt,1))==F(1,den)
    assert max(map(abs,crt))<=d+1
    if d in (5,12,20,40):
        print('signed optimum degree<=',d,'LCM',den,'CRT height',max(map(abs,crt)),
              'nonzero terms',[(j,c) for j,c in enumerate(crt) if c])
a=(3+mp.sqrt(5))/2
print('hand bound',mp.nstr(1/a,30),'e^-1',mp.nstr(mp.exp(-1),30))
z=s.symbols('z')
for ell in (3,5,7,13,23,41,67):
    # Res(Phi_l, z^2+3z+1) equals Norm(3+z+z^-1) over the full cyclotomic field.
    v=int(s.resultant(s.cyclotomic_poly(ell,z),z*z+3*z+1,z))
    fib=int(s.fibonacci(ell))
    assert v==fib*fib
    print('cyclotomic',ell,'degree',(ell-1)//2,'positive real norm',fib,
          'geometric reciprocal',mp.nstr(mp.power(fib,-mp.mpf(2)/(ell-1)),16))
for lo,hi in [('0.4213','0.422685'),('0.4222286000','0.4226846976')]:
    low,high=mp.mpf(lo),mp.mpf(hi)
    print('literature bracket',lo,hi,'tau-1/e',*[mp.nstr(v-mp.exp(-1),19) for v in (low,high)],
          'rate bounds',mp.nstr(-mp.log(high),19),mp.nstr(-mp.log(low),19),'minimum deficit',mp.nstr(1+mp.log(low),19))
for m in range(1,22):
    n=2*m-1
    inv=prod((2*j+1)*comb(2*j,j)**2 for j in range(m))
    # Integer Bareiss determinant after multiplying each row by lcm(1,...,2m-1).
    den=L(n)
    A=s.Matrix(m,m,lambda i,j:den//(i+j+1))
    assert int(A.det(method='bareiss'))*inv==den**m and inv%den==0
    if m in (2,5,10,20,21):
        print('Hilbert',m,'max moment degree',n-1,'log(1/det)/(m*n)',mp.nstr(mp.log(inv)/(m*n),18),
              'log L_n/n',mp.nstr(mp.log(den)/n,18),'invdet digits',len(str(inv)))
for n in range(2,302):
    m=(n+1)//2
    assert (comb(n,n//2)*L(m))%L(n)==0

def indices(d,r):
    if r==0:
        yield ()
    else:
        for i in range(d+1):
            for tail in indices(d-i,r-1):
                yield (i,)+tail
def prime_budget(p,d,r):
    cost,spent,e=p-1,0,0
    while spent+cost<=d:
        copies=min(r,(d-spent)//cost)
        spent+=copies*cost
        e+=copies
        if copies<r:
            break
        cost*=p
    return e

for r in (2,3,4):
    for d in (5,12,20,40):
        den=1
        for aa in indices(d,r):
            den=lcm(den,prod(i+1 for i in aa))
        alt=prod(p**prime_budget(p,d,r) for p in s.primerange(2,d+2))
        assert den==alt
        print('simplex degree',d,'variables',r,'log common denom / d',mp.nstr(mp.log(den)/d,14))

for a,b in ((1,1),(2,3)):
    for m in (3,8,18):
        det=prod(F(factorial(j)*factorial(a+j)*factorial(b+j),factorial(a+b+m+j)) for j in range(m))
        n=2*m-1+a+b
        Lm=L(n)
        G=s.Matrix(m,m,lambda i,j:s.Rational(factorial(a+i+j)*factorial(b),factorial(a+b+i+j+1))*Lm)
        assert all(x.is_Integer for x in G)
        assert F(G.det(method='bareiss'),Lm**m)==det
        print('Jacobi Hankel a,b,m,n,normalized lower',a,b,m,n,mp.nstr(mp.log(det.denominator/mp.mpf(det.numerator))/(m*n),14))
for r in (2,3,4):
    v=max(prod(x*(1-x) for x in z) for z in product((F(0),F(1,2),F(1)),repeat=r))
    assert v==F(1,4**r)
    print('box degree 2 exact minimum',r,v)

print('all integer identities passed')
