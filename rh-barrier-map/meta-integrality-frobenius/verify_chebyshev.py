"""Exact rational norm enclosures and exhaustive parity-lattice checks, degrees 1..40."""
from fractions import Fraction as F
from math import comb, factorial, isqrt, lcm
import mpmath as mp
import sympy as sp

mp.mp.dps = 90
X = sp.symbols('x')
u = X*(1-X)
FACTORS = (u,1-2*X,1-5*u,1-6*u,1-11*u+29*u**2)
# Incumbents in the order A1,A2,A3,A4,A5, from Habsieger--Salvy Table 1.
ROWS = [
(0,1),(1,0),(1,1),(2,0),(2,1),(2,2),(3,1),(3,2),(3,1,1),(4,2),
(4,1,1),(4,2,1),(4,1,2),(5,2,1),(5,3,1),(6,2,1),(6,3,1),(6,2,2),(7,3,1),(6,2,1,0,1),
(8,3,1),(8,4,1),(8,3,2),(9,4,1),(8,3,1,0,1),(9,4,2),(9,3,1,0,1),(10,4,2),(11,5,1),(10,4,1,0,1),
(11,5,2),(11,4,1,0,1),(12,5,2),(11,4,2,0,1),(11,5,1,1,1),(12,4,2,0,1),(12,5,2,0,1),(14,6,2),(13,5,2,0,1),(13,6,2,0,1)]


def value(p,x):
    out = F(0)
    for v in p:
        out = out*x+v
    return out


def norm_interval(poly):
    cs = tuple(map(int,poly.all_coeffs()))
    slope = sum((len(cs)-1-i)*abs(v) for i,v in enumerate(cs))
    low = high = max(abs(value(cs,F(0))),abs(value(cs,F(1))))
    for (a,b),_ in poly.diff().sqf_part().intervals(eps=sp.Rational(1,10**66),inf=0,sup=1):
        a,b=F(a),F(b)
        mid = abs(value(cs,(a+b)/2))
        error = slope*(b-a)/2
        low,high = max(low,mid),max(high,mid+error)
    return low, high


def parity_gram(d):
    parity = d%2
    def entry(i,j):
        s=i+j
        return sp.Rational(1, (2*s+1)*comb(2*s,s)*(2*s+3 if parity else 1))
    return sp.Matrix(d//2+1,d//2+1,entry)


def rational_ldl(G):
    L,D=G.LDLdecomposition(hermitian=False)
    return [[F(L[i,j]) for j in range(G.rows)] for i in range(G.rows)], [F(D[i,i]) for i in range(G.rows)]


def reduced_gram(d):
    G=parity_gram(d)
    C=mp.cholesky(mp.matrix([[mp.mpf(int(g.p))/int(g.q) for g in G.row(i)] for i in range(G.rows)]))
    embed=sp.Matrix(G.rows,G.rows,lambda i,j:int(mp.nint(C[i,j]*mp.mpf(10)**52)))
    _,U=embed.lll_transform()
    assert abs(U.det())==1
    return U, rational_ldl(U*G*U.T)


def lattice_vectors(L,diag,cap):
    n=len(diag)
    trail=[0]*n
    def generate(i,left):
        if i<0:
            nz=next((v for v in trail if v),0)
            if nz>0:
                yield tuple(trail)
            return
        center=-sum(L[j][i]*trail[j] for j in range(i+1,n))
        center=F(center)
        p,q=center.numerator,center.denominator
        radius=isqrt(int(left*q*q/diag[i]))
        for a in range(-((radius-p)//q),(p+radius)//q+1):
            trail[i]=a
            yield from generate(i-1,left-diag[i]*(a-center)**2)
    yield from generate(n-1,cap)


def exact_check(d,lo,hi,incumbent):
    U,(L,D)=reduced_gram(d)
    U=U.tolist()
    grid=[F(0),F(1,2)]+[F(2*i+1,256) for i in range(64)]
    total=survive=0
    for z in lattice_vectors(L,D,hi**2):
        total+=1
        coef=[sum(int(row[j])*b for b,row in zip(z,U)) for j in range(len(z))]
        if any(abs((1-2*t)**(d%2)*value(coef[::-1],t*(1-t))) >= hi for t in grid):
            continue
        survive+=1
        q=sp.Poly((1-2*X)**(d%2)*sum(c*u**j for j,c in enumerate(coef)),X)
        qlo,qhi=norm_interval(q)
        if q!=incumbent and q!=-incumbent:
            assert qlo>=hi or (q*q-sp.Rational(hi)**2).count_roots(0,1)>0, (d,q)
        assert qhi>=lo
    return lo,total,survive


def real(q):
    return mp.mpf(q.numerator)/q.denominator


if __name__=='__main__':
    print('sympy',sp.__version__,'mpmath',mp.__version__,'dps',mp.mp.dps,flush=True)
    print('d factor exponents | sup norm | -log(norm)/d | signed integral | nonzero lattice candidates up to sign / critical checks | relative enclosure')
    print("degree 0: unit integer constant, minimum norm 1, integral 1")
    for d,exps in enumerate(ROWS,1):
        p=sp.Poly(sp.prod(f**e for f,e in zip(FACTORS,exps)),X)
        assert p.degree()==d
        lo,hi=norm_interval(p)
        certified,count,last=exact_check(d,lo,hi,p)
        assert hi-certified < F(1,10**32)*hi
        cs=list(map(int,p.all_coeffs()[::-1]))
        I=sum(F(c,j+1) for j,c in enumerate(cs))
        assert (I*lcm(*range(1,d+2))).denominator==1
        print(d,exps,mp.nstr(real(hi),18),mp.nstr(-mp.log(real(hi))/d,16),I,
              count,last,mp.nstr(real((hi-certified)/hi),3),flush=True)
