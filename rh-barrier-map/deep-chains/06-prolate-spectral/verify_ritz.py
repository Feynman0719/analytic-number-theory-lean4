"""Independent multiprecision even prolate Ritz matrix at lambda=21/10."""
from math import comb
import mpmath as mp


def polynomials(size, modes, c):
    A=mp.matrix(size)
    def a(j):
        return (j+1)/mp.sqrt(abs((2*j+1)*(2*j+3)))
    for i in range(size):
        j=2*i
        A[i,i]=j*(j+1)+c*c*(a(j)**2+a(j-1)**2)
        if i+1<size:
            A[i,i+1]=A[i+1,i]=c*c*a(j)*a(j+1)
    _,U=mp.eigsy(A)
    change=mp.matrix(size)
    for j in range(size):
        # P_(2j) in powers of x^2.
        norm=mp.sqrt(mp.mpf(4*j+1)/2)/2**(2*j)
        for k in range(j+1):
            change[j-k,j]=norm*(-1)**k*comb(2*j,k)*comb(4*j-2*k,2*j)
    coeff=change*U[:,:modes]
    return [list(reversed(list(coeff[:,j]))) for j in range(modes)]


def solve(size, order, k=8):
    lam=mp.mpf(21)/10
    L=mp.log(lam)
    polys=polynomials(size,k,2*mp.pi*lam**2)
    x,w=mp.gauss_quadrature(2*size,'legendre')
    def V(t):
        z=t*t
        return [mp.polyval(poly,z) for poly in polys]
    def overlap(v):
        # Even parity halves the inner quadrature; add the transposed half.
        mid=v/(2*L)
        A=mp.matrix(len(x)//2,k)
        B=A.copy()
        for i in range(A.rows):
            u=(1-mid)*x[i]
            va,vb=V(u+mid),V(u-mid)
            for j in range(k):
                A[i,j]=va[j]*w[i]*(1-mid)
                B[i,j]=vb[j]
        H=A.T*B
        return H+H.T
    I=mp.eye(k)
    assert mp.mnorm(overlap(0)-I)<mp.mpf('1e-45')
    z=1/lam
    Q=(mp.digamma(mp.mpf(1)/4)-mp.log(mp.pi)+2*(mp.atanh(z)+mp.atan(z)))*I
    y,wt=mp.gauss_quadrature(order,'legendre')
    for yi,wi in zip(y,wt):
        v=L*(1+yi)
        Q+=wi*L*2*mp.exp(-v/2)/(-mp.expm1(-2*v))*(I-overlap(v))
    cut=Q.copy()
    for p,q in ((2,2),(2,4),(3,3)):
        term=2*mp.log(p)/mp.sqrt(q)*overlap(mp.log(q))
        Q-=term
        if p==2:
            cut-=term
    moment=mp.matrix(1,k)
    for xi,wi in zip(x,w):
        v=V(xi)
        for i in range(k):
            moment[i]+=wi*mp.cosh(L*xi/2)*v[i]
    pivot=max(range(k),key=lambda i:abs(moment[i]))
    K=mp.matrix(k,k-1)
    for j,i in enumerate(i for i in range(k) if i!=pivot):
        K[i,j]=1
        K[pivot,j]=-moment[i]/moment[pivot]
    R=K*(mp.cholesky(K.T*K).T**-1)
    assert mp.mnorm(moment*R)<mp.mpf('1e-45')
    return [mp.eigsy(R.T*A*R,eigvals_only=True)[0] for A in (cut,Q)]


if __name__=='__main__':
    mp.mp.dps=55
    vals=[]
    for size,order in ((26,48),(32,66)):
        row=solve(size,order)
        print('Legendre per parity',size,'outer quadrature',order,'prolate 8 cut/full minima',*[mp.nstr(v,42) for v in row])
        vals.append(row)
    delta=[abs(x-y) for x,y in zip(*vals)]
    print('absolute refinement',*[mp.nstr(v,5) for v in delta])
    assert max(delta)<mp.mpf('2e-11')
    print('PASS')
