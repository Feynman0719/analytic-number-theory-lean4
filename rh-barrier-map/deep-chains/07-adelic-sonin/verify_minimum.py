"""Finite-cell terms of the exact penalty-limit formula for the quotient minimum."""
from itertools import product
import mpmath as mp
import numpy as np
from scipy.special import sici
from scipy.linalg import eigvalsh


def weights(P,cut):
    data=[]
    for p in P:
        r=p**-.5
        data.append([(1/p,-r)]+[(float(p**j),(1-r*r)*r**j) for j in range(cut+1)])
    return [(np.prod([v[0] for v in row]),np.prod([v[1] for v in row])) for row in product(*data)]


def approximate(P,M,n,cut):
    lam=np.exp(.75)
    edge=np.geomspace(lam,lam*np.exp(M),n+1)
    width=np.diff(edge)
    G=np.zeros((n,n))
    for q,w in weights(P,cut):
        v=sici((2*np.pi*q)*np.outer(edge,edge))[0]
        G+=w*np.diff(np.diff(v,axis=0),axis=1)/(np.pi*np.sqrt(q))
    G/=np.sqrt(np.outer(width,width))
    # Lower step values for D in each cell; converge uniformly as n increases.
    d=np.maximum(M-np.log(edge[1:]/lam),0)
    B=G*np.sqrt(np.outer(d,d))
    norm=max(eigvalsh(np.diag(d)+eps*B)[-1] for eps in (1,-1))
    return 1.5+2*M-norm


def test_kernel():
    mp.mp.dps=55
    a,b,s,t=map(mp.mpf,('2.11','2.17','2.25','2.39'))
    for q in (mp.mpf('0.5'),mp.mpf(2)):
        k=2*mp.pi*q
        z=(mp.si(k*b*t)-mp.si(k*a*t)-mp.si(k*b*s)+mp.si(k*a*s))/(mp.pi*mp.sqrt(q))
        zz=2*mp.sqrt(q)*mp.quad(lambda x:(mp.sin(k*x*t)-mp.sin(k*x*s))/(k*x),[a,b])
        assert abs(z-zz)<mp.mpf('1e-52')
        print('cell cosine integral residual',mp.nstr(abs(z-zz),4))


if __name__=='__main__':
    test_kernel()
    for P in ((2,),(2,3)):
        for M in (1,2):
            vals=[approximate(P,M,n,20) for n in (16,32,64,128)]
            err=abs(approximate(P,M,128,16)-vals[-1])
            print('S',P,'penalty',M,'grid 16,32,64,128',*[format(v,'.9f') for v in vals],
                  'Euler tail change 16/20',format(err,'.2g'))
            assert all(x>=y-1e-10 for x,y in zip(vals,vals[1:]))
    print('PASS')
