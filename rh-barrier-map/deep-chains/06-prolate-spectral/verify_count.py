"""Rigorous inertia enclosures via the Ramis--Richard-Jung--Thomann imaginary axis."""
import mpmath as mp


def bracket_counts(energy, size):
    iv=mp.iv
    c=4*iv.pi
    bounds=[]
    for omit in (False,True):
        neg=0
        for residue in (1,3):
            previous=None
            for idx in range(size):
                j=residue+4*idx
                pivot=c*(2*j+1)+iv.mpf(2*j*j+2*j+3)/4-energy
                if omit and idx==size-1:
                    pivot-=iv.mpf((j+1)*(j+2))/4
                if previous is not None:
                    square=iv.mpf(j*(j-1)*(j-2)*(j-3))/16
                    pivot-=square/previous
                assert pivot.a>0 or pivot.b<0, ('indeterminate LDL pivot',j)
                neg+=int(pivot.b<0)
                previous=pivot
            first_omitted=j+4
            assert (c*(2*first_omitted+1)+iv.mpf(1)/4-energy).a>0
        bounds.append(neg)
    assert bounds[0]<=bounds[1]
    return tuple(bounds)


if __name__=='__main__':
    mp.iv.dps=70
    for T in (20,40,60,80,100):
        energy=mp.iv.mpf(T)**2/4
        bounds=bracket_counts(energy,40)
        print('T',T,'enclosed count',bounds)
        assert bounds[0]==bounds[1]
    for i,approx in enumerate(('39.38321657426153947615056318921518192937',
                               '94.28083377081048345986313340549750634673')):
        mid=mp.iv.mpf(approx)
        radius=mp.iv.mpf('1e-34')
        lo=bracket_counts(mid-radius,165)
        hi=bracket_counts(mid+radius,165)
        print('energy center',approx,'radius 1e-34','counts below endpoints',lo,hi)
        assert lo==(i,i) and hi==(i+1,i+1)
    print('PASS')
