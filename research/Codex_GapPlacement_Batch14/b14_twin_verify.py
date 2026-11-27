"""Independent CRT class census for the head-veto audit."""
from b14_common import np

def crt(first,n,z,ps,Q):
    # Coordinate division assigns the same least selected conductor via a separate pass.
    a=np.zeros(n,np.uint32);b=a.copy();veto=np.zeros(n,np.int64)
    minimum=np.full(n,np.iinfo(np.uint32).max,np.uint32)
    for p0 in ps[(ps>3)&(ps<=max(z,Q))][::-1]:
        p=int(p0);inv=pow(6,-1,p)
        for arm,bank in enumerate((a,b)):
            x=first+2*arm
            r=(-x*inv)%p;k=max(0,(p*p-x+5)//6)
            r=k+(r-k)%p
            if p<=z:
                veto[r::p]+=1;minimum[r::p]=p
            else:bank[r::p]=p
    ok=(a>0)&(b>0)
    key=(a[ok].astype(np.int64)<<32)|b[ok]
    order=np.argsort(key);d=veto[ok][order];earliest=minimum[ok][order]
    if not len(order):return [0]*5
    boundaries=np.r_[0,np.flatnonzero(np.diff(key[order]))+1]
    return [int(np.maximum(0,np.add.reduceat(np.where(earliest>w,1-d,0),boundaries)).sum()) for w in (7,11,13,17,19)]

