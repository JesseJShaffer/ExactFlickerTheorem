"""Tighten a proven zero law using only the support that received positive mass."""
from discover import *
from reuse import embed_primal,read,release,val
import re
def run(n,w,l):
    docs=[]
    for p in WIT.glob(f'{n}_{w}_0_{l}_*_0.gz'):
        c=tuple(map(int,p.stem.split('_')));units=([1,2,4,8] if w==2 else [1,4,12,24])[l]
        with gzip.open(p,'rt')as fp:i=int(re.match(r'\[\[\[(\d+),',fp.read(32))[1])
        if i>=units:docs.append(c)
    best={o:min((c[5]for c in docs if c[4]==o),default=None)for o in (0,1)}
    for src in docs:
        x,_=read(release(src));D=geom(src);addresses=[int(D[3][j]) for j,t in x.items() if t>0 and D[3][j]>0]
        low=min(addresses,default=n*n+1);high=max(addresses,default=n*n+1);Q=2*n;L=n*n
        hi=-((L-high)//Q)
        for o,k in ((0,max(1,(L-low)//Q+1,hi-1)),(1,max(2,hi))):
            if (o and low<=L)or (best[o] is not None and k>=best[o]):continue
            case=(n,w,0,l,o,k,0);data=geom(case);X=embed_primal(case,data,src,x)
            assert check(data,X,{});packcert(case,X,{});best[o]=k
            print('trimmed',src,'into',case,'active extrema',low,high,flush=True)
if __name__=='__main__':
    for n in (16384,32768):
        for w in (2,6):run(n,w,3)
