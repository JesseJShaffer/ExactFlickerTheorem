"""Independent ordinary Eratosthenes traversal on all prefix + selected high shells."""
from math import gcd,isqrt
import numpy as np
from summary import NAMES,TIERS,HEAD,NMAX,primeflags
from widths import halfwidth
def verify(work):
    width=np.memmap(work/'widths',mode='r',dtype='<u2')
    data=np.memmap(work/'physical',mode='r',dtype='<u4',shape=(NMAX-1,3,12))
    forecasts=np.memmap(work/'forecast',mode='r',dtype='<u4',shape=(NMAX-1,12,4))
    ps=np.flatnonzero(primeflags(NMAX)).tolist()
    selected=sorted(set(range(2,1025))|{1418,2163,9999,10000,12994,22526,27165,510510,510543,750000,948839,999999,NMAX})
    tests=0;nc=0
    for n in selected:
        lo=n*n+1;hi=(n+1)*(n+1);mid=n*(n+1);w=max(int(t) for t in TIERS if t<=n);sub=max(int(t) for t in TIERS if t<w);t=isqrt(n)
        centre=min((a for a in (mid//w*w,(mid//w+1)*w) if lo<=a<hi),key=lambda a:(abs(a-mid),a))
        clip=lambda a,b:(max(lo,a),min(hi,b))
        h=int(width[n]);assert h==halfwidth(n)
        pr=clip(mid-2*t,mid+2*t+1);seg=[[ (lo,hi) ],[pr],[clip(mid-4*t,mid+4*t+1)],[clip(lo,lo+4*t)],[clip(lo,lo+pr[1]-pr[0])]]
        for a in (w,sub):
            ww=[(z,z+a) for z in range(lo+(-lo)%a,hi-a+1,a)];assert ww;seg.extend([[ww[0]],ww])
        seg.extend([[clip(centre-o,centre+o+1)] for o in (2*t,h,w//2)])
        cut={n}
        for f in range(12):
            cut.update(min(n,b-a) for a,b in seg[f]);cut.add(int(forecasts[n-2,f,1]))
        cache={};s=np.ones(hi-lo,dtype='u1');k=0
        for b in sorted(cut):
            while k<len(ps) and ps[k]<=b:
                q=ps[k];s[(-lo)%q::q]=0;k+=1
            cache[b]=np.concatenate(([0],s.cumsum(dtype='i4')))
        for f in range(12):
            a,b=zip(*seg[f]);a=np.asarray(a,dtype='i8')-lo;b=np.asarray(b,dtype='i8')-lo
            truth=cache[n][b]-cache[n][a];j=int(truth.argmax())
            assert int(data[n-2,0,f])==int(truth[j]) and int(data[n-2,2,f])==j
            r=cache[min(n,int(b[j]-a[j]))];assert int(data[n-2,1,f])==r[b[j]]-r[a[j]]
            rb,bc,debit,ordinal=map(int,forecasts[n-2,f]);r=cache[bc]
            assert rb==r[b[ordinal]]-r[a[ordinal]] and rb-debit<=truth[ordinal]
            # Within a family, all fixed-width aligned candidates have the same unresolved cost.
            assert ordinal==int((r[b]-r[a]).argmax())
            tests+=len(seg[f]);nc+=1
    return dict(shells=len(selected),target_family_rows=nc,independently_tested_complete_candidate_intervals=tests)
