"""Source-only visibility of a single tail hit on the actual Gaussian support."""
from bisect import bisect_left,bisect_right
from fractions import Fraction
from math import gcd,isqrt,prod
from pathlib import Path
import gzip,csv,json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from intake import check
def bank(n):
    a=bytearray(n+1)
    for p in range(2,isqrt(n)+1):
        if not a[p]:
            a[p*p::p]=b'\1'*((n-p*p)//p+1)
    return [x for x in range(5,n+1,4) if not a[x]]
def enumerate_fan(n):
    l=n*n;hi=l+2*n
    out=set()
    for j in range(9):
        a=abs(n-j)
        if a>n:continue
        for k in range(isqrt(l-a*a)+1,isqrt(hi-a*a)+1):
            if (a+k)%2 and gcd(a,k)==1:out.add(a*a+k*k)
    return out
def capped(n,fan,a,b,w,ps):
    width=b-a
    usable={m for m in fan if a<=m<b and gcd(m,w)==1}
    alive=bytearray(b'\1')*width
    for p in ps[:bisect_right(ps,min(n,width))]:
        start=(-a)%p
        if start<width:alive[start::p]=bytes((width-1-start)//p+1)
    R=sum(alive[m-a] for m in usable)
    fixed=prod(p for p in ps[:bisect_right(ps,min(97,n,width))])
    sources=ps[bisect_right(ps,width):bisect_right(ps,n)]
    def price(held):
        pay=min(len(sources),held)
        for q in sources[:len(sources)-pay]:
            u=(a+q-1)//q; m=q*u
            if m in usable and gcd(u,fixed)==1:pay+=1
        return pay
    prices=[price(h) for h in (0,1,4,16)]
    return dict(N=n,physical_width=width,phi=len(usable),R_med=R,split_tail=len(sources),charged=prices,
                guaranteed=[max(0,R-v) for v in prices],upper_ratios=[str(Fraction(len(usable)-R+v,len(usable))) if usable else None for v in prices])
def run():
    check();anchors=[500,1024,4096,16384,32768,65536,131072,262144,524288,1000000];ps=bank(anchors[-1])
    out=[];tags=('first_W','first_sub','pronic_2sqrt')
    for n in anchors:
        W=max(w for w in (2,6,30,210,2310,30030,510510) if w<=n)
        sub=max(w for w in (1,2,6,30,210,2310,30030) if w<W); l=n*n;hi=(n+1)**2;mid=l+n
        seg=[((l//w+1)*w,(l//w+2)*w,w) for w in (W,sub)]+[(max(l+1,mid-2*isqrt(n)),min(hi,mid+2*isqrt(n)+1),W)]
        fan=enumerate_fan(n)
        for label,(a,b,w) in zip(tags,seg):
            row=capped(n,fan,a,b,w,ps);row['segment']=label;out.append(row)
    path=HERE/'gaussian_source_caps.json'
    path.write_text(json.dumps(dict(evidence_class='post-opening-designed source-only finite bounds',hidden_last=[0,1,4,16],head=97,rows=out),sort_keys=True,indent=2)+'\n')
    # Only now open the independent physical results for these comparisons.
    with gzip.open(HERE/'deep_segments.csv.gz','rt') as f:
        physical={(int(r['N']),int(r['segment'])):r for r in csv.DictReader(f) if int(r['N']) in anchors}
    for r in out:
        v=physical[r['N'],('first_W','first_sub','sym_2sqrt','sym_sqrt_log2','sym_half_W','pronic_2sqrt').index(r['segment'])]
        assert r['R_med']==int(v['Phi'])-int(v['Dmed']) and r['phi']==int(v['Phi']) and max(r['guaranteed'])<=int(v['primes'])
    print('Gaussian geometry: 30 source-priced anchor segments checked against independent full factorizations.')
if __name__=='__main__':run()
