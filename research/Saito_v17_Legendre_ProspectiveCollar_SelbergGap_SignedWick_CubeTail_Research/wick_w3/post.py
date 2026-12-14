"""Retrospective shell counts and slot checks after all eight prospective seals."""
from math import isqrt
from zipfile import ZipFile
from decimal import Decimal
from hashlib import sha256
import json
from forecast import ROOT,SHAPES,dump
def sieve(n):
    out=bytearray([1])*(n+1);out[:2]=bytes(2)
    for p in range(2,isqrt(n)+1):
        if out[p]:out[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p,v in enumerate(out) if v]
def run():
    seals=(ROOT/'FORECAST_COMMITMENTS.txt').read_text().splitlines();assert len(seals)==8
    for r in seals:
        h,f=r.split();assert sha256((ROOT/f).read_bytes()).hexdigest()==h
    chen=json.loads((ROOT/'receipts/wick_chen.json').read_bytes())['rows']
    ladder=json.loads((ROOT/'receipts/wick_ladder.json').read_bytes())['rows']
    with ZipFile(next((ROOT/'intake').glob('*.zip'))) as z:
        probe=json.loads(z.read('preflight/saito_v17_legendre_preflight_probe.json'))['probe3_signed_wick']
    controls=[]
    for b in probe:
        n=b['N'];a=next(r for r in ladder if (r['N'],r['wheel'])==(n,1))['shapes']
        comparisons={}
        for k in (0,1):
            for native,key in [('z','sign'),('centered_separable_z','cent')]:
                got=a[k][native];ref=b[key+'_W'+str(k)]
                comparisons[key+'_W'+str(k)]={'preflight':ref,'recomputed':got,'equal':got==ref}
        assert all(item['equal'] for item in comparisons.values())
        controls.append(dict(N=n,comparisons=comparisons))
    corr=[];checks=0
    for r in chen:
        n=r['N'];q=2*n;L=n*n
        pfs=sieve(n);remain=list(range(L+1,L+q+1));lp=[0]*q;omega=[0]*q
        for p in pfs:
            for i in range((-L-1)%p,q,p):
                if lp[i]==0:lp[i]=p
                while remain[i]%p==0:remain[i]//=p;omega[i]+=1
        for i,v in enumerate(remain):
            if v>1:
                omega[i]+=1
                if not lp[i]:lp[i]=v
        prime=[0]*3;slice2={};third=[]
        for i,(a,p) in enumerate(zip(omega,lp)):
            u=i+1;w=[1,n*min(u,q-u),u*(q-u)]
            if a==1:
                prime=[x+y for x,y in zip(prime,w)]
            elif a==2:
                v=slice2.setdefault(p,[0]*3)
                for k in range(3):v[k]+=w[k]
            elif p>=r['window_lower']:third.append(p)
        assert not third
        table=[]
        for l,h,scores in r['prefix_intervals']:
            v=[sum(a[k] for p,a in slice2.items() if p>l) for k in range(3)]
            assert v==[sum(a[k] for p,a in slice2.items() if p>h) for k in range(3)]
            for k,s in enumerate(scores):
                if s is not None:
                    assert s[0]<=v[k]+prime[k] and s[1]>=v[k] and s[2]<=prime[k]
                    checks+=1
            table.append([l,h,v])
        corr.append(dict(N=n,P_weighted=prime,P2_weight_by_prefix=table,largest_ge3_lpf=max((p for a,p in zip(omega,lp) if a>=3),default=0),
                         spectrum=['W0','W1_tent','W2_quadratic_v16_W1']))
    upgrades=json.loads((ROOT/'receipts/wick_upgrades.json').read_bytes())['rows']
    pts=[]
    for r in upgrades:
        n=r['N'];q=r['Q'];L=n*n
        for k,w in enumerate(r['local_order']):
            poly=[0]*q
            for ds in w['signed_divisors']:
                d=abs(ds);assert d<=q
                for i in range((-L-1)%d,q,d):poly[i]+=1 if ds>0 else -1
            target=bytearray([1])*q
            for p in sieve(w['cutoff']):
                for i in range((-L-1)%p,q,p):target[i]=0
            assert all(a<=b for a,b in zip(poly,target))
            value=sum(v*(1 if k==0 else n*min(u,q-u) if k==1 else u*(q-u)) for u,v in enumerate(poly,1))
            assert value==w['last']
            pts.append(dict(N=n,shape=w['shape'],slots=q,violations=0,strict_slack_slots=sum(a<b for a,b in zip(poly,target))))
    dump(ROOT/'receipts/wick_post.json',dict(evidence_class='RETROSPECTIVE_CONTROL',chen=corr,
        checked_prefix_bounds=checks,local_order_pointwise=pts,step1_parity=controls))
if __name__=='__main__':run()
