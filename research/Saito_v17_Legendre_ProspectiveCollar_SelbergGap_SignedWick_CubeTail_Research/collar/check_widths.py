"""Reprice boundary and supplemental buffer certificates with integer/rational arithmetic."""
import json
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from receiver import BASE,ROOT,matrix,validate
def check_endpoint(n,w,z,is_buffer=False):
    t=z['twice_radius']
    L=n*n;lim=((2*L-t)//2,max(L+2*n,(2*L+t)//2),0)
    if is_buffer:lim=(L-2*n*t,L+2*n+2*n*t,0)
    a,b,rr,keys,nb=matrix(n,w,'SYM',2,lim)
    assert z['columns']==len(keys)
    y={int(k):F(v) for k,v in z['y'].items()};yd=lcm(*(u.denominator for u in y.values()))
    ip=[int(yd*y.get(int(d),0)) for d in rr]
    for j in range(len(keys)):
        assert sum(ip[i] for i in a.indices[a.indptr[j]:a.indptr[j+1]])<=(yd if j==0 else 0)
    bound=F(sum(v*int(z) for v,z in zip(ip,b)),yd)
    if 'certified_lower' in z:assert bound==F(z['certified_lower'])>0
    else:
        assert bound==F(z['minimum'])
        kmap={int(k):j for j,k in enumerate(keys)}
        x={kmap[int(k)]:F(v) for k,v in z['x'].items()};xd=lcm(*(v.denominator for v in x.values()))
        sums=[0]*len(rr)
        for j,v in x.items():
            assert v>=0
            for i in a.indices[a.indptr[j]:a.indptr[j+1]]:sums[i]+=int(v*xd)
        assert all(v==int(z)*xd for v,z in zip(sums,b))
        assert x.get(0,0)==bound
    return bound
def run():
    records=[]
    for f in sorted((BASE/'widths').glob('*.json')):
        r=json.loads(f.read_bytes());n=r['N'];w=r['W']
        if r['status']=='exact':
            a=r['last_positive'];b=r['first_zero']
            lb=check_endpoint(n,w,a);ub=check_endpoint(n,w,b)
            assert lb>0 and ub==0 and a['twice_radius']+1==b['twice_radius']
            assert F(r['epsilon'])==F(b['twice_radius']//2,n*n)
            assert r['zero_at_endpoint']==(b['twice_radius']%2==0)
        elif r['status']=='positive_through_half':
            assert r['endpoint']['twice_radius']==n*n and check_endpoint(n,w,r['endpoint'])>0
        elif r['status']=='zero_at_radius_one':
            assert r['endpoint']['twice_radius']==2 and check_endpoint(n,w,r['endpoint'])==0
        else:assert r['status']=='unverified'
        records.append({k:r[k] for k in ('N','W','status','epsilon','zero_at_endpoint') if k in r})
    for p in sorted((BASE/'buffer_witnesses').glob('*.json')):
        n,w,k=map(int,p.stem.split('_'));assert validate(n,w,'BUF',k,json.loads(p.read_bytes()))
    # Recompute the discrete transition table using every exact base and supplemental law.
    by={}
    for paths in ((BASE/'witnesses').glob('*_BUF_*.json'), (BASE/'buffer_witnesses').glob('*.json')):
        for p in paths:
            r=json.loads(p.read_bytes())['receipt']
            by.setdefault((r['N'],r['W']),{})[r['parameter']]=F(r['minimum'])
    ints=[]
    for (n,w),v in sorted(by.items()):
        z=min((k for k,t in v.items() if t==0),default=None)
        l=max((k for k,t in v.items() if t>0),default=0)
        assert z is None or z>l
        ints.append(dict(N=n,W=w,last_known_positive=l,first_known_zero=z,exact=z is not None and z==l+1))
    extended=[]
    for sub in ('extended_widths','extended_buffers'):
        buffer=(sub=='extended_buffers')
        for f in sorted((BASE/sub).glob('*.json')):
            row=json.loads(f.read_bytes());n=row['N'];w=row['W']
            if row['status']=='exact':
                assert check_endpoint(n,w,row['last_positive'],buffer)>0 and check_endpoint(n,w,row['first_zero'],buffer)==0
                assert row['last_positive']['twice_radius']+1==row['first_zero']['twice_radius']
            elif row['status']=='positive_through_no_tiny_limit':
                assert check_endpoint(n,w,row['endpoint'],buffer)>0
                assert row['endpoint']['twice_radius']==((n-1)//2 if buffer else 2*(n*n-n))
            else:assert row['status']=='unverified'
            extended.append({k:row[k] for k in ('N','W','status','geometry','epsilon','zero_at_endpoint','first_zero_buffer') if k in row})
    (BASE/'buffer_critical.json').write_text(json.dumps(ints,sort_keys=True,indent=2)+'\n')
    (ROOT/'receipts'/'collar_thresholds.json').write_text(json.dumps(dict(fractional=records,integer=ints,extended=extended),sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':run()
