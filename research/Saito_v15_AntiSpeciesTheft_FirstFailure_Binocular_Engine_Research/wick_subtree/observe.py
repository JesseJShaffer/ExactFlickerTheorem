"""Post-commit physical rank sets, independent head-factor scan and local score checks."""
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
from collections import defaultdict
import json
from basis import blocks,structure
from trees import decode,digest_add
HERE=Path(__file__).resolve().parent

def physical(n,w,M,R):
    bs,_=blocks(n,w,M,R)
    start=n*n+min(b.lo for b in bs)
    end=n*n+max(b.hi for b in bs)
    fs=[[] for _ in range(end-start+1)]
    weights=[0]*len(fs)
    for b in bs:
        for u in range(b.lo,b.hi+1):weights[n*n+u-start]=b.value(u)
    ps,P,factors,ds,sign,ratio,byprime=structure(n)
    for p in ps:
        for j in range((-start)%p,len(fs),p):fs[j].append(p)
    grouped=defaultdict(int)
    for subset,v in zip(fs,weights):
        if v:grouped[tuple(subset)]+=v
    hits=dict.fromkeys(factors,0)
    profiles=[]
    for divisors,weight in grouped.items():
        increments=[];small=[1]
        for p in divisors:
            children=[p*d for d in small if p*d<=2*n]
            increments.append((p,children));small+=children
        for d in small:hits[d]+=weight
        profiles.append((weight,increments))
    W=sum(weights);V={1:W}
    for d in sorted(factors):
        if d>1:V[d]=d*hits[d]-sum(V[t] for t in ds[d] if t!=d)
    # Independent direct centered-coordinate checks, including high-rank tight support.
    sample=sorted(factors,key=lambda d:(len(factors[d]),d))
    chosen=set(sample[::max(1,len(sample)//18)]+[sample[-1],1])
    for d in chosen:
        expected=sum(weight*prod(p-1 if p in divs else -1 for p in factors[d]) for divs,weight in grouped.items())
        assert expected==V[d]
    return grouped,profiles,hits,V,len(chosen)

def audit(row):
    n=row['N'];ps,P,fs,ds,sg,ratio,groups=structure(n)
    grouped,profiles,hits,V,samples=physical(n,row['window'],row['M'],row['R'])
    W=sum(grouped.values());assert W==row['extended_weight']
    results={};checked=0
    for name,test in row['trial_subtrees'].items():
        co=decode(test['coefficient_set_bits'])
        assert max(co)==test['max_D']<=2*n
        changes=dict.fromkeys(ps,0)
        for weight,increments in profiles:
            val=1
            for p,possible in increments:
                swap=sum(sg[d] for d in possible if d in co)
                changes[p]+=weight*swap;val+=swap
                assert val<=0
                checked+=1
        h=sha256();g=sha256();current=W;main=raw=abs_wick=0;b={}
        main=W*P;wick_signed=W*P
        for p in ps:
            current+=changes[p]
            for d in groups[p]:
                if d not in co:continue
                unit=sg[d]*ratio[d];main+=unit*W;raw+=ratio[d]*abs(d*hits[d]-W)
                wick_signed+=unit*sum(V[t] for t in ds[d])
                for t in ds[d]:
                    if t==1:continue
                    old=b.get(t,0);new=old+unit;b[t]=new
                    abs_wick+=(abs(new)-abs(old))*abs(V[t])
            assert wick_signed==P*current
            digest_add(g,current);digest_add(h,main-raw);digest_add(h,main-abs_wick)
            assert main-raw<=P*current and main-abs_wick<=P*current
        assert main+sum(c*V[t] for t,c in b.items())==current*P
        assert h.hexdigest()==test['prefix_net_digest'] and g.hexdigest()==test['signed_physical_prefix_digest']
        results[name]=g.hexdigest()
    return {'N':n,'M':row['M'],'R':row['R'],'window':row['window'],
            'prefixes_per_tree':len(ps),'physical_signatures':len(profiles),
            'pointwise_rank_change_checks':checked,'direct_centered_pulse_checks':samples,
            'signed_prefix_hashes':results}
def main():
    f=HERE/'prospective.json';data=json.loads(f.read_bytes())
    ans=[audit(t) for t in data['cutoffs']]
    out={'evidence_class':'CERTIFIED_FINITE','prospective_sha256':sha256(f.read_bytes()).hexdigest(),'rows':ans}
    (HERE/'physical.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
