"""Bottom-up squarefree forest, direct summation of allowed progression weights."""
from fractions import Fraction as F
from itertools import combinations
from math import prod,gcd,isqrt
from hashlib import sha256
from array import array
import json
from forecast import ROOT,SHAPES,dump,execute

def independent(n,wheel):
    q=2*n;L=n*n
    sp=list(range(q+1))
    for p in range(2,isqrt(q)+1):
        if sp[p]==p:
            for v in range(p*p,q+1,p):
                if sp[v]==v:sp[v]=p
    ps=[j for j in range(2,q+1) if sp[j]==j and wheel%j]
    prev={p:ps[i-1] if i else 1 for i,p in enumerate(ps)}
    # Multiplication d→d*p uses smaller p, hence parent(d)=d/smallest(d).
    parity=bytearray(q+1);legal=bytearray(q+1);legal[1]=1
    data=[[0]*(q+1) for _ in range(3)]
    ix=[[],[],[]]
    for u in range(1,q+1):
        for a,v in zip(ix,[1,n*min(u,q-u),u*(q-u)]):a.append(v)
    hcache={}
    def count(d):
        assert 1<=d<=q
        if d not in hcache:hcache[d]=[sum(a[(-L-1)%d::d]) for a in ix]
        return hcache[d]
    bits=[p for p in range(2,wheel+1) if wheel%p==0 and sp[p]==p]
    rails=[]
    for k in range(len(bits)+1):
        for f in combinations(bits,k):
            m=prod(f);dels=[]
            for depth in range(k+1):
                cols=[(prod(sub),(-1)**j) for j in range(depth+1) for sub in combinations(f,j)]
                for sign in (-1,1):
                    if depth<k and (depth%2==1)!=(sign>0):continue
                    terms=cols+([(p,-1) for p in bits if p not in f] if sign>0 else [])
                    rails.append((sign,max(t for t,_ in terms),terms))
    def signedrow(d,sign):
        if wheel==1:return [sign*x for x in count(d)]
        # Full inclusion-exclusion dominates incomplete alternations exactly when available.
        if d*wheel<=q:
            terms=[(prod(t),(-1)**j)for j in range(len(bits)+1)for t in combinations(bits,j)]
            return [sum(sign*a*count(t*d)[k] for t,a in terms)for k in range(3)]
        scores=[(-x if sign<0 else 0)for x in count(d)]
        for sg,top,terms in rails:
            if sg!=sign or d*top>q:continue
            v=[0]*3
            for t,a in terms:
                row=count(t*d)
                for k in range(3):v[k]+=sign*a*row[k]
            scores=list(map(max,zip(scores,v)))
        return scores
    total=signedrow(1,1)
    for d in range(2,q+1):
        p=sp[d];v=d//p
        if gcd(d,wheel)>1 or v%p==0 or not legal[v]:continue
        neg=1-parity[v]
        if not neg and d*prev[p]>q:continue
        legal[d]=1;parity[d]=neg
        for vals,own in zip(data,signedrow(d,-1 if neg else 1)):vals[d]=own
    for d in range(q,1,-1):
        p=sp[d]
        if not legal[d] or p==d:continue
        for vals in data:
            if parity[d] or vals[d]>0:vals[d//p]+=vals[d]
    digest=sha256();z=[None]*3;before=total[:];after=[None]*3;allrows=[]
    for p in ps:
        for k,vals in enumerate(data):
            assert vals[p]<=0
            v=total[k]+vals[p]
            if z[k] is None and v<=0:z[k]=p-1;before[k]=total[k];after[k]=v
            total[k]=v
        allrows.append([p,*total])
        digest.update((' '.join(map(str,[p,*total]))+'\n').encode())
    original,cpp=execute(n,1,q,q,wheel,True if wheel==1 else False,True)
    assert cpp==allrows
    for k,row in enumerate(original['shapes']):
        if z[k] is None:z[k]=q;before[k]=total[k]
        assert (row['z'],row['last_positive_units'],row['first_nonpositive_units'])==(z[k],before[k],after[k])
    return dict(N=n,wheel=wheel,all_signed_scores_sha256=digest.hexdigest(),prefixes=len(ps),
                compared_integers=3*len(ps),largest_raw_period=max(hcache),target_label_queries=0)
if __name__=='__main__':
    rows=[independent(1<<e,w) for e in range(6,17) for w in (1,6,30)]
    dump(ROOT/'receipts/wick_independent.json',dict(evidence_class='CERTIFIED_FINITE',rows=rows,
         compared_signed_scores=sum(row['compared_integers'] for row in rows),disagreements=0))
