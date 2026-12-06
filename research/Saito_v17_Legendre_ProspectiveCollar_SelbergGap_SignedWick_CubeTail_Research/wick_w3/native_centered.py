"""Reprice the native v16 coupled centered primal and all supporting planes."""
from math import prod,isqrt
from functools import cache
from fractions import Fraction as F
from hashlib import sha256
from base64 import b85decode
from zlib import decompress
import json
from forecast import ROOT,HERE,dump
def main():
    n=8192;q=2*n
    sp=list(range(q+1))
    for p in range(2,isqrt(q)+1):
        if sp[p]==p:
            for d in range(p*p,q+1,p):
                if sp[d]==d:sp[d]=p
    ps=[p for p in range(2,n+1) if p==sp[p]]
    prior={p:(ps[j-1] if j else 1) for j,p in enumerate(ps)}
    big=prod(ps);nodes=[1];subs={1:(1,)};mu={1:1};parent={};maxp={1:1}
    for d in range(2,q+1):
        p=sp[d];u=d//p
        if u not in mu or u%p==0 or p>n:continue
        sg=-mu[u]
        if sg>0 and d*prior[p]>q:continue
        mu[d]=sg;nodes.append(d);parent[d]=u;sub=subs[u];subs[d]=sub+tuple(x*p for x in sub);maxp[d]=max(p,maxp[u])
    result=[]
    for witness in json.loads((HERE/'control/primal.dat').read_bytes()):
        w=witness['window'];weight=[1 if w=='W0' else u*(q-u) for u in range(1,q+1)]
        @cache
        def h(d):return sum(weight[(-n*n-1)%d::d])
        @cache
        def transform(d):
            if d==1:return h(1)
            return d*h(d)-sum(transform(t) for t in divisors(d) if t!=d)
        @cache
        def divisors(d):
            if d==1:return (1,)
            p=sp[d];s=divisors(d//p);return s+tuple(p*v for v in s)
        phase={v:big//v for v in nodes}
        raw=decompress(b85decode(witness['lower_support']))
        terms={8*i+j for i,x in enumerate(raw) for j in range(8) if x>>j&1}
        assert 1 in terms
        coef={};head=witness['witness_head'];children={}
        for d in nodes[1:]:children.setdefault(parent[d],[]).append(d)
        for d in terms:
            assert maxp[d]<=head
            if d>1:assert parent[d] in terms
            if mu[d]==1:assert all(u in terms for u in children.get(d,[]) if maxp[u]<=head)
            for t in subs[d]:coef[t]=coef.get(t,0)+mu[d]*phase[d]
        b=coef[1]*h(1)-sum(abs(v*transform(t)) for t,v in coef.items() if t>1)
        peak=1 if w=='W0' else n*n
        assert b>0 and F(b,big*peak)==F(witness['net'])
        caps=None
        for f in sorted((HERE/'control').glob('tangent_'+w+'_*.dat')):
            slope={int(k):v for k,v in json.loads(f.read_bytes()).items()};scale=1<<28
            assert all(abs(v)<=scale for v in slope.values())
            prices={d:mu[d]*phase[d]*(scale*h(1)-sum(slope.get(t,0)*abs(transform(t)) for t in subs[d] if t>1)) for d in nodes}
            for d in reversed(nodes[1:]):
                u=parent[d]
                if u!=1 and (mu[d]<0 or prices[d]>0):prices[u]+=prices[d]
            seq=[];score=prices[1]
            for p in ps:score+=prices[p];seq.append(score)
            caps=seq if caps is None else list(map(min,caps,seq))
        ix=max(j for j,v in enumerate(caps) if v>0)
        assert ps[ix]==head and ps[ix+1]-1==witness['cutoff']
        result.append(dict(shape=w,cutoff=ps[ix+1]-1,attained_count=str(F(b,big*peak)),first_excluded_prime=ps[ix+1],
                           largest_later_upper=str(F(max(caps[ix+1:]),big*peak*(1<<28))),all_head_prefixes=len(ps)))
    dump(ROOT/'receipts/wick_native_centered.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=result))
if __name__=='__main__':main()
