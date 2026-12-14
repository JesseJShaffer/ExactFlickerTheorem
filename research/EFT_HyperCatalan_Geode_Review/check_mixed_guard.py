#!/usr/bin/env python3
"""Exact integer control for mixed-arity guard, finite tail and root brackets."""
from check_geode import forest, comps, ipow
import json
ks=(2,3,5); D=100000; nums=(12500,1000,1); a,b=3,2; c,d=3,2
K=max(ks)
A=sum(t*ipow(a,k)*ipow(b,K-k) for k,t in zip(ks,nums))
B=D*ipow(b,K)
assert c*A*b <= d*B*(a-b)
U=sum(k*t*ipow(a,k-1)*ipow(b,K-k) for k,t in zip(ks,nums))
V=D*ipow(b,K-1)
assert 0<=U<V
# Compare the majorant's exact finite tail against the infinite-tail bound.
# Each homogeneous face layer has denominator D^F.
M=20
layers=[]
for F in range(M+1):
    val=0
    for m in comps(F,len(ks)):
        z=forest(m,ks,1)
        for t,e in zip(nums,m):z*=ipow(t,e)
        val+=z
    layers.append(val)
for j in range(M):
    s=sum(layers[F]*ipow(D,M-F) for F in range(j+1,M+1))
    assert s*b*ipow(c,j+1) <= (a-b)*ipow(d,j+1)*ipow(D,M)
# Exact sign brackets for the positive and signed variants of the same map.
T=ipow(2,40)
def f(x,ns):
    return D*ipow(T,K)-D*x*ipow(T,K-1)+sum(t*ipow(x,k)*ipow(T,K-k) for k,t in zip(ks,ns))
rows=[]
for signs in [(1,1,1),(1,-1,1),(-1,1,-1),(-1,-1,1)]:
    ns=tuple(t*s for t,s in zip(nums,signs)); lo=T//2; hi=3*T//2
    assert f(lo,ns)>=0>=f(hi,ns)
    while hi-lo>1:
        mid=(hi+lo)//2
        if f(mid,ns)>=0:lo=mid
        else:hi=mid
    assert f(lo,ns)>=0>=f(hi,ns)
    rows.append({'signs':signs,'lo':lo,'hi':hi,'den':T})
print(json.dumps({'arities':ks,'coefficient_numerators':nums,'coefficient_denominator':D,'radius':[a,b],'radial_factor':[c,d],'majorant':[A,B],'contraction':[U,V],'finite_tail_checks':M,'max_face_degree':M,'root_brackets':rows},sort_keys=True,indent=2))
