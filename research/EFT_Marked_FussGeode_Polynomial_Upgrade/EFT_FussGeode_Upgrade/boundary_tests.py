#!/usr/bin/env python3
"""Generalized cototient boundaries and negative controls for predecessor products."""
import sys,json
from collections import Counter
from pathlib import Path
from itertools import combinations_with_replacement
import engine as g
if not sys.dont_write_bytecode:raise RuntimeError('python3 -B required')
ROOT=Path(__file__).resolve().parent
bank=g.prime_bank(64);F={n:dict(g.verify_factor(n,bank)) for n in range(2,65)}
def phi_of(n,f):
    for p in f:n=n//p*(p-1)
    return n
false=[];equal=0;odd=0;rows=0;coprime_checks=0;false_ex=[]
for r in combinations_with_replacement(range(2,65),3):
    a,b,c=r;n=a*b*c;fac=Counter(F[a]);fac.update(F[b]);fac.update(F[c]);v=phi_of(n,fac)
    yes=v==(a-1)*(b-1)*(c-1)
    true=all(F[x]=={x:1} for x in r) and len(set(r))==3
    assert not true or yes
    if len(F[a])+len(F[b])+len(F[c])==len(fac):
        assert yes==true;coprime_checks+=1
    if yes:
        equal+=1
        if not true:
            false.append(r);odd+=int(a%2==b%2==c%2==1)
            if len(false_ex)<10 or (a%2==b%2==c%2==1 and not any(x['all_odd'] for x in false_ex)):
                false_ex.append({'factors':r,'n':n,'totient':v,'all_odd':a%2==b%2==c%2==1})
    rows+=1
# Global equality gate, including cases where Omega<m; no hidden rank hypothesis.
B=50000;bank=g.prime_bank(g.iroot(B,2));counts=Counter();checks=0;sharp=0
for n in range(2,B+1):
    f=g.verify_factor(n,bank);delta=n-phi_of(n,dict(f))
    for m in range(2,8):
        eq=g.ipow(n,m-1)==g.ipow(delta,m)
        assert eq==(len(f)==1 and f[0][1]==m)
        counts[m]+=eq;checks+=1
        if eq:sharp+=1
odd_bank=g.prime_bank(127);odd_f={n:dict(g.verify_factor(n,odd_bank)) for n in range(3,128,2)}
odd_false=[];odd_rows=0
for a,b,c in combinations_with_replacement(range(3,128,2),3):
    n=a*b*c;f=Counter(odd_f[a]);f.update(odd_f[b]);f.update(odd_f[c]);v=phi_of(n,f)
    yes=v==(a-1)*(b-1)*(c-1);true=len({a,b,c})==3 and all(odd_f[x]=={x:1} for x in (a,b,c))
    if yes and not true:odd_false.append({'factors':(a,b,c),'n':n,'totient':v})
    odd_rows+=1
assert any(x['factors']==(5,5,91) for x in odd_false)
out={'odd_extension_rows':odd_rows,'odd_extension_false_positives':odd_false,'triple_predecessor_rows':rows,'equalities':equal,'false_positive_count':len(false),'odd_false_positive_count':odd,'pairwise_coprime_checks':coprime_checks,'examples':false_ex,'cototient_global_boundary_checks':checks,'prime_power_equalities':dict(counts),'total_equalities':sharp}
ROOT.joinpath('results','boundary.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
print(out)
