#!/usr/bin/env python3
"""Batch 033 independent finite integer arithmetic and ET7/8/9 audit."""
from collections import Counter
from math import gcd,isqrt, factorial, lcm,prod, comb
import json
from pathlib import Path
NMAX=2100
spf=list(range(NMAX+1))
for p in range(2,isqrt(NMAX)+1):
    if spf[p]==p:
        for n in range(p*p,NMAX+1,p):
            if spf[n]==n:spf[n]=p
primes=[p for p in range(2,NMAX+1) if spf[p]==p]
def pr(n):return n>1 and spf[n]==n
def fct(n):
    d={}
    while n>1:
        p=spf[n];d[p]=d.get(p,0)+1;n//=p
    return d
def vq(n,q):
    a=0
    while n%q==0 and n>0:n//=q;a+=1
    return a
def owner(n):return spf[n] if not pr(n) else 0
def radii(E):
    m=E//2
    return range((m+1)%2,m-2,2)
c=Counter(); targets=list(range(6,2001,2)); R={E: [(E//2-r,E//2+r,r) for r in radii(E)] for E in targets}
assert sum(map(len,R.values()))==249500
assert len(targets)==998
allodd=set();witness=0
for E, rows in R.items():
    m=E//2
    assert len(rows)==(m-1)//2
    for a,b,r in rows:
        assert 3<=a<=b<=E-3 and (a+b)==E and a*b+r*r==m*m
        assert (sum(fct(a).values())+sum(fct(b).values())==2)==(pr(a) and pr(b))
        for x in (a,b):
            d=fct(x)
            if pr(x):assert owner(x)==0
            else:assert owner(x)==min(d)
            assert prod(p**z for p,z in d.items())==x
            allodd.add(x);c['endpoint_factor_and_owner_checks']+=1
        witness+=pr(a) and pr(b)
        c['physical_rows']+=1
assert witness==26550
assert len(allodd)==998 and min(allodd)==3 and max(allodd)==1997
c['witness_rows']=witness
# ET7/ET8 three nested periods, prime-power transitions and exact coordinate reconstruction
Ns=[6,8,9,11,13]; heights=[]
for N in Ns:
    W=prod(p for p in primes if p<=N)
    L=lcm(*range(1,N+1))
    A=factorial(N)
    assert A%L==L%W==0
    assert all(pr(p) for p in primes if p<=N)
    qps=[q for q in primes if q<=N]
    for x in allodd:
        a=x%W;b=(x%L)//W;d=(x%A)//L;j=x//A
        assert x==j*A+d*L+b*W+a
        assert 0<=a<W and 0<=b<L//W and 0<=d<A//L
        assert (gcd(x,W)==1)==(gcd(x,L)==1)==(gcd(x,A)==1)
        for q in qps:
            val=vq(x,q)
            w=min(val,1);lv=min(val,vq(L,q));av=min(val,vq(A,q))
            assert w<=lv<=av
            assert min(vq(x+A,q),vq(A,q))==av
            assert min(vq(x+L,q),vq(L,q))==lv
            assert vq(x+W,q)>=1 if val>=1 else (x+W)%q !=0
            c['nested_depth_and_shift_checks']+=1
        c['nested_coordinate_checks']+=1
    heights.append((N,W,L,A))
assert heights==[(6,30,60,720),(8,210,840,40320),(9,210,2520,362880),(11,2310,27720,39916800),(13,30030,360360,6227020800)]
# Full-shell ET8/ET9 source-preserving +s matched transport
expected={2:(249001,236209),6:(248004,136945),12:(246512,137212)}
# Precompute level-specific factorial-only vectors once for each integer endpoint.
extra_by_n={}
for N in (6,9,13):
    LL=lcm(*range(1,N+1));AA=factorial(N)
    pp=[q for q in primes if q<=N]
    qLc={q:vq(LL,q) for q in pp};qAc={q:vq(AA,q) for q in pp}
    extra_by_n[N]=[tuple(min(vq(x,q),qAc[q])-min(vq(x,q),qLc[q]) for q in pp) for x in range(NMAX+1)]
transitions=0;matched_total=0
retained0=Counter();gain0=Counter();loss0=Counter();entrant=Counter()
metrics={}
for s,(count,ownersExpected) in expected.items():
    matched=0;changed=0
    sub=Counter()
    for E in targets:
        if E+s not in R:continue
        transitions+=1
        # by shared lower endpoint: exactly rows with L <= E/2
        dst={a:(b,r) for a,b,r in R[E+s]}
        src={a:(b,r) for a,b,r in R[E]}
        for a,(b,r) in src.items():
            bnew,rnew=dst[a]
            assert bnew==b+s and rnew==r+s//2
            assert a*bnew==a*b+s*a
            w0=pr(a) and pr(b);w1=pr(a) and pr(bnew)
            retained0[s]+=w0 and w1;gain0[s]+=w1 and not w0;loss0[s]+=w0 and not w1
            matched+=1
            oldOwn=owner(b);newOwn=owner(bnew)
            changed+=oldOwn!=newOwn
            for N in (6,9,13):
                if extra_by_n[N][b]!=extra_by_n[N][bnew]:
                    sub[(N,'factorial_only_changed')]+=1
                    if oldOwn==newOwn:sub[(N,'factorial_only_owner_stable')]+=1
                if oldOwn!=newOwn and extra_by_n[N][b]==extra_by_n[N][bnew]:sub[(N,'owner_only_change')]+=1
                c['source_preserved_component_join_checks']+=1
            c['source_preserved_transports']+=1
        for a,(b,r) in dst.items():
            if a not in src:
                entrant[s]+=pr(a) and pr(b)
    assert matched==count,(s,matched,count)
    assert changed==ownersExpected,(s,changed,ownersExpected)
    metrics[str(s)]={'matched':matched,'owner_changes':changed,'factorial_only_changed_6':sub[(6,'factorial_only_changed')], 'factorial_only_owner_stable_6':sub[(6,'factorial_only_owner_stable')], 'owner_only_change_6':sub[(6,'owner_only_change')],'factorial_only_changed_9':sub[(9,'factorial_only_changed')], 'factorial_only_changed_13':sub[(13,'factorial_only_changed')],'entrant_witnesses':entrant[s],'retained_witnesses':retained0[s],'gained_matched':gain0[s],'lost_matched':loss0[s]}
    matched_total+=matched
assert matched_total==743517 and transitions==2984
assert [entrant[z] for z in (2,6,12)]==[166,239,397]
assert [(retained0[z],gain0[z],loss0[z]) for z in (2,6,12)]==[(4728,21655,21785),(10463,15844,15966),(10033,16111,16268)]
assert metrics['2']['factorial_only_changed_6']==55337
assert metrics['6']['factorial_only_changed_6']==55113
assert metrics['12']['factorial_only_changed_6']==54780
assert metrics['6']['factorial_only_changed_9']==18381
assert metrics['6']['factorial_only_changed_13']==36867
assert metrics['6']['factorial_only_owner_stable_6']==55112
assert metrics['6']['owner_only_change_6']==136944
# ET7 integer-line example and ET9 specific logical counterexamples
assert 9%30==39%30 and min(vq(9,3),vq(720,3))==2 and min(vq(39,3),vq(720,3))==1
assert owner(9)==owner(15)==3 and vq(9,3)!=vq(15,3)
assert owner(63)==owner(69)==3
assert owner(289)==17 and owner(301)==7
c['et7_et9_named_fixtures']+=4
# local cross-track arithmetic: owner/incidence redundancy and modular phase CRT
for E,rows in R.items():
    for a,b,r in rows:
        hits=set(p for x in (a,b) for p in fct(x) if p<x)
        inc=len(hits);block=int(bool(hits));excess=max(inc-1,0)
        assert (not bool(hits))==(pr(a) and pr(b))
        assert inc==block+excess
        c['distinct_owner_incidence_redundancy_checks']+=1
# CRT and finite twin structural infinity
for W in (6,30,210,2310):
    qs=[p for p in primes if W%p==0]
    adm={a for a in range(W) if gcd(a*(a+2),W)==1}
    assert len(adm)==prod(q-2 for q in qs if q>2)
    for H in (0,100,1000,100000):
        k=H//W+2;x=k*W-1
        assert x>H and gcd(x*(x+2),W)==1
        c['structural_infinity_fixtures']+=1
    for q in (11,13,17):
        if q in qs:continue
        inv=pow(W,-1,q)
        for u in sorted(adm)[:10]:
            bad={(-u*inv)%q, (-(u+2)*inv)%q}
            assert len(bad)==2
            assert sum(gcd((j*W+u)*(j*W+u+2),q)==1 for j in range(q))==q-2
            c['external_twin_phase_checks']+=1
# root/exponent enumeration by index and fixed profile
from itertools import combinations_with_replacement
for n in range(1,9):
    pn=primes[:n]
    for k in range(1,7):
        expected=comb(n+k-2,k-1)
        actual=sum(1 for tup in combinations_with_replacement(pn,k) if tup[-1]==pn[-1])
        assert actual==expected
        c['gpf_root_depth_cases']+=1
# local reflection and target-sharing component / generalized CRT exclusion
assert gcd(9,15)==3 and 60%3==0
assert [a for a in range(3,31,2) if a%9==0 and (60-a)%15==0]==[]
assert (sum(1 for a in range(9,31,9) if a%45==0)==0)
c['crt_physical_exclusion_examples']+=2
out={'batch':33,'all_passed':True,'scope':{'targets':'All 998 even E in 6..2000','physical_rows':249500,'retained_targets':'+2,+6,+12, each complete successor shell','nested_cutoffs':Ns,'independent_oracles':'SPF factorization, exact integer quotient/residue, physical projection, valuations, CRT, direct set comparison'},'counts':dict(c),'total_events':sum(c.values()),'matched_total':matched_total,'target_transitions':transitions,'witness_rows':witness,'components':heights,'transport_metrics':metrics}
Path('/mnt/data/Batch_033_Independent_Audit.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps({'all_passed':True,'total_events':out['total_events'],'witness_rows':witness,'matched_total':matched_total,'metrics':metrics},indent=2))
