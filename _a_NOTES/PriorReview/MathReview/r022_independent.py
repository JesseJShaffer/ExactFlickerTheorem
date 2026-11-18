#!/usr/bin/env python3
"""Separate direct SPF semiprime, direct prime q scan CRT envelope oracle.
No modular inversion, no import of R022 primary.
"""
import json,csv,math
from pathlib import Path
from itertools import combinations
W=Path('/mnt/data/r022_work')

def sieve(N):
    lp=list(range(N+1))
    lp[0]=0;lp[1]=1
    for i in range(2,math.isqrt(N)+1):
        if lp[i]==i:
            for j in range(i*i,N+1,i):
                if lp[j]==j:lp[j]=i
    return lp,[n for n in range(2,N+1) if lp[n]==n]

def cube_root(E):
    return max(2,int(round(E**(1/3)))) if False else next((n-1 for n in range(2,200) if n*n*n>E),199)

def direct(E,spf,ps):
    M=E//2;z=cube_root(E)
    active=[p for p in ps if 3<=p<=z and E%p]
    small_bound=z+max(10,math.isqrt(E)//20)
    loss=0;moment5=0;selected=0;semis=0
    for b in range(M,E-2):
        if b%2==0:continue
        p=spf[b]
        if p<=z or p==b:continue
        q=b//p
        if q<p or spf[q]!=q:continue
        semis+=1
        x=E-b
        m=sum(x%r==0 for r in active)
        if m>=5:
            v=math.comb(m-1,4)
            moment5+=math.comb(m,5)
            loss+=v
            if p<=small_bound:selected+=v
    # Independent raw residue scan using odd q, no CRT inverses or
    # reconstruction of primary cofactor residue formula.
    raw=wheel=mods=0
    p_list=[p for p in ps if z<p and p*p<=E-3]
    for factors in combinations(active,5):
        d=math.prod(factors)
        if d>M:continue
        mods+=1
        for p in p_list:
            lo=max(p,(M+p-1)//p)
            hi=(E-3)//p
            if lo>hi:continue
            if lo%2==0:lo+=1
            for q in range(lo,hi+1,2):
                if (E-p*q)%d==0:
                    raw+=1
                    if all(q%r for r in (3,5,7) if r<=z):wheel+=1
    return dict(E=E,z=z,semiprimes=semis,cofactor_fifth_moment=moment5,
         exact_cofactor_fivefold_loss=loss,selected_primefactor_credit=selected,
         envelope_raw_odd_slots=raw,envelope_wheel_slots=wheel,fivefold_products=mods)


def main():
    indexed={int(r['E']):r for r in csv.DictReader((W/'R022_Cofactor_CRT_Capacity_Grid.csv').open())}
    selected=[e for e in (6,32,100,300,600,720,1000,2000,5000,10000,30000,50000,100000,250000,500000,1000000,1200000) if e in indexed]
    spf,ps=sieve(max(selected))
    samples=[]
    for E in selected:
        d=direct(E,spf,ps)
        p=indexed[E]
        for a,b in [('semiprimes','semiprime_population'),('cofactor_fifth_moment','semiprime_fifth_moment'),
         ('exact_cofactor_fivefold_loss','cofactor_fivefold_error_AUDIT_ONLY'),('selected_primefactor_credit','prime_factor_restricted_credit'),
         ('envelope_raw_odd_slots','progression_raw_slots'),('envelope_wheel_slots','progression_smallwheel_slots'),('fivefold_products','physical_modulus5_count')]:
            assert d[a]==int(p[b]),(E,a,b,d[a],p[b])
        samples.append(d)
    result=dict(status='PASS',method='independent SPF on physical upper range plus direct odd-q loop with divisibility mod fivefold products',
                targets=len(samples),max_E=max(selected),no_mod_inverse=True,semiprime_counts_matched=True,
                fivefold_losses_matched=True,CRT_envelopes_matched=True,samples=samples)
    (W/'R022_Independent_Audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='samples'},indent=2))
if __name__=='__main__':main()
