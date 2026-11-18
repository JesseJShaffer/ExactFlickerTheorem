#!/usr/bin/env python3
"""Independent SPF/canonical owner audit; no reuse of primary primes/sixfold routines.
The source and capacity populations are reconstructed by least prime factor of
all integers on distinct endpoint populations; pair primality only for audit.
"""
import math,csv,json
from pathlib import Path
from array import array
ROOT=Path('/mnt/data/r024_work')


def full_spf(n):
    spf=array('I',range(n+1))
    for j in range(4,n+1,2):spf[j]=2
    for r in range(3,math.isqrt(n)+1,2):
        if spf[r]!=r:continue
        for k in range(r*r,n+1,2*r):
            if spf[k]==k:spf[k]=r
    return spf

def croot(E):
    z=round(E**(1/3))
    while z**3>E:z-=1
    while (z+1)**3<=E:z+=1
    return z

def validate():
    groups={}
    for a in csv.DictReader((ROOT/'R024_Interval_Source_Capacity_Grid.csv').open()):
        groups.setdefault(int(a['E']),[]).append(a)
    maxE=max(groups)
    spf=full_spf(maxE)
    result={'status':'PASS','targets':len(groups),'configs':0,'pair_identity_checks':0,'source_cofactor_matches':0,'source_sixfold_matches':0,'selected_large_source':[]}
    six_rows={}
    for x in csv.DictReader((ROOT/'R024_Source_Sixfold_CRT_Certificate_Grid.csv').open()):
        six_rows[(int(x['E']),int(x['source_cutoff']))]=x
    for E,rows in groups.items():
        z=croot(E);M=E//2
        # E-a proper clear on source: all small prime divisors are >z;
        # E-a>=M>z for E>=10000 in this audit.
        sources=[a for a in range(3,M+1,2) if spf[a]==a and spf[E-a]>z]
        # Unique upper rough semiprime has least proper prime >z; lower x
        # has no PROPER prime divisor <=z. For lower selfprime x<=z allow.
        upper=[]
        for x in range(3,M+1,2):
            b=E-x
            p=spf[b]
            q=b//p
            if p<=z or q<p or spf[q]!=q or p==b:continue
            if spf[x]<=z and spf[x]<x:continue
            upper.append((x,b,p,q))
        G=sum(spf[a]==a and spf[E-a]==E-a for a in range(3,M+1,2))
        SS=sum(spf[x]!=x and spf[E-x]!=E-x and spf[x]>z and spf[E-x]>z for x in range(3,M+1,2))
        # SS requires square/cube cutoff physical species (both rough composite)
        assert len(sources)-len(upper)==G-SS,(E,len(sources),len(upper),G,SS)
        result['pair_identity_checks']+=1
        for r in rows:
            num,den=map(int,r['lower_fraction'].split('/'))
            a_min=max(3,(M*num+den-1)//den)
            low=sum(a>=a_min for a in sources)
            assert low==int(r['partial_source_count']) and len(upper)==int(r['full_upper_capacity']),(E,r,low,len(upper))
            assert low-len(upper)==int(r['certificate_margin'])
            result['configs']+=1
        full=six_rows.get((E,z))
        if full is not None:
            active=[p for p in range(3,z+1,2) if spf[p]==p and E%p]
            true=0
            for a in range((z+1)|1,M+1,2):
                # Sixfold loss belongs to the UNSCREENED prime-source pool A,
                # precisely because upper E-a is struck by six small primes.
                if spf[a]!=a:continue
                m=sum((E-a)%p==0 for p in active)
                if m>=6:true+=math.comb(m-1,5)
            assert true==int(full['source_sixfold_credit']),(E,true,full)
            result['source_sixfold_matches']+=1
        result['source_cofactor_matches']+=1
        if E in (1000000,1500002,6006002,10000002):
            result['selected_large_source'].append(dict(E=E,source=len(sources),cofactor=len(upper),margin=len(sources)-len(upper),PP=G,SS=SS))
    (ROOT/'R024_Independent_Audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
if __name__=='__main__':validate()
