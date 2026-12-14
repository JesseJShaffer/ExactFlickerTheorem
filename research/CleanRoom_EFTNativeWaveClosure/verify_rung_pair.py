#!/usr/bin/env python3
"""Count occurrence pairs on the generated bank. All decisions are integer tests."""
from array import array
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from itertools import combinations,accumulate
from math import prod
from pathlib import Path
import json
from verify_pivot_boundary import physical
from verify_pivot_ports import (source_bank,prefix_waves,proper_flicker_rows,pulse,
    profile_from_flicker,profile,grid,root_floor,factorial_ruler,shift_counts,log_ratio,SCALE)
HERE=Path(__file__).resolve().parent

def times(x,i):
    return prod([x]*i)

def scan(n,bank,counts):
    k,f,slot=factorial_ruler(n)
    assert f+slot==n
    W=max(w for w in prefix_waves() if w<=n)
    H=W*(n//W)
    L=n*n
    U=L+2*n
    z=root_floor(n,3)
    Q=bank[bisect_right(bank,z)]
    assert times(Q,3)>n
    B=120
    powers=[1]
    for _ in range(B):
        powers.append(powers[-1]*U)
    @lru_cache(maxsize=None)
    def rung(d):
        h=times(d,B)
        u=bisect_right(powers,h)-1
        assert powers[u]<=h<powers[u+1]
        return u
    # A configuration is fixed on the whole shell.
    choices=[t for t in range(49,57) if powers[t]<=times(n+1,B)]
    weights,_=shift_counts(n,k,H)
    cm=[0]+list(accumulate(weights))
    a,b=log_ratio(f,1)
    c,d=log_ratio(n,f)
    def norm(m,den):
        x=m*(a+c)
        y=m*(b+d)
        den=den*H*cm[-1]
        return [min(x,y)//den,-(-max(x,y)//den)]
    rows=proper_flicker_rows(n,bank)
    stats=Counter()
    cuts={j:root_floor(times(n,j),20) for j in (24,25,26,27,28,29,30,31,32,34,40)}
    ledgers={key:array('i',[0])*(2*n) for key in ('short','both','transport','extreme')}
    example={}
    mass=Counter()
    y=root_floor(n,19)
    carried={key:array('i',[0])*(2*n) for key in ('exact','residual','combined','ablated','cut125','cut135')}
    # Empty proper source set has price one in every comparison.
    for x,raw in rows.items():
        if raw[0]<=y:
            continue
        i=x-L-1
        wt=cm[min(i+1,len(weights))]-cm[max(0,i-H+1)]
        exact=0
        if 1<len(raw)<14 and prod(raw)==x:
            scores,_=physical(n,x,raw,counts,False)
            exact=scores['direct']
            for key in ['a_plus_b','unsigned','no_positive_fives']:
                mass[key]+=wt*scores[key]
        carried['exact'][i]=40*exact
        if raw[0]<Q:
            for key in carried:
                carried[key][i]=40*exact
            continue
        assert all(pulse(p,x) for p in raw)
        src=profile_from_flicker(x,raw)
        occ=[p for p,e in src if p<=n for _ in range(e)]
        mult={}
        for p in raw:
            v=p
            e=0
            while v<=x and pulse(v,x):
                e+=1
                v*=p
            mult[p]=e
        assert sum(mult.values())==len(occ)
        counts['valuation_reads']+=len(raw)
        extra=[p for p,e in src if p>n for _ in range(e)]
        assert len(extra)<=1 and len(occ)+len(extra)<=5
        j=len(occ)
        es=list(combinations(occ,2))
        short=[p*r for p,r in es if p*r<=n]
        assert len(short)==sum(mult[p]*mult[r] for p,r in combinations(raw,2) if p*r<=n)+sum(
            e*(e-1)//2 for p,e in mult.items() if p*p<=n)
        upper=[(p,r) for p,r in es if p<r and p*r*r>=U]
        shadow=1-j+len(short)
        assert shadow==(0 if extra else {3:-2,4:0,5:6}[j])
        stats['proper_'+str(j)+'_outer_'+str(len(extra))]+=1
        if len(raw)!=j:
            stats['with_repeat']+=1
        mass['T']+=wt*shadow
        baseline=1-len(raw)+sum(1 for p,r in combinations(raw,2)
            if p*r<=n and p*r*p*r*Q>U)
        assert baseline<=0
        mass['unlifted']+=wt*baseline
        # On a short pair, the residue is tested for three possible remaining factors.
        full=[v for v in short if v*Q*Q*Q<=U]
        costs=[rung(v) for v in full]
        # Uncertain upper pairs only spend the charge paid by their short complements.
        upper_full=sum(1 for p,r in upper if p*r*Q*Q>U)
        upper_rungs=[rung(U//(p*r)) for p,r in upper if p*r*Q*Q<=U]
        if j==5:
            assert len(costs)==10 and sum(costs)<=4*B and not upper
            counts['five_factor']+=1
        if j==4:
            assert len(short)==3
            for p,r in upper:
                v=x//(p*r)
                assert v<=r and v in full and p*r*Q*Q<=U
        if extra:
            assert not upper
        for t in choices:
            den=10*t-4*B
            payment=sum(6*max(0,t-u) for u in costs)
            refund=den*upper_full+sum(min(den,6*max(0,t-u)) for u in upper_rungs)
            plain=den*shadow-payment
            price=plain+refund
            assert plain<=price<=0,(x,occ,extra,t,payment,refund)
            mass[t,'short']+=wt*plain
            mass[t,'both']+=wt*price
            mass[t,'paid']+=wt*payment
            mass[t,'refund']+=wt*refund
            counts['rung_tests']+=1
            if t==52:
                regular={}
                reduced={}
                single={}
                for p,r in upper:
                    D=p*r
                    certain=D*Q*Q>U
                    fee=6*max(0,t-rung(U//D))
                    oriented=(p*D<=L and r*D>U)
                    regular[p,r]=den if certain else min(den,fee)
                    reduced[p,r]=2*den*oriented if certain else min(den,fee)
                    single[p,r]=min(2*den,2*den if certain else fee)*oriented
                    if reduced[p,r] or single[p,r]:
                        assert D*D<=n*n*n,(n,x,D)
                assert sum(regular[p,r] for p,r in upper)==refund
                transport=plain+sum(reduced[p,r] for p,r in upper)
                extreme=plain+sum(single[p,r] for p,r in upper)
                carried['ablated'][i]=-payment
                carried['combined'][i]=extreme-den*shadow
                for key,cut in [('cut125',25),('cut135',27)]:
                    carried[key][i]=-payment+sum(single[p,r] for p,r in upper if p*r<=cuts[cut])
                assert -payment<=carried['cut125'][i]<=carried['cut135'][i]<=carried['combined'][i]<=40*exact
                assert transport<=0 and extreme<=0,(x,upper,transport,extreme)
                for key,val in [('short',plain),('both',price),('transport',transport),('extreme',extreme)]:
                    ledgers[key][i]=val
                for key,vals in [('both',regular),('transport',reduced),('extreme',single)]:
                    for p,r in upper:
                        if vals[p,r]:
                            for cut,Dmax in cuts.items():
                                if p*r<=Dmax:
                                    mass[key,cut]+=wt*vals[p,r]
        for name,on in [('quintet',j==5),('repeat',j>len(raw)),('upper',j==4 and upper)]:
            if on and name not in example:
                assert src==profile(x,bank)
                example[name]=dict(x=x,source=src,short=short,upper=upper,
                    coords={str(p):grid(x,W,p) for p in raw},rungs=costs)
    free=0
    for i in range(2*n):
        if L+i+1 not in rows:
            for cost in ledgers.values():
                cost[i]=40
            free+=cm[min(i+1,len(weights))]-cm[max(0,i-H+1)]
    counts['physical_addresses']+=2*n
    table={}
    for t in choices:
        den=10*t-4*B
        table[t]={s:norm(mass[t,s]+int(s in ('short','both'))*den*free,den)
            for s in ('short','both','paid','refund')}
    spans={}
    for key,ledger in ledgers.items():
        tot=sum(ledger[:H])
        bot=top=tot
        positive=int(tot>0)
        check=weights[0]*tot
        for j in range(1,len(weights)):
            tot+=ledger[j+H-1]-ledger[j-1]
            bot=min(bot,tot)
            top=max(top,tot)
            positive+=int(tot>0)
            check+=weights[j]*tot
        assert check==mass[52,'short']+40*free+mass[key,40]
        spans[key]=dict(min_ticks=bot,max_ticks=top,positive=positive,shifts=len(weights),
            scaled=norm(check,40),cuts={j:norm(mass[52,'short']+40*free+mass[key,j],40) for j in cuts})
        counts['shift_tests']+=len(weights)
    paired={}
    for key,ledger in carried.items():
        tot=sum(ledger[:H])
        bot=top=tot
        check=0
        above=0
        positive=0
        for j,wt in enumerate(weights):
            if j:
                tot+=ledger[j+H-1]-ledger[j-1]
            bot=min(bot,tot)
            top=max(top,tot)
            positive+=int(tot>0)
            above+=int(tot*(a+c)*1000000>3435*SCALE*40*H)
            check+=wt*tot
        paired[key]=dict(min_ticks=bot,max_ticks=top,shifts=len(weights),positive=positive,
            above=above,scaled=norm(check,40))
    for key in ['a_plus_b','unsigned','no_positive_fives']:
        paired[key]=dict(scaled=norm(mass[key],1))
    counts['whole_pivot_checks']+=len(weights)
    old=norm(mass['unlifted']+free,1)
    print(n,z,Q,old[0],max((r['short'][0],t) for t,r in table.items()),
        max((r['both'][0],t) for t,r in table.items()),norm(free,1)[0],spans['transport']['scaled'][0],spans['extreme']['scaled'][0],flush=True)
    return dict(N=n,W=W,H=H,Q=Q,y=y,retained=paired,spans_C52=spans,ruler=[k,f,slot],stats=stats,unlifted=old,
        raw_shadow=norm(mass['T']+free,1),prime=norm(free,1),table=table,examples=example)

def main():
    ns=[30,91,210,512,999,2310,20887,117091,510510,531441]
    bank=source_bank(max(ns))
    counts=Counter()
    r=[scan(n,bank,counts) for n in ns]
    out=dict(shells=r,unit=SCALE,native_operator_receipts=counts,all_checks_ok=True,
        evidence_class='all proper rows on exact physical clips',
        operator_map=dict(hits='proper_flicker_rows, profile_from_flicker',
            OFF='unlifted pair threshold and unreimbursed short payment',
            ON='ten integer rungs and cofactor reimbursement plus extremal transport',
            retained='physical via verify_pivot_boundary, direct subset and two-pivot cross-check'))
    (HERE/'rung_pair_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':
    main()
