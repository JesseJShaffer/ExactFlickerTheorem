#!/usr/bin/env python3
"""Exact short cofactor masks and a uniform symbolic scale calculation."""
from itertools import combinations
from math import prod,comb
from collections import Counter
import json
from verify_port_collar import (HERE,ceil_root,source_bank,proper_flicker_rows,
    times,root_floor,pulse,factorial_ruler,prefix_waves,grid)

def weights(D,bank):
    F=[(1,())]
    for p in bank:
        if p>D:
            break
        F.extend([(m*p,t+(p,)) for m,t in F if p*m<=D])
    assert len(F)<=D
    f=prod(range(1,D+1))
    phi={t:prod(p-1 for p in t) for _,t in F}
    assert all(pulse(d,f) for d in phi.values())
    G=sum(f//phi[t] for m,t in F)
    assert G>=sum(f//j for j in range(1,D+1)) and 2*G>=(1+D.bit_length())*f
    # The integer stored at t is G times the normalized weight.
    lam={m:(1-2*(len(t)%2))*m*sum(f//phi[s] for _,s in F if set(t)<=set(s)) for m,t in F}
    assert lam[1]==G and all(-D*G<=a<=D*G for a in lam.values())
    terms=Counter()
    for m,t in F:
        for b,s in F:
            terms[prod(set(t)|set(s))]+=lam[m]*lam[b]
    assert all(pulse(d,f) for d in terms)
    assert sum(a*(f//d) for d,a in terms.items())==G*f*f
    return lam,terms,G,f

def scan(n,bank,cnt):
    L=n*n
    U=L+2*n
    A=ceil_root(times(U,5),9)
    Y=A*A//U
    Z=U*U//times(A,3)+1
    W=max(w for w in prefix_waves() if w<=n)
    k,f,r=factorial_ruler(n)
    occ=Counter()
    for x,S in proper_flicker_rows(n,bank).items():
        for p,r1 in combinations(S,2):
            m=p*r1
            if m*A<x and m*S[0]>A:
                assert Y<p<r1<=Z and pulse(m,x)
                occ[p,r1]+=1
    band=[p for p in bank if Y<p<=Z]
    assert Z<=max(bank)
    for b in range(max(Y.bit_length()-1,1),Z.bit_length()):
        M=1<<b
        labels=[p for p in band if M<p<=2*M]
        assert pulse(prod(labels),comb(2*M,M))
        assert b*len(labels)<=2*M
    results=[]
    eg={}
    for D in (1,2,4,8,16):
        if D>Y:
            continue
        lam,terms,G,g=weights(D,bank)
        small=[p for p in bank if p<=D]
        on=off=ev=0
        for p,r1 in combinations(band,2):
            m=p*r1
            if m*A>=U or m*p<=A:
                continue
            raw=(U//m)-(L//m)
            projected=sum(c*(U//(m*d)-L//(m*d)) for d,c in terms.items())
            exact=clear=0
            for v in range(L//m+1,U//m+1):
                line=sum(a for d,a in lam.items() if pulse(d,v))
                hit=int(all(not pulse(d,v) for d in small))
                assert hit*G*G<=line*line
                exact+=line*line
                clear+=hit
                if not eg and D>1 and line!=G:
                    eg=dict(address=m*v,labels=[p,r1],mask=D,amplitude=[line,G],
                        coords={d:grid(m*v,W,d) for d in (m,m*2)})
            assert projected==exact and occ[p,r1]<=clear<=raw
            assert m*exact<=2*n*g*G+m*times(D,4)*G*G
            assert m*(D.bit_length()+1)*clear<=4*n+m*(D.bit_length()+1)*times(D,4)
            on+=projected
            off+=raw
            ev+=clear
            cnt['masked_pair_windows']+=1
        assert sum(occ.values())<=ev and ev*G*G<=on
        results.append(dict(D=D,ON_unexpanded=[on,G*G],inverse_count=ev,OFF_unscreened=off))
    cnt['physical_addresses']+=2*n
    cnt['pair_hits']+=sum(occ.values())
    return dict(N=n,anchor=[W,k,f,r],A=A,Y=Y,Z=Z,pairs=sum(occ.values()),mask=results,example=eg)

def scales():
    rows=[]
    for j in [10,11,12,20,100,999,10000,1000000]:
        for t in [1200*j,1200*(j+1)-1]:
            b,c,a=t-3*j,6*j+1,120*j
            v=3*(t+1)-j
            # Exponent comparisons including the smallest allowed H.
            assert b+5*(t+1)<=2*v and 10*(t+1)<=b+c+3*v and a<=b
            assert 9*v>=25*(t+1) and v<3*t
            assert 2*(2*(b+c)+4*a+100*j)+4<=5*t
            # 2^(100j) >= 10000j by induction at j=1.
            assert (1<<100)>=10000 and 10000*j>=100*(1+60*j)
            num=2*c*c*101*300*3000*(j+1)
            den=b*b*100*(1+60*j)
            assert num<den
            rows.append(dict(j=j,t=t,a=a,b=b,c=c,cut_exp=v,ratio=[num,den]))
    return rows
def main():
    ns=[91,210,512,999,2310,20887,117091,510510,531441]
    cnt=Counter()
    bank=source_bank(max(ns))
    runs=[scan(n,bank,cnt) for n in ns]
    rows=','.join(str(x['pairs']) for x in runs)
    print(rows,cnt,flush=True)
    receipt=dict(all_checks_ok=True,native_operator_receipts=cnt,shells=runs,scale_extremes=scales(),
        operator_map=dict(mask='selberg_optimal_weight_with_euler_ratio on prime subsets, checked against every inverse pulse',
        ablation='same physical pair windows with cofactor mask removed',limit='finite probes and exponent checks, no prime-survival extrapolation'))
    (HERE/'collar_octaves_receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':
    main()
