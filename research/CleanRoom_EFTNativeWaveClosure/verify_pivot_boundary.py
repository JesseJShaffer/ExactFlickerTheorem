#!/usr/bin/env python3
"""Two greatest Flicker sources, one common divisor interval, exact least-label boundaries."""
from collections import Counter
from itertools import accumulate
from math import prod
import json
from verify_inside_triples import (HERE,source_bank,prefix_waves,proper_flicker_rows,
    signed_divisors,pulse,grid,profile_from_flicker,factorial_ruler,log_ratio,
    shift_counts,SCALE,root_floor,adversarial,profile)

def boundaries(n,src,q):
    p,r=src[-1],src[-2]
    out=[]
    for d,sg in signed_divisors([u for u in src[:-2] if u!=q],n//p):
        if n<p*q*d:
            out.append((d,sg,'outer'))
        if p*r*d<=n<p*r*q*d:
            out.append((d,-sg,'inner'))
    return out

def physical(n,x,src,cnt,check):
    p,r,q=src[-1],src[-2],src[0]
    k=len(src)
    assert n*n<x<(n+1)*(n+1) and x==prod(src) and q<r<p<=n
    u=x//(p*r)
    a=sum(s for _,s in signed_divisors(src[:-1],n//p))
    b=sum(s for _,s in signed_divisors(src[:-2]+[p],n//r))
    small=signed_divisors(src[:-2],n//p)
    D=sum(s for d,s in small if p*r*d<=n)
    direct=-sum(s for _,s in signed_divisors(src,n))
    assert direct==a+b+(2-2*(k%2))*D
    assert (p*r<=n or not D) and (k%2==0 or a==b)
    band=[(d,s) for d,s in small if n<p*r*d]
    reflected=0
    for d,s in band:
        e=u//d
        assert d<e<=n and p*d<=n<r*e and r*d<=n<p*e
        assert x==p*d*r*e and pulse(d,x) and pulse(e,x)
        reflected+=s-(s if k%2==0 else -s)
    assert reflected==direct and a==sum(s for _,s in band)
    cuts=boundaries(n,src,q)
    assert a==sum(s for d,s,w in cuts)
    assert len({d for d,s,w in cuts})==len(cuts)
    flat=[(d,s) for d,s in signed_divisors(src[1:-1],n//p) if n<p*q*d]
    assert sorted(flat)==sorted((d if w=='outer' else d*r,s) for d,s,w in cuts)
    for d,s in flat:
        e=x//(p*q*d)
        assert e<=n<q*e and e>d and d*d*q*p<x
    if check:
        for t in src[:-2]:
            other=boundaries(n,src,t)
            assert a==sum(s for _,s,_ in other)
            for side in ['outer','inner']:
                for sign in [1,-1]:
                    assert sum((w,s)==(side,sign) for _,s,w in cuts)<=sum(
                        (w,s)==(side,sign) for _,s,w in other)
            assert (int(n<t*p)-sum(s<0 for _,s,_ in other)
                   <=int(n<q*p)-sum(s<0 for _,s,_ in cuts))
            cnt['other_label_checks']+=1
    pos=sum(s>0 for _,s,_ in cuts)
    neg=len(cuts)-pos
    star=int(n<q*p)
    assert not star or cuts==[(1,1,'outer')]
    if k<=5:
        assert pos==star
    loss=sum(s<0 for d,s in band)
    on=2*(k%2)*(star-neg)
    off=2*(k%2)*(star-loss)
    assert off<=on<=direct and (k>5 or on==direct)
    cnt.update(rows=1,both_short=len(small),interval=len(band),boundary=len(cuts),
        joint_nonzero=int(direct!=a+b),long_even=int(k%2==0 and p*r>n))
    return dict(direct=direct,minorant=on,raw_charge=off,star=2*(k%2)*star,
        debit=2*(k%2)*neg,outer=2*(k%2)*sum(s<0 and w=='outer' for d,s,w in cuts),
        inner=2*(k%2)*sum(s<0 and w=='inner' for d,s,w in cuts),twice_p=2*a,
        twice_r=2*b,unsigned=abs(a)+abs(b),a_plus_b=a+b,
        no_positive_fives=direct*(k!=5 or direct!=2)),cuts

def replay(row,bank,ws,cnt):
    n=row['N']
    W=max(w for w in ws if w<=n)
    H=W*(n//W)
    y=root_floor(n,19)
    k,f,h=factorial_ruler(n)
    assert f+h==n and (W,H,y)==(row['W'],row['H'],row['y'])
    weights,axes=shift_counts(n,k,H)
    span=2*n-H
    cum=[0]+list(accumulate(weights))
    lo,hi=log_ratio(f,1)
    l,u=log_ratio(n,f)
    def norm(z,den):
        a,b=z*(lo+l),z*(hi+u)
        return [min(a,b)//den,-(-max(a,b)//den)]
    diff=[0]*(span+2)
    masses=Counter()
    ranks=Counter()
    by_rank={}
    examples={}
    for x,src in proper_flicker_rows(n,bank).items():
        if src[0]<=y or len(src)>13 or prod(src)!=x:
            continue
        t=x-n*n-1
        left=max(0,t+1-H)
        right=min(t+1,span+1)
        freq=cum[min(right,len(weights))]-cum[min(left,len(weights))]
        j=len(src)
        z,cuts=physical(n,x,src,cnt,True)
        ranks[j]+=1
        diff[left]+=z['minorant']
        diff[right]-=z['minorant']
        for key,amt in z.items():
            masses[key]+=freq*amt
            by_rank.setdefault(j,Counter())[key]+=freq*amt
        for kind,on in [('star',z['star'] and j==5),('inner',z['inner']),('outer',z['outer']),
                       ('slack',z['minorant']<z['direct']),('correction',z['direct']!=z['a_plus_b'])]:
            if on and kind not in examples:
                assert profile_from_flicker(x,src)==profile(x,bank)
                examples[kind]=dict(x=x,labels=src,grid={p:grid(x,W,p) for p in (src[0],src[-2],src[-1])},
                                   cuts=cuts,terms=z)
    counts=list(accumulate(diff))
    assert counts[-1]==0 and sum(v*w for v,w in zip(counts,weights))==masses['minorant']
    counts.pop()
    den=H*cum[-1]
    def display(a):
        return {k:norm(b,den) for k,b in a.items()}
    for key in ['direct','minorant','raw_charge','no_positive_fives']:
        masses[key]+=0
    avg=display(masses)
    assert avg['direct']==row['normalized']['Y']
    assert avg['no_positive_fives'][0]<=avg['direct'][0]
    assert masses['minorant']==masses['star']-masses['debit']
    assert masses['debit']==masses['outer']+masses['inner']
    return dict(N=n,W=W,H=H,y=y,ruler=[k,f,h],ranks=ranks,normalized=avg,examples=examples,
        least_shift=counts.index(min(counts)),smallest=norm(min(counts),H),
        shifts=len(counts),positive=sum(c>0 for c in counts),
        by_rank={j:display(v) for j,v in by_rank.items()})

def main():
    old=json.loads((HERE/'two_pivots_receipt.json').read_text())['shells']
    bank=source_bank(max(row['N'] for row in old))
    ws=prefix_waves()
    cnt=Counter()
    out=[]
    for row in old:
        z=replay(row,bank,ws,cnt)
        print(z['N'],*[z['normalized'][k][0] for k in ('direct','minorant','raw_charge')],
              z['smallest'][0],z['positive'],flush=True)
        out.append(z)
    high=Counter()
    for row in adversarial(Counter()):
        src=[p for p,e in row['profile']]
        physical(row['N'],prod(src),src,high,False)
    data=dict(all_checks_ok=True,unit=SCALE,evidence_class='finite physical replay and integer identities',
        operator_map=dict(lean=['pulseGridFlickerPoly','quotientZoneFlickerPoly','inside_two_pivot_read',
            'shadow_divisor_weight_pivot','inside_quintet_star','fullShadowLow'],
            code='proper_flicker_rows -> physical -> boundaries -> contained shift differences',
            independent='full signed subsets and previous pivot receipt at the same addresses',
            EFT_ON='both greatest labels on a common interval, then least-source pairing before charging losses',
            EFT_OFF='double one source, separate absolute values, suppress star quintets or charge raw negative faces'),
        native_operator_receipts=cnt,constructed=high,shells=out)
    (HERE/'pivot_boundary_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=1)+'\n')

if __name__=='__main__':
    main()
