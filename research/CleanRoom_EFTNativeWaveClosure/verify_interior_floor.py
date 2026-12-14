#!/usr/bin/env python3
"""Endpoint floor for the common even faces, with the repeated rows restored."""
from array import array
from bisect import bisect_right
from collections import Counter
from math import prod
import json
from verify_interior_even import (HERE,proper_flicker_rows,source_bank,prefix_waves,grid,
   profile_from_flicker,profile,pulse,signed_divisors,exact_species,root_floor,factorial_ruler)
from verify_interior_selection import shift_counts,log_ratio,SCALE

# A product is sufficient for the common denominator. All used h are <= 20.
DEN=9*5*prod(range(3,20,2))
SCHEDULES=((10,3),(14,5),(15,5),(19,7),(20,7))


def prices(h,J):
    old=DEN//9*(5 if h==4 else 9) if h>=J else 0
    if h<=J or h%2:
        return 0,old
    assert 4<=h<=20 and DEN%(h-1)==0
    return (h-2)*(DEN//(h-1)),old


def short_families(bank,n,y):
    # Ascending prime extensions. Every squarefree short d is made once.
    def grow(i,d,k):
        yield d,k
        for j in range(i,bisect_right(bank,n//d)):
            p=bank[j]
            yield from grow(j+1,p*d,k+1)
    return grow(bisect_right(bank,y),1,0)


def endpoint(n,bank,ws,y,J,shifts,stats):
    # Independently compute the short-product terms with no row classification.
    small=tuple(p for p in bank if p<=y)
    A=prod(small)
    units=(1,) if A==1 else ws[A]
    def head(m):
        if A==1:
            return m
        t,r=divmod(m,A)
        return t*len(units)+bisect_right(units,r)
    sums=[0]*len(shifts)
    for d,h in short_families(bank,n,y):
        tick=DEN*(1-2*(h%2))-prices(h,J)[0]
        for i,(l,u) in enumerate(shifts):
            sums[i]+=tick*(head(u//d)-head(l//d))
        stats['endpoint_d']+=1
    return sums


def layers(src,n):
    a=[(1,0)]
    for p in src:
        a.extend([(d*p,h+1) for d,h in a if d*p<=n])
    return Counter(h for d,h in a)


def replay(n,bank,ws,stats):
    L=n*n
    W=max(w for w in ws if w<=n)
    H=(n//W)*W
    k,F,m=factorial_ruler(n)
    ll,lh=log_ratio(F,1)
    sl,sh=log_ratio(n,F)
    lo,hi=ll+sl,lh+sh
    w,axes=shift_counts(n,k,H)
    raw=proper_flicker_rows(n,bank)
    # Start every address at the d=1 pulse. Replace that read only on
    # the source incidences. The count oracle never feeds the price.
    packed=array('q',[DEN])*(2*n)
    marks=array('q',[DEN])*(2*n)
    low=array('q',[0])*(2*n)
    observed=bytearray([1])*(2*n)
    groups={}
    snapshots={}
    for r,J in SCHEDULES:
        groups.setdefault((root_floor(n,r),J),[]).append(r)
    # Keep the full profiles through D, the top square source. A row
    # which has an exterior GPF can still have nonempty short faces.
    cache=[]
    for x,src in raw.items():
        f=profile_from_flicker(x,src)
        y0=src[0]
        assert pulse(y0,x)
        v=layers(src,n)
        s=sum((1-2*(h%2))*a for h,a in v.items())
        repeated=any(d>=2 for _,d in f)
        rank=len(f)
        outside=f[-1][0]>n
        if outside or (not repeated and rank%2==0):
            assert s==0
        if rank%2==1 and not repeated and not outside:
            assert s==sum(b for d,b in signed_divisors(src[1:],n) if y0*d>n)
        tag='exterior' if outside else 'repeat' if repeated else 'even' if rank%2==0 else 'odd'
        if tag not in snapshots:
            assert profile(x,bank)==f
            snapshots[tag]=dict(x=x,grid=grid(x,W,y0),p=y0,profile=f,species=exact_species(f),layers=v,S=s)
        observed[x-L-1]=0
        cache.append((x-L-1,y0,rank,repeated,s,tuple(v.items()),len(src),prod(src)==x))
    del raw
    outputs=[]
    for (y,J),rs in groups.items():
        scale=[prices(h,J) for h in range(21)]
        old=array('q',[DEN])*(2*n)
        for index,first,rank,repeated,s,lays,count,complete in cache:
            if first<=y:
                packed[index]=marks[index]=low[index]=old[index]=0
                continue
            current=legacy=0
            for h,a in lays:
                c,d=scale[h]
                current+=c*a
                legacy+=d*a
            # Evaluate the correction directly on the distinct physical
            # proper labels, with a separate valuation-based test.
            corr=s if repeated else 0
            yval=-s if not repeated and rank%2==1 and rank<2*J else 0
            price=s*DEN-current
            correction=s if not complete or count<2*J else 0
            assert correction==corr-yval
            net=price-correction*DEN
            low[index]=yval
            packed[index]=price
            marks[index]=net
            old[index]=(s+yval-corr)*DEN-legacy
            assert net<=0 and old[index]<=0
            stats['composite_comparisons']+=1
        new=sum(marks[:H])
        gone=sum(old[:H])
        actual=sum(observed[:H])
        piece=sum(low[:H])
        check=sum(packed[:H])
        pos=opos=mass=0
        worst=best=official=lowmin=lowmax=arg=None
        for i,c in enumerate(w):
            if i:
                k1=i-1
                k2=k1+H
                new+=marks[k2]-marks[k1]
                gone+=old[k2]-old[k1]
                actual+=observed[k2]-observed[k1]
                check+=packed[k2]-packed[k1]
                piece+=low[k2]-low[k1]
            assert new<=actual*DEN and gone<=actual*DEN
            pos+=int(new>0)
            opos+=int(gone>0)
            if best is None or best<new:
                best=new
                arg=i
                calc=check
            worst=new if worst is None else min(worst,new)
            official=actual if official is None else min(official,actual)
            lowmin=piece if lowmin is None else min(lowmin,piece)
            lowmax=piece if lowmax is None else max(lowmax,piece)
            mass+=c*piece
        def bracket(numer,den):
            return [min(lo*numer,hi*numer)//den,-(-max(lo*numer,hi*numer)//den)]
        first=L+arg+1
        assert first+H-1<=L+2*n
        ends=[(L,L+2*n),(first-1,first+H-1)]
        fullp,bestp=endpoint(n,bank,ws,y,J,ends,stats)
        assert [fullp,bestp]==[sum(packed),calc]
        def signed_correction(i,jj):
            return sum(s for idx,p,_,_,s,_,count,complete in cache if p>y and
                       i<=idx<jj and (not complete or count<2*J))
        allc=signed_correction(0,2*n)
        bestc=signed_correction(arg,arg+H)
        assert fullp-allc*DEN==sum(marks)
        assert bestp-bestc*DEN==best
        stats['independent_grids']+=2
        stats['distinct_policy_clips']+=len(w)
        outputs.append(dict(r=rs,J=J,y=y,clips=len(w),positive_shared=pos,positive_unshared=opos,
            worst=worst,best=best,best_shift=arg,first=first,phase=divmod(first,W),actual_min=official,
            best_endpoint=bestp,best_correction=bestc,full_endpoint=fullp,full_correction=allc,
            score_low=bracket(lowmin,H),score_high=bracket(lowmax,H),score_avg=bracket(mass,H*sum(w))))
    return dict(N=n,W=W,H=H,ruler=[k,F,m],axes=axes,solutions=outputs,examples=snapshots)


def main():
    ns=(6,30,210,512,999,2310,20887,117091,510510)
    stats=Counter()
    ws=prefix_waves()
    frames=[]
    for n in ns:
        bank=source_bank(n)
        q=replay(n,bank,ws,stats)
        frames.append(q)
        print(n,[(e['r'],e['positive_shared'],e['positive_unshared'],e['worst']//DEN) for e in q['solutions']],flush=True)
    out=dict(frames=frames,all_checks_ok=True,integer_den=DEN,log_den=SCALE,native_operator_receipts=stats,
        operator_map=dict(on='Shared even-face upper bound, clearing both d and u by physical head',
            off='Earlier separate middle-face charges, same window and exact repeat and signed low corrections',
            independent='Endpoint difference for each d built once by ascending prime promotion vs complete physical profiles',
            lean=['shared_even_strike','interior_signed_transfer','short_layer_signs','interior_upper_split'],
            limits='Finite floors. Equal heads and rank choices merged. Signed low and repeat corrections use full composite profiles.'))
    (HERE/'interior_floor_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    print(stats)

if __name__=='__main__':
    main()
