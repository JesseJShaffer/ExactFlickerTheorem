#!/usr/bin/env python3
"""Physical GPF sign split, short positive center and fixed-word upper masks on identical clips."""
from bisect import bisect_right
from collections import Counter
import json
from math import prod
from verify_euler_head import (HERE, Q, SCALE, ceildiv, factorial_ruler, grid, log_ratio,
    mask_terms, pulse, profile, proper_flicker_rows, source_bank, root_floor, exact_species)
from verify_gpf_center import density


def center(r,c0,stats):
    B=3*r*280
    e=B//r
    f=(2*r-1)*B//(3*r)
    assert f*3*r==(2*r-1)*B
    lo,hi,_=density(B,e,f,B,stats)
    def limits(k):
        return [sum(lo[:k])*SCALE//(2*r*B*c0[1]),ceildiv(sum(hi[:k])*SCALE,2*r*B*c0[0])]
    return dict(mesh=B,through_z=limits(f),through_N=limits(B))


def detached(n,y,z,raw,bank,stats):
    # At the upper face the first skipped labels do not produce an inclusion
    # branch. Advance the exact Euler ratio iteratively before recursing.
    ps=bank[:bisect_right(bank,z)]
    t=Q(2)
    while ps and t*ps[-1]<=3*(ps[-1]-1):
        p=ps.pop()
        t=t*p/(p-1)
        stats['upper_skips']+=1
    weights=dict(mask_terms(ps,t,True,stats))
    if z<=700:
        assert weights==dict(mask_terms(bank[:bisect_right(bank,z)],Q(2),True,Counter()))
    top=ps[-1] if ps else 1
    med=bank[bisect_right(bank,y):bisect_right(bank,z)]
    def words(base,i):
        for j in range(i,len(med)):
            w=base*med[j]
            if w>n:
                return
            yield w
            yield from words(w,j)
    L=n*n
    U=L+2*n
    out=[0]*(2*n)
    cache={():1}
    checks=0
    total=0
    for w in words(1,0):
        partial=0
        for v in range(L//w+1,U//w+1):
            x=w*v
            src=raw[x]
            tag=tuple(p for p in src[:bisect_right(src,top)] if pulse(p,v))
            if tag not in cache:
                ds=[1]
                for p in tag:
                    ds += [p*d for d in ds]
                cache[tag]=sum(weights.get(d,0) for d in ds)
                assert cache[tag]>=0
            b=cache[tag]
            partial+=b
            out[x-L-1]+=b
        if w<=12 or n<=2310:
            assert partial==sum(s*(U//(w*d)-L//(w*d)) for d,s in weights.items())
            checks+=1
        total+=U//w-L//w
    stats['detached_reads']+=total
    stats['detached_direct_floors']+=checks
    return out,len(weights)


def test(row,bank,target,r,stats):
    n=row['N']
    L=n*n
    y=root_floor(n,r)
    z=root_floor((L+2*n)//(y+1),3)
    W,H=row['W'],row['H']
    assert (y,z)==(row['y'],row['z'])
    k,A,R=factorial_ruler(n)
    ln=max(log_ratio(A,1)[0]+log_ratio(A+R,A)[0],log_ratio(n,1)[0])
    unit=row['scale']
    marks={p:ceildiv(unit*log_ratio(p,1)[1],2*ln) for p in bank[:bisect_right(bank,z)]}
    raw=proper_flicker_rows(n,bank)
    off,terms=detached(n,y,z,raw,bank,stats)
    pos=[0]*(2*n)
    early=[0]*(2*n)
    neg=[0]*(2*n)
    by_kind=Counter()
    examples={}
    repeats={}
    row_sum=first=second=0
    for x,src in raw.items():
        i=x-L-1
        off[i]*=unit
        if not y<src[0]<=z:
            continue
        j=bisect_right(src,z)
        v=x
        fee=0
        for p in src[:j]:
            while pulse(p,v):
                fee+=marks[p]
                v//=p
        w=x//v
        h=len(src)-j
        if v==1:
            assert h==0
            # The smooth term and the saturated mark cancel exactly.
            assert fee>=unit
            by_kind['smooth_count']+=1
            continue
        assert fee<unit
        # Transpose back to proper sources before using any terminal classification.
        score=unit*(1-h)-fee
        if h==0:
            assert v>n and w<=n and off[i]>=unit
            tag='small' if w<=z else 'large'
            pos[i]=score
            if w<=z:
                early[i]=score
        else:
            assert score<0 and h<=2
            if h==2:
                tag='pair'
                assert v==src[-1]*src[-2]
            elif v==src[-1]:
                tag='proper'
            elif v==src[-1]*src[-1]:
                tag='tie'
                assert w*(z+1)*(z+1)<=L+2*n
            else:
                tag='mixed'
                assert v//src[-1]>n
            neg[i]=-score
        by_kind[tag]+=score
        off[i]-=fee
        assert off[i]>=score
        # Test a nonconstant integer valuation weight independently of the price.
        # Future factors are recovered here from the placed proper set and the remainder.
        tail=src[j:]
        rem=v
        for a in tail:
            rem//=a
        if rem!=1:
            tail=tail+[rem]
        assert prod(tail)==v and len(tail)<=2
        row_sum+=sum(a%12 for a in tail)-12*h
        for a in set(tail):
            assert a>z and pulse(a,x) and pulse(src[0],x//a)
            first+=a%12-12*int(a<=n)
            if pulse(a*a,x):
                assert v==a*a and w not in repeats
                repeats[w]=a
                second+=a%12
        stats['newton_labels']+=len(tail)
        if tag not in examples:
            f=profile(x,bank)
            assert w==prod(p for p,e in f if p<=z for _ in range(e))
            assert v==prod(p for p,e in f if z<p for _ in range(e))
            b=f[-1][0]
            examples[tag]=dict(x=x,w=w,v=v,terminal=b,grid=grid(x,W,b),
                source_profile=f,species=exact_species(f),score=score)
        stats['source_sign_checks']+=1
    cap=(L+2*n)//((z+1)*(z+1))
    assert len(repeats)<=cap and all(1<=w<=cap for w in repeats)
    assert row_sum==first+second
    del raw
    assert sum(pos)==row['eft_off_no_credits'] and sum(pos)-sum(neg)==row['eft_on']
    num,den=row['rho']
    limit=target*H*num*unit
    m=2*n-H+1
    p=sum(pos[:H])
    e=sum(early[:H])
    b=sum(neg[:H])
    d=sum(off[:H])
    best=[e,p,p-b,d]
    worst=list(best)
    passed=[0]*4
    for j in range(m):
        if j:
            out,add=j-1,j+H-1
            p+=pos[add]-pos[out]
            e+=early[add]-early[out]
            b+=neg[add]-neg[out]
            d+=off[add]-off[out]
        for i,c in enumerate((e,p,p-b,d)):
            if c<best[i]:
                best[i]=c
            if c>worst[i]:
                worst[i]=c
            passed[i]+=int(c*den*SCALE<limit)
    def ticks(arr):
        return [v*den*SCALE//(H*num*unit) for v in arr]
    assert ticks(best)[2]==row['best'] and ticks(worst)[2]==row['worst']
    assert passed[2]==row['below_paper_target']
    stats['matched_shifts']+=m
    return dict(N=n,z=z,y=y,ruler=[k,A,R],W=W,H=H,clips=m,unit=unit,
                min_ticks=ticks(best),max_ticks=ticks(worst),below=passed,
                signed_by_case=by_kind,examples=examples,mask_terms=terms,
                label_identity=[row_sum,first,second],tie_heads=len(repeats),tie_cap=cap)


def main():
    old=json.loads((HERE/'gpf_cube_receipt.json').read_text())
    c0=json.loads((HERE/'gpf_center_receipt.json').read_text())['c0']
    stats=Counter()
    sel=old['selected']
    t=center(sel['r'],c0,stats)
    print(t,flush=True)
    bank=source_bank(max(v['N'] for v in old['frames']))
    frames=[]
    for row in old['frames']:
        f=test(row,bank,sel['target'],sel['r'],stats)
        print(f['N'],f['min_ticks'],f['below'],flush=True)
        frames.append(f)
    data=dict(all_checks_ok=True,native_operator_receipts=stats,positive_center=t,
        columns=['through_z_positive','all_positive','eft_on_signed','eft_off_fixed_word'],
        target=sel['target'],scale=SCALE,frames=frames)
    (HERE/'gpf_signed_split_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=1)+'\n')
    print(stats)


if __name__=='__main__':
    main()
