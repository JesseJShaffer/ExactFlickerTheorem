#!/usr/bin/env python3
"""A lower bound directly on physical clips, independently using the one-boundary price."""
from array import array
from collections import Counter
from itertools import accumulate
import json
from math import prod
from verify_pivot_boundary import (HERE,source_bank,proper_flicker_rows,prefix_waves,
    profile_from_flicker,profile,pulse,grid,root_floor,factorial_ruler,shift_counts,log_ratio,SCALE)
from verify_interior_floor import DEN,prices,endpoint

def limits(n,src):
    # p is greatest, q is least. Opposite equal products never occur on a square shell.
    q,p=src[0],src[-1]
    cut=n//p
    ds=[(1,0)]
    for v in src[1:-1]:
        ds.extend([(d*v,h+1) for d,h in ds if d*v<=cut])
    exact=base=pair=0
    for d,h in ds:
        if q*d<=cut:
            continue
        assert h+2<len(src)
        if h%2:
            exact-=1
            base-=1
            pair-=1
        else:
            assert h+3<len(src) or h==0
            exact+=1
            base+=int(h==0)
            pair+=int(h<=2)
    assert base<=pair<=exact and (len(src)>5 or base==exact) and (len(src)>7 or pair==exact)
    return 2*base,2*pair,2*exact

def windows(z,H):
    t=sum(z[:H])
    yield t
    for a in range(len(z)-H):
        t+=z[a+H]-z[a]
        yield t

def run(n,bank,ws,stats,ref):
    W=max(w for w in ws if w<=n)
    H=W*(n//W)
    y=root_floor(n,19)
    k,f,slot=factorial_ruler(n)
    lo,hi=log_ratio(f,1)
    a,b=log_ratio(n,f)
    lo+=a
    hi+=b
    weights,axes=shift_counts(n,k,H)
    assert H<=n<=2*H and f+slot==n
    L=n*n
    fee=[prices(i,7)[0] for i in range(21)]
    packed=array('q',[DEN])*(2*n)
    skin=array('q',[0])*(2*n)
    wing=array('q',[0])*(2*n)
    extra=array('q',[0])*(2*n)
    stars=array('q',[0])*(2*n)
    actual=bytearray([1])*(2*n)
    sample={}
    for x,src in proper_flicker_rows(n,bank).items():
        i=x-L-1
        actual[i]=0
        if src[0]<=y:
            packed[i]=0
            continue
        faces=[(1,0)]
        for p in src:
            faces.extend([(d*p,h+1) for d,h in faces if d*p<=n])
        s=sum(1-2*(h%2) for d,h in faces)
        packed[i]=s*DEN-sum(fee[h] for d,h in faces)
        radical=prod(src)
        if radical!=x:
            if radical>n:
                skin[i]=s
            else:
                assert s==0
        elif len(src)%2 and len(src)<14:
            lower,better,target=limits(n,src)
            assert target==-s
            wing[i]=lower
            extra[i]=better-lower
            stars[i]=2*int(len(src)==5 and n<src[0]*src[-1])
            if not sample and extra[i]:
                sample=dict(x=x,source=src,first=grid(x,W,src[0]),last=grid(x,W,src[-1]),
                            lower=lower,paired=better,complete=target)
                assert profile_from_flicker(x,src)==profile(x,bank)
        assert packed[i]+DEN*(wing[i]+extra[i]-skin[i])<=0
        stats['physical_composite_caps']+=1
    phase=[0,(2*n-H)//2,2*n-H]
    checks=endpoint(n,bank,ws,y,7,[(L+i,L+i+H) for i in phase],stats)
    assert checks==[sum(packed[i:i+H]) for i in phase]
    m=Counter()
    smallest=None
    best=None
    witness=None
    special=[]
    for i,(a,b,c,d,e,z) in enumerate(zip(*(windows(seq,H) for seq in
            (packed,skin,wing,extra,stars,actual)))):
        total=a+(c-b)*DEN
        pair=total+d*DEN
        off=total-e*DEN
        assert off<=total<=pair<=z*DEN
        w=weights[i]
        m['actual']+=w*z
        m['base']+=w*total
        m['pair']+=w*pair
        m['off']+=w*off
        m['wing']+=w*c
        m['zero_low']+=int(c<=0)
        m['positive']+=int(total>0)
        m['positive_pair']+=int(pair>0)
        if c<=0 and len(special)<6:
            special.append([i,c,total,z])
        if smallest is None or total<smallest[1]:
            smallest=[i,total,pair,z]
        if best is None or total>best[1]:
            best=[i,total,pair,z]
    assert best is not None
    if best[1]>0:
        start=L+best[0]+1
        for j in range(H//W):
            t=start+j*W
            m0=t-L-1
            if sum(actual[m0:m0+W]):
                address=t+actual.index(1,m0,m0+W)-m0
                assert profile(address,bank)==[(address,1)]
                witness=dict(start=t,index=j,wave=t//W,phase=t%W,p=address)
                assert L<t<=address<t+W<=(n+1)*(n+1)
                break
        assert witness is not None
    count=2*n-H+1
    stats.update(shifts=count,positive=m['positive'],positive_pair=m['positive_pair'],
                 zero_low=m['zero_low'],shells=1,certified=int(best[1]>0))
    def units(key,mult):
        z=m[key]
        den=sum(weights)*H*mult
        return [min(z*lo,z*hi)//den,-(-max(z*lo,z*hi)//den)]
    if n in ref:
        assert ref[n]['normalized']['minorant']==units('wing',1)
    return dict(N=n,y=y,W=W,H=H,factorial=[k,f,slot],count=count,positive=m['positive'],
        positive_pair=m['positive_pair'],least=smallest,best=best,child=witness,sample=sample,
        low_nonpositive=m['zero_low'],examples_low_nonpositive=special,endpoint_checks=checks,
        EFT_ON=units('base',DEN),with_pairs=units('pair',DEN),EFT_OFF=units('off',DEN),
        actual=units('actual',1))

def main():
    ref={z['N']:z for z in json.loads((HERE/'pivot_boundary_receipt.json').read_text())['shells']}
    ns=sorted(set(range(2,513))|set(ref))
    stats=Counter()
    bank=source_bank(max(ns))
    ws=prefix_waves()
    out=[]
    small=Counter()
    for n in ns:
        z=run(n,bank,ws,stats,ref)
        if n in ref or z['positive']!=z['count']:
            out.append(z)
            print(n,z['least'],z['positive'],z['count'],flush=True)
        if n<=512:
            small.update(shells=1,shifts=z['count'],positive=z['positive'])
    r=dict(all_checks_ok=True,native_operator_receipts=stats,prefix_2_to_512=small,unit=SCALE,
        counts_denominator=DEN,shells=out,phase_fields=['shift','floor_ticks','pair_ticks','actual_primes'],
        evidence_class='finite, all contained shifts at each listed shell and N=2 to 512',
        operator_map=dict(lean=['pivot_band_complete','pivot_edge_exchange','pivot_single_expense',
            'short_pivot_least','inside_frame_floor','pooledCoefficient','sharpFrontierSources'],
            code='proper_flicker_rows -> short faces -> limits -> physical windows -> generated W child',
            independent='quotient-zone endpoint vs physical price at three clips, direct prime profiles on witnesses',
            EFT_ON='couple the two short quotients, carry every star, remove all higher positive faces',
            EFT_OFF='remove rank-five star credits on the identical positions and clips'))
    (HERE/'pivot_floor_receipt.json').write_text(json.dumps(r,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':
    main()
