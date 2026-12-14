#!/usr/bin/env python3
"""Physical common-w and GPF orderings, independent linear upper masks and clip minima."""
from bisect import bisect_right
from collections import Counter,defaultdict
from itertools import combinations
from math import prod
import json
from verify_euler_head import (HERE,SHELLS,source_bank,prefix_waves,grid,proper_flicker_rows,
    pulse,factorial_ruler,root_floor,power_cutoff,profile_from_flicker,profile,exact_species,
    mask_terms,Q,SCALE)
from verify_gpf_center import ALPHAS,ROOTS


def coefficient(n,y,z,u,F):
    # Independent of the last prime and the clip. F is the distinct support of u.
    L=n*n
    if u<2 or not y<F[0]<=z or u*F[-1]>L+2*n:
        return 0
    if u<=n:
        return int(F[-1]<=z)
    if u*z>L:
        return 1
    A=F[bisect_right(F,z):]
    if (len(A)>1 and A[0]*A[1]<=n) or (A and u//A[0]>n):
        return 0
    return int(u*F[-1]>L)-len(A)


def transpose(n,y,z,bank,stats):
    # Generate C(u) BEFORE visiting any terminal label. Includes off-GPF columns.
    L=n*n
    U=L+2*n
    costs=Counter()
    for u in range(2,U//(y+1)+1):
        F=[a for a,_ in profile(u,bank)]
        price=coefficient(n,y,z,u,F)
        if not price:
            continue
        for b in range(L//u+1,U//u+1):
            if b<2 or profile(b,bank)!=[(b,1)]:
                continue
            assert b>=F[-1] and pulse(u,u*b)
            costs[u*b]+=price
            stats['forward_GPF_columns']+=1
    for x in range(L+1,U+1):
        f=profile(x,bank)
        T=[a for a,_ in f if z<a<=n]
        expected=(1-len(T))*int(y<f[0][0]<=z and all(a*b>n for a,b in combinations(T,2)))
        assert costs[x]==expected
        for b,_ in f:
            u=x//b
            sub=[a for a,e in f if a!=b or e>1]
            assert coefficient(n,y,z,u,sub)==expected*int(b==f[-1][0])
        stats['transposed_destinations']+=1


def baseline(n,y,z,bank,raw,stats):
    # Detached fixed-w upper face at s=2 through z. No asserted lower on ab or abc.
    low=n*n
    upper=low+2*n
    medium=bank[bisect_right(bank,y):bisect_right(bank,z)]
    def words(base,i):
        for j in range(i,len(medium)):
            w=base*medium[j]
            if w>n:
                break
            yield w
            yield from words(w,j)
    terms=mask_terms(bank[:bisect_right(bank,z)],Q(2),True,stats)
    weights=dict(terms)
    price=clear=words_seen=0
    for w in words(1,0):
        words_seen+=1
        part=0
        for v in range(low//w+1,upper//w+1):
            x=w*v
            ds=[1]
            for p in raw[x]:
                if p>z:
                    break
                if pulse(p,v):
                    ds+=[p*d for d in ds]
            a=sum(weights.get(d,0) for d in ds)
            assert a>=int(len(ds)==1)
            clear+=int(len(ds)==1)
            part+=a
            stats['off_mask_reads']+=1
        if w<=24 or n<=2310:
            assert part==sum(s*(upper//(d*w)-low//(d*w)) for d,s in terms)
            stats['off_direct_floor_checks']+=1
        price+=part
    return dict(linear=price,exact_clear=clear,mask_terms=len(terms),fixed_words=words_seen)


def clips(n,W,H,y,prices,score,bank,targets,stats):
    L=n*n
    head=bank[:bisect_right(bank,y)]
    num=prod(p-1 for p in head)
    den=prod(head)
    D=sum(prices[:H])
    J=sum(score[:H])
    imin=imax=idx=0
    smallest=largest=D
    floor=J
    mass=positive=0
    count=2*n-H+1
    limits={key:0 for key in targets}
    for i in range(count):
        if i:
            D+=prices[i+H-1]-prices[i-1]
            J+=score[i+H-1]-score[i-1]
        if D<smallest:
            smallest,imin=D,i
        if D>largest:
            largest,imax=D,i
        if J<floor:
            floor,idx=J,i
        mass+=D
        positive+=int(J>0)
        for key,t in targets.items():
            limits[key]+=int(D*den*SCALE<H*num*t)
    assert positive==count
    first=L+1+imin
    assert n<=2*H and first+H-1<=L+2*n
    assert smallest*count<=mass<=largest*count
    assert mass==sum(d*min(j+1,H,count,2*n-j) for j,d in enumerate(prices))
    stats['shifts_unique_cut_and_head']+=count
    stats['positive_twice_floor']+=positive
    return dict(shifts=count,positive=positive,H=H,rho=[num,den],min_D=smallest,max_D=largest,
                average_D=[mass,count],min_start_grid=[first,first//W,first%W],
                argmin=imin,argmax=imax,twice_floor_min=floor,floor_offset=idx,
                below_paper_threshold=limits,minimum_ticks=smallest*den*SCALE//(H*num),
                mean_ticks=mass*den*SCALE//(H*count*num),worst_ticks=largest*den*SCALE//(H*num))


def physical(n,W,raw,y,z,bank,targets,stats):
    L=n*n
    U=L+2*n
    H=(n//W)*W
    assert 2*z<=n and y<z and prod([z+1]*5)>U
    off=baseline(n,y,z,bank,raw,stats)
    examples={}
    rows=Counter()
    byword=defaultdict(Counter)
    prices=[0]*(2*n)
    twice=[2]*(2*n)
    for x,S in raw.items():
        i=x-L-1
        if S[0]<=y:
            twice[i]=0
            continue
        T=S[bisect_right(S,z):]
        h=len(T)
        edges=sum(a*c<=n for a,c in combinations(T,2))
        expected=(1-h)*int(S[0]<=z and not edges)
        twice[i]=2*(1-h-expected)+edges
        assert twice[i]<=0 and h<=4
        if S[0]>z:
            continue
        hit=profile_from_flicker(x,S)
        b,depth=hit[-1]
        u=x//b
        F=[p for p,e in hit if p!=b or e>1]
        assert u>1 and u*b==x
        g=F[-1]
        d=coefficient(n,y,z,u,F)
        assert d==expected and (u*g>L)==(depth>1) and (u<=n)==(b>n)
        assert (z>=b)==(u*z>L)
        assert d>=0 or (u*u<=n*U and b*b>n)
        if d<0 and u*g<=L:
            assert u*u<=n*L
        stats['cofactor_price_identity']+=1
        prices[i]=d
        if not d:
            continue
        w=prod(p for p,e in hit if p<=z for _ in range(e))
        if d>0:
            k='exterior' if b>n else 'smooth'
        elif h==3:
            k='triple'
            assert w*w<=n and d==-2
        else:
            k='two' if x==w*T[0]*T[1] else 'repeated'
        if w<=n:
            byword[w][k]+=1
        rows[k]+=1
        if depth>1:
            rows['diagonal']+=d
        if k not in examples:
            assert profile(x,bank)==hit
            p=F[0]
            for j in (L,x,U):
                assert j%(p*b)==j%b+b*((j//b)%p)
            examples[k]=dict(x=x,b=b,u=u,w=w,gpf_u=g,price=d,
                grid_at_b=grid(x,W,b),grid_at_w=grid(x,W,w),future=T,marks=hit,
                species=exact_species(hit),valuation_total=sum(e for _,e in hit))
            stats['paired_grid_and_shear']+=1
    credit=rows['two']+rows['repeated']+2*rows['triple']
    P=rows['exterior']
    smooth=rows['smooth']
    assert off['linear']>=off['exact_clear']>=P+rows['two']+rows['triple']+rows['repeated']
    off['upper_with_exact_smooth']=off['linear']+smooth
    off['exterior_oracle_with_exact_smooth']=P+smooth
    net=P+smooth-credit
    assert net==sum(prices)
    paired=sum(min(t['exterior'],t['two']+t['repeated']+2*t['triple']) for t in byword.values())
    return dict(y=y,z=z,prices=list(targets),eft_off=off,
        eft_on=dict(full_D=net,full_twice_floor=sum(twice),rows=rows,credit=credit,
                    matched_same_w=paired,addresses=examples),
        clips=clips(n,W,H,y,prices,twice,bank,targets,stats))


def main():
    table=json.loads((HERE/'gpf_center_receipt.json').read_text())['prices']
    prev={v['N']:v for v in json.loads((HERE/'long_future_receipt.json').read_text())['frames']}
    stats=Counter()
    bank=source_bank(max(SHELLS))
    stages=prefix_waves()
    for n in range(4,65):
        for z in {2,n//2,root_floor(n,2)}:
            transpose(n,1,z,bank,stats)
    frames=[]
    for n in SHELLS:
        W=max(w for w in stages if w<=n)
        raw=proper_flicker_rows(n,bank)
        cuts=defaultdict(dict)
        for a in ALPHAS:
            z=power_cutoff(n,a,200)
            for r in ROOTS:
                y=root_floor(n,r)
                k=str(a)+'_'+str(r)
                cuts[y,z][k]=table[k]['target']
        labels=[]
        for (y,z),targets in cuts.items():
            if n<=999:
                transpose(n,y,z,bank,stats)
            x=physical(n,W,raw,y,z,bank,targets,stats)
            labels.append(x)
            if '90_12' in targets:
                assert x['eft_on']['full_D']==prev[n]['net_total']
                stats['previous_D_check']+=1
        print(n,len(labels),labels[-1]['eft_on']['full_D'],labels[-1]['clips']['twice_floor_min'],flush=True)
        frames.append(dict(N=n,W=W,ruler=factorial_ruler(n),labels=labels))
        del raw
    out=dict(all_checks_ok=True,native_operator_receipts=stats,frames=frames)
    (HERE/'gpf_transfer_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
    print(stats)


if __name__=='__main__':
    main()
