#!/usr/bin/env python3
"""Physical check of the two marked factors on the complete signed carrier."""
import json
from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from math import comb,factorial,prod
from verify_interior_selection import (HERE,grid,source_bank,proper_flicker_rows,
    prefix_waves,pulse,exact_species,profile_from_flicker,profile,factorial_ruler,
    root_floor,shift_counts,log_ratio,SCALE,signed_divisors)
from verify_inside_blocks import kernel,panels,DEN
from verify_prime_source_phase import power_cutoff
from verify_interior_even import adversarial

WEIGHTS=[kernel(J,19) for J in (3,7)]
FAC=factorial(20)

@lru_cache(maxsize=None)
def splits(k):
    # Each split is visited once. Sum both orientations of the marked factors.
    allbits=(1<<k)-1
    cuts=[]
    for A in range(1,allbits):
        rem=allbits^A
        C=(rem-1)&rem
        while C>A:
            i,j=A.bit_count(),C.bit_count()
            coeff=[w[i][j]+w[j][i] for w in WEIGHTS]
            c,d=[int(FAC*v) for v in coeff]
            assert c==FAC*coeff[0] and d==FAC*coeff[1]
            e=0
            if i+j<=4:
                e=int(15*coeff[0])
                assert e==15*coeff[0]==15*coeff[1]
            cuts.append((A,C,rem^C,c,d,e))
            C=(C-1)&rem
    assert 2*len(cuts)==prod([3]*k)-3*prod([2]*k)+3
    return cuts

def bin_read(n):
    # Right endpoints included. No floating logarithm chooses a box.
    steps=[1]
    for _ in range(DEN):
        steps.append(n*steps[-1])
    @lru_cache(maxsize=None)
    def index(d):
        v=d
        for _ in range(3):
            v*=v
        for _ in range(3):
            z=v*v
            v=z*z*v
        assert DEN==1000
        i=bisect_left(steps,v)-1
        assert steps[i]<v<=steps[i+1]
        return i
    return index

def marked(n,src,idx,cells,stats,ray):
    small,big,cap=ray
    ds=[1]
    for p in src:
        ds.extend([p*d for d in ds])
    a=b=part=thin=0
    for A,C,B,c,d,e in splits(len(src)):
        if ds[A]<=n and ds[C]<=n and ds[B]<=n:
            a+=c
            b+=d
            X,Y=ds[A],ds[C]
            if X<Y:
                X,Y=Y,X
            if small<Y<=big and X<=cap:
                assert X*Y>n and (A if ds[A]==Y else C).bit_count()==1
                thin+=d
                stats['thin_placements']+=1
            if e:
                key=idx(X),idx(Y)
                if key in cells:
                    assert Y>big
                    part+=e
                    stats['physical_selected_splits']+=1
    assert a%FAC==b%FAC==0
    return a//FAC,b//FAC,part,thin

def quotient_check(n,bank,idx,cells,y):
    # Independent column order. Generate the ranks of each marked factor
    # from trial profiles and scan the entire unrestricted third interval.
    fs={}
    for a in range(2,n+1):
        f=profile(a,bank)
        if f[0][0]>y and all(e==1 for p,e in f) and len(f)<4:
            fs[a]=len(f)
    v=0
    for a,i in fs.items():
        for c,j in fs.items():
            if c>=a or i+j>4 or a*c<=n or (idx(a),idx(c)) not in cells:
                continue
            M=a*c
            for b in range(n*n//M+1,(n*n+2*n)//M+1):
                x=M*b
                assert b<=n and pulse(M,x)
                pf=profile(x,bank)
                if pf[0][0]>y and all(e==1 for p,e in pf):
                    v+={(1,1):10,(1,2):-5,(2,1):-5,(1,3):1,(3,1):1,(2,2):4}[i,j]
    return v

def shell(n,bank,wheels,cells,stats):
    L=n*n
    W=max(w for w in wheels if w<=n)
    assert W<=n<W*next(p for p in bank if not pulse(p,W))
    H=W*(n//W)
    k,F,m=factorial_ruler(n)
    assert F+m==n
    ll,lh=log_ratio(F,1)
    gl,gh=log_ratio(n,F)
    lo,hi=ll+gl,lh+gh
    y=root_floor(n,19)
    w,axes=shift_counts(n,k,H)
    cum=[0]+list(accumulate(w))
    den=H*cum[-1]
    def price(v,d=1):
        return [min(v*lo,v*hi)//(d*den),-(-max(v*lo,v*hi)//(d*den))]
    idx=bin_read(n)
    signals=[0]*(2*n)
    removed=[0]*(2*n)
    hist=Counter()
    by=Counter()
    selected=Counter()
    examples={}
    rep=Counter()
    whole=0
    ray=(power_cutoff(n,53,DEN),root_floor(n,10),power_cutoff(n,999,DEN))
    thin=Counter()
    rows=proper_flicker_rows(n,bank)
    for x,src in rows.items():
        if src[0]<=y:
            continue
        d=prod(src)
        pf=profile_from_flicker(x,src)
        stats['profiles']+=1
        if d!=x:
            repeated=False
            rad=1
            for p,e in pf:
                cb=min(e%2,e//2)
                lin=e%2-cb
                sq=e//2-cb
                assert e==lin+2*sq+3*cb
                rad*=p
                repeated|=e>1
                if cb and p*p>n:
                    assert x//p//p<=n and d<=n
                    rep['large_cube_anchor']+=1
                    if 'cube' not in examples:
                        examples['cube']=dict(x=x,profile=pf,grid=grid(x,W,p),p=p,
                            registers=[lin,sq,cb],species=exact_species(pf),proper_product=d)
            assert d<=rad and (x//rad<=n or rad<=n)
            if not repeated:
                assert d<=n
                rep['exterior_squarefree']+=1
                continue
            ev=sum(t for _,t in signed_divisors(src,n))
            if d<=n:
                assert ev==0
                rep['removed']+=1
            else:
                assert d==rad
                rep['retained']+=1
                rep['nonzero']+=int(ev!=0)
                rep['net_shadow']+=ev
            continue
        h=len(src)
        assert h>=3 and all(e==1 for _,e in pf)
        score=-sum(t for _,t in signed_divisors(src,n))
        v35,v,part,tiny=marked(n,src,idx,cells,stats,ray)
        assert score==0 or h%2
        assert (v35,v)==(score*int(h<6),score*int(h<14))
        stats['checked_rows']+=1
        label=str(h)
        t=x-L-1
        mass=cum[min(len(w),t+1)]-cum[max(0,t-H+1)]
        signals[t]=v
        if h%2:
            q,r=src[0],src[-1]
            if q*r>n:
                assert score==2
            if h<=5:
                debit=sum(p*r<=n for p in src[:-1])
                triangle=sum(src[i]*src[j]*r<=n for i in range(h-1) for j in range(i))
                assert triangle<=1 and 2*(1-debit+triangle)==score
                assert (score>0)==(q*r>n)
                stats['least_greatest_rows']+=1
        if h==3:
            assert score==2
        if h==5:
            a3=sum(src[i]*src[j]*src[l]<=n for i in range(5)
                  for j in range(i) for l in range(j))
            assert 0<=a3<=4 and score==2*(a3-3)
            label+='_'+str(a3)
            if a3==4:
                removed[t]=v
        hist[label]+=1
        by[label]+=mass*v
        selected[label]+=mass*part
        thin[label]+=mass*tiny
        whole+=part
        if label not in examples or (part and not examples[label]['part_15']):
            p=src[0]
            assert profile(x,bank)==pf and pulse(p,x)
            examples[label]=dict(x=x,p=p,grid=grid(x,W,p),profile=pf,
                species=exact_species(pf),score=v,part_15=part)
    if n<=999:
        assert quotient_check(n,bank,idx,cells,y)==whole
        stats['independent_quotient_sums']+=1
    net=sum(by.values())
    low=sum(v for lab,v in by.items() if lab=='3' or lab.startswith('5_'))
    cost=by['5_4']
    part=sum(selected.values())
    smallsum=sum(thin.values())
    both=part*(FAC//15)+smallsum
    assert FAC%15==0
    v=sum(signals[:H])
    d=sum(removed[:H])
    least=v
    off=v-d
    sv=sd=win=wonoff=0
    for i,c in enumerate(w):
        if i:
            v+=signals[H+i-1]-signals[i-1]
            d+=removed[H+i-1]-removed[i-1]
        sv+=c*v
        sd+=c*d
        least=min(v,least)
        off=min(v-d,off)
        win+=int(v*lo*1000000>3435*SCALE*H)
        wonoff+=int((v-d)*lo*1000000>3435*SCALE*H)
    assert (sv,sd)==(net,cost)
    stats['shifts']+=len(w)
    return dict(N=n,W=W,H=H,y=y,axes=axes,factorial=[k,F,m],shifts=len(w),
        EFT_ON=dict(Y=price(net),Y35=price(low),wins=win,minimum=least),
        EFT_OFF=dict(Y=price(net-cost),Y35=price(low-cost),wins=wonoff,minimum=off),
        partial=price(part,15),thin=price(smallsum,FAC),thin_cuts=ray,
        combined=price(both,FAC),residual=price(FAC*net-both,FAC),
        thin_by_rank={key:price(v,FAC) for key,v in thin.items()},
        signed={key:price(v) for key,v in by.items()},
        part_by_rank={key:price(v,15) for key,v in selected.items()},
        rows=hist,examples=examples,repeat=rep)

def tall(stats):
    out=[]
    for row in adversarial(Counter()):
        j=row['j']
        i=row['stretch']
        signs=[]
        for J,w in zip((3,7),WEIGHTS):
            v=0
            for h in range(3):
                for a in range(2*j+1):
                    for c in range(2*j+1-a):
                        dims=(a,c,2*j-a-c)
                        if all(b<=(j-i-1 if u==h else j+i) for u,b in enumerate(dims)):
                            v+=comb(2*j,a)*comb(2*j-a,c)*w[a+int(h==0)][c+int(h==1)]
            assert v==-row['score']*int(2*j+1<2*J)
            signs.append(int(v))
        out.append([row['N'],2*j+1,row['score'],*signs])
    stats['constructed']=len(out)
    return out

def main():
    cases=(6,30,91,210,512,999,2310,20887,117091,510510,531441)
    bank=source_bank(max(cases))
    wheels=prefix_waves()
    cells,_=panels(19,1)
    stats=Counter()
    result=[]
    for n in cases:
        row=shell(n,bank,wheels,cells,stats)
        print(n,row['EFT_ON']['Y'][0],row['EFT_OFF']['Y'][0],row['partial'][0],flush=True)
        result.append(row)
    out=dict(all_checks_ok=True,shells=result,tall=tall(stats),unit=SCALE,
        native_operator_receipts=stats,
        operator_map=dict(placement='proper_flicker_rows -> profile_from_flicker -> grid',
            lean=['full_fold_proper_support','sharpFrontierSources','pooled_head_endpoints',
                  'interior_upper_split','fullShadowLow','pooled_frame_floor','inside_early_exact','inside_rank_projection'],
            control='Signed subset products, independent rank-three counts, quotient orientation and all shifts.',
            paired='Same physical shifts and factorial weights. OFF suppresses the positive five-source A3=4 term.',
            scale='Scale by ln(N) divided by H, with directed integer ticks.'))
    (HERE/'inside_triples_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':
    main()
