#!/usr/bin/env python3
"""Physical fifth-root clear followed by single and short paired pulses."""
import json
from collections import Counter
from itertools import combinations
from math import isqrt,prod
from verify_all_lane_cofactor_capacity import prefix_waves,GENERATORS
from verify_near_source_phase import factorial_ruler
from verify_prime_shadow_balance import (SHELLS,anchor_for_shell,grid,source_bank,pulse,
    root_floor,proper_flicker_rows,profile,clipped,exact_species,HERE,profile_from_flicker)


def source_only(N,z,bank):
    # Generate eligible moduli before looking at destinations.
    L=N*N
    U=N*(N+2)
    head=[p for p in bank if p<=z]
    future=[p for p in bank if z<p<=N]
    def copies(d):
        return sum(all(not pulse(p,v) for p in head) for v in range(L//d+1,U//d+1))
    pos=copies(1)
    single=sum(copies(p) for p in future)
    short=sum(copies(a*b) for a,b in combinations(future,2) if a*b<=N)
    upper=sum(copies(a*b) for a,b in combinations(future,2) if a*b*b>L)
    fix=sum(copies(p*p*r) for p in future if p*p<=N for r in future if p*r<=N)
    return [pos,single,short,upper,fix]


def check(N,bank,stages):
    W=max(w for w in stages if w<=N)
    H=W*(N//W)
    ruler=list(factorial_ruler(N))
    if N>=512:
        assert (W,H)==anchor_for_shell(N)[:2]
    L=N*N
    U=N*(N+2)
    z=max(2,root_floor(U,5))
    assert (z==2 or prod([z]*5)<=U) and U<prod([z+1]*5) and prod([z+1]*3)>N
    rows=proper_flicker_rows(N,bank)
    counts=Counter()
    examples={}
    low=[]
    refined=[]
    truth=[]
    for x in range(L+1,U+1):
        S=rows.get(x,())
        if S and S[0]<=z:
            low.append(0)
            refined.append(0)
            truth.append(0)
            continue
        h=len(S)
        pairs=[a*b for a,b in combinations(S,2) if a*b<=N]
        g=1-h+len(pairs)
        assert g<=int(h==0) and h<=4
        assert g==clipped(S,N)
        second=[(a,b) for a,b in combinations(S,2) if a*b*b>L]
        value=g+len(second)
        assert value<=int(h==0)
        fix=[(p,r) for p in S if p*p<=N for r in S if p*r<=N and pulse(p*p*r,x)]
        assert len(fix)<=1 and value+len(fix)==int(h==0),(N,x,z,S,g,second,fix)
        if fix:
            p,r=fix[0]
            d=p*p*r
            assert grid(x,W,d)==[x//W,x%W,x//d,0]
            counts['cube' if p==r else 'mixed']+=1
            key='cube' if p==r else 'mixed'
            examples.setdefault(key,dict(x=x,S=S,p=p,r=r,d=d,grid=grid(x,W,d)))
        assert len(second)==sum(x<=a*b*b for a,b in combinations(S,2))
        for a,b in second:
            d=a*b
            v=x//d
            assert d>N and b==S[-1] and v<=b and z<v<(z+1)*(z+1)
            assert grid(x,W,d)==[x//W,x%W,v,0] and pulse(d,x)
            examples.setdefault('upper_'+str(h),dict(x=x,S=S,a=a,b=b,d=d,grid=grid(x,W,d),g=g,value=value))
        counts['upper']+=len(second)
        points=0
        if h:
            # The alternative decomposition of the lower bound has no empty-row test.
            full=profile_from_flicker(x,S)
            assert sum(e for p,e in full)<=4
            assert all(pulse(d,x) for d in pairs)
            if h==3 and prod(S)==x:
                points=2
                assert g==-2 and len(second)==2
            if h==4:
                assert prod(S)==x and len(pairs)==3
            key='h'+str(h)+'_e'+str(len(pairs))
            if key not in examples:
                d=pairs[0] if pairs else S[0]
                examples[key]=dict(x=x,labels=S,depths=full,d=d,grid=grid(x,W,d),
                    species=exact_species(full),score=g)
            if value<0:
                assert value==-1 and sum(e for p,e in full)==4 and h in (2,3)
                repeated=next(p for p,e in full if e>1)
                assert pulse(repeated*repeated,x) and repeated<(z+1)*(z+1)
                examples.setdefault('lost'+str(h),dict(x=x,depths=full,p=repeated,
                    grid=grid(x,W,repeated*repeated),value=value))
                counts['loss'+str(h)]+=1
        else:
            full=[(x,1)]
        if (x-L)%237==1:
            assert profile(x,bank)==full
            counts['independent']+=1
        assert g+points<=int(h==0)
        low.append(g)
        refined.append(value)
        truth.append(int(h==0))
        counts['clear']+=1
        counts['sources']+=h
        counts['pairs']+=len(pairs)
        counts['triples']+=int(bool(points))
        counts['base_score_'+str(g)]+=1
    assert counts['clear']-counts['sources']+counts['pairs']==sum(low)
    def slide(a,w):
        vals=[sum(a[:w])]
        for i in range(w,len(a)):
            vals.append(vals[-1]+a[i]-a[i-w])
        j=vals.index(min(vals))
        return dict(minimum=vals[j],shift=j,first=vals[0],width=w,
            phase_count=len(vals),nonpositive=sum(v<=0 for v in vals))
    start=W-(L%W)-1
    if start<0:
        start+=W
    # Every aligned, contained generated wave is a separate physical object.
    aligned=[sum(low[j:j+W]) for j in range(start,len(low)-W+1,W)]
    assert aligned
    sharpened=[sum(refined[j:j+W]) for j in range(start,len(low)-W+1,W)]
    for j in range(start,len(low)-W+1,W):
        on_coset=sum(refined[j+r] for r in stages[W])
        assert on_coset<=sum(truth[j:j+W])
        if all(p<=z for p in GENERATORS if pulse(p,W)):
            assert on_coset==sum(refined[j:j+W])
    if N<=512:
        check5=source_only(N,z,bank)
        assert check5==[counts['clear'],counts['sources'],counts['pairs'],counts['upper'],
                        counts['cube']+counts['mixed']]
    assert sum(refined)==sum(low)+counts['upper']
    assert sum(truth)-sum(refined)==counts['loss2']+counts['loss3']
    assert (sum(truth)-sum(refined))*z<=2*N+z*isqrt(N)
    return dict(N=N,z=z,W=W,H=H,ruler=ruler,counts=counts,examples=examples,
        refined_total=sum(refined),refined_frame=slide(refined,H),refined_wave=slide(refined,W),
        aligned_refined_min=min(sharpened),aligned_refined_max=max(sharpened),
        total=sum(low),primes=sum(truth),min_frame=slide(low,H),
        min_wave=slide(low,W),min_prime=slide(truth,H),
        aligned=dict(minimum=min(aligned),maximum=max(aligned),count=len(aligned),
            first_start=L+1+start,best_start=L+1+start+W*aligned.index(max(aligned))))


def main():
    ns=sorted({512,999,2310,5000,30030,100000,*SHELLS})
    bank=source_bank(max(ns))
    stats=Counter()
    frames=[]
    stages=prefix_waves()
    for n in range(2,512):
        check(n,bank,stages)
        stats['prefix_shells']+=1
        stats['prefix_rows']+=2*n
    for n in ns:
        f=check(n,bank,stages)
        print(n,f['z'],f['total'],f['primes'],f['refined_total'],f['refined_wave']['minimum'],
              f['refined_frame']['minimum'],f['counts']['loss2'],f['counts']['loss3'],flush=True)
        stats.update({k:f['counts'][k] for k in ('clear','sources','pairs','upper','independent','cube','mixed')})
        frames.append(f)
    (HERE/'fifth_frontier_receipt.json').write_text(json.dumps(dict(
        all_checks_ok=True,native_operator_receipts=stats,frames=frames),sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    main()
