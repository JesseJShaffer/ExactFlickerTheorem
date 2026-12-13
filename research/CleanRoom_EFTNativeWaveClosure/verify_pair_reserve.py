#!/usr/bin/env python3
"""Signed first-owner credits on the actual Flicker grid, with integer support checks."""
from bisect import bisect_right, bisect_left
from collections import Counter
from itertools import combinations
from math import prod
import json
from verify_euler_head import (SHELLS, HERE, SCALE, R, TICK, source_bank, prefix_waves, grid,
    proper_flicker_rows, pulse, factorial_ruler, root_floor, power_cutoff, profile,
    profile_from_flicker, exact_species, envelope, slide, analytic_receipt)

B = 600
PARAMS = ((240,10),(270,8),(270,10),(270,12))


def support(i,j,L):
    # i/B upper exponent of the modulus. j/B upper exponent of the clear flag.
    if i>=B:
        return 0
    k = min(10*R,(R*(3*B-2*i)-1)//(4*j))
    assert 4*j*k < R*(3*B-2*i)
    if k<2*R:
        return 0
    return max(0, SCALE*(TICK*k-R*L[k])//(TICK*k))


def directed(a,r,L,stats):
    # Lower bounds via two independent oriented triangles. No prime counts here.
    b=B//r
    assert r*b==B
    pairs=marked=0
    bands=[]
    for i in range(2*a+1,B):
        # lower for the density integral over the triangle strip, a/B below both labels
        u=i-2*a
        mass=SCALE*(2*u-1)//(i*i)
        pa=mass*support(i,b,L)//SCALE
        pairs+=pa
        mt=0
        for j in range(b+1,B//8+1):
            if i+j>=B:
                break
            # dp/p at least 1/j and relative clear density tends to b/j
            t=(mass*support(i+j,j,L)*b)//(SCALE*j*j)
            mt+=t
            stats['triple_boxes']+=1
            stats['positive_triple_boxes']+=int(t>0)
        marked+=mt
        bands.append([i,pa,mt])
        stats['pair_boxes']+=1
    assert pairs>=marked
    return dict(a=a,r=r,pair_ticks=pairs,marked_ticks=marked,
                joint_credit=pairs//2,medium_only=marked//2,bands=bands)


def finite_laws(stats):
    # Exhaust all edge subsets and possible subsets retained by a medium owner.
    for h in range(5):
        e=h*(h-1)//2
        for mask in range(1<<e):
            c=mask.bit_count()
            assert c<=2*max(0,h-1)
            assert (2*(1-h)+c>0)==(h==0)
            for sub in range(1<<e):
                if sub & mask == sub:
                    assert sub.bit_count()<=c
                    stats['nested_masks']+=1
            stats['edge_sets']+=1
    assert 6==2*(4-1)


def frame(n,bank,stages,stats,bounds):
    W=max(w for w in stages if w<=n)
    H=W*(n//W)
    L=n*n
    U=L+2*n
    rows=proper_flicker_rows(n,bank)
    # Upper bin endpoints on the integer scale, no rounding of logarithms.
    knots=[1]
    for i in range(B):
        knots.append(knots[-1]*n)
    assert knots[-1]==prod([n]*B)
    def cutindex(x):
        k=bisect_left(knots,prod([x]*B))
        assert 1<=k<=B
        return k
    labels={}
    for a,r in PARAMS:
        y=root_floor(n,r)
        z=root_floor(U,5) if a==240 else power_cutoff(n,9,20)
        q=bank[bisect_right(bank,z)]
        assert q>z>y and prod([q]*5)>U
        # First owner is retained as an independent column in this order of summation.
        costs=Counter()
        cases={}
        triples=Counter()
        short=Counter()
        gains=[0]*(2*n)
        signed=[0]*(2*n)
        lower=[2]*(2*n)
        for x,S in rows.items():
            if S[0]<=y:
                lower[x-L-1]=0
                continue
            T=S[bisect_right(S,z):]
            h=len(T)
            assert h<=4
            edges=[(d,e) for d,e in combinations(T,2) if d*e<=n]
            c=len(edges)
            assert c<=2*max(0,h-1)
            assert all(d*e*d*e*q>U for d,e in edges)
            p=S[0]
            med=p<=z
            pos=int(med and not h)
            credit=max(0,h-1) if med else 0
            term=0 if med else c
            base=1-h
            old=0 if med else base+c
            assert old==base-pos+credit+term
            costs['E']+=pos
            costs['R']+=credit
            costs['P']+=term
            costs['A']+=c
            costs['V_zero_pairs']+=int(med and not c)*credit
            if med and h==2 and x==p*prod(T):
                assert c==0 and credit==1
                costs['pure_triprimes']+=1
            assert 2*old==2*base-2*pos+c+(2*(credit+term)-c)
            assert (2*base+c>0)==(h==0)
            signed[x-L-1]=pos-(credit if c==0 else 0)
            lower[x-L-1]=2*(base-signed[x-L-1])+c
            assert lower[x-L-1]<=2*old<=0
            assert 2*(credit+term)>=c
            stats['cleared_composite_rows']+=1
            if not c:
                continue
            short[x]=c
            gains[x-L-1]=c
            if not med:
                continue
            for d,e in edges:
                M=p*d*e
                if M>n:
                    continue
                v=x//M
                assert n<v and M*v==x
                assert not any(pulse(t,v) for t in bank[:bisect_left(bank,p)])
                if not pulse(p,v):
                    triples[x]+=1
                    if 'first' not in cases:
                        f=profile_from_flicker(x,S)
                        assert profile(x,bank)==f
                        cases['first']=dict(x=x,p=p,d=d,e=e,M=M,v=v,grid=grid(x,W,M),
                            owner_grid=grid(x,W,p),profiles=f,species=exact_species(f),h=h,edges=edges)
            assert triples[x]<=2*credit
        # Rebuild both counts in the opposite direction from the support, including
        # p to its full depth in the skipped bank, and strict cutoff tests.
        direct=Counter()
        mdir=Counter()
        used=Counter()
        future=bank[bisect_right(bank,z):bisect_right(bank,n//q)]
        for k,d in enumerate(future):
            if d*d>=n:
                break
            for e in future[k+1:bisect_right(future,n//d)]:
                m=d*e
                assert q<=d<e and m<=n
                i=cutindex(m)
                for v in range(1+L//m,U//m+1):
                    if all(not pulse(t,v) for t in bank[:bisect_right(bank,y)]):
                        direct[m*v]+=1
                for p in bank[bisect_right(bank,y):bisect_right(bank,min(z,n//m))]:
                    j=cutindex(p)
                    assert j>B//r
                    M=p*m
                    for X in (L,U):
                        assert X%M==X%m+m*((X//m)%p)
                    for v in range(1+L//M,U//M+1):
                        if any(pulse(t,v) for t in bank[:bisect_right(bank,p)]):
                            continue
                        x=M*v
                        assert pulse(M,x) and rows[x][0]==p and grid(x,W,M)==[x//W,x%W,v,0]
                        mdir[x]+=1
                        if j<=B//8 and i+j<B:
                            upper=power_cutoff(n,j,B)
                            if all(not pulse(t,v) for t in bank[:bisect_right(bank,upper)]):
                                used[x]+=1
                                if 'boxed' not in cases:
                                    cases['boxed']=dict(x=x,p=p,d=d,e=e,i=i,j=j,upper=upper,
                                       M=M,grid=grid(x,W,M),profiles=profile(x,bank))
        assert direct==short and mdir==triples
        assert all(c<=triples[x] for x,c in used.items())
        costs['B_all']=sum(triples.values())
        costs['B_boxed']=sum(used.values())
        assert costs['B_all']<=costs['A']<=2*(costs['R']+costs['P']-costs['V_zero_pairs'])
        assert costs['B_all']<=2*(costs['R']-costs['V_zero_pairs'])
        stats['pair_column_reads']+=sum(direct.values())
        stats['triple_column_reads']+=sum(mdir.values())
        stats['boxed_reads']+=sum(used.values())
        stats['shifted_clips']+=2*n-H+1
        head=bank[:bisect_right(bank,y)]
        num=prod(t-1 for t in head)
        den=prod(head)
        bound=bounds[a,r]
        span=sum(signed[:H])
        assert sum(signed)==costs['E']-costs['V_zero_pairs']
        best=worst=span
        best_at=0
        passing=0
        for start in range(2*n-H+1):
            if start:
                span+=signed[start+H-1]-signed[start-1]
            if span<best:
                best,best_at=span,start
            worst=max(worst,span)
            passing+=int(span*den*SCALE<bound*H*num)
        assert sum(signed[best_at:best_at+H])==best
        diagnostics=dict(rho=[num,den],threshold_ticks=bound,full_net=sum(signed),
            best_net=best,best_at=best_at,worst_net=worst,passing=passing,
            tested=2*n-H+1,min_twice_lower=slide(lower,H),twice_lower=sum(lower))
        labels[str(a)+'_'+str(r)]=dict(y=y,z=z,q=q,totals=costs,examples=cases,
            min_pairs=slide(gains,H),comparison=diagnostics)
    return dict(N=n,W=W,H=H,ruler=factorial_ruler(n),windows=labels)


def next_head(n,bank,stages,bound,stats):
    # Both y=2 and y=3 on identical physical addresses, before selecting the actual ruler.
    y=root_floor(n,12)
    assert y in (2,3)
    W=max(w for w in stages if w<=n)
    H=W*(n//W)
    L=n*n
    z=power_cutoff(n,9,20)
    q=bank[bisect_right(bank,z)]
    assert prod([q]*5)>n*(n+2)
    levels={j:([0]*(2*n),[2]*(2*n)) for j in (2,3)}
    first=Counter()
    rows=proper_flicker_rows(n,bank)
    for x,S in rows.items():
        p=S[0]
        T=S[bisect_right(S,z):]
        h=len(T)
        assert h<=4
        c=sum(a*b<=n for a,b in combinations(T,2))
        assert c<=2*max(h-1,0)
        debit=(1-h) if p<=z and c==0 else 0
        i=x-L-1
        for j,(net,price) in levels.items():
            net[i]=debit if j<p else 0
            price[i]=2*(1-h-net[i])+c if j<p else 0
            assert price[i]<=0
        if p==3:
            first[debit]+=1
            assert grid(x,W,3)==[x//W,x%W,x//3,0]
        assert levels[2][0][i]-levels[3][0][i]==int(p==3)*debit
    check=Counter()
    for v in range(1+L//3,n*(n+2)//3+1):
        if pulse(2,v):
            continue
        s=rows[3*v]
        assert s[0]==3
        labels=[a for a in s if a>z and pulse(a,v)]
        check[0 if len(labels)>=2 and labels[0]*labels[1]<=n else 1-len(labels)]+=1
    assert first==check
    both={}
    for j,(net,price) in levels.items():
        # For these two heads the reciprocal densities are exactly 1/2 and 1/3.
        period=prod(bank[:bisect_right(bank,j)])
        assert sum(all(not pulse(p,x) for p in bank[:bisect_right(bank,j)])
                   for x in range(1,period+1))*j==period
        v=sum(net[:H])
        worst=best=v
        passes=0
        for i in range(2*n-H+1):
            if i:
                v+=net[i+H-1]-net[i-1]
            worst=max(v,worst)
            best=min(v,best)
            passes+=int(v*SCALE*j<bound*H)
        both[j]=dict(full=sum(net),best=best,worst=worst,passing=passes,twice_min=slide(price,H))
    assert both[2]['full']-both[3]['full']==sum(d*k for d,k in check.items())
    stats['rung_first_owner_checks']+=sum(first.values())
    stats['rung_actual_shifts']+=2*n-H+1
    return dict(N=n,W=W,H=H,z=z,q=q,y=y,ruler=factorial_ruler(n),tested=2*n-H+1,
                both=both,three_only=first)


def main():
    stats=Counter()
    finite_laws(stats)
    _,L,_=envelope(stats)
    estimates=[directed(a,r,L,stats) for a,r in PARAMS]
    curves=analytic_receipt(Counter())
    bounds={}
    for e in estimates:
        a,r=e['a'],e['r']
        old=next(c['lower'] for c in curves['estimates'] if c['alpha'][0]==5*a and c['root']==r)
        bounds[a,r]=old+e['joint_credit']
    turn=prod([3]*12)
    bank=source_bank(max(max(SHELLS),turn+1))
    stages=prefix_waves()
    frames=[frame(n,bank,stages,stats,bounds) for n in sorted(set(SHELLS+(538,)))]
    extra=[next_head(n,bank,stages,bounds[270,12],stats) for n in (turn-1,turn,turn+1)]
    assert stats['boxed_reads']>0 and stats['triple_column_reads']>0
    data=dict(native_operator_receipts=stats,all_checks_ok=True,scale=SCALE,
              exponent_grid=B,lower=estimates,frames=frames,rung_checks=extra)
    (HERE/'pair_reserve_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=1)+'\n')
    print(stats)
    for e in estimates:
        print({k:v for k,v in e.items() if k!='bands'})
    print(frames[-1])


if __name__=='__main__':
    main()
