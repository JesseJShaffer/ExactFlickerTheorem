#!/usr/bin/env python3
"""Construct the quintet correction from three sources, before reading any target rank."""
from bisect import bisect_right
from collections import Counter
from math import prod,isqrt
import json
from verify_cubic_edge_loss import (pulse,prefix_waves,source_bank,proper_flicker_rows,
    grid,profile_from_flicker,profile,root_floor,exact_species,factorial_ruler,HERE,slide)


def candidates(N,z,W,bank):
    L=N*N
    U=N*(N+2)
    cut=bisect_right(bank,z)
    m=Counter()
    found={}
    for i in range(cut,len(bank)):
        a=bank[i]
        if prod([a]*5)>=U:
            break
        for j in range(i+1,len(bank)):
            b=bank[j]
            if a*prod([b]*4)>=U:
                break
            for k in range(j+1,len(bank)):
                c=bank[k]
                D=a*b*c
                if D*(c+1)*(c+2)>U:
                    break
                assert D>N and prod([D]*5)<prod([N]*6)
                m['triple_axes']+=1
                # The first two-adic phase is applied at the actual cofactor.
                t=L//D+1
                u=t+int(pulse(2,t))
                assert u>0 and not pulse(2,u) and D*(u+2)>U
                if D*u>U or u<(c+1)*(c+2):
                    continue
                m['visible']+=1
                if any(pulse(p,u) for p in bank[1:cut]):
                    continue
                m['head_clear']+=1
                x=D*u
                assert u<=N and L<x<=U and grid(x,W,D)==[x//W,x%W,u,0]
                # The proper divisor here is any integer, with no prime test.
                lo=max(c,isqrt((a*u)//c))
                hi=isqrt(u-1)
                for d in range(lo+1,hi+1):
                    m['integer_reads']+=1
                    assert c<d and a*u<c*d*d and d*d<u
                    if pulse(d,u):
                        e=u//d
                        assert d<e and a*e<c*d and x==D*d*e
                        assert x not in found
                        assert grid(x,W,D*d)==[x//W,x%W,e,0]
                        m['recoveries']+=1
                        m['over_frontier']+=int(prod([D*d]*5)>prod([N]*6))
                        found[x]=[a,b,c,d,e]
    return found,m


def cover(N,values,rows,stages,bank):
    first=N*N+1
    top=(N+1)*(N+1)
    midpoint=N*(N+1)
    widths=[w for w in stages if w<=2*N]
    assert len(values)==2*N
    # The heart of the transfer is checked on both endpoints of every
    # clipped old tile. Both quotient maps are constant between them.
    total=0
    for W,B in zip(widths,widths[1:]):
        q=B//W
        assert q*W==B and q>1
        for y in range(0,N,W):
            end=min(y+W,N)-1
            old,k=divmod(y,W)
            new,j=divmod(old,q)
            assert k==0 and old==end//W and new==y//B==end//B
            assert (old+1)*W<=(new+1)*B<=2*N
            assert old*W-new*B==j*W
            assert (top-(old+1)*W)-(top-(new+1)*B)==(q-1-j)*W
            total+=2
    assert sum(values)>0
    x=first+next(j for j,v in enumerate(values) if v>0)
    assert x not in rows and profile(x,bank)==[(x,1)]
    side=x<=midpoint
    y=x-first if side else top-1-x
    path=[]
    for W in widths:
        i=y//W
        start=first+i*W if side else top-(i+1)*W
        t,phase=divmod(start,W)
        assert phase==(first if side else top)%W
        assert first<=start<=x<start+W<=top and t>0
        assert x%W in stages[W]
        if path:
            last=path[-1]
            assert start<=last['start'] and last['start']+last['W']<=start+W
            assert (last['start']-start)%last['W']==0
        path.append(dict(W=W,t=t,phase=phase,start=start,grid=grid(x,W,x)))
    return dict(x=x,left=side,score=sum(values),tiles_checked=total,path=path)


def check(N,bank,stages,ref,failed):
    z=max(2,root_floor(N,3))
    W=max(w for w in stages if w<=N)
    found,m=candidates(N,z,W,bank)
    # Only now generate actual profile sets independently.
    expected={}
    rows=proper_flicker_rows(N,bank)
    L=N*N
    recovered=[1]*(2*N)
    for x,S in rows.items():
        j=x-L-1
        recovered[j]=0
        if S[0]<=z:
            continue
        if len(S)==5:
            assert prod(S)==x
            a,b,c,d,e=S
            if a*e<c*d:
                expected[x]=S
        if len(S)>1:
            # A second independent quotient test for the uncorrected price.
            v=1-len(S)
            for i,a in enumerate(S):
                for b in S[i+1:]:
                    u=x//(a*b)
                    v+=int((a*b<=N and all(p*a*b>u or not pulse(p,u) for p in S)) or a*b*b>L)
            v+=int(x in found)
            assert v<=0
            recovered[j]=v
            if v:
                assert any(pulse(p*p,x) for p in S)
    assert expected==found
    addressed=[]
    for x,P in sorted(found.items()):
        assert profile(x,bank)==profile_from_flicker(x,P)==[(p,1) for p in P]
        K=prod(P[:3])
        d=P[3]
        addressed.append(dict(x=x,S=P,K=K,d=d,grid=grid(x,W,K),lift=grid(x,W,K*d)))
    t=L//W+1
    k=N//W
    start=t*W
    assert k>=1 and L<start and start+k*W<=L+2*N+1
    waves=[sum(recovered[(t+i)*W+r-L-1] for r in stages[W]) for i in range(k)]
    for i,g in enumerate(waves):
        assert g<=sum((t+i)*W+r not in rows for r in stages[W])
    m['aligned_runs']+=1
    m['aligned_waves']+=len(waves)
    m['positive_runs']+=int(sum(waves)>0)
    plan=cover(N,recovered,rows,stages,bank)
    m['positive_shells']+=1
    m['nested_tile_checks']+=plan['tiles_checked']
    if N not in ref:
        if sum(waves)<=0:
            failed.append(dict(N=N,t=t,W=W,start=start,waves=waves,plan=plan,
                factorizations=[[x,profile(x,bank)] for x in range(start,start+k*W)]))
        return m
    assert sum(recovered)==ref[N]['score']+len(found)
    vals=[sum(recovered[j+r] for r in stages[W]) for j in range(W-L%W-1,2*N-W+1,W)]
    return dict(N=N,z=z,W=W,ruler=list(factorial_ruler(N)),counts=m,addresses=addressed,
        score=sum(recovered),primes=2*N-len(rows),min_width=slide(recovered,W),aligned_min=min(vals),
        run=dict(phase=0,t=t,start=start,k=k,waves=waves,score=sum(waves)),placement=plan)


def main():
    raw=json.loads((HERE/'cubic_edge_loss_receipt.json').read_text())
    assert raw['all_checks_ok']
    ref={f['N']:f for f in raw['frames']}
    bank=source_bank(max(ref))
    stages=prefix_waves()
    stats=Counter()
    frames=[]
    failed=[]
    for n in range(2,512):
        stats.update(check(n,bank,stages,ref,failed))
        stats['prefix_shells']+=1
    for n in sorted(ref):
        f=check(n,bank,stages,ref,failed)
        stats.update(f['counts'])
        frames.append(f)
        print(n,f['counts'],f['score'],flush=True)
    unit=cover(1,[int(x%2 in stages[2] and profile(x,bank)==[(x,1)]) for x in range(2,4)],
               proper_flicker_rows(1,bank),stages,bank)
    (HERE/'triple_quotient_recovery_receipt.json').write_text(json.dumps(dict(
        all_checks_ok=True,native_operator_receipts=stats,frames=frames,
        base_wave=unit,failed_fixed_runs=failed),indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    main()
