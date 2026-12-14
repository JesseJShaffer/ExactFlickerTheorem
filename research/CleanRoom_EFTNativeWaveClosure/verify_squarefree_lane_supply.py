#!/usr/bin/env python3
"""Square-shell squarefree supply on every admissible translated lane."""
from collections import Counter
from math import prod
from functools import lru_cache
from pathlib import Path
import json

from probe_native_wave_turnover import profile, pulse, exact_species
from verify_all_lane_cofactor_capacity import source_bank
from verify_near_source_phase import factorial_ruler, root_floor
from verify_newton_prefix_transfer import grid

HERE = Path(__file__).resolve().parent


@lru_cache(maxsize=None)
def reciprocal(A, p):
    # A*v = p*m+1 followed by a single quadratic lift.
    v=next((p*m+1)//A for m in range(A) if pulse(A,p*m+1))
    w=(v*(2-A*v))%(p*p)
    assert pulse(p*p,A*w-1) and 0 < w < p*p
    return w


@lru_cache(maxsize=None)
def late_roots(N, A, rail):
    # Reverse the square clock. One root at most per cofactor in this shell.
    out=[]
    for d in range(rail or 6,A*A,6):
        lo=root_floor((N*N)//d,2)
        hi=root_floor((N*(N+2))//d,2)
        assert hi-lo in (0,1)
        if lo<hi and hi*hi*d%6==rail:
            x=hi*hi*d
            assert N*N < x <= N*(N+2) and x%6==rail
            out.append((x,d,hi))
    return out


def one_lane(N,A,r,bank,control,stats):
    Y=N//A
    J=2*Y
    t0=(N*N-r)//A+1
    x0=A*t0+r
    assert A%6==0 and A*A<=Y and 1<=r<=A
    assert N*N < x0 <= N*N+A and x0+(J-1)*A<=N*(N+2)
    head=[p for p in bank if pulse(p,A) and pulse(p,r)]
    live=[p for p in head if not pulse(p*p,A)]
    fixed=[p for p in head if pulse(p*p,A) and pulse(p*p,r)]
    if fixed or len(live)>1:
        stats['excluded_static_repeat' if fixed else 'excluded_multi']+=1
        return None
    early=set()
    if live:
        p=live[0]
        assert pulse(p,x0)
        j=next(j for j in range(p) if pulse(p*p,x0+A*j))
        early=set(range(j,J,p))
    assert len(early)<=Y
    middle=set()
    multiplicity=0
    for p in bank:
        if pulse(p,A):
            continue
        assert p>=5 and p%2
        D=p*p
        phase=(-x0*reciprocal(A,p))%D
        hits=range(phase,J,D)
        assert D*len(hits)<=J+D
        for i in hits:
            assert grid(x0+i*A,A,D)[2:]==[(x0+i*A)//D,0]
        multiplicity+=len(hits)
        middle.update(hits)
    assert len(middle)<=multiplicity and 4*multiplicity<=3*Y
    high=set()
    all_roots=set()
    for x,d,p in late_roots(N,A,r%6):
        i,rem=divmod(x-x0,A)
        if rem or not 0<=i<J:
            continue
        assert grid(x,A,p*p)[2:]==[d,0]
        all_roots.add(i)
        if p>Y and p*p%24==1:
            high.add(i)
    assert high<=all_roots and 6*len(all_roots)<=A*A
    stats["large_root_cover"]+=len(all_roots)
    bad=early|middle|high
    good=J-len(bad)
    assert 12*good>=15*Y-12*len(early)-2*A*A>=Y
    assert live or 12*good>=13*Y
    if not live:
        paired=Y-len({i//2 for i in bad})
        assert 12*paired>=Y
        stats['protected_lanes']+=1
        stats['paired_disjoint']+=paired
    stats.update(lanes=1,addresses=J,squarefree=good,anchor_hits=len(early),
                 middle_hits=len(middle),large_square_hits=len(high),overlaps=len(early)+len(middle)+len(high)-len(bad))
    if control:
        independent={i for i in range(J) if any(e>1 for p,e in profile(x0+A*i,control))}
        assert bad==independent
        stats['independent_profiles']+=J
    return dict(slot=r,head=head,unlocked=live,first=x0,start=t0,J=J,
                early=len(early),middle=len(middle),high=len(high),squarefree=good)


def shell(A,N,all_lanes,stats):
    Y=N//A
    bank=source_bank(2*(Y//2)+3)
    control=source_bank(N) if N<=1800 else ()
    choices=range(1,A+1) if all_lanes or A<=36 else sorted({r for r in (1,2,3,4,5,6,7,11,13,17,A-1,A) if r<=A})
    rows=[]
    for r in choices:
        t=one_lane(N,A,r,bank,control,stats)
        if t:
            rows.append(t)
    worst=min(rows,key=lambda z:z['squarefree'])
    W=A
    x=worst['first']
    # Finish the residual through its own square frontier.
    leftover=x
    fx=[]
    for p in bank:
        if pulse(p,leftover):
            e=0
            while pulse(p,leftover):
                e+=1
                leftover//=p
            fx.append((p,e))
    if leftover>1:
        if leftover<=Y*Y:
            fx.append((leftover,1))
        else:
            fx.extend(profile(leftover,source_bank(root_floor(leftover,2))))
    assert prod(prod([p]*e) for p,e in fx)==x
    worst.update(physical_grid=grid(x,W,fx[0][0]),prime_ex=fx,species=exact_species(fx))
    return dict(A=A,N=N,Y=Y,ruler=factorial_ruler(N),lanes=len(rows),
                min_q=worst,all_slots_visited=len(choices)==A)


def main():
    stats=Counter()
    frames=[]
    for A in (6,12,24,30,36,120,210):
        for off in (0,1,A-1):
            z=shell(A,A*A*A+off,A<=36,stats)
            print(A,z['N'],z['lanes'],z['min_q']['squarefree'],z['min_q']['J'],flush=True)
            frames.append(z)
    for A,N in ((6,20887),(30,117091),(30,510510)):
        frames.append(shell(A,N,False,stats))
    out=dict(all_checks_ok=True,native_operator_receipts=stats,frames=frames)
    (HERE/'squarefree_lane_supply_receipt.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
    print(stats)


if __name__=='__main__':
    main()
