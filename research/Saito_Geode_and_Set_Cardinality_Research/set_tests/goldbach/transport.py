"""Exact V13 shared-frame turnover as cardinalities of Boolean combinations of CRT sets."""
from argparse import ArgumentParser
from itertools import combinations
import json
from math import gcd, isqrt
from pathlib import Path
from quotas import ClearSet, Progression, Stats, is_prime, next_owners, prime_basis, reflected_clock


def domain(M,ell):
    return max(ell,M//ell+1),(2*M-3)//ell


def mixed_clear_set(frames, active, ell, sqrt_u, basis, stats):
    """An active endpoint is constrained to be rough through its full square horizon."""
    heads=[]
    for p in basis:
        blocked={0} if p<=sqrt_u else set()
        for i,M in enumerate(frames):
            cutoff=isqrt(M-1) if i in active else 3
            if p<=max(3,cutoff):
                clock=reflected_clock(2*M,ell,p)
                if clock==(1,0):
                    return ClearSet([(2,(0,1))],stats)
                if clock:
                    blocked.add(clock[1])
        if blocked:
            heads.append((p,tuple(sorted(blocked))))
    return ClearSet(heads,stats)


def simultaneous(frames,ell,a,b,basis,stats):
    if b<a:
        return 0
    # Every point is in every frame's reciprocal window. At its far end a
    # small prime seed may divide itself. There is at most one such address.
    h=[isqrt(M-1) for M in frames]
    edge=min([b]+[(2*M-z-1)//ell for M,z in zip(frames,h)])
    edge=max(a-1,edge)
    if b-edge>1:
        raise ValueError('Small-seed boundary exceeds a single address on these rows.')
    seed=0
    if edge<b:
        seed=int(is_prime(b) and all(gcd(2*M-ell*b,6)==1 and not is_prime(2*M-ell*b)
                                    for M in frames))
    if edge<a:
        return seed
    carrier=Progression(a,1,edge)
    indices=tuple(range(len(frames)))
    total=0
    for order in range(len(frames)+1):
        for active in combinations(indices,order):
            clear=mixed_clear_set(frames,active,ell,isqrt(b),basis,stats)
            if clear.empty and order==0:
                return seed
            total+=(-1 if order%2 else 1)*clear.cardinality(carrier)
    return total+seed


def evaluate_transport(M,ell):
    if not is_prime(ell) or ell<=isqrt(M):
        raise ValueError('The prime row owner must be eligible in both adjacent frames.')
    a0,b0=domain(M,ell)
    a1,b1=domain(M+1,ell)
    a,b=max(a0,a1),min(b0,b1)
    basis=prime_basis(max(3,isqrt(M),isqrt(max(b0,b1,0))))
    stats=Stats()
    old=simultaneous([M],ell,a,b,basis,stats)
    new=simultaneous([M+1],ell,a,b,basis,stats)
    phase_excluded=M%3==1 and ell>3 and a>3
    retained=0 if phase_excluded else simultaneous([M,M+1],ell,a,b,basis,stats)
    outside_old=sum(simultaneous([M],ell,u,v,basis,stats) for u,v in
                    ((a0,min(b0,a-1)),(max(a0,b+1),b0))) if a<=b else simultaneous([M],ell,a0,b0,basis,stats)
    outside_new=sum(simultaneous([M+1],ell,u,v,basis,stats) for u,v in
                    ((a1,min(b1,a-1)),(max(a1,b+1),b1))) if a<=b else simultaneous([M+1],ell,a1,b1,basis,stats)
    return {'M':M,'ell':ell,'common':[a,b],'common_old':old,'common_new':new,
            'retained':retained,'released':old-retained,'entered':new-retained,
            'old_only':outside_old,'new_only':outside_new,'phase_excluded':phase_excluded,
            'cardinality_nodes':stats.cardinality_nodes}


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--midpoint',action='append',type=int,required=True)
    parser.add_argument('--owners',type=int,default=3)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    rows=[evaluate_transport(M,ell) for M in args.midpoint for ell in next_owners(M,args.owners)]
    data=json.dumps({'rows':rows},indent=2)+'\n'
    if args.output:
        args.output.write_text(data)
    else:
        print(data,end='')


if __name__=='__main__':
    main()
