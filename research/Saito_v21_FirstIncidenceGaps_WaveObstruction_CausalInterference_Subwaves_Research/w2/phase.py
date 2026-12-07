"""Translation-free native open-slot and disjoint-owner capacities."""
from bisect import bisect_left
from functools import lru_cache
from math import gcd,isqrt
WHEELS=(6,30,210,2310,30030)

def primes(n):
    return tuple(p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1)))

ROOTS=primes(1300)
assert len(ROOTS)>200

@lru_cache(None)
def carrier(w):
    unit=[int(gcd(r,w)==1) for r in range(w)]
    a=[0]
    for bit in unit*((541+w-1)//w+2): a.append(a[-1]+bit)
    return unit,a,tuple(i for i,x in enumerate(unit) if x)

@lru_cache(None)
def maxslots(w,span):
    u,pref,rr=carrier(w)
    return max(pref[r+span]-pref[r] for r in range(w))

@lru_cache(None)
def rough_cof(q,count):
    small=[p for p in ROOTS if p<q]
    found=[]; z=q
    while len(found)<count:
        if all(z%p for p in small if p*p<=z):
            # A proper factor below q is detected by a factor through sqrt(z),
            # unless z itself is prime below q; z>=q by construction.
            found.append(z)
        z+=2
    return found

def early_limit(head,g):
    # Small left primes in the anchor need not be unit starts.
    # Exclude them only with an interior source prime witness.
    return [p for p,nxt in zip(ROOTS,ROOTS[1:])
            if p<=head and p%2 and nxt>=p+g]

def floor_row(w,g):
    unit,prefix,res=carrier(w)
    head=max(p for p in ROOTS if w%p==0); qnext=next(p for p in ROOTS if p>head)
    opens=[prefix[r+g]-prefix[r+1] for r in res]
    low=min(opens)
    admiss=[(r,o) for r,o in zip(res,opens) if unit[(r+g)%w]]
    u=min(o for r,o in admiss)
    entrants=[q for q in ROOTS if q>head][:max(1,u)]
    # The interior odd addresses span g-4 between the first and last for g>=4.
    # For a single owner q, its occupied odd rough cofactors fit in a common
    # interval of length floor((g-4)/q)+1. The next onset is q times the
    # next odd cofactor with no smaller divisor.
    limits=[]; onsets=[]
    for q in entrants:
        cap=maxslots(w,(g-4)//q+1) if g>=4 else 0
        active=rough_cof(q,cap)
        onsets.extend(q*z for z in active)
        limits.append((q,cap))
    onsets.sort()
    incidence_cut=onsets[u-1] if u else 0
    # Include the squares from later roots if they are active earlier than the
    # selected u-th onset. The u first owners already supply u square onsets,
    # thus q beyond this prefix cannot contribute below the cut.
    assert not u or incidence_cut<=entrants[-1]**2
    short=bool(u and g<2*qnext)
    antitone=max((q*(entrants[-1]+2*(u-i-1)) for i,q in enumerate(entrants)),default=0) if short else 0
    assert not short or antitone==entrants[-1]**2==incidence_cut
    tiny=early_limit(head,g); lower=max(head+1,incidence_cut+2-g,3)
    # An actual unit start may have MORE than u open entries. Price its exact
    # phase-dependent demand at the same sorted onset schedule.
    hi_u=max(o for _,o in admiss)
    if hi_u>u:
        for q in (q for q in ROOTS if q>entrants[-1]):
            # Need enough roots for the largest demand.
            if q> [p for p in ROOTS if p>head][hi_u-1]:break
            cap=maxslots(w,(g-4)//q+1) if g>=4 else 0
            onsets.extend(q*z for z in rough_cof(q,cap))
        onsets.sort()
    def next_left(r,o):
        f=max(head+1,3,(onsets[o-1]+2-g if o else 0))
        return f+(r-f)%w
    best=min(next_left(r,o) for r,o in admiss)
    sound=min([best]+tiny)
    first=next(r for r,o in admiss if next_left(r,o)==best)
    phase_min=next(r for r,o in zip(res,opens) if o==low)
    onset=incidence_cut
    activation=[sum(q**e<=onset for q in entrants) for e in (2,3,5)]
    return dict(W=w,U=low,min_endpoint_admissible=u,argmin_left=phase_min,
        min_endpoint_phase=next(r for r,o in admiss if o==u),
        minimizing_phase_count=sum(o==low for o in opens),
        q_next=qnext,short_cell=int(short),antitone_min_upper=antitone,
        square_only=max(3,qnext*qnext+2-g) if u else 3,
        capacity_onset=onset,necessary_left=lower,phase_lift=best,
        winning_phase=first,exceptional_starts=tiny,L_min_det=sound,
        active_depth_2_3_5=activation,
        future_capacity=sum(cap for q,cap in limits if q*q<=onset))
