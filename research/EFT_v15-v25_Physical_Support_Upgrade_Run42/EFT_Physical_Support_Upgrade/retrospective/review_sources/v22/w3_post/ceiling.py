"""Finite #118 producer using early disjoint loss and late per-source upper debits."""
from math import gcd,isqrt
from independent import independent_flags

def price(lo,hi,W,head):
    n=isqrt(hi+2);f=independent_flags(n)
    qs=[2*i+1 for i,bit in enumerate(f) if bit and 2*i+1>head]
    # Only structural cardinal locations and prime sources through square cutoff enter.
    seats={x for x in range(lo+(5-lo)%6,hi+1,6) if gcd(x,W)==gcd(x+2,W)==1}
    hits=[]
    for q in qs:
        owners=set()
        for offset in [0,2]:
            start=max(q*q,lo+offset)
            y=start+(-start)%q
            owners.update(v-offset for v in range(y,hi+offset+1,q) if v-offset in seats)
        hits.append(owners)
    used=set();trajectory=[]
    for i in range(len(qs)+1):
        later=sum(len(group-used) for group in hits[i:])
        bound=len(used)+later
        trajectory.append(dict(earliest_sources_used=i,early_head=(qs[i-1] if i else head),
                             early_disjoint_loss=len(used),later_source_debit=later,
                             failed_upper=bound,margin=len(seats)-bound))
        if bound<len(seats) or i==len(qs):break
        used.update(hits[i])
    return dict(evidence_class='POST_OPENING_DERIVED_SOURCE_BOUND',source_count=len(qs),seat_count=len(seats),
                raw_debit=trajectory[0]['failed_upper'],first_strict=trajectory[-1]['margin']>0,
                first_strict_or_terminal=trajectory[-1],trajectory=trajectory)
