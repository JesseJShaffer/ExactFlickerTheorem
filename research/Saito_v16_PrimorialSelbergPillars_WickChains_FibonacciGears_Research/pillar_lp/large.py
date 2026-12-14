"""Necessary and conditional sufficient cap scales at the extended gear censuses."""
import json
from fractions import Fraction as F
from pathlib import Path
from model import metadata,price,DEN,floor,small_divs
from groups16 import partition
T=1<<66
HERE=Path(__file__).parent
def put(n,w):
    ps,rows,values,B=metadata(n,w);freq=dict(zip(rows,values));lb=B-F(20*n**3,DEN)
    caps={}
    for f in ('Fib','Lucas','Dyad','Heron3'):
        gs=partition(n,w,f)
        buckets=[]
        for group in gs.values():
            h=sum((F(2*n,d)for d in group),F())
            # Disjoint assigned primes give non-overlapping groups of mixed atoms.
            # Each subgroup consumes the same visible row resource at that prime.
            choices=[]
            for reverse in (False,True):
                rem={};upper=F()
                for d in sorted(group):
                    divs=small_divs(d,2*n)
                    if reverse:p=max(v for v in divs if v in ps_set[n,w])
                    else:p=min(v for v in divs if v>1)
                    cnt=min(freq[d],rem.get(p,freq[p]))
                    rem[p]=rem.get(p,freq[p])-cnt
                    upper+=cnt*(price(n*n)-price(d)+F(4,DEN))
                choices.append(upper)
            buckets.append((h,min(choices)))
        frozen=F();active=sum(h for h,u in buckets);feasible=True
        for rate,h,u in sorted((u/h,h,u) for h,u in buckets):
            cut=(lb-frozen)/active
            if cut<=rate:break
            frozen+=u;active-=h
            if not active:feasible=False;break
        top=max(u/h for h,u in buckets)
        caps[f]=dict(necessary_lower_ticks=floor(cut*T) if feasible else None,
              largest_possible_finite_cap_upper_ticks=-floor(-top*T),
              outer_status='finite_interval_or_infeasible' if feasible else 'infeasible',
              groups=len(buckets))
    return dict(N=n,W=w,denominator=T,families=caps)
ps_set={}
def main():
    out=[]
    for n in (4096,8192,16384,32768):
        for w in (2,6):
            ps_set[n,w]=set(metadata(n,w)[0]);out.append(put(n,w))
    (HERE/'extended_forecast.json').write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,rows=out),sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
