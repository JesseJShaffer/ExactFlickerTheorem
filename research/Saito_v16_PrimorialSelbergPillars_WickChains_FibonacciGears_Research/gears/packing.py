"""Exact projected first-owner packing LP, conditional and physical support controls."""
from common import *
from pathlib import Path
import json
from fractions import Fraction as F
from itertools import accumulate
HERE=Path(__file__).parent
@cache
def pref(w):return list(accumulate((int(gcd(d,w)==1) for d in range(2*w)),initial=0))
@cache
def period_range(w,length):
    p=pref(w);h,b=divmod(length,w);base=h*p[w]
    if b==0:return base,base
    vals=[p[j+b]-p[j] for j in range(w)]
    return base+min(vals),base+max(vals)
def lucas(n,w):
    ps=head(n);L=n*n;Q=2*n;instances=doubles=0;patterns=0
    for j in range(1,len(FIB)-4):
        a,b=FIB[j:j+2];jump=2*(a+3*b)
        if jump>=Q:break
        assert gcd(a,b)==1 and jump==2*LUC[j+2]
        for middle in (2*b,4*b):
            allowed=[s for s in range(w) if all(gcd(s+k,w)==1 for k in (0,middle,jump))]
            def phases(low,hi,mod,rs):
                return sum((hi-t)//mod-(low-t)//mod for t in rs)
            instances+=phases(L,L+Q-jump,w,allowed);patterns+=1
            for q in ps:
                if w%q==0 or middle%q:continue
                assert b%q==0 and jump%q!=0
                # Parameterize the left position as q*y and intersect the three W rails.
                ok=[s for s in range(w) if q*s%w in allowed]
                doubles+=phases(L//q,(L+Q-jump)//q,w,ok)
    return dict(patterns=patterns,embedded_triples=instances,double_hits_escaping=doubles,
                possible_same_prime_triple_hits=0)
def solve(n,w,conditioned):
    L=n*n;Q=2*n;ps=[p for p in head(n) if w%p]
    total=count(n,w);rmin,rmax=period_range(w,Q);phi=pref(w)[w];rblocks=(Q//w)*phi
    def visible(d):return d*(1 if conditioned else w)<=Q
    def cap(d):return period_range(w,-(-Q//d))[1]
    totals=[0]*5;cut=[None]*5;prev=[];pairs=trips=0;bounds=[]
    raw=0;legacy=None
    for q in ps:
        raw+=-(-Q//(2*q))
        if legacy is None and raw>=rblocks:legacy=q
        tq=count(n,w,q) if visible(q) else cap(q)
        known=[]
        for p in prev:
            if not visible(p*q):break
            t=count(n,w,p*q);pairs+=1
            if t:known.append((p,t))
        a1=a2=0;prior=[]
        for p,t in known:
            overlap=0;best=0
            for f,v in prior:
                if visible(f*p*q):u=count(n,w,f*p*q);trips+=1
                else:u=min(t,v,cap(f*p*q))
                overlap+=u;best=max(best,v+t-u)
            a1=max(a1,t);a2=max(a2,t,best,a2+t-overlap)
            prior.append((p,t))
        assert 0<=a1<=a2<=tq
        bounds.append((q,tq,a1,a2))
        for i,h in enumerate((-(-Q//(2*q)),cap(q),tq,tq-a1,tq-a2)):
            totals[i]+=h
            if cut[i] is None and totals[i]>=(rblocks if i==0 else rmin if i==1 else total):cut[i]=q
        prev.append(q)
    return dict(W=w,native_rail=conditioned,complete_block_lower=rblocks,R_min=rmin,R_max=rmax,M=total,
                floors=cut,LP_caps_at_N=totals,raw_complete_block=legacy,legal_pair_rows=pairs,
                nonempty_parent_triple_rows_used=trips,stage_bounds=bounds)
def main():
    rows=[]
    ns=sorted({1<<k for k in range(7,16)}|{30030})
    for n in ns:
        ww=[w for w in (2,6,30,210,2310,30030) if w<=2*n]
        r=[]
        for w in ww:
            for cond in (False,True):
                row=solve(n,w,cond)
                if w not in (2,6):row.pop('stage_bounds')
                r.append(row)
        rows.append(dict(N=n,models=r,lucas={w:lucas(n,w)for w in (2,6)}))
    (HERE/'packing_forecast.json').write_text(json.dumps(dict(rows=rows,target_label_queries=0,evidence_class='CERTIFIED_FINITE'),sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
