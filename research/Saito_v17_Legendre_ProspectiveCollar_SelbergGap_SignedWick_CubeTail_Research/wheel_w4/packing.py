"""First-owner capacity via observable rail moments and integral union bounds."""
from functools import cache
from itertools import accumulate
from math import gcd, lcm, isqrt
from pathlib import Path
import json
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
WHEELS = (2, 6, 30, 34, 55, 89, 144, 210, 2310, 30030)
SCALES = (128, 256, 512, 1024, 4096, 8192, 16384, 30030, 32768)

@cache
def primes(n):
    marks = bytearray(b'\1') * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if marks[p]:
            marks[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if marks[p]]

@cache
def divisors(w):
    terms = [(1, 1)]
    t = w
    for p in primes(isqrt(w)+1):
        if t % p == 0:
            terms += [(f*p, -a) for f,a in terms]
            while t % p == 0:
                t //= p
    if t > 1:
        terms += [(f*t,-a) for f,a in terms]
    return terms

def period_count(n,w,d,ch=0):
    if gcd(w,d)>1 or ch and d%2==0:
        return 0
    L=n*n
    U=L+2*n
    ans=0
    for f,a in divisors(w):
        step=f*d
        if not ch:
            ans += a*(U//step-L//step)
        elif step%2:
            r=(ch*step)%4
            ans += a*((U//step-r)//4-(L//step-r)//4)
    return ans

@cache
def rail_prefix(w,ch):
    v=lcm(w,4) if ch else w
    twice=[int(gcd(j,w)==1 and (not ch or j%4==ch)) for j in range(2*v)]
    return v,np.array(list(accumulate(twice,initial=0)),dtype=np.int32)

@cache
def envelope(w,ch,size):
    v,pre=rail_prefix(w,ch)
    n,k=divmod(size,v)
    hi=pre[k:k+v]-pre[:v]
    return n*int(pre[v])+int(hi.max())

def solve(n,w,ch,native):
    Q=2*n
    base=lcm(w,4) if ch else w
    horizon=Q if native else Q//base
    active=[p for p in primes(n) if w%p and (not ch or p%2)]
    # Multiplication by an odd unit either preserves or exchanges the two chiral rails.
    @cache
    def cap(d):
        return envelope(w,(ch*d)%4 if ch else 0,(Q+d-1)//d)
    @cache
    def count(d):
        assert d<=horizon
        return period_count(n,w,d,ch)
    if horizon>=1:
        goal=count(1)
    else:
        v,pre=rail_prefix(w,ch)
        b,k=divmod(Q,v)
        goal=b*int(pre[v])+int((pre[k:k+v]-pre[:v]).min())
    total=[0,0,0]
    floor=[None,None,None]
    quadruples=0
    previous=[]
    for q in active:
        tq=count(q) if q<=horizon else cap(q)
        parents=[]
        for p in previous:
            if p*q>horizon:
                break
            t=count(p*q)
            if t:
                parents.append((p,t))
        previous.append(q)
        best=0
        enhanced=0
        for order in (parents, parents[::-1],sorted(parents,key=lambda t:(-t[1],-t[0])),sorted(parents,key=lambda t:(t[1],t[0]))):
            kept=[]
            value=0
            improved=0
            for p,t in order:
                overlaps=[]
                for f,v in kept:
                    d=q*p*f
                    overlaps.append(count(d) if d<=horizon else min(t,v,cap(d)))
                penalty=sum(overlaps)
                # Upper-bound the union of overlaps by a spanning star.
                # The centre with smallest prime admits the widest fourth-moment horizon.
                saving=0
                if len(kept)>=2:
                    f0=min(f for f,v in kept)
                    for f,v in kept:
                        d=q*p*f*f0
                        if f!=f0 and d<=horizon:
                            saving+=count(d)
                            quadruples+=1
                if t>penalty:
                    value+=t-penalty
                    improved+=t-penalty+saving
                    kept.append((p,t))
                # A candidate can be added as the last term even when not retained.
                else:
                    enhanced=max(enhanced,improved+max(0,t-penalty+saving))
            best=max(best,value)
            enhanced=max(enhanced,improved)
        base_bound=0
        for j,(p,t) in enumerate(parents):
            penalty=0
            pair=t
            for f,v in parents[:j]:
                d=q*p*f
                u=count(d) if d<=horizon else min(t,v,cap(d))
                penalty+=u
                pair=max(pair,v+t-u)
            base_bound=max(base_bound,pair,base_bound+t-penalty)
        best=max(best,base_bound)
        strong=max(best,enhanced)
        assert 0<=best<=strong<=tq
        for i,v in enumerate((tq,tq-best,tq-strong)):
            total[i]+=v
            if floor[i] is None and total[i]>=goal:
                floor[i]=q
    return dict(N=n,W=w,chiral=ch,native=native,goal=goal,horizon=horizon,
                owners_include_two=(2 in active),capacity=total,first_possible_cover=floor,
                fourfold_pricings=quadruples)

def write(path,obj):
    path.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')

def main():
    for w in WHEELS:
        for ch in (0,1,3):
            L=128**2
            for d in range(1,257):
                brute=sum(gcd(m,w)==1 and (not ch or m%4==ch) for m in range((L//d+1)*d,L+257,d))
                assert brute==period_count(128,w,d,ch)
    rs=[solve(n,w,ch,native) for n in SCALES for w in WHEELS for ch in (0,1,3) for native in (False,True)]
    write(ROOT/'receipts'/'packing.json',dict(rows=rs,stage_names=['one_owner','pair_triple','pair_triple_quad'],brute_parity=7680))
    pick=[r for r in rs if r['N'] in (30030,32768) and r['W'] in (2,6,30,210,34,55,89) and r['chiral']==0]
    write(ROOT/'forecasts'/'F7.json',dict(id='F7',target_label_queries=0,evidence_class='PROSPECTIVE_SEALED',rows=pick,
        convention='First head factor whose cumulative capacity reaches the rail goal; null means full coverage is infeasible. On odd unconditioned wheels factor 2 is a separate owner, never a Pven.'))
if __name__=='__main__':
    main()
