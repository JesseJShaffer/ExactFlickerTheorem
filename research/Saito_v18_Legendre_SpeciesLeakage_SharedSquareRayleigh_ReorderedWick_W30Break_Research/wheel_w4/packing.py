"""First-owner capacity via observable rail moments and integral union bounds."""
from functools import cache
from itertools import accumulate
from math import gcd, lcm, isqrt
from pathlib import Path
import json
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
WHEELS = (2,6,30,210,2310,30030,510510)
SCALES = (8192,16384,32768,65536)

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


@cache
def rail(w,mod,res):
    # Prefix boundaries are actual physical residues, independent of primality.
    period=lcm(w,mod)
    x=np.arange(period,dtype=np.int32)
    valid=np.ones(period,dtype=bool)
    for p,_ in divisors(w):
        if p>1 and all(p%q for q in range(2,isqrt(p)+1)):
            valid &= x%p!=0
    if mod>1:valid &= x%mod==res
    pre=np.empty(2*period+1,dtype=np.int32);pre[0]=0
    np.cumsum(np.tile(valid,2),out=pre[1:])
    return period,pre

@cache
def extremes(w,mod,res,size):
    v,pre=rail(w,mod,res)
    a,k=divmod(size,v)
    col=pre[k:k+v]-pre[:v]
    return a*int(pre[v])+int(col.min()),a*int(pre[v])+int(col.max())

def lane(d,mod,res):
    g=gcd(d,mod)
    if res%g:return 0,0
    v=mod//g
    return v, (res//g)*pow(d//g,-1,v)%v if v>1 else 0

def rank(x,w,mod,res):
    v,pre=rail(w,mod,res)
    a,k=divmod(x+1,v)
    return int(pre[v])*a+int(pre[k])

def solve(n,w,mod,res,native):
    Q=2*n;L=n*n;U=L+Q
    period=lcm(w,mod)
    horizon=Q if native else Q//period
    active=[p for p in primes(n) if w%p]
    @cache
    def cap(d):
        mo,k=lane(d,mod,res)
        return extremes(w,mo,k,(Q+d-1)//d)[1] if mo else 0
    @cache
    def count(d):
        assert d<=horizon
        mo,k=lane(d,mod,res)
        return rank(U//d,w,mo,k)-rank(L//d,w,mo,k) if mo else 0
    goal=count(1) if horizon else extremes(w,mod,res,Q)[0]
    total=[0,0,0]
    cut=isqrt(Q)
    used_at_cut=0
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
        if q<=cut:used_at_cut+=tq-strong
        for i,v in enumerate((tq,tq-best,tq-strong)):
            total[i]+=v
            if floor[i] is None and total[i]>=goal:
                floor[i]=q
    return dict(N=n,W=w,split_modulus=mod,residue=res,native=native,goal=goal,horizon=horizon,
                owners_include_two=(2 in active),capacity=total,first_possible_cover=floor,
                fourfold_pricings=quadruples, common_cut=cut, survivors_at_cut=max(0,goal-used_at_cut))


def run():
    from hashlib import sha256
    raw=[];out=[];brute=0
    for w in WHEELS:
        for mod in (1,4,8,12):
            for res in range(mod):
                if gcd(gcd(w,mod),res)>1:continue
                for d in (1,3,7,11,17,31,43,97):
                    if gcd(d,w)>1:continue
                    mo,k=lane(d,mod,res)
                    for l,delta in ((719,231),(722,91)):
                        actual=sum(gcd(t,w)==1 and t%mod==res for t in range((l//d+1)*d,l+delta+1,d))
                        expected=rank((l+delta)//d,w,mo,k)-rank(l//d,w,mo,k) if mo else 0
                        assert actual==expected;brute+=1
        for n in SCALES:
            for native in (False,True):
                base=solve(n,w,1,0,native);raw.append(base)
                for mod in (4,8,12):
                    group=[solve(n,w,mod,r,native) for r in range(mod) if gcd(gcd(w,mod),r)==1]
                    raw.extend(group)
                    if native:assert sum(g['goal'] for g in group)==base['goal']
                    key=lambda x: n+1 if x is None else x
                    v=max([base['first_possible_cover'][2]]+[g['first_possible_cover'][2] for g in group],key=key)
                    out.append(dict(N=n,W=w,modulus=mod,track='conditioned' if native else 'strict',lane_thresholds=[g['first_possible_cover'][2]for g in group],
                               unsplit=base['first_possible_cover'][2],combined=v,threshold_gain=None if v is None or base['first_possible_cover'][2] is None else v-base['first_possible_cover'][2],
                               sum_survivors_at_common_cut=sum(g['survivors_at_cut'] for g in group),unsplit_survivors_at_common_cut=base['survivors_at_cut']))
        rail.cache_clear();extremes.cache_clear()
    assert len(out)==168
    dest=ROOT/'receipts'/'w4_packing.json'
    dest.write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,raw=raw,comparisons=out,brute_count_checks=brute),sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':run()
