"""Prospective reordered one-shell prefix certificates; accept only integer scores."""
from common import *
from functools import cache
from math import isqrt
import hashlib
def prime_bank(n):
    live=bytearray(b'\1')*(n+1);live[:2]=b'\0\0'
    for d in range(2,isqrt(n)+1):
        if live[d]:live[d*d::d]=bytes((n-d*d)//d+1)
    return [i for i,ok in enumerate(live) if ok]
@cache
def prices(n,d):
    assert 0<d<=2*n
    lo=n*n; q=2*n; hi=lo+q;m=lo+n
    i,j=lo//d,hi//d
    def first(t):return t*(t+1)//2
    def second(t):return t*(t+1)*(2*t+1)//6
    def shift(t):return d*(first(t)-first(i))-lo*(t-i)
    total=shift(j);left=shift(m//d);cnt=j-i
    square=d*d*(second(j)-second(i))-2*lo*d*(first(j)-first(i))+cnt*lo*lo
    return (cnt,n*(2*left+q*(j-m//d)-total),q*total-square)
def case(n,w,k,keep=False):
    buf=subprocess.check_output([binary('reordered_wick'),str(n),str(w),str(k),'1'],text=True)
    cur=[0]*3; seen=[{} for _ in cur];last=[None]*3;snap=[None]*3
    checksum=hashlib.sha256();lines=0;maxd=0
    ps=set(prime_bank(2*n));rows=[];tails=[[] for _ in cur]
    for line in buf.splitlines():
        v=line.split()
        if v[0]=='states':states=int(v[1]);continue
        p,j,total=map(int,v[:3]);reset=v[3]=='S';terms=list(map(int,v[4:]));assert len(terms)==len(set(map(abs,terms)))
        if reset:cur[j]=0;seen[j]={}
        for t in terms:
            d=abs(t);assert d<=n or d not in ps
            maxd=max(maxd,d);cur[j]+=(1 if t>0 else -1)*prices(n,d)[j]
        assert cur[j]==total,(n,w,k,p,j,cur[j],total)
        if last[j] is None and total<=0:
            assert tails[j][-1][1]>0
            z=p-1; wts=sorted(seen[j].items())
            last[j]=dict(shape=NAMES[j],z=z,last_positive=tails[j][-1][1],first_nonpositive=total,
                first_failing_prime=p,cube_margin=z**3-n*n-2*n,s_lt_three_halves=z**3>(2*n)**2,
                s_ticks176=ratio_log(2*n,z),count_signed_terms=len(wts),
                witness_sha256=sha256(json.dumps(wts,separators=(',',':')).encode()).hexdigest())
            if keep:snap[j]=dict(wts)
        for t in terms:
            d=abs(t);assert d not in seen[j]
            seen[j][d]=1 if t>0 else -1
        tails[j].append((p,total));checksum.update(f'{p},{j},{total}\n'.encode());lines+=1
    assert all(last)
    ans=dict(N=n,W=w,K=k,head_seed=[p for p in sorted(ps) if w%p][:k],shapes=last,
        prefix_scores_checked=lines,prefix_sha256=checksum.hexdigest(),raw_max_period=maxd,
        seed_DP_states=states,target_label_queries=0)
    return (ans,snap,tails) if keep else ans
def main():
    ablations=[];allrows=[]
    for n in (1024,4096,8192,16384):
        for w in (1,6):
            for k in (8,9,10):ablations.append(case(n,w,k))
    # Larger seed blocks include every admissible ordering of their predecessor.
    # Use the largest total achieved cutoff, with smaller K breaking exact ties.
    quality={k:sum(sum(s['z'] for s in r['shapes']) for r in ablations if r['K']==k) for k in (8,9,10)}
    best=max(quality,key=lambda k:(quality[k],-k))
    for n in (1024,4096,8192,16384,32768,65536,131072):
        for w in (1,6):
            r=next((r for r in ablations if r['N']==n and r['W']==w and r['K']==best),None)
            r=r or case(n,w,best);std=case(n,w,0)
            allrows.append(dict(reordered=r,standard=std))
    expect={1024:[352,346,348],4096:[700,690,690],8192:[1020,1048,1032]}
    for n,z in expect.items():assert [s['z'] for s in next(r for r in ablations if (r['N'],r['W'],r['K'])==(n,1,8))['shapes']]==z
    dump(ROOT/'forecasts/F5.json',dict(id='F5',evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,
         solver='C++17 independent order in every Buchstab branch; integer direction-specific raw wheel pricing',
         winning_K=best,K_objective=quality,ablations=ablations,rows=allrows))
if __name__=='__main__':main()
