#!/usr/bin/env python3
"""Set-union Burau cap and bilateral return replay. No destination prime lookup."""
import argparse, bisect, collections, json, pathlib
from math import isqrt
from set_audit import primes,geom,read_archive

def energy(points):
    return sum((b-a)*(b-a-1) for a,b in zip(points,points[1:]))

def gap_floor(w,cap):return max(0,-(-w*w//(cap+w))-1)

def burau(n,fi,ps):
    a,w=geom(n,fi);z=isqrt(n);live=set(range(a+1+((a+1)%2==0),a+w,2));tail={}
    for p in ps[:bisect.bisect_right(ps,n)]:
        if p==2:continue
        start=max(a+1,p*p);first=start+(-start)%p
        if first%2==0:first+=p
        hits=set(range(first,a+w,2*p))
        if p<=z:live-=hits
        elif hits:tail[p]=hits
    base=energy([a,*sorted(live),a+w]);global_cap=local_cap=base;exact=base;lo=z;stages=[]
    while lo<n:
        top=min(n,2*lo);raw=set.union(set(),*(tail[p] for p in tail if lo<p<=top));death=live&raw
        previous=[a,*sorted(live),a+w];live-=death;after=[a,*sorted(live),a+w]
        D=max(b-a for a,b in zip(after,after[1:]));K=len(death);gc=K*2*(D//2)*((D+1)//2)
        # Each retained interval contains k first deaths. If its k+1 old gaps
        # have total d, their minimum possible square energy is attained by
        # equal integer gaps. Thus the local debit upper uses d,k alone.
        local=0
        for x,y in zip(after,after[1:]):
            k=bisect.bisect_left(previous,y)-bisect.bisect_right(previous,x)
            d=y-x;s,r=divmod(d,k+1);local+=d*d-(k+1-r)*s*s-r*(s+1)**2
        e=energy(after)-energy(previous);assert 0<=e<=local and e<=gc
        global_cap+=gc;local_cap+=local;exact+=e;stages.append(dict(lo=lo,top=top,first_deaths=K,maximum_gap=D,global_debit=gc,local_debit=local,exact_debit=e));lo=top
    assert exact==energy([a,*sorted(live),a+w]);return dict(N=n,theta=fi,L=w,base=base,global_cap=global_cap,local_cap=local_cap,global_floor=gap_floor(w,global_cap),local_floor=gap_floor(w,local_cap),exact_X=exact,exact_survivors=len(live),stages=stages)

def strike_mask(m,lo,offset,ps,ceiling):
    """One byte per physical six-rail index. p² guard precedes phase alignment."""
    flag=bytearray(b'\1')*m
    for p in ps:
        if p<=3 or p>ceiling:continue
        # 6j+lo+offset ≡ 0 mod p, j>=ceil((p²-lo-offset)/6)
        phase=(-(lo+offset)*pow(6,-1,p))%p;start=max(0,-(-(p*p-lo-offset)//6));j=start+(phase-start)%p
        if j<m:flag[j::p]=bytes((m-1-j)//p+1)
    return flag

def bilateral(lo,W,h,gap,ps):
    m=4*W//6;offset=5 if gap==2 else 1
    l0=strike_mask(m,lo,offset,ps,h);u0=strike_mask(m,lo,offset+gap,ps,h)
    l=strike_mask(m,lo,offset,ps,isqrt(lo+4*W+1));u=strike_mask(m,lo,offset+gap,ps,isqrt(lo+4*W+1))
    H=int.from_bytes(l0,'little')&int.from_bytes(u0,'little');L=int.from_bytes(l,'little');U=int.from_bytes(u,'little')
    first=(H&~L).bit_count();second=(H&~U).bit_count();both=(H&~L&~U).bit_count();wins=(H&L&U).bit_count();size=H.bit_count();assert size-first-second+both==wins
    # Enumerate only selected head positions; one common rank per physical pair.
    live=(H&L&U).to_bytes(m,'little');head=H.to_bytes(m,'little');idx=0;last=-1;X=0;maxgap=0
    for j in range(m):
        if not head[j]:continue
        if live[j]:d=idx-last;X+=d*(d-1);maxgap=max(maxgap,d);last=idx
        idx+=1
    d=size-last;X+=d*(d-1);maxgap=max(maxgap,d);assert idx==size
    return dict(lo=lo,head_size=size,arm_kills=[first,second,both],survivors=wins,X=X,collapse_ceiling=size*(size+1),largest_gap=maxgap)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('archive');ap.add_argument('--out',type=pathlib.Path,default=pathlib.Path('results'));a=ap.parse_args();_,obj=read_archive(a.archive)
    frames=obj('w1/frames.json')['frames'];ps=primes(max(x['N'] for x in frames));out=[]
    for r in frames:
        fi=('pronic','two_thirds','three_quarters','seven_eighths').index(r['theta']);f=burau(r['N'],fi,ps);old=r['rows']['raw']['physical_burau'];assert f['exact_X']==old['exact_X'];f['legacy_cap']=old['grouped_Cap'];f['legacy_floor']=old['multi_floor'];assert f['local_floor']<=f['exact_survivors'];out.append(f)
    (a.out/'burau.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n');print('Burau',len(out),'frames',flush=True)
    old=obj('gt/receipt.json')['burau'];rows={};sources=primes(isqrt(max(r['hi'] for r in old.values())+1));W=2;i=1
    while str(W*sources[i])+'/0/twin' in old:
        W*=sources[i];h=sources[i];q=sources[i+1];j=i+2
        for stage in (0,1):
            lo=(j+stage*q)*4*W
            for gap,name in ((2,'twin'),(4,'cousin')):
                key=f'{W}/{stage}/{name}';r=bilateral(lo,W,h,gap,sources);assert all(r[k]==old[key][k] for k in r),(key,r,old[key]);rows[key]=r
        i+=1
    assert len(rows)==len(old)
    (a.out/'bilateral.json').write_text(json.dumps(rows,indent=2,sort_keys=True)+'\n');print('Bilateral',len(rows),'frames',flush=True)
if __name__=='__main__':main()
