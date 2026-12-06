"""First strictly positive bound on a continuous prefix of integer endpoint ceilings."""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import subprocess
import numpy as np
from forecast import ROOT
def locate(td,source):
    hist={};x=0
    for ln in source.splitlines():
        k,*data=ln.split();v=list(map(int,data))
        if k=='X':x=v[0]
        if k=='H' and v[0] in (12,30,42,60,90,210):hist[x,v[0]]=v[1:]
    exe=td/'cross_root';subprocess.run(['g++','-std=c++17','-O3',str(ROOT/'w3/root_opt.cpp'),'-o',str(exe)],check=True)
    port=subprocess.Popen([exe,'4'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    out=[]
    try:
        for d in (12,30,42,60,90,210):
            events=np.memmap(td/f'{d}.bin',dtype='<u8',mode='r')
            R=len(hist[10**9,d]);base=hist[10**6,d]+[0]*(R-len(hist[10**6,d]));step=16384
            counts=np.array(base,dtype=np.int64);prefixes=[counts.copy()]
            for i in range(0,len(events),step):
                counts+=np.bincount((events[i:i+step]&255).astype('i'),minlength=R);prefixes.append(counts.copy())
            assert counts.tolist()==hist[10**9,d]
            @lru_cache(None)
            def at(j):
                i,z=divmod(j,step);prefix=prefixes[i]+np.bincount((events[i*step:i*step+z]&255).astype('i'),minlength=R)
                return prefix.tolist()
            @lru_cache(None)
            def price(j,k):
                h=at(j)
                if k==9:
                    while len(h)>1 and h[-1]==0:h=h[:-1]
                    port.stdin.write(f"0 {d} {len(h)-1} "+' '.join(map(str,h))+'\n');port.stdin.flush()
                    for degree in (5,7,9):
                        vals=list(map(int,port.stdout.readline().split()))
                        assert vals[2]==degree
                    return F(vals[3],vals[4])
                from post import tri
                return F(sum(t*tri(k,r)for r,t in enumerate(h)),k*(k+1)//2)
            for degree in (3,5,7,9):
                flags={'tested_intervals':0,'pruned_intervals':0}
                def search(lo,hi):
                    flags['tested_intervals']+=1
                    v=price(lo,degree)
                    if v>0:return lo
                    if v+at(hi)[0]-at(lo)[0]<=0:
                        flags['pruned_intervals']+=1;return None
                    if hi-lo<=1:return hi if price(hi,degree)>0 else None
                    mid=(lo+hi)//2
                    ans=search(lo,mid)
                    return ans if ans is not None else search(mid,hi)
                j=search(0,len(events))
                left=10**6 if j==0 else None if j is None else int(events[j-1])//256
                out.append(dict(d=d,degree=degree,first_positive_X=left,positive_at_initial_endpoint=(j==0),terminal_events=len(events),
                    normalized_bound_at_transition=str(price(j,degree)) if j is not None else None,
                    preceding_normalized_value=str(price(j-1,degree)) if j else None,**flags))
            price.cache_clear();at.cache_clear();del events
    finally:
        port.stdin.close();assert port.wait()==0
    return dict(evidence_class='CERTIFIED_FINITE',X_range=[10**6,10**9],semantics='First positive integer lower bound among all inclusive ceilings in range. Search bound over [l,h]: each normalized minorant is 1 at zero, nonpositive elsewhere; at most the additional zero mass can increase its cumulative value. Degree nine maximizes over all nonoverlapping integer pairs.',rows=out)
