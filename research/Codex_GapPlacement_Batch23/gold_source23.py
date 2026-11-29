"""Replay discovered source support at actual copies, then authenticate the predicted LPF sheets."""
from bisect import bisect_right
from hashlib import sha256
from math import isqrt
import json
import numpy as np
from native23 import HERE, WORK, receipt


def replay_sheet(a,b,primes,expected):
    # Allocate clear rows. The historical destination LPF file is never loaded here.
    size=(b-a)//2+1
    owners=np.zeros(size,dtype='<u8')
    counts=[0,0]
    used=0
    for p in primes[:bisect_right(primes,isqrt(b))]:
        if p==2:
            continue
        first=max(a,p*p)
        first+=(-first)%p
        if first%2==0:
            first+=p
        if first>b:
            continue
        u,rem=divmod(first,p)
        assert not rem and u>=p and u%2
        used+=1
        # Multiples n and their quotients each advance on their own physical chart.
        i=(first-a)//2
        ticks=1+(size-1-i)//p
        assert first+2*p*(ticks-1)==p*(u+2*(ticks-1))
        counts[(first%4)//2]+=(ticks+1)//2
        counts[1-first%4//2]+=ticks//2
        lane=owners[i::p]
        lane[lane==0]=p
    actual=sha256(owners).hexdigest()
    assert actual==expected
    waves={}
    for A in (840,2310):
        # Joint normalization and physical copy totals on each sheet, prior to the fold.
        grouped=[]
        for t in range(a//A,b//A+1):
            left=max(a,t*A+1);right=min(b,(t+1)*A-1)
            if left>right:continue
            row=[]
            for r in (1,3):
                n=left+(r-left)%4
                slab=owners[(n-a)//2:(right-a)//2+1:2]
                row.append([len(slab),int(np.count_nonzero(slab==0))])
            grouped.append([t,*row])
        assert sum(l[0]+r[0] for t,l,r in grouped)==size
        waves[A]=grouped
    return dict(span=[a,b],active_sources=used,chiral_distinct_source_incidences=counts,
                first_owner_sha256=actual,waves=waves)


def main():
    sheets=json.loads((HERE/'gold_sheets23.json').read_bytes());out={}
    for n in (23,24,25):
        ps=sorted(map(int,(WORK/f'narrow{n}_factors.txt').read_text().splitlines()))
        out[n]=[replay_sheet(a,b,ps,digest) for a,b,digest,_ in sheets[str(n)]]
    receipt('gold_source23',out)

if __name__=='__main__':main()
