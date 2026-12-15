"""Enter via the earlier generators for each suffix of the cofactor grid."""
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import os

from back_replay import cuts

ROOT=Path(__file__).resolve().parent


def limits(n,net,frozen,crest):
    """Full direct pulse traversal for small N in increasing order of physical address."""
    m=n//3
    first=(5*n+6)//7
    a=n*n
    H=2*n-m
    ps=set(frozen((a+2*n)//first))
    offsets=[0]*(n+1)
    slots=[0]*(n+1)
    rise=even=odd=uniform=count=0
    for t in range(1,2*n+1):
        x=a+t
        duration=sum(1 for s in range(m) if s<t<=s+H)
        for j in range(first+1,n+1):
            p=x//j
            if p*j!=x:
                continue
            sg=crest(j)-crest(j-1)
            if not sg:
                continue
            assert n<p
            offsets[j]+=29*sg*duration
            uniform+=29*sg*duration
            if p in ps:
                d=p+j-2*n
                assert d>=1 and p*d==t+(p-n)*(p-n)
                assert j%6 in (1,5) if sg>0 else j%6==0 or j%10==0 or j%15==0
                count+=1
                value=(prod([p]*20).bit_length()-1)*duration
                if sg>0:
                    assert d//2*2==d
                    rise+=value
                    neighbor=j-1 if j%6==1 else j+1
                    assert crest(neighbor)-crest(neighbor-1)==-1
                elif d//2*2==d:
                    assert j%15==0
                    even+=value
                else:
                    odd+=value
                slots[j]+=sg*value
    trace={n:net}
    for k in range(n,first,-1):
        trace[k-1]=trace[k]+offsets[k]-slots[k]
    cap,peak=max((v,k) for k,v in trace.items())
    m6,b6=min((6*v-(174*k-142*n)*m,-k) for k,v in trace.items() if 6*k>=5*n)
    m7,b7=min((7*v-(210*k-146*n)*m,-k) for k,v in trace.items())
    return [first,peak,cap,-b6,m6,-b7,m7,trace[first],rise,even,odd,uniform,count]


def batch(data,grid,frozen,crest):
    records={}
    for line in data.splitlines():
        n,lo,k,cap,k6,g6,k7,g7,v,rise,even,odd,grid_part,hits=map(int,line.split())
        area=n*(n//3)
        net=sum(grid[n]["prime"])-sum(grid[n]["grid"])
        if n<=210:
            assert list(map(int,line.split()[1:]))==limits(n,net,frozen,crest)
        assert lo==(5*n+6)//7 and lo<=k<=n and 5*n<=6*k6<=6*n and lo<=k7<=n
        assert v==net-rise+even+odd+grid_part and max(v,net)<=cap
        assert g6<=6*net-32*area and g7<=min(7*net-64*area,7*v-(210*lo-146*n)*(n//3))
        assert n not in records
        records[n]=dict(first=lo,peak_at=k,peak=str(Q(cap,area)),at_first=str(Q(v,area)),
                        effective_min=[k6,g6],eventual_min=[k7,g7],hits=hits,uniform=grid_part,
                        rise=rise,even_debit=even,odd_debit=odd,
                        eft_off=str(Q(rise+even+odd,area)),eft_on=str(Q(rise-even-odd,area)))
    assert records.keys()==grid.keys()
    return dict(total_cuts=sum(n+1-r["first"] for n,r in records.items()),rows=records,
                raw_sha256=sha256(data).hexdigest(),direct=[n for n in records if n<=210])


def run(products,frozen,crest):
    grid=products['results']
    src=('ramp_read.cpp','native_bank.hpp')
    hashes={f:sha256((ROOT/f).read_bytes()).hexdigest() for f in src}
    inputs=cuts()
    for n,r in grid.items():
        base=sum(r["prime"])-sum(r["grid"])
        assert abs(base)<1<<63
        inputs+=(str(n)+' '+str(base)+'\n').encode()
    with TemporaryDirectory(dir=ROOT/'.work') as tmp:
        exe=Path(tmp)/'ramps'
        env=dict(os.environ,TMPDIR=tmp)
        check_output(['g++','-std=c++17','-Wall','-Wextra','-Werror','-O3',ROOT/src[0],'-o',exe],env=env)
        data=check_output([exe],input=inputs,env=env)
    assert all(sha256((ROOT/f).read_bytes()).hexdigest()==h for f,h in hashes.items())
    return dict(sources=hashes,**batch(data,grid,frozen,crest))
