"""Physical cofactor cells, doubled shifts and the constant-price comparison."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import os

from back_replay import cuts

ROOT=Path(__file__).resolve().parent
DOMAIN=[(n,100) for n in (30,60,103,210,1000,2310)]+[(8192,12),(30030,12),(510510,12),(33554432,7)]


def direct(n,frozen,crest):
    """Read the two quotient endpoints directly for every shift in the square."""
    X=n*n
    m=n//3
    H=2*n-m
    bank=set(p for p in frozen((X+2*n)//6) if n<p)
    b=(n//6).bit_length()
    a,g=[0]*b,[0]*b
    aa=gg=0
    for j in range(6,n+1):
        sg=crest(j)-crest(j-1)
        k=(j//6).bit_length()-1
        area=0
        for s in range(m):
            for p in range((X+s)//j+1,(X+s+H)//j+1):
                assert X+s<p*j<=X+s+H and n<p<=(X+2*n)//6
                area+=1
                g[k]+=sg*29
                gg+=abs(sg)*29
                if p in bank:
                    assert sg==crest(j*p)-crest(j*p-1)
                    w=prod([p]*20).bit_length()-1
                    a[k]+=sg*w
                    aa+=abs(sg)*w
        assert 4*abs(j*area-m*H)<=j*j
    return [aa,gg]+[v for pair in zip(a,g) for v in pair]


def far(n,m,bank,crest):
    Y=n*n+2*n
    H=2*n-n//25
    sep=[0]*(n+1)
    group=[0]*(n//6).bit_length()
    tax=0
    for p in bank:
        w=prod([p]*20).bit_length()-1
        for j in range(6,Y//p+1):
            r=Y+1-j*p
            l=max(0,r-H)
            value=w*(crest(j)-crest(j-1))*(2*(min(r,m)-min(l,m))-(min(r,2*m)-min(l,2*m)))
            sep[j]+=value
            tax+=abs(value)
            group[(j//6).bit_length()-1]+=value
    return [tax,sum(max(0,x) for x in sep),sum(max(0,sum(sep[k:k+30])) for k in range(6,n+1,30)),*group]


def report(raw,backs,frozen,crest):
    observed=defaultdict(list)
    small={n:[p for p in frozen((n*n+2*n)//6) if n<p] for n,_ in DOMAIN if n<=210}
    grid={}
    for line in raw.splitlines():
        n,i,m,*z=map(int,line.split())
        b=(n//6).bit_length()
        if i==-1:
            assert n not in grid and m==n//3 and len(z)==2+2*b
            if n in small:
                assert direct(n,frozen,crest)==z
            a,g=z[2::2],z[3::2]
            assert sum(abs(v) for v in a)<=z[0] and sum(abs(v) for v in g)<=z[1]
            excess=sum(a)-sum(g)
            if n>=1<<25:
                assert sum(g)<=3*n*m
            assert z[0]+z[1]>=sum(abs(u-v) for u,v in zip(a,g))>=abs(excess)
            grid[n]=dict(shifts=m,window=2*n-m,prime=a,grid=g,eft_on=str(Q(excess,n*m)),
                         eft_off=str(Q(z[0]+z[1],n*m)),positive_groups=str(Q(sum(max(0,u-v) for u,v in zip(a,g)),n*m)))
            continue
        assert i==len(observed[n]) and b==len(z)-3
        if n in small:
            assert z==far(n,m,small[n],crest)
        data=backs["results"][n]["rows"]
        assert data[i][1]==m and data[i+1][1]==2*m
        assert sum(z[3:])==2*data[i][2]-data[i+1][2]
        tax,jpos,cycle,*g=z
        if n<1000000:
            assert tax>=jpos>=cycle>=max(0,sum(g))
        else:
            assert jpos==cycle==0
        assert tax>=sum(abs(v) for v in g)
        observed[n].append([Q(v,2*m*n) for v in (tax,jpos,cycle,sum(max(0,v) for v in g),max(0,sum(g)))])
    assert set(observed)==set(grid)==set(dict(DOMAIN))
    for n,L in DOMAIN:
        rows=observed[n]
        assert len(rows)==min(L,n.bit_length()+5)
        grid[n]["doubled"]=dict(zip(('eft_off','by_cofactor','by_30_turn','by_doubling','eft_on'),
            [str(sum(v)) if n<1000000 or i not in (1,2) else None for i,v in enumerate(zip(*rows))]))
        grid[n]["contrasts"]=len(rows)
    return dict(results=grid,independent=list(small),raw_sha256=sha256(raw).hexdigest(),
                contrasts=sum(map(len,observed.values())))


def run(backs,frozen,crest):
    source=('product_read.cpp','native_bank.hpp')
    hashes={f:sha256((ROOT/f).read_bytes()).hexdigest() for f in source}
    with TemporaryDirectory(dir=ROOT/'.work') as tmp:
        exe=Path(tmp)/'products'
        env=dict(os.environ,TMPDIR=tmp)
        check_output(['g++','-std=c++17','-Wall','-Wextra','-Werror','-O3',ROOT/source[0],'-o',exe],env=env)
        data=check_output([exe,*[str(v) for pair in DOMAIN for v in pair]],input=cuts(),env=env)
    assert all(sha256((ROOT/f).read_bytes()).hexdigest()==h for f,h in hashes.items())
    return dict(sources=hashes,**report(data,backs,frozen,crest))
