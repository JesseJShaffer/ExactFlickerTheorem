"""Earlier-owner mean losses on doubled sets of physical shifts."""
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import check_output
import os

ROOT=Path(__file__).resolve().parent
DOMAIN=[(n,100) for n in (30,60,103,210,1000,2310,8192,30030)]+[(510510,13),(33554432,8)]


def cuts():
    output=[]
    for k in range(1101):
        a,b=0,1<<55
        while b>a+1:
            m=(a+b)//2
            if prod([m]*20)<1<<k:
                a=m
            else:
                b=m
        assert prod([a]*20)<1<<k<=prod([b]*20)
        output.append(b)
    return (" ".join(map(str,output))+"\n").encode()


def owner_check(n,frozen,crest):
    """Transpose the address walk to generator cells, with exact interval multiplicities."""
    Y=n*n+2*n
    H=2*n-n//25
    T=n.bit_length()+5
    L=(Y>>T)+1
    assert L<=1+n//25 and Y<L*(1<<T)<=Y+64*n
    src=[p for p in frozen(Y//6) if n<p]
    row=[]
    for k in range(T+1):
        m=L<<k
        base=raw=endpoint=0
        for p in src:
            w=prod([p]*20).bit_length()-1
            for u in range(6,Y//p+1):
                x=p*u
                d=crest(u)-crest(u-1)
                assert d==crest(x)-crest(x-1)
                a=max(0,Y-x-H+1)
                b=min(m,Y-x+1)
                base+=max(0,b-a)*w*d
                raw+=max(0,b-a)*w*abs(d)
                endpoint+=(a<=m-1<b)*w*d
        row.append((k,m,base,raw,endpoint))
    return row


def generator_masses(n,frozen,crest):
    """Independently use placement intervals for each owner, not a rolling scan."""
    Y=n*n+2*n
    H=2*n-n//25
    T=n.bit_length()+5
    M=((Y>>T)+1)<<T
    nets,events=([0]*(M+1) for _ in range(2))
    for p in frozen(Y//6):
        if p<=n:
            continue
        w=prod([p]*20).bit_length()-1
        for u in range(6,Y//p+1):
            x=p*u
            a,b=max(0,Y-x-H+1),Y-x+1
            d=crest(u)-crest(u-1)
            assert 0<=a<b<=M and d==crest(x)-crest(x-1)
            nets[a]+=w*d
            nets[b]-=w*d
            events[a]+=w*abs(d)
            events[b]-=w*abs(d)
    for vec in (nets,events):
        first=second=0
        for i in range(M+1):
            delta=vec[i]
            vec[i]=second
            first+=delta
            second+=first
        assert first==0
    return nets,events


def report(raw,frozen,crest):
    table=defaultdict(list)
    diag={n:generator_masses(n,frozen,crest) for n,_ in DOMAIN if n<=210}
    counts=defaultdict(int)
    first_contrast={}
    contrasts=defaultdict(int)
    ungrouped=defaultdict(int)
    for line in raw.splitlines():
        n,k,m,b,u,t=map(int,line.split())
        if k==-1:
            i,e,r,j=m,b,u,t
            T=n.bit_length()+5
            width=(1+((n*n+2*n)>>T))<<i
            assert 0<=i<T and j==counts[n,i] and abs(e)<=r
            counts[n,i]+=1
            if j==0:
                assert (i,width)==table[n][-1][:2]
                first_contrast[n,i]=(e,r)
            if n in diag:
                net,ev=diag[n]
                a=2*j*width
                assert 2*net[a+width]-net[a]-net[a+2*width]==e
                assert ev[a+2*width]-ev[a]==r
            contrasts[n]+=prod([e]*4)<<(4*(T-i-1))
            ungrouped[n]+=prod([r]*4)<<(4*(T-i-1))
            continue
        table[n].append((k,m,b,u,t))
    assert list(table)==[n for n,_ in DOMAIN]
    entries={}
    for n,limit in DOMAIN:
        Y=n*n+2*n
        T=n.bit_length()+5
        L=(Y>>T)+1
        rows=table[n]
        assert len(rows)==min(limit,T+1)
        assert all((j,L<<j)==r[:2] and abs(r[2])<=r[3] for j,r in enumerate(rows))
        if n<=210:
            assert owner_check(n,frozen,crest)==rows
        slopes=[Q(r[2],n*r[1]) for r in rows]
        changes=[a-b for a,b in zip(slopes,slopes[1:])]
        on=sum(max(0,v) for v in changes)
        off=sum(Q(r[3],n*r[1])for r in rows[1:])
        assert off>=on>=slopes[0]-slopes[-1]
        loss=0
        for a,b in zip(rows,rows[1:]):
            loss=2*loss+max(0,2*a[2]-b[2])
        assert on==Q(loss,n*rows[-1][1])
        e=len(changes)*len(changes)*len(changes)*sum(prod([d]*4)for d in changes)
        assert prod([on]*4)<=e
        if len(rows)==T+1:
            assert Y<rows[-1][1]<=Y+64*n and rows[-1][2]<=0
        entries[n]=dict(width=L,levels=T,full=len(rows)==T+1,rows=rows,
                        signed_drop=str(slopes[0]-slopes[-1]),eft_on=str(on),eft_off=str(off),
                        normalized_fourth=str(e),integer_loss=loss)
        if len(rows)==T+1:
            assert all(counts[n,i]==1<<max(0,T-i-2) for i in range(T))
            for i in range(T):
                assert first_contrast[n,i]==(2*rows[i][2]-rows[i+1][2],rows[i+1][3])
            M=rows[-1][1]
            factor=Q(T*T*T,prod([n*M]*4))
            assert e<=factor*contrasts[n]<=factor*ungrouped[n]
            entries[n].update(tree_fourth=str(factor*contrasts[n]),
                              tree_raw_fourth=str(factor*ungrouped[n]),
                              blocks=sum(counts[n,i] for i in range(T)))
        else:
            assert not any(counts[n,i] for i in range(T))
    return dict(tree_blocks=sum(counts.values()),results=entries,checked_cells=list(n for n,_ in DOMAIN if n<=210),
                raw_sha256=sha256(raw).hexdigest(),
                covered_contrasts=sum(len(e['rows'])-1 for e in entries.values()))


def run(frozen,crest):
    files=('backscan.cpp','native_bank.hpp')
    sources={f:sha256((ROOT/f).read_bytes()).hexdigest() for f in files}
    with TemporaryDirectory(dir=ROOT/'.work') as tmp:
        exe=Path(tmp)/"backscan"
        env=dict(os.environ,TMPDIR=tmp)
        check_output(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',ROOT/files[0],'-o',exe],env=env)
        data=check_output([exe,*[str(v) for pair in DOMAIN for v in pair]],input=cuts(),env=env)
    assert all(sha256((ROOT/f).read_bytes()).hexdigest()==h for f,h in sources.items())
    return dict(sources=sources,**report(data,frozen,crest))
