"""Compare nested real addresses separately from factorial-weight changes."""
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import os
from back_replay import cuts

ROOT=Path(__file__).resolve().parent
# Divisor coefficients. The middle two are different period-210 projections.
# PegBoard/Wheel210ChebyshevAndPartialSum.lean and LegendreLMT/crest_comparison.py.
BANKS=[
(30,1,{1:1,2:-1,3:-1,5:-1,30:1}),
(210,1,{1:1,6:1,70:1,2:-1,3:-1,5:-1,7:-1,210:-1}),
(210,2,{1:2,2:-2,3:-2,5:-2,6:2,7:-2,21:1,42:-1,105:-1,210:1}),
(2310,48,{1:48,2:-48,3:-48,5:-48,6:48,7:-48,10:48,11:-48,
          14:17,15:-4,21:6,22:16,30:-28,33:1,35:-6,42:-30,55:5,
          66:-1,70:-28,77:1,105:16,110:-18,154:12,165:9,210:8,
          231:-3,330:2,385:-3,462:2,770:7,1155:6,2310:-7})]


def table():
    rows=[]
    for W,d,b in BANKS:
        assert all(W//k*k==W for k in b)
        assert sum(Q(x,k) for k,x in b.items())==0
        levels=[sum((i//k)*v for k,v in b.items()) for i in range(W)]
        assert min(levels)==0 and levels[1]==d
        row=[(levels[j]-levels[j-1])*(48//d) for j in range(W)]
        assert row[2:6]==[0]*4
        rows.append(row*(30030//W))
    for W in (30,210,2310,30030):
        primes=[p for p in (2,3,5,7,11,13) if W//p*p==W]
        v=prod(p-1 for p in primes)
        active=[sum(int(j//p!=(j-1)//p) for p in primes) for j in range(W)]
        rows.append([(W if x==0 else 0)-v for x in active]*(30030//W))
    for W in (210,2310,30030):
        primes=[p for p in (2,3,5,7,11,13) if W//p*p==W]
        v=prod(p-1 for p in primes)
        pos=W-11*v//4
        def layer(j):
            s=[p for p in primes if j//p!=(j-1)//p]
            if not s:
                return pos
            return 0 if len(s)==1 and s[0]<=5 else -v
        values=[layer(t) for t in range(W)]
        assert sum(values)==0
        rows.append(values*(30030//W))
    return list(zip(*rows))


def charges():
    return cuts()+''.join(' '.join(map(str,row))+'\n' for row in table()).encode()

SCALES=[48]*4+[22,162,1830,24270,78,990,14190]
WIDTHS=[30,210,2310,30030,510510,9699690,720,5040,40320,362880,3628800,990]


def direct(n,frozen,crest,marks):
    """Traverse physical offsets, then all cofactor addresses. No clipped traversal."""
    a=n*n
    m=n//3
    H=2*n-m
    ps=set(frozen(a+2*n))
    price=lambda p: prod([p]*20).bit_length()-1
    old=sum(price(p)+1 for p in ps if p<=n)
    count=0
    rim=range(1,2*n+1)
    mass=dict.fromkeys(rim,0)
    ledger=[[0,0,0] for _ in SCALES]
    labels={}
    for t in rim:
        x=a+t
        count+=int(x in ps)
        length=sum(1 for s in range(m) if s<t<=s+H)
        for j in range(2,n+1):
            p=x//j
            if j*p!=x:
                continue
            assert p>n
            rate=price(p) if p in ps else 0
            if rate:
                mass[t]+=rate*(crest(j)-crest(j-1))
            w=labels.setdefault(p,[0]*len(SCALES))
            for i,h in enumerate(marks[j]):
                e=length*h
                ledger[i][0]+=rate*e
                ledger[i][1]+=29*e
                ledger[i][2]+=abs((rate-29)*e)
                w[i]+=(rate-29)*e
    out=[n,old,count,sum(mass.values())]
    for i,tri in enumerate(ledger):
        out.extend(tri)
        out.extend(sum(w[i]*w[j] for w in labels.values()) for j in range(0 if i<4 else i,i+1))
    for W in WIDTHS:
        J=[t for t in rim if (a+t)//W*W>a and (1+(a+t)//W)*W<=a+2*n+1]
        if J:
            out.extend([W,min(J),max(J)+1,sum(a+t in ps for t in J),sum(mass[t] for t in J)])
    return out


def batch(data,grid,frozen,crest):
    records={}
    marks=table()
    for l in zip(*marks):
        assert sum(l)==0
    for i,W in enumerate(WIDTHS[:4],4):
        v=W-SCALES[i]
        assert sum(row[i]*row[i] for row in marks[:W])==W*v*(W-v)
    for line in data.splitlines():
        vals=list(map(int,line.split()))
        n,c,count,total,*tail=vals
        if n<=210:
            assert direct(n,frozen,crest,marks)==vals
        assert n in grid and n not in records
        m=n//3
        H=2*n-m
        C=(c+19)//20
        grams={}
        pay=[]
        base=[]
        gross=[]
        D=SCALES
        for i,d in enumerate(D):
            a,b,g,*tail=tail
            pay.append(Q(a,d))
            base.append(Q(b,d))
            gross.append(Q(g,d))
            assert abs(a-b)<=g
            for j in range(0 if i<4 else i,i+1):
                grams[i,j]=Q(tail.pop(0),d*D[j])
            for j in range(i if i<4 else 0):
                assert grams[i,j]*grams[i,j]<=grams[i,i]*grams[j,j]
        assert pay[0]==sum(grid[n]["prime"]) and base[0]==sum(grid[n]["grid"])
        diag=[grams[i,i] for i in range(len(D))]
        E=[a-b for a,b in zip(pay,base)]
        gap=(43*n-20-20*C-H)*m-pay[0]
        def stats(e,q):
            threshold=gap+e
            gain=(threshold/(gap+E[0]))*(threshold/(gap+E[0]))*diag[0]/q
            return [str(e/(m*n)),str(q/diag[0]),str(threshold/(m*n)),
                    str(gain) if min(gap+E[0],threshold)>0 else None]
        summary=[stats(e,q) for e,q in zip(E,diag)]
        blend=stats((3*E[0]+7*E[3])/10,(9*diag[0]+42*grams[3,0]+49*diag[3])/100)
        cuts={}
        while tail:
            W,l,h,p,v,*tail=tail
            assert 1<=l<h<=2*n+1 and l<=W and 2*n+1-h<W
            assert (n*n+l)//W*W==n*n+l and (n*n+h)//W*W==n*n+h
            assert W not in cuts and 0<=p<=min(count,h-l)
            cuts[W]=[l,h,p,v+h-l]
        edges={}
        for W,(l,h,p,t) in cuts.items():
            for V,(ll,hh,pp,tt) in cuts.items():
                if V>W and V//W*W==V:
                    assert l<=ll and hh<=h and pp<=p
                    if (l,h)==(ll,hh):
                        assert (p,t)==(pp,tt)
                    edges[f'{W}/{V}']=[ll-l+h-hh,p-pp,t-tt]
        records[n]=dict(bank=C,primes=count,total=total,shared_gap=str(gap),
                        pay=list(map(str,pay)),grid=list(map(str,base)),gross=list(map(str,gross)),
                        gram=[str(v) for v in grams.values()],scores=summary,blend=blend,
                        cuts=cuts,overhang=edges)
    assert grid.keys()==records.keys()
    return dict(raw_sha256=sha256(data).hexdigest(),direct=[n for n in records if n<=210],
                columns=["E/(N m)","Q/Q30","translated threshold/(N m)","squared threshold per Q vs 30"],
                banks=["30","210a","210b","2310","U30","U210","U2310","U30030","L210","L2310","L30030"],
                scales=SCALES,rows=records)


def run(products,frozen,crest):
    grid=products["results"]
    src=("ruler_read.cpp","native_bank.hpp")
    hashes={f:sha256((ROOT/f).read_bytes()).hexdigest() for f in src}
    with TemporaryDirectory(dir=ROOT/'.work') as tmp:
        exe=Path(tmp)/'rulers'
        env=dict(os.environ,TMPDIR=tmp)
        check_output(['g++','-std=c++17','-Wall','-Wextra','-Werror','-O3',ROOT/src[0],'-o',exe],env=env)
        data=check_output([exe,*map(str,sorted(grid))],input=charges(),env=env)
    assert all(sha256((ROOT/f).read_bytes()).hexdigest()==h for f,h in hashes.items())
    return dict(sources=hashes,**batch(data,grid,frozen,crest))
