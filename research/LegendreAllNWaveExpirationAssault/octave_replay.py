"""Read each earlier label once. Keep cancellations before testing its energy."""
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import os
from back_replay import cuts

ROOT=Path(__file__).resolve().parent


def fourth(t,a,b,c):
    return t*t*t*t-6*t*t*a+3*a*a+8*t*b-6*c


def small(n,frozen,crest):
    X=n*n
    Y=X+2*n
    m=n//3
    H=2*n-m
    primes=set(frozen(Y//6))
    def delta(p):
        return (prod([p]*20).bit_length()-1 if p in primes else 0)-29
    # Independently find the earliest minimizing cutoff from physical addresses.
    hist=[0]*(n+1)
    labels=set()
    events=raw=0
    for x in range(X+1,Y+1):
        span=sum(X+s<x<=X+s+H for s in range(m))
        for j in range(6,n+1):
            p=x//j
            if j*p!=x or crest(j)==crest(j-1):
                continue
            amount=delta(p)*span*(crest(j)-crest(j-1))
            hist[j]+=amount
            events+=1
            raw+=abs(amount)
            labels.add(p)
    out=[n,events,events-len(labels),raw]
    for low in (n,(7*n+7)//8,(3*n+3)//4):
        net,K=min((sum(hist[:i+1]),i) for i in range(low,n+1))
        def state(x,p):
            return crest(max(5,min(K,x//p)))
        values=[]
        for p in range(n+1,Y//6+1):
            charge=delta(p)*sum(state(X+s+H,p)-state(X+s,p) for s in range(m))
            if charge:
                values.append(charge)
        assert sum(values)==net
        mom=[sum(prod([v]*j) for v in values) for j in range(1,5)]
        # Ordered distinct labels by incremental insertion at any position.
        e=[1,0,0,0,0]
        for v in values:
            for i in range(4,0,-1):
                e[i]+=i*v*e[i-1]
        assert fourth(*mom)==e[4]
        out.extend([K]+mom)
    return out


def batch(data,grid,frozen,crest):
    rows={}
    direct=[]
    for want,line in enumerate(data.splitlines(),16):
        read=list(map(int,line.split()))
        n,visits,repeats,raw,*v=read
        assert want==n<8192 and len(v)==15
        if n<=64 or n in (103,210):
            assert read==small(n,frozen,crest)
            direct.append(n)
        if n in grid:
            assert v[1]==sum(grid[n]['prime'])-sum(grid[n]['grid'])
        assert v[0]==n and v[11]<=v[6]<=v[1] and v[5]*8>=7*n and v[10]*4>=3*n
        Z=1<<(n.bit_length()-1)
        if Z not in rows:
            rows[Z]=dict(visits=0,repeated_visits=0,eft_off=0,
                         plans=[dict(signed=0,positive=0,distinct=0,correction=0,
                                     fail=[0]*3,peak=(Q(0),0,0)) for _ in range(3)])
        row=rows[Z]
        row['visits']+=visits
        row['repeated_visits']+=repeats
        row['eft_off']+=prod([raw]*4)
        for i,plan in enumerate(row['plans']):
            K,t,a,b,c=v[5*i:5*i+5]
            assert K<=n and abs(t)<=raw and 0<=c<=a*a and t*t<=(visits-repeats)*a
            distinct=fourth(t,a,b,c)
            assert t*t*t*t<=2*distinct+114*a*a
            plan['signed']+=prod([t]*4)
            plan['positive']+=prod([max(t,0)]*4)
            plan['distinct']+=distinct
            plan['correction']+=114*a*a
            if t>0:
                assert a>0
                plan['peak']=max(plan['peak'],(Q(t*t,a),n,K))
                for l in (1,2,3):
                    plan['fail'][l-1]+=int(t*t>l*a)
    assert n==8191
    for Z,row in rows.items():
        for plan in row['plans']:
            val,where,K=plan['peak']
            plan['peak']=[str(val),where,K]
    return dict(groups=rows,direct=direct,shells=n-15,raw_sha256=sha256(data).hexdigest(),
                plans=['full','least on 8K >= 7N','least on 4K >= 3N'],
                fail='number with positive signed total squared above 1, 2, 3 times label energy')


def run(products,frozen,crest):
    src=('octave_read.cpp','native_bank.hpp')
    hashes={f:sha256((ROOT/f).read_bytes()).hexdigest() for f in src}
    with TemporaryDirectory(dir=ROOT/'.work') as tmp:
        exe=Path(tmp)/'octave'
        env=dict(os.environ,TMPDIR=tmp)
        check_output(['g++','-std=c++17','-Wall','-Wextra','-Werror','-O3',ROOT/src[0],'-o',exe],env=env)
        data=check_output([exe],input=cuts(),env=env)
    assert all(sha256((ROOT/f).read_bytes()).hexdigest()==h for f,h in hashes.items())
    return dict(sources=hashes,**batch(data,products['results'],frozen,crest))
