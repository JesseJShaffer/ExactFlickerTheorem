"""Independent arithmetic checks for collar certificates, with exact row pricing."""
import sys
from pathlib import Path
from fractions import Fraction
from math import gcd,lcm,isqrt
from functools import cache
import json
from receiver import BASE,matrix,interval,exact_check,rows,divisors,QLOG

@cache
def getfile(name):
    return json.loads((BASE/'witnesses'/name).read_text())
@cache
def zero_source(name):
    a=getfile(name);seen={name}
    while 'zero_from' in a:
        k=a['zero_from'];assert k not in seen;seen.add(k);a=getfile(k)
    return a

@cache
def primes(n):
    b=bytearray(n+1)
    for d in range(2,isqrt(n)+1):
        if not b[d]:b[d*d::d]=b'\1'*((n-d*d)//d+1)
    return {i for i in range(2,n+1) if not b[i]}

def validated_zero(name):
    o=getfile(name);r=o['receipt'];source=zero_source(name)
    n,w,k,p=r['N'],r['W'],r['universe'],r['parameter']
    lo,hi,omin=interval(n,k,p)
    target=Fraction(source['x'].get('-1','0'));assert target==0
    v=[(int(t),Fraction(z)) for t,z in source['x'].items()]
    for s,z in v:
        assert z>0
        if s>0:
            assert lo<s<=hi and gcd(s,w)==1
            if omin:assert len(factor(s,n))>=omin
    return True

@cache
def factor(s,n):
    t=s;out=[]
    for p in sorted(primes(n)):
        if p*p>t:break
        while t%p==0:out.append(p);t//=p
    if t>1:assert t in primes(n);out.append(t)
    return out

def check(name):
    obj=getfile(name);r=obj['receipt'];n,w,k,p=r['N'],r['W'],r['universe'],r['parameter']
    assert r['target_label_queries']==0 and r['status']=='EXACT'
    if 'zero_from' in obj:
        assert Fraction(r['minimum'])==0
        return validated_zero(name)
    if 'direct_zero' in obj:
        assert r['minimum']=='0' and not obj['y'] and '-1' not in obj['x']
        raw=rows(n,w);acc={};lo,hi,omin=interval(n,k,p)
        law={int(s):Fraction(t) for s,t in obj['x'].items()}
        den=lcm(*(t.denominator for t in law.values()))
        for s,t in law.items():
            assert t>0 and gcd(abs(s),w)==1
            if s<0:assert 2<=-s<=n
            ff=factor(abs(s),n)
            if s>0:assert lo<s<=hi and len(ff)>=omin
            ds={1}
            for prime in ff:ds.update(d*prime for d in list(ds) if d*prime<=2*n)
            for d in ds:acc[d]=acc.get(d,0)+int(t*den)
        assert acc=={d:v*den for d,v in raw.items()}
        return True
    if 'union_generator' in obj:
        from scipy import sparse
        import numpy as np
        opts=obj['union_generator'];a,b,rr,keys,base=matrix(n,w,k,p,opts[0])
        for lim in opts[1:]:
            z,_,_,kk,_=matrix(n,w,k,p,lim)
            a=sparse.hstack((a,z[:,base:]),format='csc');keys=np.concatenate((keys,kk[base:]))
        assert obj['receipt']['minimum']=='0'
        assert not obj['y']
    else:
        a,b,rr,keys,_=matrix(n,w,k,p,tuple(obj['restricted_generator']) if 'restricted_generator' in obj else None)
    def mapped(key,z):
        m={int(t):i for i,t in enumerate(key)}
        return {m[int(j)]:Fraction(v) for j,v in z.items()}
    x=mapped(keys,obj['x']);y=mapped(rr,obj['y'])
    if 'restricted_generator' in obj:
        assert Fraction(r['minimum'])==0 and not y
    assert exact_check(a,b,x,y) and x.get(0,0)==Fraction(r['minimum'])
    return True

def independent_generation():
    # Cross-check all columns on a small, fully generated collar, including the
    # equality implication pruning against an independently derived criterion.
    for n,w in [(16,2),(18,6),(20,30),(24,35)]:
        a,b,rr,keys,b0=matrix(n,w,'BUF',1)
        lo,hi,_=interval(n,'BUF',1)
        from receiver import wheel_terms,count
        candidates={1}
        for p in sorted(primes(n)):
            if w%p==0:continue
            todo=set(candidates)
            while todo:
                t={x*p for x in todo if x*p<=hi}
                candidates|=t;todo=t
        truth=set()
        head={d:count(n,wheel_terms(w),d) for d in range(1,2*n+1) if gcd(d,w)==1 and (d<=n or d not in primes(2*n))}
        for s in candidates:
            if s<=lo:continue
            dd={d for d in head if s%d==0}
            if any(head[d]==0 for d in dd):continue
            if any(v%d==0 and head[v]==head[d] and v not in dd for d in dd for v in head):continue
            truth.add(s)
        assert truth==set(keys[b0:])
        for j in range(a.shape[1]):
            assert set(rr[a.indices[a.indptr[j]:a.indptr[j+1]]])=={d for d in rr if abs(keys[j])%d==0}

if __name__=='__main__':
    independent_generation()
    files=sorted((BASE/'witnesses').glob('*.json'))
    for f in files:check(f.name)
    print(f'PASS {len(files)} incidence optima; rational primal/dual checks; 4 independent donor enumeration checks')
