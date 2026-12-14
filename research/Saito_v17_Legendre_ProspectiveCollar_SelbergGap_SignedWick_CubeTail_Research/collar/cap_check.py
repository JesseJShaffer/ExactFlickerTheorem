"""Independent direct prime-factor and moment verification for paired cap laws."""
from fractions import Fraction as F
from collections import Counter
from functools import cache
from math import gcd,isqrt,lcm
import json
from pathlib import Path
from post_budget import BASE,Bint,SCALE,QLOG,seal
from logs_v16 import log_interval
from groups16 import partition
import sys
sys.set_int_max_str_digits(0)
@cache
def primes(n):
    s=bytearray(n+1)
    for p in range(2,isqrt(n)+1):
        if not s[p]:s[p*p::p]=b'\1'*((n-p*p)//p+1)
    return tuple(p for p in range(2,n+1) if not s[p])
@cache
def fac(s,n):
    m=s;omega=0;divs=[1]
    for p in primes(n):
        if p*p>m:break
        old=list(divs);pk=1
        while m%p==0:
            m//=p;pk*=p;omega+=1
            divs.extend(d*pk for d in old if d*pk<=2*n)
    if m>1:
        assert m<=n
        omega+=1;divs.extend(d*m for d in list(divs) if d*m<=2*n)
    return omega,divs
@cache
def raw(n,w):
    # Independent *post* physical counting on raw divisors.
    zz=set(primes(2*n));L=n*n;U=L+2*n
    ans={}
    for d in range(1,2*n+1):
        if gcd(d,w)>1 or d>n and d in zz:continue
        ans[d]=sum(gcd(t,w)==1 for t in range((L//d+1)*d,U+1,d))
    return ans
def inspect(path):
    o=json.loads(path.read_text());n=o['N'];w=o['W'];kind=o['universe'];law={int(s):F(v) for s,v in o['law'].items()}
    den=lcm(*(v.denominator for v in law.values()));moment=Counter()
    mixed={};lo=hi=F(0)
    for s,v in law.items():
        assert v>0 and s!=-1 and gcd(abs(s),w)==1
        om,ds=fac(abs(s),n)
        if s<0:
            assert 2<=-s<=n
            l,h=log_interval(n*n,-s)
            lo+=v*F(l,SCALE);hi+=v*F(h,SCALE)
            mixed[-s]=v*F(h,SCALE)
        elif kind=='BUF':
            assert n*n-8*n<s<=n*n+10*n
        else:assert om>=3 and s<=n*n+2*n
        vi=int(v*den)
        for d in ds:moment[d]+=vi
    assert all(moment[d]==v*den for d,v in raw(n,w).items())
    assert [str(lo),str(hi)]==o['charge_interval']
    caps={}
    for family in ('Fib','Lucas','Heron3'):
        groups=partition(n,w,family)
        # Independent row construction from all legal multipliers; verify exhaustive,
        # disjoint band membership and the harmonic denominator of each separate band.
        atoms={d:j for j,ds in groups.items() for d in ds}
        assert len(atoms)==sum(map(len,groups.values()))
        head=[d for d in range(2,n+1) if gcd(d,w)==1]
        assert set(head)==set(atoms)
        H=Counter();P=Counter()
        for d in head:
            j=atoms[d];H[j]+=F(2*n,d);P[j]+=mixed.get(d,F(0))
        caps[family]=max(P[j]/h for j,h in H.items())
    assert caps['Heron3']==F(o['cap_upper'])
    return (lo,hi),caps
def run():
    seal();rows=[]
    paths=sorted(BASE.glob('heron_*_*.json'))
    for n,w,prefix in [(32768,6,'heron_'),(8192,2,'smallheron_')]:
      for k in ['BUF','OMEGA3']:
        fs=sorted(BASE.glob(prefix+k+'_[0-9]*.json'))
        if len(fs)<2:continue
        (l0,h0),c0=inspect(fs[0]);(l1,h1),c1=inspect(fs[-1])
        bl,bh=Bint(n,w);assert h0<F(bl,SCALE)<=F(bh,SCALE)<l1
        combined={f:max(c0[f],c1[f]) for f in c0}
        # An outward enclosure of the optimum; the ceiling upper bounds come
        # from interpolation and the floor follows by summing all band caps.
        H=sum((F(2*n,d) for d in range(2,n+1) if gcd(d,w)==1),F())
        rows.append({'N':n,'W':w,'universe':k,'common_lower_ticks66':str(F(bl,SCALE)/H*QLOG//1),
            'upper_ticks66':{f:str(-(-v*QLOG//1)) for f,v in combined.items()},
            'exact_B_interval':[str(F(bl,SCALE)),str(F(bh,SCALE))],'evidence_class':'RETROSPECTIVE_CONTROL'})
    (BASE/'cap_checks.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
    return rows
if __name__=='__main__':
    for r in run():print(r['N'],r['universe'],{k:int(v)/QLOG for k,v in r['upper_ticks66'].items()},'lower',int(r['common_lower_ticks66'])/QLOG)
