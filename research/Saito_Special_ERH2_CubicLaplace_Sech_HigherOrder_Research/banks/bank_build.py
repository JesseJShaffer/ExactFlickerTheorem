"""Build the segmented integer bank and independently audit every endpoint."""
from functools import cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import json, subprocess, sys, time
from mpmath.ctx_iv import MPIntervalContext

ROOT=Path(__file__).resolve().parent
DS=(163,427,643,1007,1307,1451,1723,10007,20011,30011,50023,100003,100151)
EXTRA=()
PAIRS=((163,427),(163,1451),(427,643),(1007,1451),(1307,1723),(1451,1723),(10007,20011),(30011,50023))
S=1<<48
@cache
def pi_count(x):
    if x<2:return 0
    r=isqrt(x)
    points=list(range(1,r+1))+[x//j for j in range(1,r+1) if x//j>r]
    points.sort(reverse=True)
    t={v:v-1 for v in points}
    for p in range(2,r+1):
        if t[p]==t[p-1]:continue
        a=t[p-1]
        for v in points:
            if v<p*p:break
            t[v]-=t[v//p]-a
    return t[x]
def jobs():
    ret=[]
    for d in DS:
        cuts={isqrt(d**t) for t in (1,2,3,4)}
        if d<=1723:cuts.update((isqrt(d**5),d**3))
        if d==10007:cuts.add(5000000)
        if d>20011:cuts.update((50000000,250000000))
        ret.append((d,0,sorted(cuts)))
    for d,f in PAIRS:
        cuts={d*f if d<10007 else 50000000}
        if (d,f)==(163,427):cuts.add(min(isqrt((d*f)**3),25000000))
        ret.append((d,f,sorted(cuts)))
    return ret
def inputs():
    iv=MPIntervalContext();iv.dps=53
    def floor(x):
        a,b=int(x.a),int(x.b)
        assert a==b;return a
    logs=[floor(iv.log(2**k)*S) if k else 0 for k in range(35)]
    anchors=[floor(iv.log(iv.mpf((1<<15)+j)/(1<<15))*S) if j else 0 for j in range(1<<15)]
    edges=[1]+[floor(iv.exp(iv.mpf(j)/16))+1 for j in range(1,382)]
    j=jobs()
    data=['35 '+str(len(edges)),' '.join(map(str,logs)),' '.join(map(str,anchors)),' '.join(map(str,edges)),str(len(j))]
    data+=[' '.join(map(str,[a,b,len(xs),*xs]))for a,b,xs in j]
    return '\n'.join(data)+'\n',edges
def primes_list(x):
    flags=bytearray([1])*(x+1)
    for p in range(2,isqrt(x)+1):
        if flags[p]:flags[p*p::p]=bytes((x-p*p)//p+1)
    return [p for p in range(2,x+1)if flags[p]]
def build(raw):
    data,edges=inputs()
    with TemporaryDirectory() as name:
        exe=Path(name)/'prefix'
        subprocess.run(['c++','-O3','-std=c++17',str(ROOT/'bank.cpp'),'-o',str(exe)],check=True)
        with raw.open('w') as f:
            subprocess.run([str(exe)],input=data,stdout=f,text=True,check=True)
    return edges
def certify(raw,edges,output):
    _,roots=inputs() if edges is None else (0,edges)
    factors={d:[p for p in primes_list(d) if d%p==0]for d in DS+EXTRA}
    def euler(n,d):
        c=1
        for p in factors[d]:
            r=pow(n%p,(p-1)//2,p);c*=r if r<2 else -1
        return c
    def prod(f):
        v=1
        for p in f:v*=p
        return v
    for d in DS+EXTRA:assert prod(factors[d])==d and d%4==3
    for d,f in PAIRS:assert all(f%p for p in factors[d])
    chars={};records={};powerbank=[]
    maximum=max(max(h)for _,_,h in jobs())
    for p in primes_list(isqrt(maximum)):
        n=p*p;e=2
        while n<=maximum:
            powerbank.append((n,p,e));n*=p;e+=1
    powerbank.sort()
    for line in raw.read_text().splitlines():
        t=line.split()
        if t[0]=='C':
            d=int(t[1]);chars[d]=[euler(r,d)for r in range(d)]
            assert t[2]==''.join(str(1+c)for c in chars[d])
        elif t[0]=='P':
            d,f,h,np,nh,*hist=map(int,t[1:])
            assert np==pi_count(h)
            counts=[0]*5
            for n,p,e in powerbank:
                if n>h:break
                w=(1+chars[d][p%d]**e)*(1+chars[f][p%f]**e if f else 1)
                counts[w]+=1
            assert sum(counts)==nh and counts==hist
            key=f'{d},{f},{h}'
            assert key not in records
            row=records[key]={'X':h,'D':[d,f]if f else [d],'pi':np,'higher':nh,'higher_weight_histogram':hist,'moments':[]}
        else:
            assert t[0]=='B'
            b,count,*m=map(int,t[1:]);assert len(m)==13 and all(v>=w>=0 for v,w in zip(m,m[1:]))
            row['moments'].append([b,count,*m])
    assert len(records)==sum(len(h) for _,_,h in jobs()) and len(chars)==len(DS)
    bank={'evidence_class':'CERTIFIED_FINITE','mass_scale':1<<70,'clock_scale':S,'clock_error_ticks':64,'bins_per_nat':16,
          'degrees':12,'edges':roots,'records':records,'character_audit':{str(d):{'factors':factors[d],'verified_residues':d,
             'euler_checksum':sha256(bytes(v+1 for v in chars[d])).hexdigest()}for d in DS+EXTRA}}
    output.write_text(json.dumps(bank,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':
    with TemporaryDirectory() as name:
        raw=Path(name)/'raw';edges=build(raw);certify(raw,edges,Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'bank.json')
