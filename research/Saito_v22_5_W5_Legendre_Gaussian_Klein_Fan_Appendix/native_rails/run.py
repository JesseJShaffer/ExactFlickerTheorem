"""Rebuild the native m=2,3,4 physical rank/semiprime and raw representation receipts."""
import argparse, hashlib, json, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
from math import comb,gcd,isqrt
from pathlib import Path
HERE=Path(__file__).resolve().parent
DEGS=(5,6,7);DENS=(15,21,28);HORIZON=250000
GROUPS=((1,500),(1,10000),(1,100000),(1,250000),(99901,100000),(249901,250000))
def bank(n):
    bits=bytearray([1])*(n+1);bits[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if bits[p]:bits[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if bits[p]]

def geode(d,r):
    T=d*(d+1)//2
    return sum((-1)**k*comb(r,k)*(T if k<d-1 else T-1 if k==d-1 else T-d) for k in range(d+1))
WEIGHTS={d:[geode(d,r) for r in range(12)] for d in DEGS}
def bounds(rank):
    vals=[]
    for d,den in zip(DEGS,DENS):
        num=sum(w*n for w,n in zip(WEIGHTS[d],rank));v=max(0,-(-num//den)) if d%2 else min(sum(rank),num//den)
        assert v<=rank[0] if d%2 else v>=rank[0];vals.append(v)
    return vals

def inverse(N,ps):
    L=N*N;U=L+2*N;out=[[0]*25,[0]*25];duplicates=[]
    for n in range(L+1,U+1):
        i=0 if n%12==1 else 1 if n%12==11 else -1
        if i<0:continue
        reps=[]
        for m in (2,3,4):
            a=N+m;s=a*a-(1 if i==0 else -1)*n
            if s<3 or s%3:continue
            k=isqrt(s//3)
            if 3*k*k==s and gcd(a,k)==1:reps.append([m,k])
        if not reps:continue
        rem=n;f=[]
        for p in ps:
            if p*p>rem:break
            while rem%p==0:f.append(p);rem//=p
        if rem>1:f.append(rem)
        assert all(p%12 in (1,11) for p in f)
        rec=out[i];r=sum(p*p<=n for p in set(f));rec[r]+=1
        if len(f)==2:rec[12+(2 if i else int(f[0]%12==11))]+=1
        rec[15]+=len(reps);rec[16]+=len(reps)*(len(f)==1);rec[17]+=len(reps)>1;rec[18]+=len(reps)>2
        for m,k in reps:rec[19+m-2]+=1;rec[22+m-2]+=len(f)==1
        if len(reps)>1 and len(f)==1:duplicates.append(dict(N=N,physical_prime=n,sheet='negative' if i else 'positive',m_k=reps))
    return out[0]+out[1],duplicates

def init():return dict(count=0,raw=[0]*25,ls=[0]*3,exact=[0]*3,positive=[0]*3,hit=0)
def seal(t):
    s=t['raw'];rank=s[:12];bounds_by=dict(zip(('G5','U6','G7'),t['ls']))
    return dict(shells=t['count'],physical_slots=sum(rank),physical_primes=rank[0],rank_histogram=rank,Omega2=sum(s[12:15]),Omega2_R1_R1=s[12],Omega2_R11_R11=s[13],Omega2_R1_R11=s[14],Omega2_squares=0,raw_representations=s[15],raw_prime_representations=s[16],multi_rep_physical_slots=s[17],three_rep_physical_slots=s[18],raw_reps_by_m_234=s[19:22],raw_prime_reps_by_m_234=s[22:25],sum_of_shell_by_rail_integer_bounds=bounds_by,pooled_rank_bounds=dict(zip(('G5','U6','G7'),bounds(rank))),shells_with_prime=t['hit'],shells_with_bound_equal_truth=dict(zip(('G5','U6','G7'),t['exact'])),shells_with_positive_bound=dict(zip(('G5','U6','G7'),t['positive'])))

def analyze(files):
    ps=bank(HORIZON);sample=set(range(1,65))|{128,1024,10000,100000,249999,250000};expected=1;hashword=hashlib.sha256();dups=[]
    tracker={(b,i):init() for b in GROUPS for i in (0,1,2)}
    for p in sorted(files):
        with p.open('rb') as f:
            for line in f:
                hashword.update(line);N,*x=map(int,line.split());assert len(x)==50 and N==expected;expected+=1
                pos,neg=x[:25],x[25:];union=[a+b for a,b in zip(pos,neg)]
                if N in sample or (N<=10000 and (pos[16]!=pos[0] or neg[16]!=neg[0])):
                    other,w=inverse(N,ps);assert x==other
                    if N<=10000:dups.extend(w)
                vals=[bounds(pos[:12]),bounds(neg[:12])];vals.append([a+b for a,b in zip(*vals)])
                for i,o in enumerate((pos,neg,union)):
                    assert sum(o[:12])+o[17]+o[18]==o[15] and o[0]<=o[16] and sum(o[19:22])==o[15] and sum(o[22:25])==o[16]
                    for b in GROUPS:
                        if not b[0]<=N<=b[1]:continue
                        t=tracker[b,i];t['count']+=1;t['hit']+=o[0]>0
                        for j,n in enumerate(o):t['raw'][j]+=n
                        for j,v in enumerate(vals[i]):t['ls'][j]+=v;t['exact'][j]+=v==o[0];t['positive'][j]+=v>0
    assert expected==HORIZON+1
    tabs={f'{a}..{b}':{key:seal(tracker[(a,b),i]) for i,key in enumerate(('native_positive_R1','negative_R11_control','signed_union'))} for a,b in GROUPS}
    prefix=tabs['1..10000']['native_positive_R1'];assert prefix['raw_prime_representations']==42160 and prefix['physical_primes']==42158
    return dict(evidence_class='EXACT_NATIVE_M234_PHYSICAL_RAIL_AND_FULL_SQUARE_CUTOFF_FACTORIZATION',native_form='positive (N+m)^2-3k^2, m=2,3,4; k>0; gcd(N+m,k)=1; odd physical n coprime to 3; N²<n<(N+1)². Separate negative-sheet and signed-union controls.',rank='distinct physical prime divisor p with p²<=n; no omitted head',bands=tabs,prefix_prime_multi_rep_examples=dups,independent_inverse_shells=sorted(sample),physical_serialized_row_sha256=hashword.hexdigest())

def main():
    cli=argparse.ArgumentParser();cli.add_argument('--parts',type=Path);cli.add_argument('--jobs',type=int,default=3);cli.add_argument('--check',action='store_true');v=cli.parse_args()
    if v.parts:res=analyze(v.parts.glob('*.rows'))
    else:
        with tempfile.TemporaryDirectory() as temp:
            d=Path(temp);exe=d/'census';subprocess.run(['g++','-O3','-std=c++17',str(HERE/'census.cpp'),'-o',str(exe)],check=True)
            def work(a):
                p=d/f'{a:06d}.rows'
                with p.open('wb') as f:subprocess.run([str(exe),str(a),str(min(HORIZON,a+4999))],stdout=f,check=True)
                return p
            with ThreadPoolExecutor(max_workers=v.jobs) as q:res=analyze(list(q.map(work,range(1,HORIZON+1,5000))))
    encoded=(json.dumps(res,sort_keys=True,indent=2)+'\n').encode();dest=HERE/'RESULTS.json'
    if v.check:assert encoded==dest.read_bytes()
    else:dest.write_bytes(encoded)
    print('Native positive-sheet m=2,3,4 receipt and signed controls verified.')
if __name__=='__main__':main()
