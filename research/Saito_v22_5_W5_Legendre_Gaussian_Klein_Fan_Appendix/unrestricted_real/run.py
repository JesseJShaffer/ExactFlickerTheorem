"""Replay the unbounded real-norm census, including physical and constructive controls."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import chain
from math import comb, gcd, isqrt, prod
from pathlib import Path
import argparse
import json
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LIMIT=250000
RANKS=12

def bank(limit):
    x=bytearray([1])*(limit+1);x[:2]=b'\0\0'
    for p in range(2,isqrt(limit)+1):
        if x[p]:x[p*p::p]=bytes((limit-p*p)//p+1)
    return x

def g(d,r):
    t=comb(d+1,2)
    return sum((-1)**k*comb(r,k)*(t if k<d-1 else t-1 if k==d-1 else t-d) for k in range(d+1))
WEIGHTS={d:[g(d,r) for r in range(RANKS)] for d in [5,6,7]}

def bounds(ranks):
    slots=sum(ranks);out=[]
    for d in (5,6,7):
        den=comb(d+1,2);v=sum(c*w for c,w in zip(ranks,WEIGHTS[d]));b=max(0,-(-v//den)) if d%2 else min(slots,v//den)
        assert b<=ranks[0] if d%2 else b>=ranks[0]
        out.append(b)
    return out

def independent_shell(N,ps):
    """Remove full prime powers on the complete odd shell. No subgroup parity shortcut."""
    L=N*N;U=L+2*N;base=L+1 if L%2==0 else L+2
    ms=list(range(base,U+1,2));res=ms.copy();fs=[[] for m in ms]
    for q in ps:
        if q==2:continue
        if q*q>U:break
        i=(-base*pow(2,-1,q))%q
        for j in range(i,len(ms),q):
            while res[j]%q==0:fs[j].append(q);res[j]//=q
    out=[0]*43
    for m,values,large in zip(ms,fs,res):
        if m%3==0:continue
        if large>1:values.append(large)
        assert prod(values)==m
        real=all(p%12 in (1,11) for p in values)
        if real:
            offset=0 if m%12==1 else 12
            out[offset+sum(p*p<=m for p in set(values))]+=1
        forms=4*real
        for bit,d in ((1,1),(2,3)):
            off=m-L;k=isqrt(off//d)
            if d*k*k==off and gcd(N,k)==1:forms|=bit
        if forms and len(values)==1 and m>5:out[24+forms]+=1
        if forms and len(values)==2:
            out[32+forms]+=1
            if real:out[40+(2 if m%12==11 else int(values[0]%12==11))]+=1
    return out

def mul(A,B):
    a,b=A;c,d=B
    return (a*c+3*b*d,a*d+b*c)

def witness():
    generators={11:(1,2),13:(4,1),23:(2,3),37:(7,2),47:(1,4),59:(4,5),61:(8,1)}
    assert all(abs(a*a-3*b*b)==p for p,(a,b) in generators.items())
    # Multiplicities use a consistent choice of conjugate above each prime.
    supports=[[11],[13],[11,23],[11,11,11],[11,13,23,37,47,59],[13,13,23,23,37,47,59],[11,11,11,37,47,59,61],[11,23,23,37,47,59,61]]
    out=[]
    for factors in supports:
        n=prod(factors);N=isqrt(n)
        if N>LIMIT or n==N*N:continue
        v=(1,0)
        for p in factors:v=mul(v,generators[p])
        while v[0]<N:v=mul(v,(2,1))
        a,k=v;assert k>0 and gcd(a,k)==1 and abs(a*a-3*k*k)==n and N*N<n<(N+1)**2
        local=[]
        for m in range(9):
            for sign in (1,-1):
                u=(N+m)**2-sign*n
                if u>0 and u%3==0:
                    z=isqrt(u//3)
                    if 3*z*z==u and gcd(N+m,z)==1:local.append([m,z,sign])
        out.append(dict(N=N,n=n,m=a-N,k=k,sign=1 if a*a-3*k*k>0 else -1,prime_factors=factors,finite_M8_all_witnesses=local))
    assert any(not e['finite_M8_all_witnesses'] and e['N']>1000 for e in out)
    return out

BANDS=((1,10000),(1,100000),(1,250000),(99901,100000),(249901,250000))

def group():return dict(n=0,rank=[[0]*12 for _ in range(2)],local=[[0]*3 for _ in range(2)],positive=[[0]*3 for _ in range(2)],exact=[[0]*3 for _ in range(2)],pm=[0]*8,om=[0]*8,pairs=[0]*3,hits=[0]*8)
def summarize(z):
    rails={}
    for i,rail in enumerate(('1','11')):
        hist=z['rank'][i];p=hist[0];r={'slots':sum(hist),'primes':p,'proper_source_rank':hist,'sum_of_per_shell_integer_bounds':dict(zip(('G5','U6','G7'),z['local'][i])),'band_pooled_bounds':dict(zip(('G5','U6','G7'),bounds(hist))),'shells_with_positive_bound':dict(zip(('G5','U6','G7'),z['positive'][i])),'shells_with_bound_equal_truth':dict(zip(('G5','U6','G7'),z['exact'][i]))}
        r['primes_exclusive_to_unrestricted_real']=p-(z['pm'][5]+z['pm'][6] if i==0 else 0)
        r['semiprimes']=sum(z['pairs'][:2]) if i==0 else z['pairs'][2]
        r['semiprimes_exclusive_to_unrestricted_real']=r['semiprimes']-(z['om'][5]+z['om'][6] if i==0 else 0)
        rails[rail]=r
    return dict(shells=z['n'],rail=rails,physical_prime_membership_mask_gt5=z['pm'],physical_Omega2_membership_mask=z['om'],N_shell_hit_mask_gt5=z['hits'],unrestricted_Omega2_unordered_pairs=dict(zip(('R1*R1','R11*R11','R1*R11'),z['pairs'])),Omega2_squares=0)

def analyze(paths):
    flags=bank(LIMIT);ps=[n for n in range(2,LIMIT+1) if flags[n]];anchors={1,2,3,13,64,257,10000,100000,249999,250000}
    ref={n:independent_shell(n,ps) for n in sorted(anchors)};groups={b:group() for b in (*BANDS,'prime_N','prime_N_gt5')};digest=sha256();missing=[[],[]];expected=1
    for path in sorted(paths):
        with path.open('rb') as f:
            for line in f:
                digest.update(line);N,*a=map(int,line.split());assert N==expected and len(a)==43;expected+=1
                if N in ref:assert a==ref[N],N
                ranks=[a[:12],a[12:24]];pm,om,pairs=a[24:32],a[32:40],a[40:43];assert sum(pairs)==sum(om[4:]) and pm[3]==pm[7]==om[3]==om[7]==0
                assert sum(x[0] for x in ranks)==sum(pm[4:]);live=[bounds(x) for x in ranks];hit=0
                for j,w in enumerate(pm):
                    if w:hit|=j
                if not hit&4:missing[0].append(N)
                if not hit:missing[1].append(N)
                keys=[b for b in BANDS if b[0]<=N<=b[1]]
                if flags[N]:keys.append('prime_N')
                if N>5 and flags[N]:keys.append('prime_N_gt5')
                for key in keys:
                    z=groups[key];z['n']+=1;z['hits'][hit]+=1
                    for i in range(2):
                        for k,c in enumerate(ranks[i]):z['rank'][i][k]+=c
                        for k,v in enumerate(live[i]):z['local'][i][k]+=v;z['positive'][i][k]+=v>0;z['exact'][i][k]+=v==ranks[i][0]
                    for k in range(8):z['pm'][k]+=pm[k];z['om'][k]+=om[k]
                    for k in range(3):z['pairs'][k]+=pairs[k]
    assert expected==LIMIT+1
    return dict(scope='Unrestricted positive addresses coprime to six in strict consecutive-square shells. All norm-factor primes lie in R1/R11. Physical prime masks use q>5. Adding the lower unit prime 5 adds one Gaussian-only physical address at N=2. No square can lie inside a shell.',mask_bits=['anchored N^2+k^2','anchored N^2+3k^2','unrestricted absolute real norm'],raw_ascending_row_sha256=digest.hexdigest(),independent_full_valuation_shells=sorted(ref),candidate_missing_N_gt5={'unrestricted_real':missing[0],'three_channel_union':missing[1]},witnesses=witness(),bands={f'{b[0]}..{b[1]}' if isinstance(b,tuple) else b:summarize(z) for b,z in groups.items()})

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--write',action='store_true');ap.add_argument('--parts',type=Path);ap.add_argument('--jobs',type=int,default=3);args=ap.parse_args()
    if args.parts:res=analyze(args.parts.glob('*.rows'))
    else:
        with tempfile.TemporaryDirectory() as d:
            folder=Path(d);exe=folder/'census';subprocess.run(['g++','-std=c++17','-O3',str(HERE/'census.cpp'),'-o',str(exe)],check=True)
            def work(a):
                fn=folder/f'{a:06d}.rows'
                with fn.open('wb') as f:subprocess.run([str(exe),str(a),str(min(LIMIT,a+4999))],stdout=f,check=True)
                return fn
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:res=analyze(list(pool.map(work,range(1,LIMIT+1,5000))))
    data=(json.dumps(res,sort_keys=True,indent=2)+'\n').encode();dest=HERE/'RESULTS.json'
    if args.write:dest.write_bytes(data)
    else:assert dest.read_bytes()==data
    print('Unrestricted signed-norm census: all 250,000 shells passed.')
if __name__=='__main__':main()
