"""Create per-shell receipts and reproduce the three physical bands with integer arithmetic."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
from math import comb,gcd,isqrt,prod
import argparse,gzip,json,tempfile,subprocess
from contextlib import ExitStack
from concurrent.futures import ThreadPoolExecutor
from itertools import chain

HERE=Path(__file__).resolve().parent
DEPTH=(-1,0,1,2,4,8)
NAMES=('Unit','P-A','P-B','SQ-A','SQ-B','SQ/SQ','C-A','SQ-A/C-A','SQ-B/C-A','C/C','P/SQ','P/C','SQ/C','P/SQ/C')
OTHER=('P2_plus_plus','P2_minus_minus','P2_plus_plus_squares','P2_minus_minus_squares','any_minus_source_or_cofactor','representations','multiply_represented_slots','three_or_more_representations','max_representations')
COLS=NAMES+tuple('rank_'+str(i) for i in range(13))+OTHER
BANDS=((1,100),(101,1000),(1001,10000),(1,10000),(10001,25000),(25001,50000),(50001,99900),(99901,100000),(1,100000),(100001,150000),(150001,200000),(200001,249900),(249901,250000),(1,250000))

def geode(d,r):
    T=d*(d+1)//2
    return sum(((-1)**k)*(T if k<d-1 else T-1 if k==d-1 else T-d)*comb(r,k) for k in range(d+1))
G={d:[geode(d,r) for r in range(13)] for d in (5,6,7)}

def metrics(hist):
    ranks=hist[14:27];ns=sum(ranks);assert ns==sum(hist[:14]) and ranks[0]==hist[1]
    out={'slots':ns,'primes':hist[1],'rank':ranks,'species':dict(zip(NAMES,hist[:14])),**dict(zip(OTHER,hist[27:]))}
    for d in G:
        denom=d*(d+1)//2;num=sum(a*b for a,b in zip(ranks,G[d]));floor=num//denom
        bound=max(0,-(-num//denom)) if d%2 else min(ns,floor)
        if d%2:assert bound<=hist[1]
        else:assert bound>=hist[1]
        out[('G' if d%2 else 'U')+str(d)]={'weighted_sum':num,'denominator':denom,'integer_bound':bound}
    return out

def ratio(a,b):
    return None if b==0 else str(Fraction(a,b))

def species_ref(values):
    ex=Counter(values);singles=sum(e==1 for e in ex.values());evens=sum(e%2==0 for e in ex.values());odds=sum(e>1 and e%2>0 for e in ex.values());depth=sum((e-3)//2 for e in ex.values() if e>3 and e%2)
    if not values:return 0
    if not evens and not odds:return 1 if singles==1 else 2
    if not singles and not odds:return (3 if len(values)==2 else 4) if evens==1 else 5
    if not singles and not evens:return 9 if odds>1 else 6 if depth==0 else 7 if depth==1 else 8
    return {(True,True,False):10,(True,False,True):11,(False,True,True):12,(True,True,True):13}[bool(singles),bool(evens),bool(odds)]

def reference(N):
    L=N*N;U=L+2*N;result={j:[0]*len(COLS) for j in DEPTH}
    for n in range(L+1,U+1):
        if n%4!=1:continue
        rest=n;fs=[];d=2
        while d*d<=rest:
            while rest%d==0:fs.append(d);rest//=d
            d=d+1 if d==2 else d+2
        if rest>1:fs.append(rest)
        assert prod(fs)==n
        reps=[]
        for j in range(9):
            a=N-j;rem=n-a*a
            if rem<=0:continue
            k=isqrt(rem)
            if k*k==rem and gcd(a,k)==1 and (a-k)%2:reps.append(j)
        for j in DEPTH:
            c=sum(k<=j for k in reps)
            if j>=0 and not c:continue
            x=result[j];x[species_ref(fs)]+=1;x[14+sum(p*p<=n for p in set(fs))]+=1
            if len(fs)==2:
                m=fs[0]%4==3;assert m==(fs[1]%4==3);x[27+int(m)]+=1
                if fs[0]==fs[1]:x[29+int(m)]+=1
            x[31]+=any(p%4==3 for p in fs);x[32]+=c;x[33]+=c>=2;x[34]+=c>=3;x[35]=max(x[35],c)
    return result

def produce(raw):
    aggs={(a,b,j):[0]*len(COLS) for a,b in BANDS for j in DEPTH};bounds=Counter();nrows=0;checks=0
    previous=None; touched=0; signalled=set()
    stack=ExitStack()
    temp_paths=[]
    def output(name,header):
        dest=HERE/name;temp=dest.with_suffix('.next');temp_paths.append((temp,dest))
        f=stack.enter_context(temp.open('wb'));z=stack.enter_context(gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0,compresslevel=5));z.write((header+'\n').encode());return z
    density=output('density_by_shell.csv.gz','N,J,slots,primes');full=output('tomography_by_shell.csv.gz','N,J,'+','.join(COLS))
    for line in raw:
        N,J,*hist=map(int,line.split()); assert len(hist)==len(COLS)
        if N!=previous:
            assert N==touched+1;touched+=1; signalled={};active=[(a,b) for a,b in BANDS if a<=N<=b];
            small=reference(N) if N<=64 or N in (97,128,257,1024) else None;previous=N
        if small is not None:assert hist==small[J],(N,J,hist,small[J]);checks+=1
        assert J==DEPTH[len(signalled)];signalled[J]=True
        ns=sum(hist[:14]);ranks=hist[14:27];assert ns==sum(ranks) and ranks[0]==hist[1]
        density.write(f'{N},{J},{ns},{hist[1]}\n'.encode());full.write(line.strip().replace(' ',',').encode()+b'\n');nrows+=1
        weights={d:sum(r*w for r,w in zip(ranks,G[d])) for d in G};lo5=max(0,-(-weights[5]//15));lo7=max(0,-(-weights[7]//28));up6=min(ns,weights[6]//21)
        assert max(lo5,lo7)<=hist[1]<=up6
        if J==-1:
            assert ns==(N*N+2*N+3)//4-(N*N+3)//4
            baseline=[ns,hist[1]]
        else:assert ns<=baseline[0] and hist[1]<=baseline[1] and not hist[31] and not hist[28] and not hist[30]
        for a,b in active:
                z=aggs[a,b,J]
                for i,v in enumerate(hist[:-1]):z[i]+=v
                z[-1]=max(z[-1],hist[-1]);bounds[a,b,J,'G5']+=lo5;bounds[a,b,J,'G7']+=lo7;bounds[a,b,J,'U6']+=up6
    stack.close()
    assert nrows==1500000 and touched==250000
    for src,dest in temp_paths:src.replace(dest)
    groups={}
    for a,b in BANDS:
        group={};base=metrics(aggs[a,b,-1]);slots=base['slots'];truth=base['primes']
        for j in DEPTH:
            m=metrics(aggs[a,b,j]);s=m['slots'];p=m['primes'];m['prime_density']=ratio(p,s);m['enrichment_vs_W_plus']=ratio(p*slots,truth*s);m['prime_capture_fraction_of_W_plus']=ratio(p,truth)
            m['strict_P2_minus_minus_fraction']=ratio(m['P2_minus_minus']-m['P2_minus_minus_squares'],(m['P2_minus_minus']+m['P2_plus_plus']-m['P2_plus_plus_squares']-m['P2_minus_minus_squares']))
            for d in ('G5','G7','U6'):
                nb=bounds[a,b,j,d];m[d]['sum_of_per_shell_integer_bounds']=nb;m[d]['bound_per_slot']=ratio(nb,s);m[d]['bound_to_true_primes']=ratio(nb,p)
            group[str(j)]=m
        groups[f'{a}..{b}']=group
    summary={'evidence_class':'EXACT_PHYSICAL_FACTORIZATION_AND_DEDUPLICATED_GAUSSIAN_CENSUS','shell_count':touched,'per_carrier_rows':nrows,'small_independent_reference_rows':checks,'rank_definition':'number of distinct prime divisors q of physical m satisfying q*q<=m; no omitted head','species_order':NAMES,'bands':groups}
    (HERE/'tomography.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')


def run():
    parser=argparse.ArgumentParser();parser.add_argument('--raw',type=Path,nargs='+');parser.add_argument('--jobs',type=int,default=3);args=parser.parse_args()
    if args.raw:
        with ExitStack() as stack:produce(chain.from_iterable(stack.enter_context(p.open()) for p in args.raw))
        return
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp);exe=tmp/'census';subprocess.run(['g++','-std=c++17','-O3',str(HERE/'census.cpp'),'-o',str(exe)],check=True)
        def segment(start):
            path=tmp/f'{start:07}.rows';stop=min(250000,start+4999)
            with path.open('wb') as out:subprocess.run([str(exe),str(start),str(stop)],check=True,stdout=out)
            return path
        with ThreadPoolExecutor(max_workers=max(1,args.jobs)) as pool,ExitStack() as stack:
            # The map preserves ascending shell order for every worker count.
            produce(chain.from_iterable(stack.enter_context(path.open()) for path in pool.map(segment,range(1,250001,5000))))
if __name__=='__main__':run()
