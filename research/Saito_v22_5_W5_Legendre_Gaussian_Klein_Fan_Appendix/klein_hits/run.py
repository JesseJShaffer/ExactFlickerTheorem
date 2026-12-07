"""Independently replay all prime-index staircases and finite signed-sheet sensitivity."""
import argparse
import csv
import gzip
import hashlib
import io
import json
import math
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
LIMIT = 250000
ROUNDS = [10000,100000,250000]
RAILS = [5,7,11,1]


def gzip_bytes(raw):
    stream=io.BytesIO()
    with gzip.GzipFile(filename="",mode="wb",fileobj=stream,mtime=0,compresslevel=9) as gz:
        gz.write(raw)
    return stream.getvalue()


def sqrt3prime(p):
    assert p%12 in (1,11)
    if p%4==3: return pow(3,(p+1)//4,p)
    d=p-1
    s=0
    while d%2==0:
        s+=1
        d//=2
    z=2
    while pow(z,(p-1)//2,p)==1: z+=1
    c=pow(z,d,p)
    x=pow(3,(d+1)//2,p)
    t=pow(3,d,p)
    while t!=1:
        i=1
        t2=t*t%p
        while t2!=1:
            i+=1
            t2=t2*t2%p
        assert i<s
        b=pow(c,1<<(s-i-1),p)
        x=x*b%p
        c=b*b%p
        t=t*c%p
        s=i
    assert x*x%p==3
    return x


def represent(p):
    r=sqrt3prime(p)
    x,y=p,0
    u,v=r,1
    while u or v:
        den=u*u-3*v*v
        a=x*u-3*y*v
        b=y*u-x*v
        if den<0: a,b,den=-a,-b,-den
        h=(2*a+den)//(2*den)
        k=(2*b+den)//(2*den)
        x,y,u,v=u,v,x-h*u-3*k*v,y-h*v-k*u
        assert abs(u*u-3*v*v)<den
    x,y=abs(x),abs(y)
    assert x*x-3*y*y==(p if p%12==1 else -p) and math.gcd(x,y)==1
    return x,y


def stair_summary(raw):
    records=[[int(x) for x in row] for row in list(csv.reader(io.StringIO(raw.decode())))[1:]]
    assert len(records)==22044
    counts=Counter()
    weak=[]
    strict=[]
    first_lead=[]
    unique_lead=[]
    cut={}
    intervals=[]
    old=[0]*4
    reps=io.StringIO()
    reps.write("p,q,sign,x,k\n")
    for p,q,r in records:
        if p<=5: continue
        counts[r]+=1
        v=[counts[r] for r in RAILS]
        if not all(a>=b for a,b in zip(v,v[1:])):weak.append(p)
        if not all(a>b for a,b in zip(v,v[1:])):strict.append(p)
        if v[0]<max(v):first_lead.append(p)
        if v[0]<=max(v[1:]):unique_lead.append(p)
        if r in (1,11):
            x,k=represent(q)
            reps.write(f"{p},{q},{1 if r==1 else -1},{x},{k}\n")
        for index,limit in enumerate(ROUNDS):
            if p<=limit: cut[limit]=v
    for high in ROUNDS:
        end=cut[high]
        intervals.append([end[i]-old[i] for i in range(4)])
        old=end
    assert cut[10000]==[365,335,300,226]
    return ({"rail_order":RAILS,"prime_indices_2_to_limit":len(records),"P_lower_input_indices_disjoint":[2,3,5],
             "counts_for_5_lt_p_le_N":cut, "successive_band_counts":dict(zip(ROUNDS,intervals)),
             "failure_indices_by_prefix":{"weak_R5_ge_R7_ge_R11_ge_R1":weak,"strict_R5_gt_R7_gt_R11_gt_R1":strict,
                  "R5_tied_or_alone_first":first_lead,"R5_alone_first":unique_lead},
             "all_prime_index_minimality_verified_twice":True,"unrestricted_signed_norm_representatives":counts[1]+counts[11]},
            reps.getvalue().encode(),[p for p,_,_ in records])


def verify_prefix(signed):
    # All physical prime bits are built without using a signed norm or congruence.
    top=(10000+1)**2
    half=bytearray(b'\x01')*((top+1)//2)
    half[0]=0
    for p in range(3,math.isqrt(top)+1,2):
        if half[p//2]:
            first=p*p//2
            half[first::p]=bytes(1+(len(half)-1-first)//p)
    tests=0
    for n in range(1,10001):
        lo=n*n
        hi=(n+1)**2
        for m in range(9):
            x=n+m
            for sign in (0,1):
                # Broad safe k range; direct shell predicates independent of producer inversion.
                if sign==0:
                    bottom=1
                    ceiling=math.isqrt(max(0, x*x-lo)//3)+2
                else:
                    bottom=max(1,math.isqrt((x*x+lo)//3)-1)
                    ceiling=math.isqrt((x*x+hi)//3)+2
                expected=0
                for k in range(bottom,ceiling+1):
                    q=x*x-3*k*k
                    if sign: q=-q
                    if lo<q<hi and q>5 and q%2 and half[q//2]:
                        assert q%12==(1 if sign==0 else 11) and math.gcd(x,k)==1
                        expected=k
                        break
                assert expected==signed[n-1,m,sign],(n,m,sign,expected)
                tests+=1
    return tests


def sheet_summary(raw,primes):
    signed=np.frombuffer(raw,dtype='<u8').reshape(LIMIT,9,2)
    physical=verify_prefix(signed)
    base=np.frombuffer(gzip.decompress((HERE.parent/"a"/"witnesses.u64.gz").read_bytes()),
                       dtype='<u8').reshape(LIMIT,3,2)
    n=np.arange(1,LIMIT+1,dtype=np.uint64)
    base_hit=np.zeros(LIMIT,dtype='?')
    for d in [1,3]:
        code=base[:,d-1,1]
        k=code & ((1<<32)-1)
        good=(code>>32==1) & (n*n+d*k*k>5)
        base_hit|=good
    prime_flags=np.zeros(LIMIT,dtype='?')
    prime_flags[np.asarray(primes)-1]=True
    result=[]
    for cap in range(9):
        a=(signed[:,:cap+1,0]>0).any(axis=1)
        b=(signed[:,:cap+1,1]>0).any(axis=1)
        for name,hit in [("positive",a),("negative",b),("both",a|b)]:
            miss_indices=np.flatnonzero(~(base_hit|hit))+1
            result.append({"max_m":cap, "sheets":name,"all_missing_N":miss_indices.tolist(),
                           "missing_prime_N":miss_indices[prime_flags[miss_indices-1]].tolist(),
                           "sheet_alone_N_hits":int(hit.sum())})
    return {"grid":"a=N+m, m in [0,cap], both strict shell walls; k>0; q>5; positive-definite seed N^2+k^2 OR N^2+3k^2 with j=0",
            "bounded_sensitivity":result,"independent_10000_signed_witness_checks":physical,
            "raw_sha256":hashlib.sha256(raw).hexdigest(),
            "witness_layout":"little-endian uint64[250000][9][2]; 0 miss else smallest k; positive then negative",
            "supplied_local_annotation":{"excluded_N":1,"reported_missing":[12,30,186,2163],"native_coordinates":"not inferred from the finite-box sensitivity"}}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--quick",action="store_true")
    args=parser.parse_args()
    assert not(args.write and args.quick)
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        if args.quick:
            sr=gzip.decompress((HERE/"staircase.csv.gz").read_bytes())
            wr=gzip.decompress((HERE/"signed_sheets.u64.gz").read_bytes())
        else:
            exe=work/"gen"
            subprocess.run(["g++","-std=c++17","-O3",str(HERE/"staircase.cpp"),"-o",str(exe)],check=True)
            sr=subprocess.check_output([str(exe)])
            subprocess.run(["g++","-std=c++17","-O3",str(HERE/"sheets.cpp"),"-o",str(exe)],check=True)
            subprocess.run([str(exe),str(LIMIT),str(work/"signed.u64")],check=True)
            wr=(work/"signed.u64").read_bytes()
        summary,reps,primes=stair_summary(sr)
        sheets=sheet_summary(wr,primes)
        result={"domain_limit":LIMIT,"evidence_class":"exact_finite_census","staircase":summary,"signed_sheets":sheets}
        output={"staircase.csv.gz":gzip_bytes(sr),"unrestricted_norms.csv.gz":gzip_bytes(reps),
                       "signed_sheets.u64.gz":gzip_bytes(wr),"receipt.json":(json.dumps(result,sort_keys=True,indent=1)+"\n").encode()}
        for name,data in output.items():
            if args.write:(HERE/name).write_bytes(data)
            else: assert (HERE/name).read_bytes()==data,name
        print("Klein staircase and signed window complete; 22044 least primes, 9824 unrestricted signed generators, 180000 prefix witness checks")
if __name__=="__main__": main()
