"""Re-evaluate the confirmed native #030 coordinates and independently reproduce both smoke boxes."""
import argparse
import gzip
import hashlib
import io
import json
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path

import numpy as np

HERE=Path(__file__).resolve().parent
LIMIT=250000
NATIVE=(2,3,4)
ALLOWED=((1,5),(1,7),(1,11))


def compressed(raw):
    f=io.BytesIO()
    with gzip.GzipFile(filename="",mode="wb",fileobj=f,mtime=0,compresslevel=9) as z:
        z.write(raw)
    return f.getvalue()


def in_shell(n,channel,offsets):
    lo=n*n
    hi=(n+1)**2
    if channel<2:
        d=[1,3][channel]
        for k in range(1,isqrt(2*n//d)+1):
            q=lo+d*k*k
            if gcd(n,k)==1 and gcd(q,6)==1:
                yield 0,k,q
    else:
        for m in offsets:
            a=n+m
            # Inclusive direct comparison against strict physical walls for every trial.
            for k in range(1,isqrt(max(0,a*a-lo)//3)+1):
                q=a*a-3*k*k
                if lo<q<hi and gcd(a,k)==1 and gcd(q,6)==1:
                    yield m,k,q


def primes_array(high):
    arr=bytearray(b'\1')*((high+1)//2)
    arr[0]=0
    for p in range(3,isqrt(high)+1,2):
        if arr[p//2]:
            a=p*p//2
            arr[a::p]=bytes(1+(len(arr)-1-a)//p)
    return arr


def immunity():
    bank_bits=primes_array(501)
    bank=[2]+[p for p in range(3,502,2) if bank_bits[p//2]]
    @lru_cache(None)
    def factors(q):
        r=q
        result=[]
        for p in bank:
            if p*p>r: break
            while r%p==0:
                result.append(p)
                r//=p
        if r>1: result.append(r)
        return result
    forb_primes=[[p for p in bank if 7<=p<=500 and p%12 not in residues] for residues in ALLOWED]
    modulus_checks=[0,0,0]
    modulus_hits=[0,0,0]
    raw=[0,0,0]
    lower=[0,0,0]
    forbidden=[0,0,0]
    document=io.StringIO()
    document.write("N,channel,m,k,value,factors_with_multiplicity\n")
    for n in range(2,501):
        for c in range(3):
            for m,k,q in in_shell(n,c,range(2,10)):
                fs=factors(q)
                for forbidden_prime in forb_primes[c]:
                    modulus_checks[c]+=1
                    modulus_hits[c]+=q%forbidden_prime==0
                lower[c]+=5 in fs
                forbidden[c]+=any(p%12 not in ALLOWED[c] for p in fs)
                raw[c]+=1
                document.write(f"{n},{c+1},{m},{k},{q},{'*'.join(map(str,fs))}\n")
    assert raw==[4268,1841,3665] and forbidden==[0,0,0]
    assert modulus_checks==[209132,86527,168590] and sum(modulus_checks)==464249
    assert modulus_hits==[0,0,0]
    return {"independent_forbidden_q_prime_range_inclusive":[7,500],
            "forbidden_primes_tested_per_channel":[len(fps) for fps in forb_primes],
            "witness_times_q_modulo_checks":modulus_checks,"modulo_test_total":sum(modulus_checks),
            "forbidden_modulo_zero_counts":modulus_hits,
            "N_inclusive":[2,500],"indefinite_m_inclusive":[2,9],"sign":"positive",
            "raw_primitive_unit_representations":raw,"any_forbidden_divisor":forbidden,
            "representations_containing_lower_factor_5":lower,"total":sum(raw),
            "allowed_prime_factor_residues_mod_12":ALLOWED},document.getvalue().encode()


def smoke(native_hits):
    bank=primes_array(10001**2)
    reps=[0,0,0]
    num=[0,0,0]
    total_distinct=[0,0,0]
    missing=[]
    jointly=[]
    lower=0
    for n in range(2,10001):
        good=[]
        prime_values=set()
        for c in range(3):
            distinct=set()
            for _,_,q in in_shell(n,c,NATIVE):
                if bank[q//2]:
                    reps[c]+=1
                    distinct.add(q)
                    if q==5:lower+=1
            total_distinct[c]+=len(distinct)
            num[c]+=bool(distinct)
            good.append(bool(distinct))
            prime_values.update(distinct)
        if not prime_values: missing.append(n)
        if all(good):jointly.append(n)
        assert tuple(good)==tuple(bool(x) for x in native_hits[n-1]),(n,good)
    assert reps[2]==42160 and missing==[12,30,186,2163]
    return {"N_inclusive":[2,10000],"three_native_channels_hit_shells":num,
            "prime_representations_raw":reps,"distinct_physical_primes_by_channel":total_distinct,
            "P_lower_5_in_gaussian_raw":lower,"native_all_missing":missing,
            "all_three_channels_hit_same_shell_count":len(jointly),"crosschecked_channel_entries":29997}


def evaluate():
    norm=np.frombuffer(gzip.decompress((HERE.parent/"a"/"witnesses.u64.gz").read_bytes()),
                       dtype='<u8').reshape(LIMIT,3,2)
    signed=np.frombuffer(gzip.decompress((HERE.parent/"klein_hits"/"signed_sheets.u64.gz").read_bytes()),
                         dtype='<u8').reshape(LIMIT,9,2)
    gauss=norm[:,0,1]>>32==1
    eis=norm[:,2,1]>>32==1
    # On nontrivial shells, 3|N makes every N²+3k² a proper multiple of 3.
    indices=np.arange(1,LIMIT+1)
    assert not eis[(indices>=2)&(indices%3==0)].any()
    eis=eis & (indices%3!=0)
    pos=(signed[:,2:5,0]>0).any(axis=1)
    neg=(signed[:,2:5,1]>0).any(axis=1)
    native=np.stack([gauss,eis,pos],axis=1)
    smoke_receipt=smoke(native)
    prime_bits=primes_array(LIMIT)
    pindex=np.fromiter((p==2 or (p>2 and p%2 and prime_bits[p//2]) for p in range(1,LIMIT+1)),bool)
    out=[]
    for label,hit in [('anchored_only',gauss|eis),('signed_positive_alone',pos),
                      ('signed_negative_alone',neg),('signed_either_alone',pos|neg),
                      ('native_positive_union',gauss|eis|pos),('negative_replaces_positive',gauss|eis|neg),
                      ('both_signed_sheets_union',gauss|eis|pos|neg)]:
        prefixes=[]
        for high in (10000,100000,LIMIT):
            good=hit[1:high]
            pidx=pindex[1:high]
            i=np.flatnonzero(~good)+2
            ip=np.flatnonzero(~good&pidx)+2
            row={"N_max":high,"eligible_N":high-1,"all_N_hits":int(good.sum()),
                 "all_N_miss_count":len(i),"all_N_misses_sha256_uint64_le":hashlib.sha256(i.astype('<u8').tobytes()).hexdigest(),
                 "prime_N_count":int(pidx.sum()),"prime_N_miss_count":len(ip),
                 "prime_N_misses_sha256_uint64_le":hashlib.sha256(ip.astype('<u8').tobytes()).hexdigest()}
            if len(i)<=500:row['all_N_misses']=i.tolist()
            if len(ip)<=500:row['prime_N_misses']=ip.tolist()
            prefixes.append(row)
        out.append({'track':label,'prefixes':prefixes})
    assert out[4]['prefixes'][-1]['all_N_misses']==[12,30,186,2163]
    assert out[6]['prefixes'][-1]['all_N_misses']==[30,2163]
    imm,table=immunity()
    return {"evidence_class":"exact_finite_native_and_sign_control","N_min":2,"N_max":LIMIT,
            "native_positive_offsets":NATIVE,"negative_offsets":NATIVE,"immunity":imm,"smoke":smoke_receipt,
            "large_finite_tracks":out,"physical_signed_and_norm_sources":["../klein_hits/signed_sheets.u64.gz","../a/witnesses.u64.gz"]},table


def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('--write',action='store_true')
    args=arg.parse_args()
    result,trail=evaluate()
    files={'receipt.json':(json.dumps(result,sort_keys=True,indent=1)+'\n').encode(),
           'immunity_ledger.csv.gz':compressed(trail)}
    for name,raw in files.items():
        if args.write:(HERE/name).write_bytes(raw)
        else:assert (HERE/name).read_bytes()==raw,name
    print('Native #030: 9774 immunity records, 42160 positive signed prime representations, 4 misses through 250000; both signs leave 2')
if __name__=='__main__':main()
