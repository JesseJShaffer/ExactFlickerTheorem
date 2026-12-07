"""One-million-shell, physical signed-Gaussian-fan rank census. Run from any directory."""
import argparse
import csv
import gzip
import hashlib
import io
import json
import os
import subprocess
import tempfile
from math import comb, gcd, isqrt, prod
from pathlib import Path

import numpy as np

HERE=Path(__file__).resolve().parent
LIMIT=1_000_000
SPOTS=[4639,63113,100000,135729,151072,250000,396437,396438,396439,524288,864931,948839,999999,1000000]
W5_RANK_DIGEST="396454e715725ebb047d9d2fba44a7585a9dfcea0964a51587162145f6bb8284"


def gz(data):
    buf=io.BytesIO()
    with gzip.GzipFile(fileobj=buf,filename="",mode="wb",mtime=0,compresslevel=6) as stream:
        stream.write(data)
    return buf.getvalue()


def geode(d,r):
    t=d*(d+1)//2
    return sum((-1)**j*comb(r,j)*coef for j,coef in enumerate([t]*(d-1)+[t-1,t-d]))


def track(arr,low):
    a=np.asarray(arr,dtype='i8')
    p=a[:,0]
    losses=a[:,4]+20*a[:,7]+105*a[:,8]
    g5=15*p-losses
    upper=a[:,5]+35*a[:,8]
    g7=28*p-a[:,6]
    def condition(mask):
        v=np.flatnonzero(mask)
        return {'count':len(v),'first_N':int(v[0])+low if len(v) else None}
    return {'N_inclusive':[low,low+len(p)-1],'cells':len(p),'slots':int(a.sum()),'rank_histogram':a.sum(axis=0).tolist(),
            'B4_to_B8_maxima':a[:,4:].max(axis=0).tolist(),
            'B4_to_B8_first_argmax_N':(a[:,4:].argmax(axis=0)+low).tolist(),
            'prime_empty':condition(p==0),'B6_ge_28':condition(a[:,6]>=28),'rank8_present':condition(a[:,8]>0),
            'G5_raw_nonpositive':condition(g5<=0),'G5_raw_negative':condition(g5<0),
            'G5_rounded_nonpositive':condition((g5+14)//15<=0),'G5_rounded_error':condition(losses>=15),
            'G5_nonpositive_nonempty':condition((g5<=0)&(a.sum(axis=1)>0)),
            'G7_raw_not_28P':condition(g7!=28*p),'G7_rounded_error':condition(a[:,6]>=28),
            'U6_raw_not_21P':condition(upper!=0),'U6_rounded_error':condition(upper>=21),
            'integer_G5_loss_sum':int((losses//15).sum()),'integer_U6_excess_sum':int((upper//21).sum()),
            'integer_G7_loss_sum':int((a[:,6]//28).sum()),
            'masked_owner_numerical_excess_before_per_source_floor':int(a[:,6:].sum()),
            'masked_exact_primes':int(p.sum()),'masked_additional_prime_units_vs_rounded_G5':int((losses//15).sum()),
            'masked_additional_prime_units_vs_rounded_G7':int((a[:,6]//28).sum())}


def prime(v):
    if v<2:return False
    return all(v%p for p in range(2,isqrt(v)+1))


def anchored_rescues(miss):
    out=[]
    for n in miss:
        lo=n*n
        hi=(n+1)**2
        found={}
        for name,d,mset in [('Eisenstein',3,[0]),('positive_real',-3,[1,3,7])]:
            for m in mset:
                a=n+m
                bound=isqrt((hi-1-a*a)//d) if d>0 else isqrt((a*a-lo-1)//(-d))
                for k in range(1,bound+1):
                    v=a*a+d*k*k
                    if lo<v<hi and gcd(a,k)==1 and gcd(v,6)==1 and prime(v):
                        found[name]=[m,k,v]
                        break
                if name in found:break
        out.append({'N':n,'rescuing_first_witness_by_channel':found})
    return out


def complete_rank8(limit):
    top=limit*limit+2*limit
    least=[5,13,17,29,37,41,53,61]
    bound=top//prod(least[:7])
    ps=[p for p in range(5,bound+1,4) if prime(p)]
    seen,represented=set(),{}
    def walk(prefix,start,value):
        if len(prefix)==8:
            for multiplier in range(1,top//value+1):
                address=value*multiplier
                # Max multiplier is 6. Primitivity excludes inert 3 and parity excludes 2.
                if multiplier not in [1,5]:continue
                assert address not in seen
                seen.add(address)
                n=isqrt(address)
                if n>limit or address==n*n:continue
                pairs=[]
                for j in range(9):
                    a=n-j
                    rem=address-a*a
                    if rem>0:
                        k=isqrt(rem)
                        if k*k==rem and gcd(a,k)==1 and (a+k)%2:pairs.append([j,k])
                if pairs:represented[address]={'N':n,'m':address,'offset_k_pairs':pairs,'distinct_sources':prefix,'extra_multiplier':multiplier}
            return
        left=8-len(prefix)
        for i in range(start,len(ps)-left+1):
            if value*prod(ps[i:i+left])>top:break
            walk(prefix+[ps[i]],i+1,value*ps[i])
    walk([],0,1)
    return len(seen),[represented[k] for k in sorted(represented)]


def collect(stage):
    raw=(stage/"hist").read_bytes()
    data=np.frombuffer(raw,dtype="<u2").reshape(LIMIT-1,22)
    raw1,raw5=data[:,:9],data[:,9:18]
    ranks=raw1+raw5
    prefix_digest=hashlib.sha256(ranks[:249999].astype('<u2').tobytes()).hexdigest()
    assert prefix_digest==W5_RANK_DIGEST
    checks=maskqueries=excess=0
    for r in csv.reader(io.StringIO((stage/"spots").read_text())):
        n,*v=map(int,r)
        assert data[n-2,:18].tolist()==v[:18],n
        assert v[-2]==v[-1]==int(ranks[n-2,6:].sum()),n
        checks+=1;maskqueries+=v[-3];excess+=v[-2]
    witnesses=int(np.count_nonzero(ranks[:,8]))
    candidate_count,eight=complete_rank8(LIMIT)
    assert [(r['N'],r['m']) for r in eight]==[tuple(map(int,r)) for r in csv.reader(io.StringIO((stage/'rank8').read_text()))]
    assert len(eight)==witnesses==int(ranks[:,8].sum())
    semi={r[0]:r[1:] for r in [list(map(int,r)) for r in csv.reader(io.StringIO((stage/'semis').read_text()))]}
    assert semi[250000][1]==2109750255
    ps=[p for p in range(3,1001,2) if prime(p)]
    # Full direct ordinary sieve is independent of the residue-class quotient summation.
    top=1000**2+2000
    bits=bytearray(b'\1')*(top+1);bits[:2]=bytes(2)
    for p in range(2,isqrt(top)+1):
        if bits[p]: bits[p*p::p]=bytes((top-p*p)//p+1)
    direct=[sum(bits[q] for p in ps if p%4==r for q in range(p+4,top//p+1,4)) for r in (1,3)]
    assert direct==semi[1000]
    j0miss=(np.flatnonzero(data[:,18]==0)+2).tolist()
    rescue=anchored_rescues(j0miss)
    klein_misses=[r['N'] for r in rescue if not r['rescuing_first_witness_by_channel']]
    scopes={'all':ranks,'R1':raw1,'R5':raw5}
    aggregates={name:track(a,2) for name,a in scopes.items()}
    prefix={str(high):track(ranks[:high-1],2) for high in (10000,100000,250000,500000)}
    bands={}
    for name,a in scopes.items():
        band=[]
        low=2
        while low<=LIMIT:
            high=min(2*low-1,LIMIT)
            band.append(track(a[low-2:high-1],low))
            low*=2
        bands[name]=band
    w=aggregates['all']
    shared={'N_max_tested':LIMIT,'G_N8_misses_N_ge_2':w['prime_empty']['count'],
            'G_N8_max_B6_per_shell':w['B4_to_B8_maxima'][2],'G_N8_g7_exact_shells':LIMIT-1-w['G7_rounded_error']['count'],
            'G_N8_g5_positive_shells':LIMIT-1-w['G5_raw_nonpositive']['count'],
            'klein3_137_misses_N_ge_2':len(klein_misses),'W_minus_times_W_minus_semiprimes_eliminated':semi[LIMIT][1],
            'rank6_growth_law_summary':"B6 maxima 1,5,8,14,23 at N ceilings 10000,100000,250000,500000,1000000. Maximum 23 first occurs at N=948839. Finite census; no asymptotic extrapolation."}
    assert shared['G_N8_misses_N_ge_2']==0
    record={'evidence_class':'exact_finite_physical_source_census','history_prefix':prefix,'scopes':aggregates,
            'dyadic_bands':bands,'per_shell_format':{'first_N':2,'last_N':LIMIT,'dtype':'little endian unsigned 16-bit counters, 22 per N',
                'columns':['R1_B0_to_B8 (9)','R5_B0_to_B8 (9)','Gaussian_j0_prime_count','primitive_signed_representations',
                           'distinct_m_with_multiple_representations','max_representations_for_one_m']},
            'maximum_representation_count':int(data[:,21].max()),'physical_address_sha256':hashlib.sha256(raw).hexdigest(),
            'all_eight_factor_candidate_values':candidate_count,'all_rank8_slots':eight,
            'W5_source_prefix_rank_B0_to_B8_sha256':prefix_digest,'W5_reference_tomography_gz_sha256':'575bbfa078571b72165d7ef51c1f868a60657e904984d34eadc2fb4ad7ae455a',
            'independent_direct_physical_shells':checks,'direct_masked_tile_q_groups':maskqueries,'direct_groups_with_positive_remainder':excess,
            'prime_product_residue_control_columns':['W+ times W+','W- times W-'],'physical_semiprimes':semi,
            'Klein137_anchor_Gaussian_miss_rescues':rescue,'Klein137_missing_N_ge_2':klein_misses,
            'sample_independent_semiprime_sieve_limit':top,
            'Geode_values_rank0_to8':{str(d):[geode(d,r) for r in range(9)] for d in [5,6,7]},
            'signed_raw_rails':{'P_Lower':'To obtain strict PrimeSubfamily R5, move prime 5 at N=2 to P_Lower. No other data change. R7 and R11 are empty.','G_N8':'primitive opposite-parity signed coordinates; map conjugate/repeated representations to one physical address.'}}
    return {'rank_by_shell.u16.gz':gz(raw),'rank_horizon.json':(json.dumps(record,sort_keys=True,indent=1)+'\n').encode(),
            'klein4_rank7_horizon.json':(json.dumps(shared,sort_keys=True,indent=2)+'\n').encode()}


def main():
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from intake import check
    check()
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--threads',type=int,default=3)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        stage=Path(tmp)
        for name in ('fan','semiprimes','audit'):
            subprocess.run(['g++','-O3','-std=c++17','-fopenmp',str(HERE/(name+'.cpp')),'-o',str(stage/name)],check=True)
        subprocess.run([str(stage/'fan'),str(LIMIT),str(stage/'hist'),str(stage/'rank8'),str(args.threads)],check=True)
        for name,target,inp in [('semiprimes','semis',[1000,250000,LIMIT]),('audit','spots',SPOTS)]:
            with (stage/target).open('w') as f:
                subprocess.run([str(stage/name),*map(str,inp)],check=True,stdout=f)
        for name,payload in collect(stage).items():
            if args.write:(HERE/name).write_bytes(payload)
            else:assert (HERE/name).read_bytes()==payload,name
    print('W2 fan/rail and complete rank-8 census through 1000000, masked debits, signed semiprimes and W5 prefix all agree.')
if __name__=='__main__':main()
