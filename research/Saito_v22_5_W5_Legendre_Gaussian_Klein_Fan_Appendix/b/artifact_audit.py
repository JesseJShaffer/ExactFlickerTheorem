"""Reprice complete prefix prime totals and independently refactor high Gaussian fan slots."""
from collections import Counter
import csv,gzip,json,subprocess,tempfile
from math import gcd,isqrt
from pathlib import Path
from tomography import COLS,DEPTH,HERE,NAMES,species_ref

def audit():
    anchors=(10000,50001,99901,100000,249901,250000)
    rows={}
    with gzip.open(HERE/'tomography_by_shell.csv.gz','rt') as src:
        for line in src:
            n=line.split(',',1)[0]
            if n=='N' or int(n) not in anchors:continue
            N,j,*raw=map(int,line.split(','));rows[N,j]=dict(zip(COLS,raw))
    T=max(anchors);ps=[True]*(T+1);ps[0:2]=[False]*2
    for p in range(2,isqrt(T)+1):
        if ps[p]:ps[p*p::p]=[False]*((T-p*p)//p+1)
    ps=[i for i,prime in enumerate(ps) if prime];validated=[]
    for N in anchors:
        groups={j:Counter() for j in DEPTH[1:]};witness=None
        L=N*N;U=L+2*N
        # Scan m first. Each test for k is independent of generator interval bounds.
        for m in range(L+1+(1-L-1)%4,U+1,4):
            fan=[]
            for j in range(9):
                a=N-j;s=m-a*a
                if s<1:continue
                k=isqrt(s)
                if k*k==s and gcd(a,k)==1 and (a+k)%2:fan.append([j,k])
            if not fan:continue
            r=m;factors=[]
            for p in ps:
                if p*p>r:break
                while r%p==0:r//=p;factors.append(p)
            if r>1:factors.append(r)
            assert all(p%4==1 for p in factors)
            rank=sum(p*p<=m for p in set(factors));species=NAMES[species_ref(factors)]
            if len(fan)>=2 and witness is None:witness=dict(m=m,j_k=fan,prime_factors=factors)
            for j in groups:
                reps=sum(k<=j for k,_ in fan)
                if reps:
                    g=groups[j];g[species]+=1;g['rank_'+str(rank)]+=1;g['representations']+=reps;g['multiply_represented_slots']+=reps>=2
        for j,g in groups.items():
            for key in (*NAMES,*['rank_'+str(r) for r in range(13)],'representations','multiply_represented_slots'):
                assert g[key]==rows[N,j][key],(N,j,key)
        validated.append(dict(N=N,J8_slots=sum(groups[8][s] for s in NAMES),J8_primes=groups[8]['P-A'],first_duplicate=witness))
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'quartic';subprocess.run(['g++','-std=c++17','-O3',str(HERE/'prime_quartic_check.cpp'),'-o',str(exe)],check=True)
        check=subprocess.check_output([str(exe)],text=True)
    t=json.loads((HERE/'tomography.json').read_text());pfx=[]
    for line in check.splitlines():
        n,plus,minus=map(int,line.split());assert plus==t['bands'][f'1..{n}']['-1']['primes'];pfx.append(dict(N=n,prime_1_mod4=plus,prime_3_mod4=minus))
    proof=dict(evidence_class='EXACT_INDEPENDENT_RESIDUE_CLASS_PRIME_COUNT_AND_HIGH_FAN_FACTORIZATION',method='Floor-quotient odd-residue prime count on [1,N^2+2N], and m-first inverse-square tests followed by direct prime divisions on every high anchor fan.',prefix_prime_crosscheck=pfx,duplicate_and_refactor_controls=validated)
    (HERE/'artifact_audit.json').write_text(json.dumps(proof,indent=2,sort_keys=True)+'\n')
if __name__=='__main__':audit()
