#!/usr/bin/env python3
"""R020 exact modular/source/semiprime exchange with two independent factor routes.
Uses prime sieve/SPF and proper CRT coprimality, NOT Goldbach witness tests for the
capacity computation. Factorization/trial-divisor cross-checks can be enabled.
Bounded offline research only; no universal distribution hypothesis in code.
"""
from bisect import bisect_right
from fractions import Fraction
from math import gcd, isqrt, log
import json, csv, argparse, time, pathlib


def spf_table(limit):
    s=list(range(limit+1))
    if limit>=1:s[1]=1
    for p in range(2,isqrt(limit)+1):
        if s[p]==p:
            for n in range(p*p,limit+1,p):
                if s[n]==n:s[n]=p
    bits=bytearray(limit+1)
    for n in range(2,limit+1):bits[n]=int(s[n]==n)
    return s,bits,[n for n in range(2,limit+1) if bits[n]]


def cube_root(n):
    z=max(2,int(n**(1/3)))
    while (z+1)**3<=n:z+=1
    while z>2 and z**3>n:z-=1
    return z


def screen_data(z,E,primes):
    w=1;w_active=1;phi=1;A=1;all_odd=[]
    for l in primes:
        if l>z:break
        if l==2:continue
        all_odd.append(l)
        w*=l;phi*=l-1
        if E%l!=0:w_active*=l
        A*= (l-1 if E%l==0 else l-2)
    return w, w_active, Fraction(A,phi), len(all_odd)


def audit_target(E,spf,bits,primes,verify_primary=False):
    assert E%2==0 and E>=6
    M=E//2;z=cube_root(E);W,Wactive,a,np=screen_data(z,E,primes)
    assert z<M and E-3<(z+1)**3
    P=bisect_right(primes,M)-bisect_right(primes,z)
    source_core=source_edges=0
    for x in range(3,M+1,2):
        if not bits[x]:continue
        if gcd(E-x,W)==1:
            if x>z:source_core+=1
            else:source_edges+=1
    T=Ucore=Uedges=0
    for u in range(M,E-2):
        if not(u&1):continue
        p=spf[u]
        if p<=z or p==u:continue
        q=u//p
        if q<p or not bits[q]:continue
        T+=1
        x=E-u
        if gcd(x,W)==1:Ucore+=1
        elif x<=z and bits[x]:Uedges+=1
    S=source_core+source_edges
    U=Ucore+Uedges
    # Exact resonance quotient for x,q above z; prime-self exceptions use full W.
    if E<=10000:
        for x in range(z+1,M+1,2):
            if bits[x]:assert (gcd(E-x,W)==1)==(gcd(E-x,Wactive)==1)
        for u in range(M,E-2):
            if not(u&1):continue
            p=spf[u];q=u//p
            if p>z and q>=p and bits[q]:assert (gcd(E-u,W)==1)==(gcd(E-u,Wactive)==1)
    main=a*(P-T)
    ds=Fraction(source_core)-a*P
    du=Fraction(Ucore)-a*T
    exact=main+ds-du+source_edges-Uedges
    assert exact==S-U
    # Valid deterministic, error-budget sufficient condition (generally too coarse)
    conservative=main-abs(ds)-abs(du)-bisect_right(primes,z)+1
    assert conservative<=S-U, (E,z,conservative,S-U,source_edges,Uedges,ds,du,a,P,T)
    # Source/capacity counts use distinct mechanisms: primality only on x for S,
    # factorization only on u and modular/prime-self screen on x for U.
    if verify_primary:
        import sys
        sys.path.insert(0,'/mnt/data/r019_work')
        import r019_math
        semis=r019_math.semiprimes(E,primes)
        rows=r019_math.certificate(E,z,z,bits,primes,semis)
        assert (S,U)==(rows['source_count'],rows['semiprime_cap']), (E,S,U,rows)
    r=dict(E=E,M=M,z=z,wheel_prime_count=np,wheel_bits=W.bit_length(),effective_period_bits=Wactive.bit_length(),
           alpha_num=a.numerator,alpha_den=a.denominator,
           alpha_float=round(float(a),8),prime_pool_gt_z=P,
           unfiltered_upper_rough_semiprimes=T,unfiltered_ratio=round(T/P,8) if P else None,
           source_core=source_core,source_prime_self=source_edges,
           upper_core=Ucore,upper_prime_self=Uedges,
           source=S,upper_capacity=U,margin=S-U,
           main=float(main),prime_source_discrepancy=float(ds),
           prime_cofactor_discrepancy=float(du),
           prime_self_delta=source_edges-Uedges,
           exact_balance=float(exact),
           coarse_absolute_error_bound=float(conservative),
           main_positive=bool(main>0),
           coarse_error_suffices=bool(conservative>0))
    return r


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--max-e',type=int,default=1200000)
    ap.add_argument('--outdir',default='/mnt/data/r020_work')
    ap.add_argument('--verify-primary',action='store_true')
    args=ap.parse_args()
    t=time.monotonic()
    spf,bits,primes=spf_table(args.max_e)
    targets=list(range(6,min(1200,args.max_e)+1,2))
    extra=[1220,1450,2000,3000,4000,5000,6000,7000,8000,9000,10000,12346,17776,21000,30000,50000,65536,100000,120000,200000,250000,300000,500000,700000,900000,1000000,1100000,1200000]
    targets+= [n for n in extra if n<=args.max_e and n not in targets]
    records=[audit_target(e,spf,bits,primes,args.verify_primary) for e in targets]
    out=pathlib.Path(args.outdir);out.mkdir(parents=True,exist_ok=True)
    with (out/'R020_Prime_Semiprime_AP_Exchange_Grid.csv').open('w',newline='') as f:
        dw=csv.DictWriter(f,fieldnames=list(records[0]));dw.writeheader();dw.writerows(records)
    report=dict(status='PASS', method='Independent SPF and exact prime-modular CRT source/cofactor occupancy',
       targets=len(records),min_e=targets[0],max_e=max(targets),
       all_exact_balance=all(x['exact_balance']==x['margin'] for x in records),
       positive_margin_count=sum(x['margin']>0 for x in records),
       main_positive_count=sum(x['main_positive'] for x in records),
       coarse_error_suffices_count=sum(x['coarse_error_suffices'] for x in records),
       unfiltered_upper_exceeds_source_count=sum(x['unfiltered_upper_rough_semiprimes']>x['source'] for x in records),
       max_T_over_P=max((x['unfiltered_ratio'] or 0) for x in records),
       selected=[x for x in records if x['E'] in {6,500,2000,10000,100000,1000000,1200000}],
       runtime_seconds=round(time.monotonic()-t,2),
       warnings=['Asymptotic main term requires a uniform prime-progressions error bound; finite exact signed errors provide diagnostics, not a universal bound.'])
    (out/'R020_Prime_Semiprime_AP_Audit.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
