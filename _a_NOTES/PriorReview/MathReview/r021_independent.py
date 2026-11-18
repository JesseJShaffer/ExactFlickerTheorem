#!/usr/bin/env python3
"""Independent R021 verifier, separate Eratosthenes + direct p*q construction.
No imports from the R020/R021 certificate computation.
"""
import csv,json,math,bisect
from pathlib import Path
W=Path('/mnt/data/r021_work')

def primes_and_bits(N):
    composite=bytearray(N+1)
    for p in range(2,math.isqrt(N)+1):
        if not composite[p]:composite[p*p:N+1:p]=b'\x01'*((N-p*p)//p+1)
    ps=[p for p in range(2,N+1) if not composite[p]]
    return ps,composite

def root3(E):
    z=2
    while (z+1)**3<=E:z+=1
    return z

def binter(m,k):
    return sum((1 if j%2==0 else -1)*math.comb(m,j) for j in range(min(m,k)+1))

def semis(E,z,ps):
    M=E//2
    result=[]
    for i,p in enumerate(ps):
        if p<=z:continue
        if p*p>E-3:break
        lo=max(p,(M+p-1)//p)
        hi=(E-3)//p
        i0=bisect.bisect_left(ps,lo)
        for j in range(i0,len(ps)):
            q=ps[j]
            if q>hi:break
            result.append(p*q)
    assert len(result)==len(set(result))
    return result

def check(E,ps,composite,primary):
    M=E//2;z=root3(E)
    A=[a for a in ps if z<a<=M]
    B=semis(E,z,ps)
    active=[p for p in ps if 3<=p<=z and E%p!=0]
    aa=[sum((E-a)%p==0 for p in active) for a in A]
    bb=[sum((E-b)%p==0 for p in active) for b in B]
    Sa=sum(m==0 for m in aa);Ub=sum(m==0 for m in bb)
    allbase=[p for p in ps if 3<=p<=z]
    edgeS=sum(all((E-p)%q for q in allbase) for p in allbase)
    edgeU=sum(3<=E-b<=z and not composite[E-b] for b in B)
    exact=Sa-Ub+edgeS-edgeU
    lower5=sum(binter(m,5) for m in aa);upper4=sum(binter(m,4) for m in bb)
    bound5=lower5-upper4+edgeS-edgeU
    lossA=sum(math.comb(m-1,5) for m in aa if m>=6)
    lossB=sum(math.comb(m-1,4) for m in bb if m>=5)
    assert bound5==exact-lossA-lossB,(E,bound5,exact,lossA,lossB)
    assert exact==int(primary['margin'])
    assert bound5==int(primary['exact_self_floor_k5_4'])
    assert Sa==int(primary['S_core']) and Ub==int(primary['U_core'])
    assert len(A)==int(primary['P']) and len(B)==int(primary['T'])
    assert edgeS==int(primary['s']) and edgeU==int(primary['u'])
    assert max(aa,default=0)<=int(primary['source_product_cap'])
    assert max(bb,default=0)<=int(primary['cofactor_product_cap'])
    return dict(E=E,prime_source=len(A),rough_semiprimes=len(B),exact_margin=exact,lower5_upper4=bound5,source_overcount=lossA,cofactor_overcount=lossB)

def main():
    table={int(row['E']):row for row in csv.DictReader(open(W/'R021_Phase_Depth_Certificate_Grid.csv'))}
    targets=[e for e in range(6,606,2) if e in table]+[e for e in (2000,10000,30000,100000,500000,1000000,1200000) if e in table]
    ps,composite=primes_and_bits(max(targets))
    samples=[]
    for e in targets:
        val=check(e,ps,composite,table[e])
        if e in (32,10000,100000,500000,1000000,1200000):samples.append(val)
    result=dict(status='PASS',method='Separate Eratosthenes; independent ordered prime-product enumeration; integer sitewise Bonferroni',
       targets=len(targets),max_E=max(targets),all_bound_exact_gaps=True,all_parent_core_counts_matched=True,
       all_product_caps_valid=True,samples=samples)
    (W/'R021_Independent_Audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
