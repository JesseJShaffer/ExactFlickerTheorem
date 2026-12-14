"""Exact squarefree conductor decomposition of the distributed reset, without complex arithmetic."""
import argparse
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import gcd, prod
from pathlib import Path
import pair_shell as shell

HERE = Path(__file__).resolve().parent

def divisor_data(primes):
    return {prod(ss):((-1)**len(ss),prod(p-1 for p in ss))
            for size in range(len(primes)+1) for ss in combinations(primes,size)}

def ramanujan(modulus,h,divisors):
    # c_m(h) = mu(m/gcd(m,h))*phi(m)/phi(m/gcd(m,h)) for a squarefree modulus.
    conductor = modulus//gcd(modulus,h)
    return divisors[conductor][0]*divisors[modulus][1]//divisors[conductor][1]

def bank(primes,K):
    if not 1<=K<=len(primes):
        raise ValueError('group count must use nonempty groups')
    groups=[1]*K
    phis=[1]*K
    for p in primes:
        i=min(range(K),key=groups.__getitem__)
        groups[i] *= p
        phis[i] *= p-1
    jumps={1:K,**{g:-phi for g,phi in zip(groups,phis)}}
    period=prod(primes)
    return groups,[jumps.get(gcd(r,period),0) for r in range(period)]

def spectrum(H,primes,K,check_all_phases):
    W=prod(primes)
    assert len(H)==W
    divisors=divisor_data(primes)
    groups,a=bank(primes,K)
    assert sum(a)==0
    prefix_energies={}
    for v in divisors:
        B=[0]*v
        for r,val in enumerate(H):
            B[r%v]+=val
        prefix_energies[v]=sum(b*b for b in B)
    terms=[]
    for d in sorted(divisors):
        h=W//d
        contraction=0
        for g in groups:
            di=g//gcd(g,h)
            mu,phi=divisors[di]
            contraction+=mu*phi
        # eigen is K times the exact rational bank eigenvalue.
        eigen=ramanujan(W,h,divisors)*(K-contraction)
        Ram=[ramanujan(d,r,divisors) for r in range(W)]
        orbit=sum(x*c for x,c in zip(a,Ram))
        assert orbit==divisors[d][1]*eigen
        assert eigen==K*ramanujan(W,h,divisors)-sum(
              divisors[g][1]*ramanujan(W//g,h,divisors) for g in groups)
        E=sum(v*divisors[d//v][0]*e for v,e in prefix_energies.items() if d%v==0)
        assert E>=0
        terms.append((d,eigen,E,eigen*sum(x*c for x,c in zip(H,Ram))))
    total=sum(A*A*E for d,A,E,F in terms)
    direct=sum(x*y for x,y in zip(H,a))
    assert sum(F for d,A,E,F in terms)==W*direct
    if check_all_phases:
        wire=shell.dot_by_phase(H,a)
        assert direct==wire[0] and sum(wire)==0 and W*sum(x*x for x in wire)==total
    return groups,terms,total,direct

def physical_histogram(N,W):
    L,U=N*N,N*N+2*N
    t=shell.eighth_root(N**9*shell.TICKS**8)
    ulog=shell.log_integer(U)
    H=[0]*W
    rows=shell.divisor_rows(N)
    for j in range(2,U*shell.TICKS//t+1):
        lo=max(0,U*shell.TICKS//j-max(shell.ceil_div(L*shell.TICKS,j),t+1))
        H[j%W]-=3*lo
        row=rows.get(j)
        if row is not None:
            # 3K-Qsq equals three times the proper-owner pair expression.
            geom=3*(row[shell.M0]-sum(row[shell.SINGLES:shell.PAIRS]))+2*sum(row[shell.PAIRS:shell.BANDS])
            assert geom==3*row[shell.PRIME]-row[shell.SQ]
            log_lo=(ulog[0]-shell.log_integer(j)[1])*shell.TICKS//shell.LOG_PREC
            H[j%W]+=geom*log_lo
    return H

def create():
    checks=[]
    for primes,K in [([2,3],1),([2,3,5],1),([2,3,5],2),([2,3,5,7],2),([2,3,5,7,11],3)]:
        W=prod(primes)
        H=[(r*r+11*r+3)%97-48 for r in range(W)]
        groups,terms,total,direct=spectrum(H,primes,K,True)
        checks.append({'W':W,'K':K,'groups':groups,'conductors':len(terms),'null_eigenvalue_conductors':[d for d,A,E,F in terms if A==0]})
    N=1000000
    primes=[2,3,5,7]
    W,K=prod(primes),2
    H=physical_histogram(N,W)
    groups,terms,total,direct=spectrum(H,primes,K,True)
    quantization=3*shell.TICKS
    data=[]
    for d,A,E,F in terms:
        data.append({'d':d,'bank_eigenvalue':str(Fraction(A,K)),'E_d_histogram_ticks_squared':str(E),
                     'fraction_of_translated_variance':str(Fraction(A*A*E,total)),
                     'variance_percent_floor_hundredths':A*A*E*10000//total,
                     'D0_contribution_over_N':str(Fraction(F,W*quantization*K*N))})
    return {'method':'Integer Ramanujan conductor projection and direct common-phase cyclic cross check',
            'bank_tests':checks,'physical_N':N,'bank_W':W,'K':K,'groups':groups,
            'beta':'9/8','histogram_denominator':quantization,
            'quantized_histogram_sha256':sha256((' '.join(map(str,H))).encode()).hexdigest(),
            'quantized_D0_over_N':str(Fraction(direct,quantization*K*N)),
            'quantized_variance_over_N_squared':str(Fraction(total,(W*quantization*K*N)**2)),
            'terms':data}

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    data=create()
    path=HERE/'spectrum_receipt.json'
    if args.write:
        path.write_text(json.dumps(data,indent=2)+'\n')
    else:
        assert json.loads(path.read_text())==data
    print('Ramanujan, residue sums and directly shifted physical histograms agree')
if __name__=='__main__':
    main()
