"""Retrospective per-owner slot LP on physical progressions, on/off Lucas cut check."""
import json,sys
from math import gcd,isqrt
from pathlib import Path

def main(dest):
    n=128;L=n*n;U=n*(n+2);fib=[0,1]
    while fib[-1]<U:fib.append(sum(fib[-2:]))
    ranks={m:next((i for i in range(2,isqrt(m)+1)if m%i==0),m)for m in range(L+1,U+1)}
    output=[]
    for w in (2,6):
        ms=[m for m in ranks if gcd(w,m)==1]
        primes=[q for q in range(2,n+1) if w%q and all(q%i for i in range(2,isqrt(q)+1))]
        slots={q:{m for m in ms if m%q==0} for q in primes}
        paths=[]
        for j in range(1,len(fib)-4):
            offs=[2*(fib[j+2]-fib[j]),2*(fib[j+3]-fib[j])];last=2*(fib[j+4]-fib[j])
            if last>=2*n:break
            for middle in offs:
                for m in ms:
                    chain=(m,m+middle,m+last)
                    if chain[-1]<=U and all(gcd(x,w)==1 for x in chain):paths.append(chain)
        example=(16385,16387,16393)
        assert example in paths and [ranks[m] for m in example]==[5,7,13]
        valid=0
        for p,cells in slots.items():
            for chain in paths:
                assert len(cells.intersection(chain))<=2
                valid+=1
        # LP: maximize sum x[q,m] on q|m, 0<=x[q,m], sum_q x[q,m]<=1.
        # Matching dual: price 1 for exactly the slots hit by an active q, 0 elsewhere.
        # Assign each hit slot to its LPF. All post-added Lucas inequalities are satisfied.
        primal=sum(1 for m in ms if ranks[m]<=n)
        dual=len(set().union(*slots.values()))
        assert primal==dual
        output.append({'N':n,'W':w,'eligible_triples':len(paths),'per_prime_inequalities_checked':valid,
            'position_LP_without_Lucas':dual,'position_LP_with_Lucas':primal,
            'invalid_global_owner_blind_cut_example':example,'distinct_owners':[ranks[m] for m in example]})
    dest.write_text(json.dumps(output,indent=2)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]))
