"""Exact three-way fit: two composite witnesses and independently certified prime endpoints."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path

from coupler import CONDUCTORS, alphabet, complete_records, subset_records
from prime_shell import prime_base

HERE = Path(__file__).resolve().parent
TICK = 10**14

def jacobi(x, d):
    sign = 1
    x %= d
    while x:
        while x % 2 == 0:
            x //= 2
            if d % 8 in (3, 5):
                sign = -sign
        if (x % 4, d % 4) == (3, 3):
            sign = -sign
        x, d = d % x, x
    return sign if d == 1 else 0

def prime_flags(limit):
    flags=bytearray([1])*(limit+1)
    flags[:2]=bytes(2)
    for p in range(2,isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p]=bytes((limit-p*p)//p+1)
    return flags

def ticks(h):
    return [h.numerator*TICK//h.denominator, -((-h.numerator*TICK)//h.denominator)]

def bounded_sum(keys):
    # Exact outward rounding per distinct endpoint avoids an enormous denominator
    # when a full window has hundreds of thousands of endpoint records.
    low=high=0
    for p in keys:
        q,r=divmod(TICK,p)
        low+=q
        high+=q+int(r!=0)
    return [low,high]

def fit(d, complete=False):
    y,z=d*d,d**8
    if complete:
        flags=prime_flags(z)
        split=bytearray(1 if jacobi(x,d)==1 else 0 for x in range(d))
        target={p for p in range(y+1,z+1) if flags[p] and split[p%d]}
        records,_=complete_records(d)
        seeds=[]
    else:
        seeds=alphabet(d)
        primes=prime_base(isqrt(seeds[-1]))
        # Independent trial-division certificates for potential solutions.
        assert all(all(p%t for t in primes if t*t<=p) for p in seeds)
        target={p for p in seeds if jacobi(p,d)==1}
        records=subset_records(seeds,y,z)
    rows=Counter()
    degree=Counter()
    incoming=Counter()
    outgoing=Counter()
    examples=[]
    for fs,n,inside in records:
        if not inside:
            continue
        a,b=fs[0],fs[-1]
        left=all(jacobi(p,d)==1 for p in fs)
        right=a<b and jacobi(a*a-1,d)>-1
        solution=n in target
        if a<n:
            assert n%a==0 and not solution
        if solution:
            assert left
        rows['carrier']+=1
        rows['left']+=int(left)
        rows['right']+=int(right)
        rows['solution']+=int(solution)
        rows['L_and_R']+=int(left and right)
        rows['L_and_S_same_address']+=int(left and solution)
        rows['R_and_S_same_address']+=int(right and solution)
        rows['L_and_R_and_S_same_address']+=int(left and right and solution)
        if right:
            for p in (a,b):
                if p in target:
                    rows['R_and_S_endpoint_edges_before_L']+=1
        if not(left and right):
            continue
        assert a<b<n and n%a==n%b==0
        assert a in target and b in target
        if len(examples)<3:
            examples.append(dict(n=n,factors=list(fs),endpoint_solutions=[a,b],
                                 shifted_chi=jacobi(a*a-1,d)))
        degree[a]+=1
        degree[b]+=1
        outgoing[a]+=1
        incoming[b]+=1
    edges=sum(degree.values())
    assert edges==2*rows['L_and_R']
    assert not rows['L_and_R_and_S_same_address'] and not rows['R_and_S_same_address']
    assert rows['L_and_S_same_address']==len(target)==rows['solution']
    maxdeg=max(degree.values(),default=0)
    # Exact for sampled alphabets; outward termwise bounds for the complete carrier.
    if complete:
        harmonic=bounded_sum(degree)
        weighted=[sum(degree[p]*(TICK//p) for p in degree),
                  sum(degree[p]*(-((-TICK)//p)) for p in degree)]
    else:
        harmonic=ticks(sum((Fraction(1,p) for p in degree),Fraction()))
        weighted=ticks(sum((Fraction(c,p) for p,c in degree.items()),Fraction()))
    minimum=(edges+maxdeg-1)//maxdeg if maxdeg else 0
    assert len(degree)>=minimum
    histogram=Counter(degree.values())
    return dict(D=d,coverage='full rough carrier' if complete else '16-generator clipped support',
                generators=seeds,sets_and_pairs=dict(rows),example_fits=examples,
                endpoint_relation={'triple_incidence_edges':edges,'distinct_solution_image':len(degree),
                  'split_primes_in_test_carrier':len(target),
                  'distinct_prime_image_harmonic_ticks':harmonic,'edge_harmonic_ticks_with_repetition':weighted,
                  'positive_multiplicity_min':min(degree.values(),default=0),'max_multiplicity':maxdeg,
                  'cardinality_lower_from_max_multiplicity':minimum,
                  'solutions_with_at_least_two_distinct_witness_addresses':sum(c>=2 for c in degree.values()),
                  'solutions_witnessed_as_both_LPF_and_GPF':len(outgoing.keys() & incoming.keys()),
                  'positive_degree_histogram':dict(sorted(histogram.items()))},
                liouville_desert={'split_solution_count':0,'three_way_endpoint_fits':0})

def document():
    group=[fit(d) for d in CONDUCTORS]
    def low(name):
        return min(row['endpoint_relation'][name] for row in group)
    # Generic pairwise-only falsification example.
    aa={0,1}
    bb={1,2}
    cc={0,2}
    assert aa & bb and bb & cc and cc & aa and not aa & bb & cc
    small=fit(7,True)
    demo=small['example_fits'][0]
    assert demo==dict(n=3551,factors=[53,67],endpoint_solutions=[53,67],shifted_chi=1)
    assert jacobi(53,7)==jacobi(67,7)==jacobi(71,7)==1 and jacobi(53*53-1,7)==1
    assert 71 in prime_base(71) and 3551%71!=0
    return dict(tick_scale=TICK,physical_countertest={
                    'D':7,'n':3551,'PrimeEX':4,'flog_ratio':[67,53],
                    'admitted_split_prime_solutions':[53,67],'rejected_unrelated_split_prime':71},
                low_over_six={
                 'two_witness_addresses':min(x['sets_and_pairs']['L_and_R'] for x in group),
                 'prime_endpoint_edges':low('triple_incidence_edges'),
                 'deduplicated_prime_solutions':low('distinct_solution_image')},
                pairwise_only_example={'L':sorted(aa),'R':sorted(bb),'S':sorted(cc),
                                       'pairwise_singles':[1,2,0],'triple':[]},
                named_supports=group,complete_small=small)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write',action='store_true')
    opts=ap.parse_args()
    out=json.dumps(document(),indent=2,sort_keys=True)+'\n'
    file=HERE/'three_way.json'
    if opts.write:
        file.write_text(out)
    elif file.read_text()!=out:
        raise SystemExit('Three-way certificate mismatch')
    print('PASS two-witness/solution incidence at six supports and full D=7')
