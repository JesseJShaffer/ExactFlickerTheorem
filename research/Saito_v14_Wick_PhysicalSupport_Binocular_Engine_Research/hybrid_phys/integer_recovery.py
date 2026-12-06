"""Source-only integer recovery from exact finite multiplier counts and small valuations."""
from bisect import bisect_right
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
WICK = HERE.parent / 'wick'
sys.path.insert(0,str(WICK))
from shell_source import bank, count_sources


def primes_through(last):
    marks = bytearray(last+1)
    for p in range(2,isqrt(last)+1):
        if not marks[p]:
            marks[p*p::p] = bytes([1])*((last-p*p)//p+1)
    return [p for p in range(2,last+1) if not marks[p]]


def restricted_quotients(n):
    L=n*n; U=L+2*n
    last=U//2
    assert last<=L
    source=primes_through(last)
    counts=[bisect_right(source,U//d)-bisect_right(source,L//d) for d in range(2,n+1)]
    return counts,last


def derived_quotients(n):
    L=n*n;U=L+2*n
    c,p,head,sources=bank(n)
    assert max(sources)<=U//2<=L
    out=[count_sources(L//d+1,U//d,c,p,head,sources)[2] for d in range(2,n+1)]
    return out,max(sources)


def fingerprint(v):
    return sha256(v.to_bytes(max(1,(v.bit_length()+7)//8),'big')).hexdigest()


def rebuild(n,counts,last,kind):
    L=n*n;U=L+2*n;size=2*n
    assert len(counts)==n-1 and all(c>=0 for c in counts) and last<=L
    leftover=size-sum(counts)
    assert 0<=leftover<=size
    # At every prime power, subtract its contribution on the small mixed cofactors.
    # The resulting exponent ledger is the product of the unknown smooth addresses.
    factors=[]
    for p in primes_through(n):
        exp=0;power=p
        while power<=U:
            exp+=U//power-L//power
            if power<=n:exp-=sum(counts[d-2] for d in range(power,n+1,power))
            power*=p
        assert exp>=0
        if exp:factors.append(p**exp)
    while len(factors)>1:
        half=[a*b for a,b in zip(factors[::2],factors[1::2])]
        if len(factors)%2:half.append(factors[-1])
        factors=half
    product=factors[0] if factors else 1
    lo,hi=0,leftover+1
    assert product<L**hi
    while lo+1<hi:
        m=(lo+hi)//2
        if L**m<=product:lo=m
        else:hi=m
    assert L**lo<=product<L**(lo+1)
    target=leftover-lo
    # E=exp(B-sum g)=L**leftover/product, so this is an exact integer version of the ceiling.
    assert L**leftover<=product*L**target
    if target:assert product*L**(target-1)<L**leftover
    else:assert product<L**(leftover+1)
    counts_bytes=json.dumps(counts,separators=(',',':')).encode()
    return {'N':n,'target_label_queries':0,'quotient_method':kind,'max_source_integer':last,
            'mixed_count':sum(counts),'smooth_count_recovered':lo,'prime_count_recovered':target,
            'smooth_product_sha256':fingerprint(product),'smooth_product_bit_length':product.bit_length(),
            'slice_counts_sha256':sha256(counts_bytes).hexdigest(),'integer_bracket_verified':True}


def produce():
    rows=[]
    for n in range(2,129):
        counts,last=restricted_quotients(n)
        rows.append(rebuild(n,counts,last,'restricted_quotient_prime_list'))
    for i,expected in [(0,(2,1)),(1,(2,1))]:
        assert (rows[i]['prime_count_recovered'],rows[i]['smooth_count_recovered'])==expected
    # This script is also a standalone pre-stage producer. The W1 comparison is deliberately
    # deferred to the independent checker so prospective producers can run concurrently.
    dyadic=[]
    for k in range(5,16):
        n=1<<k
        counts,last=derived_quotients(n)
        row=rebuild(n,counts,last,'cubic_cutoff_source_pair_subtraction')
        if n<=128:
            common=rows[n-2]
            assert all(common[key]==row[key] for key in
                       ['slice_counts_sha256','smooth_product_sha256','prime_count_recovered'])
        dyadic.append(row)
    return {'evidence_class':'CERTIFIED_FINITE','target_label_queries':0,'all_integer_N_2_to_128':rows,
            'dyadic_N_32_to_32768':dyadic,'recovery_rule':'P=2N-sum_d x_d-max{j:L^j<=S_product}'}


if __name__=='__main__':
    (HERE/'integer_recovery.json').write_text(json.dumps(produce(),sort_keys=True,separators=(',',':'))+'\n')
