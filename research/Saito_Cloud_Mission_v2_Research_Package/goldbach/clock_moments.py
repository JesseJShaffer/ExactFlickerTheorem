"""Catalog-free aggregate owner-clock bounds at fixed intersection order.

Target counts use sums of clipped CRT intersections. Bit-sliced multiplicity is
an exact finite evaluator of the moments, avoiding expansion of all subsets.
"""
from collections import defaultdict
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
import argparse
import json

from catalog_free import (MIDPOINTS, bisect_right, cubert, division_clock, interval_word,
                          prime_basis, rough_word, sparse_class)


def hit_groups(word_clocks, mode):
    if mode == 'single':
        return [m for p,m in word_clocks]
    if mode == 'paired':
        return [word_clocks[i][1] | (word_clocks[i+1][1] if i+1<len(word_clocks) else 0)
                for i in range(0,len(word_clocks),2)]
    # All low head hits in one exact union; all larger owners in adjacent pairs.
    head=0
    tail=[]
    for p,m in word_clocks:
        if p<=29:
            head|=m
        else:
            tail.append((p,m))
    return [head]+hit_groups(tail,'paired')


def cardinal_histogram(groups,cofactor_head,cofactor_columns):
    binary=[]
    for m in groups:
        layer=0
        while m:
            if layer==len(binary):
                binary.append(m)
                break
            carry=binary[layer]&m
            binary[layer]^=m
            m=carry
            layer+=1
    hist={}
    max_m=(1 << len(binary))-1
    for multiplicity in range(max_m+1):
        mask=cofactor_head
        for i,plane in enumerate(binary):
            mask &= plane if (multiplicity>>i)&1 else ~plane
        # A cofactor in a head-cleared residual column is necessarily a semiprime
        # or a square; disjointness proved by the cube-horizon lemma.
        total=mask.bit_count()-sum((mask & c).bit_count() for c in cofactor_columns)
        if total:
            hist[multiplicity]=total
    return hist


def symbolic_cap(h,mmax):
    # h[t] = sum of all t-fold grouped CRT overlaps on the prime cofactor carrier.
    # Binomial(m-1,j) controls the remainder of odd-order Bonferroni sums.
    caps={}
    for odd in (1,3,5):
        base=sum((1 if t%2 else -1)*h[t] for t in range(1,odd+1))
        tight=(Fraction(base)-Fraction(odd+1,mmax)*h[odd+1]).__floor__()
        caps['order_'+str(odd)]=base
        caps['order_'+str(odd+1)+'_bounded_rank']=tight
    return caps


def cube_group_pair_blocks(raw, lower_head, cofactor_head, cofactor_columns, length):
    head=0
    tails=[]
    for p,m in raw:
        if p<=lower_head:
            head |= m
        else:
            tails.append(m)
    # All operations below are on head-cleared small-cofactor words. We use
    # bit-sliced moment evaluations independent of numerical counterfactuals.
    stages={0:interval_word(0,length-1)}
    for g in [head]+tails:
        changed={}
        for t,m in stages.items():
            stay,advance=m & ~g,m & g
            if stay:
                changed[t]=changed.get(t,0)|stay
            if advance:
                changed[t+1]=changed.get(t+1,0)|advance
        stages=changed
    assert all(t<=3 for t in stages)
    out={}
    for width in (30,12,4):
        bound=0
        count=0
        for i in range(0,length,width):
            capacity=interval_word(i,min(length-1,i+width-1))<<i
            b1=b2=wanted=0
            for t,m in stages.items():
                if not t:
                    continue
                part=m & cofactor_head & capacity
                n=part.bit_count()-sum((part & c).bit_count() for c in cofactor_columns)
                b1+=n*t
                b2+=n*comb(t,2)
                wanted+=n
            value=(3*b1-2*b2)//3
            assert value>=wanted
            if width==4:
                assert value==wanted
            bound+=value
            count+=wanted
        out[width]=bound
    return out


def measure(M,ell,basis):
    E=2*M
    a,b=max(ell,M//ell+1),(E-3)//ell
    h=cubert(b)
    ownerp=[p for p in basis if 5<=p<=isqrt(M-1) and p*p<=E-ell*a]
    raw=[(p,division_clock(a,min(b,(E-p*p)//ell),E,ell,p)) for p in ownerp]
    clear_lower=interval_word(a,b) & ~division_clock(a,b,E,ell,2) & ~division_clock(a,b,E,ell,3)
    head=rough_word(a,b,basis,h) & clear_lower
    cols=[sparse_class(a,b,0,r) & ~interval_word(a,max(a-1,r*r-1))
          for r in basis if h<r<=isqrt(b)]
    out={}
    for mode in ('single','paired','head29_plus_pairs'):
        groups=hit_groups(raw,mode)
        mult=cardinal_histogram(groups,head,cols)
        # Analytic upper bound on number of occupied groups from the smallest
        # prime in each group. Reflected x is at most E-ell*a.
        mins=(ownerp if mode=='single' else ownerp[::2]) if mode!='head29_plus_pairs' else (
            [ownerp[0]]+[p for p in ownerp if p>29][::2])
        bound=0
        product=1
        for p in mins:
            product*=p
            if product>E-ell*a:
                break
            bound+=1
        assert max(mult)<=bound
        overlaps={t:sum(comb(m,t)*n for m,n in mult.items() if m>=t) for t in range(1,7)}
        caps=symbolic_cap(overlaps,bound)
        exact=sum(n for m,n in mult.items() if m)
        assert min(caps.values())>=exact
        out[mode]={'theoretical_max_distinct_groups':bound,
                   'intersection_sums_order_1_through_6':list(overlaps.values()),
                   'card_upper':caps,'exact':exact}
    assert len({v['exact'] for v in out.values()})==1
    return {'M':M,'ell':ell,'methods':out,
            'cube_group_fixed_order2_upper':cube_group_pair_blocks(
                raw,cubert(M-1),head,cols,b-a+1)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=Path(__file__).with_name('moment_receipt.json'))
    args=parser.parse_args()
    primes=prime_basis(isqrt(max(MIDPOINTS))+200)
    rows=[]
    for M in MIDPOINTS:
        index=bisect_right(primes,isqrt(M-1))
        rows.extend(measure(M,ell,primes) for ell in primes[index:index+3])
    summary={}
    for mode in rows[0]['methods']:
        totals=defaultdict(int)
        for row in rows:
            for key,n in row['methods'][mode]['card_upper'].items():
                totals[key]+=n
        summary[mode]=dict(totals)
    blocks={b:sum(r['cube_group_fixed_order2_upper'][b] for r in rows) for b in (30,12,4)}
    args.output.write_text(json.dumps({'rows':rows,'aggregate':summary,
                                      'cube_group_fixed_order2_aggregate':blocks},indent=2)+'\n')
    print(json.dumps(summary,indent=2)); print(blocks)

if __name__=='__main__':
    main()
