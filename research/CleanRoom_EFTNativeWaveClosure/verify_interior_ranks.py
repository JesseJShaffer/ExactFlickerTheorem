#!/usr/bin/env python3
"""Test the doubled boundary, exact owner release and the growing rank cutoff."""
from collections import Counter
from itertools import combinations
from math import comb, prod, factorial
import json
from verify_interior_frontier import (HERE,SHELLS,grid,tick,pulse,PREC,proper_flicker_rows,
    prefix_waves,source_bank,factorial_ruler,profile_from_flicker,signed_divisors,profile,
    exact_species)


def price_by_subsets(n,src,f,vals):
    # Per-source rank. Include a repeated source in the quotient exactly once.
    total=0
    for p in src:
        row=[a for a,e in f if a!=p or e>=2]
        total+=vals[p]*sum(mu for d,mu in signed_divisors(row,n) if p*d>2*n)
    return total


def check(n,bank,waves,stats):
    L=n*n
    W=max(w for w in waves if w<=n)
    vals={p:tick(p,PREC) for p in bank if p<=n}
    lowcount=Counter()
    sums=Counter()
    examples={}
    case=Counter()
    pos=neg=off=0
    for x,src in proper_flicker_rows(n,bank).items():
        f=profile_from_flicker(x,src)
        if f[-1][0]>n:
            continue
        k=len(src)
        j=k//2
        even=src[:2*j]
        assert len(even)==2*j
        prods=[prod(t) for t in combinations(even,j)]
        assert len(prods)==comb(2*j,j)
        kept=sum(d<=n for d in prods)
        assert 2*kept>=len(prods) and (1<<k)<=4*(2*j+1)*kept
        slots=signed_divisors(src,n)
        b=sum(mu for d,mu in slots)
        s=src[0]
        assert b==sum(mu for d,mu in slots if not pulse(s,d) and n<s*d)
        rep=[p for p,e in f if e>1]
        if not rep and k%2==0:
            assert b==0
        # Every label is a product from the same row. A repeated p has
        # an additional term at the prefix N/p.
        repeats=0
        for p in rep:
            at=sum(mu for d,mu in slots if d*p<=n)
            assert at==sum(mu for d,mu in slots if not pulse(p,d) and d*p<=n<d*p*p)
            repeats+=at*vals[p]
        central=b*sum(vals[p] for p in src)-repeats
        side=total=0
        for p,e in f:
            t=vals[p]
            for d,mu in slots:
                if (e==1 and pulse(p,d)) or p*d<=n:
                    continue
                if p*d<=2*n:
                    side+=mu*t
                else:
                    total+=mu*t
                    off+=t
        assert central==total+side
        if n<=2310 or x-L<=100 or k>=8:
            assert total==price_by_subsets(n,src,f,vals)
            case['source_cross_checks']+=1
        rank=sum(e for p,e in f)
        if rank<=3:
            assert total<=0
        if rank==4 and k==4:
            # A triple in the doubled interval has all its strict subproducts at most N.
            # Every two-prime positive mark then has its own unique pair.
            pairs=sum(vals[p]+vals[q] for p,q in combinations(src,2) if n<p*q<=2*n)
            triples=sum(sum(vals[p] for p in T) for T in combinations(src,3) if n<prod(T)<=2*n)
            assert total==pairs-triples
            case['squarefree_four_checks']+=1
        assert abs(total)<=4*(2*j+1)*kept*sum(vals[p] for p in src)
        case['rows']+=1
        case['middle_subsets']+=kept
        case['repeated_rows']+=int(bool(rep))
        if rep and repeats:
            case['repeated_corrections']+=1
        sums[k]+=total
        lowcount[k]+=1
        pos+=max(total,0)
        neg+=min(total,0)
        kind='repeated' if repeats else 'positive' if total>0 else 'negative' if total<0 else 'zero'
        if kind not in examples or k>examples[kind]['r']:
            examples[kind]=dict(r=k,x=x,profile=f,grid=grid(x,W,s),radix=tick(x,PREC),
                    species=exact_species(f),sharp=b,edge=side,paired=total,repeat=repeats,kept=kept)
    for key,row in examples.items():
        assert profile(row['x'],bank)==row['profile']
    stats.update(case)
    return dict(N=n,W=W,C=2*n,factorial=factorial_ruler(n),interior_counts=lowcount,
        interior_ticks=sums,EFT_ON=pos+neg,EFT_OFF=off,positive=pos,
        negative=neg,checks=case,examples=examples)


def finite_law(bank,stats):
    # Elementary symmetric sums in a common primorial denominator.
    for k in (0,1,3,6,13,21,42,64,101,151):
        primes=bank[:k]
        W=prod(primes)
        h=sum(W//p for p in primes)
        num=[1]
        for p in primes:
            num=[a+b*(W//p) for a,b in zip(num+[0],[0]+num,strict=True)]
        z=1
        for j in range(min(15,k)+1):
            assert factorial(j)*num[j]<=z
            if k<=13:
                assert num[j]==sum(prod(W//p for p in t) for t in combinations(primes,j))
            z*=h
            stats['factorial_prices']+=1
        if k:
            for j in range(k//2+1):
                assert (1<<(2*j))<=(2*j+1)*comb(2*j,j)
                stats['middle_inequalities']+=1
    # Diagonal when a label divides both factors. Independent hit counts would
    # read it twice. Check the union, then the signed even truncation.
    for a in range(1,81):
        for b in range(1,81):
            active=0
            for p in bank[:8]:
                d,e=pulse(p,a),pulse(p,b)
                assert d+e-d*e==pulse(p,a*b)
                stats['bilateral_overlap']+=d*e
                active+=d+e-d*e
            for j in (0,2,4,6,8):
                u=sum((1-2*(i%2))*comb(active,i)*prod([5]*i)*prod([6]*(active-i))
                      for i in range(min(j,active)+1))
                assert u>=1 and (j<active or u==1)
                stats['rank_discounts']+=1


def main():
    bank=source_bank(max(SHELLS))
    waves=prefix_waves()
    counts=Counter()
    finite_law(bank,counts)
    frames=[]
    for n in SHELLS:
        a=check(n,bank,waves,counts)
        frames.append(a)
        print(n,a['EFT_ON'],a['EFT_OFF'],flush=True)
    r=dict(all_checks_ok=True,native_operator_receipts=counts,frames=frames,precision=PREC,
        operator_map=dict(on='Signed marks using the complete proper prime-power profile and separate repeat term',
          off='Absolute price of each unpaired mark on exactly the same proper-only rows',
          lean=['sharpFrontierSources','interior_mark_edges','shadow_divisor_weight_pivot',
              'even_full_shadow_square_midpoint','bonfPoly_even_nonneg_and_ge_ind'],
          scope='Only the physical proper-only rows. Ranks count distinct primes. Binary ticks from exteriorTick.'))
    (HERE/'interior_ranks_receipt.json').write_text(json.dumps(r,indent=1,sort_keys=True)+'\n')
    print(counts)


if __name__=='__main__':
    main()
