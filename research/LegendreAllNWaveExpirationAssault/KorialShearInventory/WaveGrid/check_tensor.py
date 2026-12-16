"""Depth-zero localized #051 products versus signs discarded prior to grouping."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import prod, isqrt
import json
from check_wave import HERE, Stage, pulse


def labels(s,cut):
    bank=[p for p in s.bank if p<=cut]
    D={1:()}
    for p in bank:
        D.update({d*p:r+(p,) for d,r in D.items() if d*p<=cut})
    phi={d:prod(p-1 for p in r) for d,r in D.items()}
    G=sum(Q(1,h) for h in phi.values())
    w={d:(-1)**len(r)*d/G*sum(Q(1,phi[e]) for e in D if pulse(d,e)) for d,r in D.items()}
    coeff=defaultdict(Q)
    powers={}
    for d,r in D.items():
        for e,t in D.items():
            factors=tuple(sorted(set(r+t)))
            m=prod(factors)
            coeff[m]+=w[d]*w[e]
            powers[m]=factors
    assert sum(a/m for m,a in coeff.items())==1/G
    return D,G,w,coeff,powers


def compare(s,t,P,E,cut,f):
    D,G,w,coeff,powers=f
    v=s.grid(t)
    pr,read,leaks,_=s.physical(t)
    assert pr==P and v==read
    C=len(v)
    # Exact cell contraction computed from the physical coordinate, no q>z masks on b.
    hits=Counter()
    even=Counter()
    for a,d,b in v:
        x=a*d*b
        assert all(pulse(p,x)==pulse(p,b) for p in s.bank)
        key=tuple(p for p in s.bank if p<=cut and pulse(p,x))
        hits[key]+=1
        depth=2
        rest=b
        for p in s.ps:
            if p*p>rest:
                break
            for _ in range(b.bit_length()):
                if not pulse(p,rest):
                    break
                depth+=1
                rest//=p
        depth+=int(rest>1)
        if depth%2==0:
            even[key]+=2
    dc=Counter()
    for tag,c in hits.items():
        for size in range(len(tag)+1):
            for r in combinations(tag,size):
                dc[prod(r)]+=c
    cache={():C}
    def cross(T):
        if T not in cache:
            cache[T]=sum((-1)**(len(T)-k)*prod(r)*dc[prod(r)]
                for k in range(len(T)+1) for r in combinations(T,k))
        return cache[T]
    price=Q(C)/G
    tri=unsigned=axis=exact=raw=Q()
    missing=Q()
    peak=(Q(),0)
    amplitude=Q()
    norms={k:[Q(),Q()] for k in (0,1,2,3,4)}
    max_count=0
    for m,l in coeff.items():
        if m==1:
            exact+=C*l
            continue
        r=powers[m]
        parts=[cross(T) for k in range(1,len(r)+1) for T in combinations(r,k)]
        signed=sum(parts)
        assert signed==m*dc[m]-C
        if len(r)>1:
            missing+=abs(l/m*sum(parts[len(r):]))
        tri+=abs(l/m*signed)
        unsigned+=abs(l/m)*sum(map(abs,parts))
        axis+=abs(l/m*sum(parts[:len(r)]))
        raw+=abs(l/m)*(m*dc[m]+C)
        exact+=l*dc[m]
        for k in norms:
            price_rung=isqrt(isqrt(m**k))
            norms[k][0]+=abs(l)*price_rung/m
            norms[k][1]=max(norms[k][1],Q(abs(signed),price_rung))
        amplitude+=abs(l)/m
        max_count=max(max_count,abs(signed))
        peak=max(peak,(Q(signed*signed,m*max(1,C)),m))
    def recompute(tags):
        total=sum(tags.values())
        return Q(total)/G+sum(abs(l*(sum(c for tag,c in tags.items()
            if pulse(m,prod(tag)))-Q(total,m))) for m,l in coeff.items())
    delete_charge=recompute(hits)
    even_charge=recompute(even)
    assert delete_charge==price+tri and even_charge>=0 and delete_charge>=-E
    # Independent direct #051 product for every used subset, including absent supports.
    for T,val in cache.items():
        assert val==sum(c*prod(p*(p in tag)-1 for p in T) for tag,c in hits.items())
    assert all(tri<=a*b for a,b in norms.values())
    assert tri<=amplitude*max_count and amplitude<=G**3-1
    dual=sum(abs(w[d]*w[e])/prod(set(D[d]+D[e])) for d in D for e in D)-1
    assert amplitude<=dual<=G**3-1
    projected=sum(c*sum(w[d] for d in D if pulse(d,prod(tag)))**2 for tag,c in hits.items())
    assert len(leaks)<=exact==projected<=price+tri<=price+unsigned<=price+raw
    assert abs(tri-axis)<=missing
    assert all(cost>=0 for cost in [price+tri,price+raw,price+unsigned])
    data=dict(W=s.W,t=t,cut=cut,slots=P,room=P-E,C=C,leaks=len(leaks),support=len(D),
              lcm=len(coeff),modes=len(cache),main=str(price),square=str(exact),
              paid=str(price+tri),drop_cross=str(price+axis),separate=str(price+unsigned),
              no_center=str(price+raw),peak=[str(peak[0]),peak[1]],
              rank_prices={k:str(price+a*b) for k,(a,b) in norms.items()},
              worst_count=max_count,weighted_peak=str(price+amplitude*max_count),
              cubic_peak=str(price+(G**3-1)*max_count),G=str(G),coherent=str(exact-price),mixed=str(missing),
              positive=[cost<P-E for cost in (price+raw,price+unsigned,price+tri,2*price)],
              control_charges=[str(delete_charge),str(even_charge)],controls=[delete_charge < -E,even_charge<0])
    return data


def run():
    results=[]
    for r in json.loads((HERE/'receipt_wave.json').read_text())['stages']:
        s=Stage(r['n'])
        for c in sorted(set([s.q,isqrt(s.y),isqrt(s.y*isqrt(s.y)),s.y])):
            if c<s.q:
                continue
            f=labels(s,c)
            for t,row in r['witnesses'].items():
                data=compare(s,int(t),row['P'],row.get('ext_extra',0),c,f)
                results.append(data)
                print(r['n'],t,c,data['room'],*[str(Q(k)*1000//data['room']) for k in data['rank_prices'].values()],flush=True)
    (HERE/'receipt_tensor.json').write_text(json.dumps(dict(all_checks_ok=True, trials=results,
        native_operator_receipts={'clock_products':sum(r['modes'] for r in results),
          'physical_row_marks':sum(r['C'] for r in results),
          'signed_lcm_terms':sum(r['lcm'] for r in results),'controls':2*len(results)},operators={'rectangle':'Stage.grid against Stage.physical including PrimeEX',
        'tensor':'CosetTensorBridge.multiStrandBurauTensor evaluated via signed physical supports',
        'weights':'#169 projected row-square compared to grouped lcm terms by exact rational identities',
        'control':'Recompute the signed grouped price after deleting primes or retaining twice the even-depth marks. Wave-base readings -E_extra and 0 are checked in receipt_wave.'}),indent=2,sort_keys=True)+'\n')


if __name__=='__main__':
    assert __debug__
    run()
