"""Supply standalone Lucas certificates for actual middle-bank pairs in all 360 experiments."""
from itertools import product
from fractions import Fraction
from functools import lru_cache
from math import factorial
from pathlib import Path
import json
import sys
from common22 import HOME_DIR, receipt
from spot22 import certificates, read_certificates, insist

KEY=('n','native','rail','d','A')


def log_interval(y):
    t=(y-1)/(y+1)
    lower=2*sum(t**(2*j+1)/(2*j+1) for j in range(18))
    upper=lower+2*t**37/(37*(1-t*t))
    return lower,upper


@lru_cache(None)
def physical_width(n,A):
    base=factorial(n)
    exponent=base.bit_length()-1
    a,b=log_interval(Fraction(2))
    lo,hi=log_interval(Fraction(base,1<<exponent))
    coefficient={840:8,2310:32}[A]
    lower=coefficient*(exponent*a+lo)**2//A
    upper=coefficient*(exponent*b+hi)**2//A
    insist(lower==upper,'ambiguous aperture width')
    return A*(lower+1)


def verify(proof):
    gold=json.loads((HOME_DIR/'gold22.json').read_bytes())
    rows={tuple(row[k] for k in KEY): row for level in gold['factorials'] for row in level['rows']}
    domain=set(product((20,21,22),(False,True),range(0,12,2),(2,24,5040,2310,factorial(11)),(840,2310)))
    checked=set()
    ns=set()
    minimum=min(r['reserve'] for r in rows.values())
    for entry in proof['windows']:
        k=tuple(entry[:5]); n,native,r,d,A=k
        insist(k in domain and k not in checked,'repeated or missing experiment')
        checked.add(k)
        target=factorial(n)+r+d;row=rows[k]
        twice_slip=(n-1)*(n-2)
        first=(3*factorial(n)//8+1 if native else 10081)+twice_slip
        width=physical_width(n,A)
        last=first+width-twice_slip-2
        insist((first,width)==(row['low'],row['width']),'aperture/clip reconstruction')
        values=entry[5]
        insist(values==sorted(set(values)) and len(values)==(minimum if row['reserve']==minimum else 1),
               'witness multiplicity')
        for a in values:
            b=target-a
            insist(first<=a<=last and a%2==1 and 2<=a<=b and (4*a>target)==native,
                   'witness outside physical clip')
            ns.update((a,b))
    insist(checked==domain,'incomplete domain')
    read_certificates(proof['lucas_nodes'],[],sorted(ns))
    return len(ns)


def main():
    dest=HOME_DIR/'winners22.json'
    if '--verify' in sys.argv:
        print('distinct certified prime endpoints',verify(json.loads(dest.read_bytes())))
        return
    stocks=json.loads((HOME_DIR/'stock22.json').read_bytes())
    cases=[[*(r[k] for k in KEY),r['witness_lower']] for r in stocks['rows']]
    ns={p for n,native,r,d,A,addresses in cases for a in addresses for p in (a,factorial(n)+r+d-a)}
    proofs,composite=certificates(sorted(ns))
    insist(not composite,'predicted winning endpoint has a proper factor')
    blob=dict(windows=cases,lucas_nodes=proofs)
    insist(verify(blob)==len(ns),'endpoint count')
    receipt('winners22',blob)


if __name__=='__main__':
    main()
