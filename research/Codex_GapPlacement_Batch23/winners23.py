"""Standalone recursive Lucas verification, with factor discovery confined to production."""
from fractions import Fraction
from itertools import product
from math import factorial,gcd,prod
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent

def width(n,A):
    def log_bound(y):
        t=(y-1)/(y+1);s=2*sum(t**(2*j+1)/(2*j+1) for j in range(18))
        return s,s+2*t**37/(37*(1-t*t))
    f=factorial(n);e=f.bit_length()-1;l,h=log_bound(Fraction(2));v,w=log_bound(Fraction(f,1<<e))
    c={840:8,2310:32}[A]
    a=c*(e*l+v)**2//A;b=c*(e*h+w)**2//A
    assert a==b
    return A*(1+a)

def verify(obj):
    primes=set()
    for p,g,fs in obj['lucas_nodes']:
        assert p not in primes and (not primes or p>prev)
        if p==2:assert not fs and g==0
        else:
            assert [x for x,e in fs]==sorted(set(x for x,e in fs)) and all(x in primes and e>0 for x,e in fs)
            assert prod(x**e for x,e in fs)==p-1 and 1<g<p and pow(g,p-1,p)==1
            assert all(gcd(pow(g,(p-1)//x,p)-1,p)==1 for x,e in fs)
        primes.add(p);prev=p
    domain=set(product(range(23,26),(False,True),range(0,12,2),(2,24,5040,2310,factorial(11)),(840,2310)))
    used=set()
    for n,native,r,d,A,values in obj['windows']:
        domain.remove((n,native,r,d,A))
        F=factorial(n)+r+d;s=(n-1)*(n-2)
        low=(3*factorial(n)//8+1 if native else 10081)+s
        high=low+width(n,A)-s-2
        assert values and sorted(set(values))==values
        for a in values:
            b=F-a
            assert low<=a<=high and (4*a>F)==native and a<=b and a in primes and b in primes
            used.update((a,b))
    assert not domain
    closure=used.copy()
    for p,g,fs in reversed(obj['lucas_nodes']):
        if p in closure:closure.update(x for x,e in fs)
    assert closure==primes
    return len(used)

def main():
    if '--verify' in sys.argv:
        print('certified distinct endpoints',verify(json.loads((HERE/'winners23.json').read_text())));return
    from native23 import OLD,receipt
    sys.path.insert(0,str(OLD))
    from spot22 import certificates
    rows=json.loads((HERE/'gold23.json').read_text())['rows']
    minimum=min(r['reserve'] for r in rows);assert minimum>0
    windows=[];ps=set()
    for r in rows:
        n,native,rail,d,A=[r[k] for k in ('n','native','rail','d','A')]
        chosen=r['winners'] if r['reserve']==minimum else r['winners'][:1]
        windows.append([n,native,rail,d,A,chosen]);ps.update(chosen);ps.update(factorial(n)+rail+d-a for a in chosen)
    proof,composites=certificates(sorted(ps));assert not composites
    obj=dict(windows=windows,lucas_nodes=proof);assert verify(obj)==len(ps)
    receipt('winners23',obj)

if __name__=='__main__':main()
