"""Independent post-prediction audit of the four small physical Legendre children."""
from shared import *
from functools import lru_cache
from sympy import factorint,isprime
from fractions import Fraction as F

def run():
    prime_nodes={};children=[]
    def prime(n):
        if n==2:return
        if n in prime_nodes:return
        factors={int(p):int(e) for p,e in factorint(n-1).items()}
        assert math.prod(p**e for p,e in factors.items())==n-1
        for p in factors:prime(p)
        for a in range(2,n):
            if pow(a,n-1,n)==1 and all(math.gcd(pow(a,(n-1)//p,n)-1,n)==1 for p in factors):break
        else:raise ValueError(n)
        prime_nodes[n]=[a,sorted(factors.items())]
    for r in read(HERE/'cofactor.json'):
        s=r['S'];verified=[];composites=[];lanes=[0,0]
        for i in range(1155):
            n=s*s+1+2*i
            if isprime(n):
                prime(n);verified.append(i);lanes[(n%4)//2]+=1
            else:
                p=min(map(int,factorint(n,limit=10000)))
                if p==n:p=min(map(int,factorint(n)))
                assert 1<p<n and n%p==0;composites.append([i,p])
        assert lanes==r['charts']['210']['owner']
        children.append(dict(S=s,prime_slots=verified,composite_divisors=composites,counts=lanes))
    return dict(children=children,lucas=prime_nodes)
if __name__=='__main__':emit('child_audit',run())

