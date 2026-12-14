"""Independent exact CRT cross-moment check for adjacent midpoint capacities."""
from fractions import Fraction as F
from itertools import product
from math import prod

def audit():
    primes=(3,5,7,11)
    modulus=prod(primes)
    local_mean=prod(1-F(1,(p-1)**2) for p in primes)
    def state(m):
        return local_mean*prod(F(p-1,p-2) for p in primes if m%p==0)
    z=[state(m) for m in range(modulus)]
    zn=z[1:]+z[:1]
    def mean(values):return sum(values)/modulus
    assert mean(z)==1 and mean(zn)==1
    v=mean([(x-1)**2 for x in z])
    c=mean([(x-1)*(y-1) for x,y in zip(z,zn)])
    assert v==prod(1+F(1,(p-1)**3) for p in primes)-1
    assert c==prod(1-F(1,(p-1)**4) for p in primes)-1
    for a,b in product((1,2,3),repeat=2):
        eta=F(a*a+b*b,(a+b)**2)
        r=[(a*x+b*y)/(a+b) for x,y in zip(z,zn)]
        assert mean(r)==1 and mean([(u-1)**2 for u in r])==eta*v+(1-eta)*c
    return modulus,v,c
if __name__=='__main__':
    n,v,c=audit()
    print(f'{n} consecutive physical midpoints; marginal variance {v}; adjacent covariance {c}; nine exact mixture checks passed.')
