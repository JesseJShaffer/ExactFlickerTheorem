"""Disjoint physical sets, finite-difference progression prices and divisor supports."""
from dataclasses import dataclass
from functools import cache
from itertools import combinations
from math import comb, isqrt, prod


@cache
def primes_to(limit):
    mask = bytearray(limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not mask[p]:
            mask[p*p::p] = bytes([1]) * ((limit-p*p)//p+1)
    return tuple(p for p in range(2, limit+1) if not mask[p])


def address(m, d, A):
    t_wave, r_slot = divmod(m, A)
    u_cof, rem = divmod(m, d)
    block, phase = divmod(t_wave, d)
    assert A*t_wave+r_slot == d*u_cof+rem == m
    assert (block*d+phase)*A+r_slot == m and 0 <= phase < d
    return rem


@dataclass(frozen=True)
class Piece:
    lo: int
    hi: int
    coefficients: tuple
    origin: int
    step: int = 1

    def value(self, u):
        x = (u-self.origin)*self.step
        total = 0
        for c in reversed(self.coefficients):
            total = total*x+c
        return total

    def progression(self, n, d):
        first = self.lo+(-n*n-self.lo) % d
        if first > self.hi:
            return 0
        assert address(n*n+first, d, n) == 0
        count = (self.hi-first)//d+1
        if len(self.coefficients)==1:
            return count*self.coefficients[0]
        depth = min(len(self.coefficients), count)
        row = [self.value(first+i*d) for i in range(depth)]
        total = 0
        for j in range(depth):
            total += comb(count,j+1)*row[0]
            row = [b-a for a,b in zip(row,row[1:])]
        return total


def pieces(n, name, R=0, coupled=False):
    L=2*n
    core=(Piece(1,L,(1,),0),)
    if name=='W0':
        return core+( (Piece(L+2,4*n+3,(1,),0),) if coupled else () )
    if name=='W1':
        w1=(Piece(1,L,(0,L,-1),0),)
        return w1+( (Piece(L+2,4*n+3,(0,L+2,-1),L+1),) if coupled else () )
    assert name in ('crown','wings') and 0<R<=n and not coupled
    wings=(Piece(1-R,0,(0,0,3*R,-2),-R), Piece(L+1,L+R,(0,0,3*R,-2),L+R+1,-1))
    return wings if name=='wings' else (wings[0],Piece(1,L,(R**3,),0),wings[1])


def mass(n, blocks, d=1):
    return sum(b.progression(n,d) for b in blocks)


def supported(P, Q):
    stack=[(1,(),0)]
    while stack:
        d,fs,idx=stack.pop()
        yield d,fs
        for j in range(idx,len(P)):
            p=P[j]
            if p*d>Q:
                break
            stack.append((p*d,fs+(p,),j+1))


def rosser(fs,Q):
    prefix=1
    for k,p in enumerate(reversed(fs),1):
        prefix*=p
        if k % 2==0 and prefix*p>Q:
            return 0
    return (-1)**len(fs)


def differences(values):
    cc=[]
    while values:
        cc.append(values[0])
        values=[b-a for a,b in zip(values,values[1:])]
    return tuple(cc)


def pair_values(roots):
    d=2*len(roots)+1
    return differences([(1-r)*prod((r-g)*(r-g-1) for g in roots) for r in range(d+1)])


FACES={name:pair_values(rs) for name,rs in [('G3',(3,)),('G5',(2,5)),('G7',(2,4,7)),('A5_37',(3,7))]}
HEAD=primes_to(53)
PAPER=prod(HEAD)
SUBSETS=tuple(tuple(prod(fs) for fs in combinations(HEAD,j)) for j in range(8))


def upper(e,r):
    if r==0:
        return e*(e+1)//2
    return comb(r-1,e-2)*(r-e)*(r-e-1)//2


def score(cc,r):
    return sum(c*comb(r,j) for j,c in enumerate(cc) if j<=r)


def next_cut(P,j,n):
    return (P[j+1]-1) if j+1<len(P) else n
