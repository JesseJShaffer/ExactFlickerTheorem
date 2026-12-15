"""Check the recursive reciprocal roots on the exact PrimeEX addresses."""
from collections import Counter
from math import prod, isqrt
from signed_shell import collect, frozen, pulse, cube_root, registers, floor_root


def rung(x, factors):
    """Repeated factors occur at different indices in the ordered peel."""
    k = len(factors)
    assert factors == sorted(factors) and x == prod(factors)
    d, u = 1, x
    for i,p in enumerate(factors):
        assert d*u == x and pulse(p, u)
        assert d <= prod([p]*i) and prod([p]*(k-i)) <= u
        assert prod([d]*k) <= prod([x]*i)
        assert prod([x]*(k-i)) <= prod([u]*k)
        assert (prod([p]*k) <= x) == (prod([p]*(k-1)) <= x//p)
        assert (prod([p]*k) >= x) == (prod([p]*(k-1)) >= x//p)
        u //= p
        d *= p
    assert d == x and u == 1


def check(n):
    Y, N = isqrt(n), n
    U = N*N+2*N
    Z, j, a = cube_root(U),cube_root(n),floor_root(U,5)
    data, examples = Counter(), {}
    for x,A0,f in collect(n,frozen(n),pulse):
        factors = [p for p,k in f.items() for _ in range(k)]
        p = factors[0]
        if p <= j:
            continue
        rung(x,factors)
        k = len(factors)
        assert k <= 5
        if p > a:
            assert k <= 4
        S = sum(Y<q<=Z for q in f)
        T = sum(Z<q<=N for q in f)
        value = (1-S)*(1-T)
        A, B = factors[-1], prod(factors[:-1])
        assert (A>B) == (A>N) == (A0>1)
        if A>N:
            assert k<=3 and T+S<=1
            assert value == int(all(q<=Y for q in factors[:-1]))
        else:
            assert (value>0) == (k==5 and A<=Y)
        if k==3:
            G,H,A = factors
            assert (H*H*H<=x) == (H*H<=A*G)
            if A>H*G:
                assert G*G*G*G<x and (value==int(H<=Y))
                data['external_triple']+=1
                data['middle_above_cube']+=int(H*H*H>x)
        if k==4:
            G,H,F,E = factors
            assert G*G*G*G<=x<=E*E*E*E
            assert (F*F*F*F>=x)==(F*F*F>=E*H*G)
            assert (H*H*H*H<=x)==(H*H*H<=E*F*G)
        if p<=Y:
            if value>0:
                if A>N:
                    kind='singleton' if k==2 else 'small_pair'
                else:
                    kind='five_small'
            else:
                kind='credit' if value<0 else 'zero'
            data[kind]+=1
            data['signed']+=value
            data['negative_units']+=max(0,-value)
            data['first_hits']+=1
            if kind not in examples:
                t,r=divmod(x,210)
                examples[kind]=dict(x=x,W=210,wave=t,slot=r,p=p,u=x//p,rem=x-p*(x//p),
                    factors=factors,RSC=registers(f),score=value)
    assert data['signed']==data['singleton']+data['small_pair']+data['five_small']-data['negative_units']
    return dict(counts=data,root=j,sqrt=Y,examples=examples)


def root_batch():
    # Include equality at repeated factors and unordered composite branches.
    for f in ([2,2],[3,3,3],[5,5,5,5],[3,11,37],[3,5,7,17],[3,7,101,103],
              [3,11,13,17],[3,5,7,101],[2,3,3,5,11,11],[2,2,3,3,3,5,7,13]):
        rung(prod(f), list(f))
    A,H,G=37,11,3
    assert A>H*G and H*H*H>A*H*G
    return {n:check(n) for n in [210,2310,10007,30030,100003,510510]}


if __name__ == '__main__':
    import json
    print(json.dumps(root_batch(),sort_keys=True))
