"""Physical target-opening stage and independent, strictly below-shell quotient census."""
from bisect import bisect_right
from functools import cache
from arithmetic import primes_to
from shell_source import bank, count_sources

@cache
def shell(n):
    L=n*n;Q=2*n;U=L+Q
    head=primes_to(n)
    rem=list(range(L+1,U+1))
    known={}
    for p in head:
        a=p;e=0
        while a<=U:
            e+=U//a-L//a;a*=p
        known[p]=e
        for i in range((-L-1)%p,Q,p):
            while rem[i]%p==0:rem[i]//=p
    mixed=[0]*(n+1)
    prime=smooth=0
    for u,q in enumerate(rem,1):
        if q==1:smooth+=1
        elif q==L+u:prime+=1
        else:
            d=(L+u)//q
            assert 2<=d<=n<q
            mixed[d]+=1
    assert sum(mixed)+prime+smooth==Q
    if n<=128:
        lower_primes=primes_to(U//2)
        assert U//2<=L
        independent=[bisect_right(lower_primes,U//d)-bisect_right(lower_primes,L//d) for d in range(2,n+1)]
    else:
        a,b,heads,sources=bank(n)
        independent=[count_sources(L//d+1,U//d,a,b,heads,sources)[2] for d in range(2,n+1)]
    assert mixed[2:]==independent
    return mixed,known,prime,smooth
