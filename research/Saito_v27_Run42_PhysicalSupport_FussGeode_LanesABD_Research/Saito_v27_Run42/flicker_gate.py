"""User-directed pointwise square-onset controls. All limits are test horizons."""
from collections import Counter
from itertools import combinations
from bisect import bisect_left,bisect_right
from pathlib import Path
import json
import fg_engine as g

ROOT=Path(__file__).resolve().parent

def eps(U,b):return min(1,max(0,U-b+1))

def onset(ps,q0,head):
    """First head-rough address of a nonempty distinct prime-source face."""
    d=1
    for p in ps:d*=p
    h=max(1,g.ceil_div(max(ps)*max(ps),d))
    u=h
    while any(u%p==0 for p in head):u+=1
    assert u==1 or u>=q0
    return d*u,d,u

def proper(p,a,U):
    return set(range(p*max(p,g.ceil_div(a,p)),U+1,p))

def one_arm(a,U,h,bank):
    q0=next(p for p in bank if p>h);head=[p for p in bank if p<=h]
    C=set(range(max(2,a),U+1))
    for p in head:C-=proper(p,a,U)
    src=[p for p in bank if p>=q0 and p*p<=U]
    hits={p:proper(p,a,U)&C for p in src}
    H=[p for p in src if p*q0*q0>U];L=[p for p in src if p*q0*q0<=U]
    high=set();low=set();ms=Counter();rank=Counter()
    for p in H:
        assert not (high&hits[p]);high|=hits[p]
        # Head-rough cofactor < q0*q0 is prime; use independently generated prime prefix.
        lo=max(p,g.ceil_div(a,p));hi=U//p
        assert hi<q0*q0
        assert len(hits[p])==max(0,bisect_right(bank,hi)-bisect_left(bank,lo))
        for x in hits[p]:
            u=x//p;assert g.witness(x,30,p)[-1]==0 and u>=p
    for p in L:low|=hits[p];rank.update(hits[p])
    assert not high&low
    for p,q in combinations(src,2):
        actual=hits[p]&hits[q];b,d,u=onset((p,q),q0,head)
        assert not actual or b<=U
        # Gate by physical window, not just global upper boundary.
        assert actual=={d*k for k in range(max(g.ceil_div(a,d),g.ceil_div(q*q,d)),U//d+1) if all(k%v for v in head)}
        if p in H or q in H:assert not actual
        ms['pair_checks']+=1
        if b>U:ms['onset_zero_pairs']+=1
        elif not actual:ms['phase_zero_pairs']+=1
    # Exact signed polynomial on live carrier (high region has rank one).
    P=C-high-low
    for x in C:
        r=rank[x];v=1-sum((-1 if j%2==0 else 1)*g.choose(r,j) for j in range(1,r+1))
        assert v==int(r==0)
        assert int(x in P)==v*(1-int(x in high))
        f=g.verify_factor(x,bank);assert (x in P)==(len(f)==1 and f[0][1]==1)
        R,S,B,A,T,*_=g.rsc(f);assert R*S*S*B*B*B==A*T*T==x
    return C,high,low,P,hits,ms

def main():
    # Complete bank to the highest cofactor queried by any test, not a fixed mathematical cap.
    gridU=(20,35,49,50,75,100,121,175,210,343,512,1000,1729,4096)
    bank=g.prime_bank(max(gridU)+32);tot=Counter();examples={}
    for U in gridU:
        for a in sorted({1,2,max(1,U//3),max(1,U//2),max(1,U-31),U}):
            for h in (1,2,3,5,7,11,19,31):
                C,H,L,P,src,m=one_arm(a,U,h,bank);tot.update(m);tot['windows']+=1;tot['live_rows']+=len(C);tot['high_hits']+=len(H)
                if a==1 and U==100 and h==3:
                    assert 35 in src[5] and 35 not in src[7] and not src[5]&src[7]
                    examples['a1_U100_q0_5']={'source5':sorted(src[5]),'source7':sorted(src[7]),'high':sorted(H),'primes':sorted(P)}
    # Bilateral pullbacks on common coordinate, including small prime headers.
    for kind in ('goldbach','gap'):
        for v in (2,4,6,30,100,112,120,210,720,1024):
            if kind=='goldbach':
                E=v;lo=2;hi=E//2;U=E-2;f=lambda x:E-x
            else:
                lo=2;hi=150;U=hi+v;f=lambda x:x+v
            if hi<lo:continue
            for h in (2,3,5,7,11):
                C,H,L,P,_,_=one_arm(lo,U,h,bank)
                R={x for x in range(lo,hi+1) if x in C and f(x) in C}
                h1=R&H;l1=R&L;h2={x for x in R if f(x) in H};l2={x for x in R if f(x) in L}
                assert not h1&l1 and not h2&l2
                a1=h1|l1;a2=h2|l2;W=R-(a1|a2)
                assert len(W)==len(R)-len(a1)-len(a2)+sum(len(x&y) for x in (h1,l1) for y in (h2,l2))
                assert W=={x for x in R if x in P and f(x) in P}
                tot['bilateral_frames']+=1;tot['bilateral_live_rows']+=len(R);tot['bilateral_high_high']+=len(h1&h2)
                if kind=='goldbach' and v==100 and h==3:
                    assert 35 in h1&h2;examples['goldbach_cross_arm']=[35,65]
                if kind=='gap' and v==2 and h==3:
                    assert 119 in h1&h2;examples['twin_cross_arm']=[119,121]
    # Universal U6 integer identity; no table cutoff in implementation.
    for r in range(1025):
        v=21*sum((-1 if j%2 else 1)*g.choose(r,j) for j in range(5))-20*g.choose(r,5)+15*g.choose(r,6)
        assert v==(21 if r==0 else g.choose(r-1,4)*(r-6)*(r-7)//2)
    tot['u6_checks']=1025
    # Exact threshold (even very large coordinates) does not enumerate a physical carrier.
    for q in (5,7,101,100000000000000000000003):
        for q0 in (5,7,101):
            b=q*q0*q0;assert eps(b-1,b)==0 and eps(b,b)==1 and eps(b+1,b)==1
    out={'counts':dict(tot),'examples':examples,'evidence':'finite set controls of all-scale onset and arm partition identities; no prime existence claim'}
    ROOT.joinpath('results','flicker_gate.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n');print(out)
if __name__=='__main__':main()
