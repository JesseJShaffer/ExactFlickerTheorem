"""Physical owner and reference moments. No limiting density enters the checks."""
from collections import Counter
from math import prod
from fractions import Fraction
from rank_replay import collect


def inspect(N,frozen,pulse,registers,crest,raw):
    k=N.bit_length()
    bank=frozen(N)
    columns={}
    allcells=owner2=pos2=neg2=base2=outer=weak=hits=grid_weight=0
    best=None
    bins={}
    widths=Counter()
    for x,p,ff in collect(N,bank,pulse):
        i,j,_,l,_,s,B=registers(ff)
        K=i+2*B+3*l
        w=i+j+l-s
        assert K==sum(ff.values()) and w==len(ff)
        cells=[(1,0)]
        for q,e in ff.items():
            small=cells[:]
            for _ in range(e):
                small=[(a*q,h+1) for a,h in small if a*q<=N]
                cells.extend(small)
        t=prod(e+1 for e in ff.values())
        d=len(cells)
        assert 2*d==t
        total=sum(h for a,h in cells)
        moment=sum((2*h-K)*(2*h-K) for a,h in cells)
        val=sum(1<<h for a,h in cells)
        assert 3*moment==d*sum(e*(e+2) for e in ff.values())<=d*K*(K+2)
        assert (19*K-25)*d<=90*total
        r=max(0,(19*K-25)//90)
        assert (d<<r)<=val
        for a,h in cells:
            if a in columns:
                assert columns[a]==h
            else:
                columns[a]=h
        grid_weight+=val
        allcells+=d
        hits+=1
        c=bins.setdefault(K,Counter())
        c.update(rows=1,grid=d,weighted=val,rank_sum=total,lower_rank=r,flipped=d*K-2*total)
        if K>=5:
            score=Fraction(total,K*d)
            if best is None or score<best[0]:
                best=(score,x,K,ff,total,d)
        if K<=1 or p<=1:continue
        assert p>N
        a=x//p
        assert p*a==x and (a,K-1) in cells
        z=prod([q for q,e in ff.items() if q!=p and e%2])
        u=prod(prod([q]*(e//2)) for q,e in ff.items() if q!=p)
        t0=sum(e//2 for q,e in ff.items() if q!=p)
        ids=[b for b,h in cells if pulse(b,z)]
        assert u*u*z==a
        assert (len(ids)<<(2*t0))==1<<(K-1)
        assert all(pulse(u*u*b,x) for b in ids)
        base2+=1<<(w-1)
        owner2+=1<<(K-1)
        mark=crest(a)-crest(a-1)
        if mark>0:
            assert min(ff)>=7
            pos2+=1<<(K-1)
        if mark<0:neg2+=1<<(K-1)
        outer+=1
        widths[K]+=1
        weak+=int(w==K)
    assert hits==2*N
    assert allcells-hits==raw['columns']['cells']
    assert sorted(columns)==list(range(1,N+1))
    X=N*N
    Y=X+2*N
    assert grid_weight==sum(((Y//a-X//a)<<h) for a,h in columns.items())
    assert sum((v << (int(u.split('/')[0])-1)) for u,v in raw['clocks'].items())==owner2
    assert base2<=owner2<=18*N*k*k and 5*pos2<=28*N*k and grid_weight<=18*N*k*k*k
    assert sum((d['grid']<<max(0,(19*t-25)//90)) for t,d in bins.items())<=grid_weight
    return dict(counts=dict(allcells=allcells,grid_weight=grid_weight,exterior=outer,pure=weak,
        support_only=base2,total_rank=owner2,positive=pos2,negative=neg2),
        lowest=[str(best[0]),*best[1:]],by_rank=bins,exterior_ranks=widths)


def run(ranks,frozen,pulse,registers,crest):
    return dict(rows={n:inspect(n,frozen,pulse,registers,crest,d) for n,d in ranks['rows'].items()},
        key="Grid includes unit cofactor. Positive is the +1 crest step. Lowest is min sum of shorter ranks divided by rank times divisor-pair count among physical ranks >= 5.",
        ablation="EFT-OFF assigns distinct-source weight only. EFT-ON uses the full indexed clock and the disjoint square times squarefree reconstruction.")
