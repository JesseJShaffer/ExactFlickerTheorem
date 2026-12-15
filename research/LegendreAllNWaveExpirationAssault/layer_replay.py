"""Paired band reads. The false singleton-price model retains only first hits.
The signed price and unit reference keep the same owner cuts at every depth.
"""
from math import comb,prod
from fractions import Fraction as Q
from collections import Counter
from transfer_replay import price,physical_area,K
from rank_replay import collect


def run(frozen,pulse,registers):
    # ln 2 bracket proved independently by reference_replay.
    lower,upper=69314718,69314719
    out={}
    for N in (210,2310,10000,60060,120120):
        bank=frozen(N)
        levels=[2,4,16,256,65536]
        levels=[v for v in levels if v<=N]
        L=N//3
        H=2*N-L
        X=N*N
        volume=L*H
        pay=[0]*(N+1)
        weight=pay.copy()
        support=[[] for _ in range(N+1)]
        for p in bank:
            for j in range(p,N+1,p):
                assert pulse(p,j)
                support[j].append(p)
        rank=[Counter() for z in levels]
        pure=[[0,0,0] for z in levels]
        trace={}
        for x,p,f in collect(N,bank,pulse):
            if p<=1:
                continue
            j=x//p
            assert pulse(p,x) and 1<=j<=N and set(support[j])==set(f)-{p}
            k,a,_,b,_,s,B=registers(f)
            assert k+a+b-s==1+len(support[j]) and k+2*B+3*b==sum(f.values())
            h=min(x-X,L)-max(x-X-H,0)
            pay[j]+=price(p)*h
            weight[j]+=h
            for i,z in enumerate(levels):
                if support[j] and support[j][0]<=z:
                    break
                rank[i][k+2*B+3*b]+=h
                if j==1:
                    continue
                # For an exterior owner the repeated part lives in its cofactor.
                assert (a==0 and b==0)==all(not pulse(q*q,j) for q in support[j])
                if a or b:
                    pure[i][2]+=h
                else:
                    assert k>=2
                    pure[i][0]+=price(p)*h
                    pure[i][1]+=h
            if h and not trace and j>1 and len(support[j])>=2 and support[j][0]>4:
                trace=dict(x=x,p=p,j=j,primeEx=list(f.items()),wave=x//30,slot=x%30,
                           exponent=k+2*B+3*b,hold=h,rem=x-p*j)
        area=[0]+[physical_area(X,H,L,j) for j in range(1,N+1)]
        assert area[1]==volume

        def bounds(t,w,r):
            return Q(t*lower,K*100000000)-r,Q((t+w)*upper,K*100000000)-r

        def scaled(t):
            a,b=t
            return [a*1000000//volume,-(-b*1000000//volume)]
        total=bounds(sum(pay),sum(weight),sum(area))
        prime=bounds(pay[1],weight[1],volume)
        rows=[]
        t=1
        for z,spectrum,(pp,pw,rx) in zip(levels,rank,pure):
            bh=[p for p in bank if t<p<=z]
            rho=Q(prod(p-1 for p in bank if p<=z),prod(p for p in bank if p<=z))
            counts=Counter()
            raw=Counter()
            # The forward physical read uses distinct hits in this block.
            for j in range(1,N+1):
                S=support[j]
                if S and S[0]<=t:
                    continue
                b=sum(p<=z for p in S)
                counts[b]+=1
                for a,w in zip(('p','w','g'),(pay[j],weight[j],area[j])):
                    raw[b,a]+=w
            # Independent product reads on transposed, generated #171 labels.
            cols=Counter()
            for r in range(max(counts)+1):
                def subsets(i,d,m):
                    if m==0:
                        yield d
                        return
                    for l in range(i,len(bh)):
                        q=bh[l]
                        if q*d>N:
                            break
                        yield from subsets(l+1,q*d,m-1)
                for d in subsets(0,1,r):
                    for j in range(d,N+1,d):
                        if support[j] and support[j][0]<=t:
                            continue
                        cols[r,'p']+=pay[j]
                        cols[r,'w']+=weight[j]
                        cols[r,'g']+=area[j]
                for a in 'pwg':
                    assert cols[r,a]==sum(comb(b,r)*raw[b,a] for b in counts)
            def read(order,a):
                return sum((1 if l%2==0 else -1)*cols[l,a] for l in range(order+1))
            for a in 'pwg':
                assert read(max(counts),a)==raw[0,a]
                for r in (0,2,4):
                    assert read(r+1,a)<=raw[0,a]<=read(r,a)
            def gap(order):
                return (cols[order,'p']+cols[order,'w'])*upper//K+cols[order,'g']*100000000
            actual=bounds(*(raw[0,a] for a in 'pwg'))
            proper=bounds(raw[0,'p']-pay[1],raw[0,'w']-weight[1],raw[0,'g']-area[1])
            centered=actual[0]-rho*total[1],actual[1]-rho*total[0]
            assert raw[0,'w']==sum(spectrum.values())
            # Difference in the brackets obtained by degree 0/1 or 2/3 on the two signs.
            pure_cost=bounds(pp,pw,raw[0,'g']-area[1])
            assert pw+rx+weight[1]==raw[0,'w'] and pure_cost[0]<=proper[0] and pure_cost[1]<=proper[1]
            height=1
            roof=z+1
            while roof<=N:
                roof*=z+1
                height+=1
            assert all(k<=height for k in spectrum)
            assert rx*z<=3*N*L
            if height<=2:
                assert rx==0
            rows.append(dict(pure_pressure=scaled(pure_cost),repeated_hold=rx,horizon=height,z=z,t=t,max_band=max(counts),over_two=sum(v for k,v in spectrum.items() if k>2),
                             ranks=dict(sorted(spectrum.items())),all=scaled(actual),proper=scaled(proper),
                             centered=scaled(centered),raw_gap=gap(1)//(100*volume),
                             order2_gap=gap(3)//(100*volume),order4_gap=gap(5)//(100*volume)))
            t=z
        out[N]=dict(prime=scaled(prime),trace=trace,layers=rows)
    return dict(rows=out,scope='All entries per million of LH. The prime column subtracts LH from the natural-log price. Proper excludes the unit j=1. Centered removes Euler share times the total unfiltered residual. Gap is bracket width from the first omitted incidence at the upper owner price, rounded down. The lower degrees test the mechanism outside the analytic onset. All shifts are conserved. Pure pressure uses all reference labels and only #026 pure proper owners. Rank totals measure held shifts.')
