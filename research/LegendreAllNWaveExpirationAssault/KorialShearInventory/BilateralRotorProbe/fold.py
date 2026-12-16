"""Clipped midpoint ledger on the existing CarryStrip addresses. Integers only."""
from collections import Counter
from math import prod
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"LongLag"))
from check_mates import record_rows, pulse
from check_long import UNIT
from replay import registers


def phases(m,p):
    return (m-1)*((p+1)//2)%p, (-(m+1))*((p+1)//2)%p


def prefix(j,p,h):
    return j//p+int(h<j%p)


def f13(n,p,q,depth,side,tally):
    # On the raw odd interval, in increasing order. The masked computation
    # below also checks the actual arms. No complete-period assumption.
    m=n*(n+1)
    J=n//2
    u=m+1 if side else m+1-2*J
    def count(d):
        inv=(d+1)//2
        return prefix(J,d,(-u*inv)%d)
    a=p**depth
    rhs=p*q*count(a*p*q)-p*count(a*p)-q*count(a*q)+count(a)
    lhs=sum((p*pulse(p*a,x)-pulse(a,x))*(q*pulse(q,x)-1)
            for x in range(u,u+2*J,2))
    assert lhs==rhs
    tally["f13_distinct_prime_localized_depthBand_cross"]+=1
    tally["multiStrandBurauTensor"]+=J
    return lhs


ROT=((1,0),(0,1),(-1,0),(0,-1))


def register(x,ps,n,tally,check):
    # Read #051 occupancy on the 30 ruler until the extra terminal digit.
    t,r=divmod(x,30)
    a=x
    exp={}
    for p in ps:
        d=p
        for e in range(1,x.bit_length()+1):
            if not pulse(d,t*30+r):
                break
            assert a%p==0
            a//=p
            d*=p
        else:
            raise AssertionError
        assert e>=2
        exp[p]=e-1
    if a>1:
        assert a>n
        exp[a]=1
    k,j,_,ell,_,s,B=registers(exp)
    depth=k+2*B+3*ell
    assert 1<=depth<=5 and sum(exp.values())==depth
    assert len(exp)==k+j+ell-s
    re,im=ROT[depth%4]
    assert ROT[(depth-1)%4]==(im,-re)
    if depth<=2:
        assert (im==1)==(not ps)
    tau=prod(v+1 for v in exp.values())
    fms=tau-2
    pms=len(exp) if ps else 0
    surplus=fms-pms
    if check:
        D=[1]
        for p,v in exp.items():
            D+=[d*p**e for d in D for e in range(1,v+1)]
        assert len(set(D))==tau and all(pulse(d,x) for d in D)
        assert sum(1<d<x and d not in exp for d in D)==surplus
        tally["properFMSZeroSet"]+=1
    if ps:
        assert (surplus==0)==(depth==2)
    tally["prefixCosetOccupancyTensor"]+=depth
    tally["omegaQuarterTurnRotor"]+=1
    return depth,surplus


def load(n,tally):
    b,s,z,T,_,_,h,twin,bank,by_key,by_slot,credit=record_rows(n,tally)
    m=n*(n+1)
    J=n//2
    # Clip the HPC odd rows and carry the right endpoint separately.
    dead=set()
    for p in bank[1:]:
        lam,mu=phases(m,p)
        assert (lam==mu)==(m%p==0)
        assert len(range(lam,J,p))==prefix(J,p,lam)
        assert len(range(mu,J,p))==prefix(J,p,mu)
        if p<=b:
            dead.update(n-1-2*j for j in range(lam,J,p))
            dead.update(n+1+2*j for j in range(mu,J,p))
            if n%2 and pulse(p,m+n):
                dead.add(2*n)
    tally["adapterC_hpc_row_rays_and_coherent_defect_tower"]+=len(bank)-1
    rows={}
    stats=Counter()
    pairs=[]
    mixed=[]
    cells=Counter()
    for i in range(1+n%2,2*n+1,2):
        if i in dead:
            continue
        x=n*n+i
        ps=tuple(by_slot.get(i,()))
        depth,sur=register(x,ps,n,tally,n<=319 or i%127==1)
        assert twin[i]==2*(depth%2==0)
        k=len(ps)-h[i]
        g=k+h[i]-k*h[i]
        c=max(0,k-1) if not h[i] else 0
        assert h[i]<=2 and g==int(bool(ps))+c
        rows[i]=(ps,k,g,c,depth)
        stats["d"+str(depth)]+=1
        stats["im_plus_one_aliases"]+=depth==5
        stats["surplus"]+=sur
        for p in ps[:k]:
            for q in ps[k:]:
                assert p*q>n and depth in (3,4)
                mixed.append((i,p,q))
    assert len(rows)==T["b_rows"] and stats['d1']==T['P']
    assert sum(d[3] for d in rows.values())==credit["real"]
    assert sum(len(d[0]) for d in rows.values())==sum(map(len,by_key.values()))
    runs=0
    last=False
    W=30 if b>=5 else 6
    head=(2,3,5) if W==30 else (2,3)
    def unit(x):
        return all(not pulse(p,x) for p in head)
    allowed={u for u in range(W) if unit(m+W-u) and unit(m+u)}
    for j in range(J):
        r=1+2*j
        i,jj=n-r,n+r
        a,bothhere=i in rows,i in rows and jj in rows
        assert (r%W in allowed)==(unit(m-r) and unit(m+r))
        assert not bothhere or r%W in allowed
        tally['omcBilateralRadiusCoset']+=1
        if not bothhere:
            last=False
            stats['single_arms']+=int(a)+int(jj in rows)
            continue
        runs+=int(not last)
        last=True
        L,U=m-r,m+r
        assert L*U+r*r==m*m and L+U==2*m
        key=tuple(r//v for v in (6,10,15,30,42,210))
        cells[key]+=1
        pairs.append((i,jj))
        lp,rp=rows[i][0],rows[jj][0]
        name=('C' if lp else 'P')+('C' if rp else 'P')
        stats[name]+=1
        seen=set(lp)|set(rp)
        if seen:
            stats["blocked"]+=1
            stats["redundancy"]+=len(seen)-1
        stats["ray_hits"]+=len(seen)
        for p in sorted(seen):
            lam,mu=phases(m,p)
            assert (j%p==lam)==(p in lp) and (j%p==mu)==(p in rp)
            assert (p in lp and p in rp)==(pulse(p,m) and pulse(p,r))
            stats['synchronized']+=lam==mu
            t=L if p in lp else U
            first=lp[0] if t==L else rp[0]
            stats['new' if p==min(seen) else 'same' if first<p else 'cross']+=1
            lower=int(m%p<r%p)
            upper=int(m%p+r%p>=p)
            assert L//p+U//p==2*(m//p)+upper-lower
            assert L%p+U%p==2*(m%p)+p*(lower-upper)
            assert p*p*(t//p//p)+p*(t//p%p)+t%p==t
    stats["runs"]=runs
    stats["cells"]=len(cells)
    stats["both"]=len(pairs)
    stats["edge"]=int(2*n in rows)
    assert sum(cells.values())==len(pairs)
    assert 2*len(pairs)+stats["single_arms"]+stats["edge"]==len(rows)
    assert stats["blocked"]==len(pairs)-stats["PP"]==stats['new']
    assert stats["ray_hits"]==stats["blocked"]+stats["redundancy"]==stats["new"]+stats["same"]+stats["cross"]
    tally.update(omc6DCellFiber_partition_sum=len(pairs),v58RayProperStrike=stats["ray_hits"],
                 midpointLowerBorrow=stats["ray_hits"],OMCPairwiseLedger=len(pairs))
    P=next(p for p in bank if p>b)
    Q=next(q for q in bank if q>z)
    stats['f13']=[f13(n,P,Q,e,a,tally) for e in (0,1) for a in (0,1)]
    return b,z,T,rows,pairs,mixed,stats
