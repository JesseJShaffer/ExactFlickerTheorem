"""Successor support vs a numerical cut, anchored on the very same #051 tensor."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
import json
from check_tensor import Stage,labels,pulse,HERE
from check_wave import prime_ex


def axes(s):
    c=s.y
    D,G,w,L,primes=labels(s,c)
    gaps={}
    for m in L:
        gaps[m]=[d for d in range(1,c//s.q+1) if pulse(d,m) and m<=c*d]
    T={d for d in D if c<s.q*d}
    high={m for m in L if c*c<s.q*m}
    extended={m for m in L if c<m and not gaps[m]}
    assert high<=extended and s.q<=c
    # No wave address has been inspected. Charge the exact short-axis weights.
    B=set()
    h=Q()
    for d in sorted(D,reverse=True):
        if d>1 and d not in T:
            step=G*abs(w[d])/d
            if 3*(h+step)<=1:
                h+=step
                B.add(d)
    allowed={m for m in L if c<m and set(gaps[m])<=B and
             (len(gaps[m])<=1 or all(j in s.bank for j in gaps[m]))}
    assert extended<=allowed
    links={}
    plain=Counter()
    # Independent test by all possible pairs of supported axes.
    low=set()
    cost=Q()
    for d in D:
        for e in D:
            m=prod(set(D[d]+D[e]))
            links.setdefault((m,e),[]).append(d)
            plain[m]+=abs(w[d]*w[e])
            if d not in T or e not in T:
                low.add(m)
            if m in extended:
                assert d*e==m and d in T and e in T
                cost+=abs(w[d]*w[e])/m
    assert low==set(L)-extended
    mass=sum(abs(L[m])/m for m in extended)
    height=sum(abs(w[d])/d for d in T)
    assert mass==cost<=height**2
    cancelled=Counter()
    larger=Counter()
    extra=double=0
    for (m,e),ds in links.items():
        if m not in allowed:
            continue
        root=m//e
        assert root in ds and root*e==m and set(ds+[e])<=T|B
        others=set(ds)-{root}
        assert len(others)<=2
        extra+=bool(others)
        double+=len(others)==2
        for d in others:
            g=d//root
            assert g in s.bank and g*root==d and pulse(g,e) and e//g in s.bank
            assert root in B and d in T and 0<=w[d]<=-w[root]
        col=sum(w[d] for d in ds)
        assert abs(col)<=abs(w[root])
        cancelled[m]+=col*w[e]
        larger[m]+=abs(w[e]*w[root])
    assert all(cancelled[m]==L[m] and abs(L[m])<=larger[m]<=plain[m] for m in allowed)
    restricted=sum(abs(L[m])/m for m in allowed)
    envelope=sum(abs(w[d])/d for d in T|B)**2
    assert restricted<=sum(larger[m]/m for m in allowed)<=envelope
    return (L,primes,gaps,high,extended,G,allowed),dict(W=s.W,cut=c,q=s.q,size=len(high),
        extended=len(extended),allowed=len(allowed),bank=sorted(B),budget_used=str(h),
        extra_columns=extra,two_extensions=double,selected_weight=str(restricted),
        selected_cap=str(envelope),unsigned_weight=str(sum(plain[m]/m for m in allowed)),
        all_labels=len(L)-1,weight=str(mass),weight_limit=str(height**2))


def reads(s,t,marks,hist,info):
    L,primes,gaps,high,ext,G,allowed=info
    uncovered=multiaxis=0
    interior=Q()
    C=sum(hist.values())
    hits=Counter()
    for b,v in hist.items():
        f=[p for p in s.bank if pulse(p,b)]
        for j in range(1,len(f)+1):
            for z in combinations(f,j):
                hits[prod(z)]+=v
    counts=[0]*3
    costs=[Q()]*3
    survivors=[]
    signed=unsigned=Q(C)/G
    for m,w in L.items():
        if m==1:
            continue
        H=isqrt(s.W)*isqrt(m)
        T=m*hits[m]-C
        signed+=abs(w)*abs(T)/m
        unsigned+=abs(w)*(C+(m-2)*hits[m])/m
        if abs(T)<=H:
            continue
        ix=0 if m in high else 1 if m in ext else 2
        counts[ix]+=1
        costs[ix]+=abs(w)*(abs(T)-H)/m
        if m not in allowed:
            uncovered+=1
            interior+=abs(w)*(abs(T)-H)/m
        if m in allowed and len(gaps[m])>1:
            multiaxis+=1
        if ix==2 or (m==2537 and t==19527005):
            arows=[]
            for a,p,b in marks:
                if pulse(m,b):
                    x=a*p*b
                    tile,r=divmod(x,s.W)
                    arows.append([tile,r,a,p,b,b//m,x%4])
            survivors.append(dict(m=m,support=primes[m],short=gaps[m],read=T,limit=H,
                marks=arows,kind=ix,selected=m in allowed,coefficient=str(w)))
    assert 0<=signed<=unsigned
    return dict(C=C,counts=counts,uncovered=uncovered,interior=str(interior),multi=multiaxis,excess=list(map(str,costs)),signed=str(signed),
                unsigned=str(unsigned),events=survivors)


def run():
    trials=[]
    inventory=[]
    regs=0
    data=json.loads((HERE/'receipt_wave.json').read_text())['stages']
    old=json.loads((HERE/'receipt_terminal.json').read_text())['trials']
    for r in data+[dict(n=6)]:
        s=Stage(r['n'])
        info,stats=axes(s)
        inventory.append(stats)
        times=([t for t in range(s.end-55,s.end+1) if s.fresh(t)][-2:] if s.n==6 else
               sorted(map(int,r['witnesses'])) if s.n==3 else
               [t for t in range(r['first'],r['last']+1) if s.fresh(t)])
        for t in times:
            P,grid,_,flow=s.physical(t)
            assert s.fresh(t) and sum(flow.values())==s.phi
            F=prime_ex(s,t,t+2)
            assert P==sum(len(v)==1 for v in F.values())
            A={x for x,v in F.items() if v[0]>s.z}
            E={x for x,v in F.items() if len(v)==2 and v[0]>s.z}
            assert all(len(F[x])<=2 for x in A) and len(A)-len(E)==P
            twins=Counter()
            live=Counter()
            hi=(t+2)*s.W-1
            for a,p,b in grid:
                x=a*p*b
                top,off=divmod(hi,a)
                assert b==top//p and off+a*(top%p)==hi-x<2*s.W
                assert x not in A and F[x].count(a)>0 and F[x].count(p)>0
                assert all(pulse(j,b)==pulse(j,x) for j in s.bank)
                regs+=1
                live[b]+=1
                twins[b]+=2*int(len(F[x])%2==0)
            row=reads(s,t,grid,live,info)
            even=reads(s,t,grid,twins,info)
            removed=sum(len(F[x])>1 for x in A)-len(E)
            doubled=2*(sum(len(F[x])%2==0 for x in A)-sum(len(F[x])%2==0 for x in E))
            assert removed==doubled==0
            assert all(Q(model[key])>=credit for model,credit in ((row,removed),(even,doubled))
                       for key in ('signed','unsigned'))
            for u in old:
                if (u['W'],u['t'])==(s.W,t):
                    assert Q(row['signed'])==Q(u['full']['whole'])+Q(u['full']['dc'])
                    assert sum(map(Q,row['excess'][1:]))==Q(u['full']['after'])
            trials.append(dict(stage=s.n,t=t,P=P,deleted=removed,doubled=doubled,physical=row,twin=even))
        print(stats['W'],len(times),stats['size'],stats['extended'],stats['allowed'],stats['bank'],stats['all_labels'],flush=True)
    summary={}
    for key in ('physical','twin'):
        pop=[v[key] for v in trials]
        summary[key]=dict(large=[sum(r['counts'][i] for r in pop) for i in range(3)],
            uncovered=sum(r['uncovered'] for r in pop),multi=sum(r['multi'] for r in pop),
            active=sum(bool(r['counts'][2]) for r in pop),
            passes={op:sum(Q(v[key][op])<(v['P'] if key=='physical' else v['doubled'])
                          for v in trials) for op in ('signed','unsigned')})
    print(summary)
    d=dict(all_checks_ok=True,summary=summary,stages=inventory,tests=trials,
           native_operator_receipts=dict(controls=2*len(trials),transports=regs,stages=len(inventory)),
           operators=dict(physical='Stage.physical #026/F47 vs prime_ex through the square frontier',
             divisor='exact short divisor gate vs two-label enumeration on each generated bank',
             signs='#051 pulse product through the bank, checked by #163 tail placement',
             events='unweighted physical mark addresses, a,d,b,b/m and chiral lane even for synthetic controls'))
    (HERE/'receipt_divisor.json').write_text(json.dumps(d,sort_keys=True,indent=2)+'\n')


if __name__=='__main__':
    assert __debug__
    run()
