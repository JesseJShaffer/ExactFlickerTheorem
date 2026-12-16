"""Test exact top label cost before bounding the signed readings."""
import json
from math import isqrt,prod
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
from check_tensor import Stage,labels,pulse,HERE
from check_wave import prime_ex

def live(s,c):
    D,G,w,L,R=labels(s,c)
    bank={d:prod(p-1 for p in r) for d,r in D.items()}
    terminal={d for d in D if d*s.q>c}
    times={d*k for d in terminal for k in range(1,c//d+1)}
    assert len(times)==sum(c//d for d in terminal)<=c
    for d in terminal:
        assert [i for i in D if pulse(d,i)]==[d] and abs(w[d])*G*bank[d]==d
        assert d*sum(Q(1,bank[i]) for i in D if pulse(i,d))**-1==bank[d]
    height=sum(Q(1,bank[i]) for i in terminal)
    axis=sum(Q(1,bank[d]*d) for d in D)
    assert height<=2*axis<=2+Q(2,isqrt(s.q)-1)
    top=Counter()
    for d in D:
        for e in D:
            m=prod(set(D[d]+D[e]))
            if m*s.q>c*c:
                assert d*e==m and d in terminal and e in terminal
                top[m]+=1
    assert set(top)=={m for m in L if m*s.q>c*c}
    mass=Q()
    for m,mult in top.items():
        assert L[m]*G**2==Q((-1)**len(R[m])*mult*m,prod(p-1 for p in R[m]))
        mass+=abs(L[m])/m
    assert mass*G**2<=height**2
    return D,G,L,top,mass,height,axis

def scan(s,a,ref,c,info):
    D,G,L,top,mass,height,axis=info
    total=sum(a.values())
    hits=Counter()
    for b,k in a.items():
        labels_b=tuple(p for p in s.bank if pulse(p,b))
        for i in range(len(labels_b)+1):
            for v in combinations(labels_b,i):
                hits[prod(v)]+=k
    before=after=early=terminal=excess=Q()
    large=0
    count=0
    mags=[]
    for m,coef in L.items():
        if m==1:
            continue
        mag=abs(m*hits[m]-total)
        val=abs(coef)/m
        h=isqrt(s.W)*isqrt(m)
        before+=mag*val
        high=val*max(0,mag-h)
        excess+=high
        if m in top:
            terminal+=mag*val
            if mag>h:
                count+=1
            large+=int(m>s.y)
            mags.append(mag)
            if m*s.q>=(s.y+1)**2:
                assert hits[m]==a[m]
        else:
            early+=mag*val
            after+=high
    peak=max(mags,default=0)
    assert before==terminal+early and Q(ref['excess'])==excess and Q(ref['tri'])==total/G+before
    assert terminal<=peak*mass<=peak*(height/G)**2
    return dict(dc=str(total/G),whole=str(before),excess=str(excess),top=str(terminal),top_hit=count,
        after=str(after),peak=peak,total=total,charged=str(total/G+early+max(Q(27*s.W,50),peak)*mass),
        long=large)

def run():
    data=json.loads((HERE/'receipt_rung.json').read_text())['trials']
    result=[]
    for n in (3,4,5):
        s=Stage(n)
        c=s.y
        info=live(s,c)
        D,G,L,top,mass,height,axis=info
        for r in data:
            if (r['W'],r['cut'])!=(s.W,c):
                continue
            t=r['t']
            P,v,_,_=s.physical(t)
            assert s.grid(t)==v and P==r['room']-r['deleted_room']
            F=prime_ex(s,t,t+2)
            a=Counter(b for _,_,b in v)
            even=Counter()
            for i,d,b in v:
                assert all(pulse(p,i*d*b)==pulse(p,b) for p in s.bank)
                even[b]+=2*int(len(F[i*d*b])%2==0)
            full=scan(s,a,r['signs'],c,info)
            twin=scan(s,even,r['even'],c,info)
            assert r['deleted_room']<=0<=Q(full['charged']) and r['even_room']==0<=Q(twin['charged'])
            result.append(dict(n=n,t=t,W=s.W,c=c,q=s.q,labels=len(D),top=len(top),modes=len(L)-1,
                G=str(G),axis=str(axis),height=str(height),mass=str(mass),room=r['room'],full=full,twin=twin))
            print(s.W,t,len(top),len(L)-1,full['top_hit'],full['peak'],*[Q(f)*10**6//r['room'] for f in [full['top'],full['after'],full['charged'],Q(27*s.W,50)*mass,Q(27*s.W,50)*(height/G)**2]],flush=True)
    return result

def prefix():
    ps=Stage(3).ps
    w,phi=6,2
    for n,p in enumerate(ps[2:-1],2):
        w*=p
        phi*=p-1
        q=ps[n+1]
        assert q>=3*n+1 and (n-1)*q**3<=n*(q-1)**3
        assert w**3<=53*(n-1)*phi**3
        if n>=256:
            assert 64**(n-64)<=w and 3*n<=4*(n-64)
    assert 4*125*71**2<3*8*48**3
    return len(ps)-3


if __name__=='__main__':
    assert __debug__
    rows=run()
    receipt=dict(trials=rows,all_checks_ok=True,native_operator_receipts=dict(
        generation_steps=prefix(),active_top=sum(r['top'] for r in rows),
        controls=2*len(rows),physical=sum(r['full']['total'] for r in rows)),
        operators=dict(roles='Stage.grid vs Stage.physical with #026 PrimeEX control',
        ablation='#051 contracted on the physical surface, exact top vs coefficient ceiling',
        inventory='#171 prefix ratios, terminal slots, coprime label multiplication'))
    (HERE/'receipt_terminal.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
