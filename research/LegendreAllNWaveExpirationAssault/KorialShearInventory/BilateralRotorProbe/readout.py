"""Read the same signed charge by arms, localized tensor, and indexed rotor."""
from collections import Counter, defaultdict
from math import isqrt

from fold import UNIT, ROT
from cross import quad_reads


def channels(n,b,z,rows,pairs,mixed,mode,tally):
    keep={i for i,(_,_,_,_,d) in rows.items() if mode=="physical" or
          (d>1 if mode=="delete" else d%2==0)}
    mate={i:j for a,b in pairs if a in keep and b in keep for i,j in ((a,b),(b,a))}
    # Read both arms as one pair first and append every remaining carrier row once.
    order=[i for i in mate]+[i for i in rows if i in keep and i not in mate]
    assert len(set(order))==len(order)==len(keep)
    raw,net,both,blind,raw_both,raw_blind=(Counter() for _ in range(6))
    bins=defaultdict(lambda:[0]*4)
    C=boost=P=0
    mirrors=[]
    for i in order:
        ps,k,g,c,depth=rows[i]
        h=len(ps)-k
        assert k*h<=3
        C+=c
        P+=not ps
        v=w=1
        if i in mate:
            other=rows[mate[i]]
            v=other[2]
            w=1+other[3]
            boost+=(1+c)*(w-1)
            if i<n and ps and other[0]:
                mirrors.append((ps[0],other[0][0]))
        for p in ps:
            a=1 if p>z else 1-h
            raw[p]+=1
            net[p]+=a
            both[p]+=a*v
            blind[p]+=a*w
            raw_both[p]+=v
            raw_blind[p]+=w
            bins[p][depth%4]+=a
    A=len(keep)
    B=A+C
    assert B-sum(net.values())==P
    assert sum(both.values())<=sum(blind.values())<=B+boost
    if mode!="physical":
        assert not P and both==blind and sum(both.values())==B+boost
    # Masked #051 cross at depths zero, grouped by the four local occupancy bits.
    cells={}
    cross=Counter()
    o3,o4=Counter(),Counter()
    edges={3:[],4:[]}
    for i,p,q in mixed:
        if i not in keep:
            continue
        assert (p,q) not in cells
        u=raw[p]
        v=raw[q]
        # Independent clipped cofactor and return at the composite modulus.
        top=(n*n+2*n)//q//p
        x=p*q*(top-1+top%2)
        count=int(x-n*n in keep)
        assert count==1 and x==n*n+i
        X=(p-1)*(q-1)*count-(p-1)*(u-count)-(q-1)*(v-count)+(A-u-v+count)
        a,left=divmod(X+p*u+q*v-A,p*q)
        assert (a,left)==(1,0) and (n*n+i)%(p*q)==0
        cells[p,q]=X-A
        depth=rows[i][4]
        re,im=ROT[depth%4]
        assert (re,im) in ((0,-1),(1,0))
        o3[p]-=im*a
        o4[p]+=re*a
        edges[depth].append((p,q))
        cross["negative" if X<0 else "zero" if X==0 else "positive"]+=1
    tensor={p:u-o3[p]-o4[p] for p,u in raw.items()}
    assert dict(net)==tensor=={p:sum(v) for p,v in bins.items()}
    tally['mixed_depthBand_cross_on_mask']+=len(cells)
    pc,qc=quad_reads(n,b,z,raw,cells,keep,A,tally)
    assert all(pc[p]<=o3[p]+o4[p] for p in raw)
    return dict(A=A,B=B,P=P,mate=mate,positive=pc,quadratic=qc,boost=boost,raw=raw,net=net,both=both,blind=blind,
                raw_both=raw_both,raw_blind=raw_blind,bins=bins,edges=edges,
                mirrors=mirrors,o3=o3,o4=o4,cross=cross,pairs=len(mate)//2)


def weight(p,z):
    return (3 if p>z else 5)*p


def result(B,D,F,R,Q,scale=1):
    # Rational arithmetic through the final strict comparison.
    denom=UNIT*scale**2
    root=isqrt(R*Q//denom)
    room=B-D-F-root
    assert (room>0)==(B>D+F and (B-D-F)**2*denom>R*Q)
    ppm=((D+F)*10**6+isqrt(R*Q*10**12//denom))//B
    return [room,ppm,B,D,F,R,Q,scale]


def bill(B,D,net,kept,z,M):
    F=R=Q=0
    residual={}
    for p in kept:
        t=max(0,net[p])
        F+=min(M,t)
        if t<=M:
            continue
        w=weight(p,z)
        R+=(UNIT+w-1)//w
        residual[p]=t-M
        Q+=w*(t-M)**2
    assert sum(residual.values())**2*UNIT<=R*Q
    return result(B,D,F,R,Q),residual


def flow(base,residual,z,links):
    # One pass, at most one unit per actual incidence, no new active keys.
    _,_,B,D,F,R,Q,_=base
    scale=64
    v={p:t*scale for p,t in residual.items()}
    gain=0
    for p,q in links:
        if p==q or p not in v or q not in v:
            continue
        a,b=weight(p,z),weight(q,z)
        d=a*v[p]-b*v[q]
        t=min(scale,(abs(d)+(a+b)//2)//(a+b))
        move=min(t,v[p]) if d>=0 else -min(t,v[q])
        saved=2*d*move-(a+b)*move**2
        assert saved>=0
        gain+=saved
        v[p]-=move
        v[q]+=move
    assert sum(v.values())==scale*sum(residual.values()) and all(t>=0 for t in v.values())
    Qnew=sum(weight(p,z)*t*t for p,t in v.items())
    assert Qnew+gain==scale**2*Q and sum(v.values())**2*UNIT<=R*Qnew
    return result(B,D,F,R,Qnew,scale)
