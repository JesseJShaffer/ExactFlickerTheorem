"""Full addressed block replay for the reciprocal split, including double hits."""
from bisect import bisect_right
from collections import Counter
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from replay import Stage, pulse, registers, profile

CHALLENGES=(44713,53872,54924,55568)


def wave_rows(s,a,b):
    """Wave-by-wave F22 factor recovery. Read the transposed columns separately."""
    W=s.W
    L,U=a*W,(b+1)*W-1
    data={w*W+r:{} for w in range(a,b+1) for r in s.slots}
    mid=s.ps[len(s.head):bisect_right(s.ps,s.y)]
    # All integer divisors in the upper band, including products.
    # This runs before the upper prime labels are used for comparison.
    rectangle=Counter()
    for j in range(s.z//W,isqrt(U)//W+1):
        for r in s.slots:
            d=j*W+r
            if d<=s.z or d*d>U:
                continue
            for u in range(max(d,(L-1)//d+1),U//d+1):
                x=d*u
                if x in data:
                    rectangle[x]+=1
    trans=Counter()
    hits=Counter()
    for p in s.ps[len(s.head):bisect_right(s.ps,isqrt(U))]:
        for v in range((L-1)//p+1,U//p+1):
            x=p*v
            if x not in data:
                continue
            power=p
            e=1
            while pulse(power*p,x):
                e+=1
                power*=p
            data[x][p]=e
            if p>s.z and p<=v:
                # Separate the overhanging collinear leg of the same hyperbola.
                trans[x//W, min((q for q in mid if pulse(q,v)),default=s.y+1)]+=1
    for i in range(a,b+1):
        rows=[]
        for r in s.slots:
            x=i*W+r
            f=data[x]
            D=R=1
            for p,e in f.items():
                for _ in range(e):
                    R*=p
                if p<=s.z:
                    D=R
            if x!=R:
                assert x//R>isqrt(U) and pulse(R,x)
                f[x//R]=1
            q=min(f)
            k,j,_,ell,_,sh,d=registers(f)
            tag=(k,j,ell,sh,d)
            depth=k+2*d+3*ell
            up=[p for p in f if s.z<p and p*p<=x]
            multiples=[1]
            for p,e in f.items():
                if p>s.z:
                    break
                old=multiples.copy()
                h=1
                for _ in range(e):
                    h*=p
                    multiples.extend(d*h for d in old if d*h<=isqrt(x))
            absorbed=sum(d>s.z for d in multiples)
            if q>isqrt(s.top)//(s.z+1):
                assert absorbed+len(up)==rectangle[x], (x,D,absorbed,up,f,rectangle[x])
            for p in up:
                hits[i,min(q,s.y+1)]+=1
            columns=[]
            for p in up:
                v=x//p
                if v>=2*p:
                    for u in f:
                        if s.y<u and u*u<=v and pulse(u,v):
                            columns.append((u,p,v//u))
            rows.append((x,q,D,len(up),up[0] if up else 0,depth,absorbed,tag,columns))
        yield i,rows
    assert hits==trans


def need_cut(z,base,goal,witnesses):
    if base>goal:
        return z
    for p,e in sorted(witnesses):
        base+=e
        if base>goal:
            return p
    return None


def evaluate(s,t,rows,heads):
    N=isqrt(t*s.W)
    top=(t+2)*s.W-1
    assert N*N<t*s.W<=top<(N+1)*(N+1) and top<(s.z+1)*(s.z+1)*(s.z+1)
    P=sum(depth==1 for _,_,_,_,_,depth,_,_,_ in rows)
    Rz=sum(D==1 for _,_,D,*_ in rows)
    C=[col for row in rows for col in row[-1]]
    # c = next prime. Its one-donor form eliminates precisely the rows with q | b.
    reduced=sum(not pulse(s.q,b) for a,p,b in C)
    if s.n==3 and t in CHALLENGES:
        chk,cols=profile(s,t)
        assert chk['P']==P and sorted(C)==cols and not chk['eft_on']
    for y in heads:
        assert N<(y+1)*(s.z+1)
        high=charge=diag=raw=0
        detail=[]
        witnesses=[]
        for x,q,D,T,p,depth,absorbed,tag,_ in rows:
            if q<=y:
                continue
            raw+=absorbed+T
            charge+=T
            if D==1:
                assert T==int(depth!=1)
            elif N<D<x:
                assert T==1
                high+=1
            elif T:
                v=x//D
                assert D<=N and D==q and depth==3 and p<=v//p
                assert (v//p)>s.z and p*(v//p)==v and p*D>N
                e=2-int(v==p*p)
                assert T==e and p<=isqrt(top//D)
                diag+=int(e==1)
                witnesses.append((p,e))
                if s.n==3 and t in (*CHALLENGES,55428,57142):
                    w,r=divmod(x,s.W)
                    # Independently enumerate the short doors, integers only.
                    doors=[d for d in range(s.z+1,isqrt(v)+1) if pulse(d,v)]
                    assert doors==[p]
                    assert (v//p)*p*D==x
                    detail.append(dict(wave=w,slot=r,x=x,D=D,p=p,cofactor=v//p,paid=e,RSC=tag))
        off=Rz-charge
        low=off+high
        assert low+sum(e for p,e in witnesses)==P
        out=dict(t=t,N=N,primes=P,clear=Rz,upper=charge,OFF=off,absorbed=high,
                 ON=low,diagonal=diag,pairs=len(witnesses),rows=len(C),cut=reduced,
                 safety=isqrt(top//(y+1)),integer_hits=raw,low_products=raw-charge)
        if detail:
            out["addressed"]=detail
        for label,goal in [('live',0),('c1',len(C)),('cq',reduced)]:
            out[label]=need_cut(s.z,low,goal,witnesses)
        yield y,out


def report(n):
    s=Stage(n)
    thresholds=sorted({isqrt(s.top)//(s.z+1),s.y})
    counts={y:Counter() for y in thresholds}
    details={y:{} for y in thresholds}
    first=(s.prev//s.head[-1])+1
    if n==3:
        spans=[(k,min(k+255,s.end+1)) for k in range(first,s.end+2,256)]
    else:
        starts=[]
        for j in [1,2,3,4,5,6,7,8]:
            t=first+(s.end-first)*j//8
            while not s.fresh(t):
                t-=1
            starts.append(t)
        spans=[(k,k+1) for k in starts]
    last=-1
    flow=sha256()
    for a,b in spans:
        for i,right in wave_rows(s,a,b):
            t=i-1
            if t==last and s.fresh(t):
                flow.update(repr([(x[-2],y[-2]) for x,y in zip(left,right)]).encode())
                for y,c in evaluate(s,t,left+right,thresholds):
                    summary=counts[y]
                    keep=details[y]
                    summary['blocks']+=1
                    for key in ['OFF','ON']:
                        summary[key+'_positive']+=int(c[key]>0)
                        summary[key+'_beats_cq']+=int(c[key]>c['cut'])
                        key2='least_'+key
                        if key2 not in keep or keep[key2][key]>c[key]:
                            keep[key2]=c
                    for key in ['live','cq','c1']:
                        if c[key] is None:
                            summary[key+'_fail']+=1
                            keep.setdefault(key+'_fail',c)
                        else:
                            summary[key+'_no_search']+=int(c[key]==s.z)
                            key2='max_'+key
                            if key2 not in keep or keep[key2][key]<c[key]:
                                keep[key2]=c
                    if n==3 and t in CHALLENGES:
                        keep['exception_'+str(t)]=c
                    summary['diag_visits']+=c['diagonal']
            last,left=i,right
    if n==3:
        assert all(c['blocks']==50336 for c in counts.values())
    return dict(W=s.W,z=s.z,heads=counts,extrema=details,F47=flow.hexdigest(),full=n==3)


if __name__=='__main__':
    import json
    for n in [3,4,5,6]:
        print(json.dumps(report(n),sort_keys=True),flush=True)
