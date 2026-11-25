"""V21: exact exceptional CRT anchors, phase-locked ternary ancestry and deduplicated
physical donor expansion. Finite benchmark, not an unconditional return proof.
Uses existing P(n+1) alphabet, no ternary trust imports. No upper return labels
are used for selecting triples or calculating the signed failure-moment certificate.
"""
import bisect as bi
import csv, math, argparse
from collections import Counter
from pathlib import Path
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent

def anchors(a,p,q):
    X=p*q
    def crt(r,s):return r+p*((s-r)*pow(p,-1,q)%q)
    return crt((-2*a)%p,a%q),crt(a%p,(-2*a)%q)

def inherited(a,p,q,t):return (a-t)%p==0 or (a-t)%q==0

def original(E,P,prime):
    M=E//2;z=math.isqrt(M)+1;b=(E-3)//z
    Q=P[bi.bisect_left(P,z):bi.bisect_right(P,b)]
    for p in Q:
        if p*p>E-3:break
        l=max(p+1,(M+1+p-1)//p);u=(E-3)//p
        for q in P[bi.bisect_left(P,l):bi.bisect_right(P,u)]:
            a=E-p*q
            if a in prime and 3<=a<M and math.gcd(a,E)==1:
                yield a,p,q

def balanced(X,P,prime,b,limit,Dmax=1080):
    # All selected donors are distinct, outside the narrow factor bank, legal lower
    # addresses. Choice depends solely on X and prime alphabet, not E-u return.
    for D in (36,90,180,360,720,1080):
        if D>Dmax:break
        lo=max(b+1,(X-D+2)//3,5);hi=min(limit,(X+D)//3)
        candidates=P[bi.bisect_left(P,lo):bi.bisect_right(P,hi)]
        for i,u in enumerate(candidates):
            if 3*u>=X:break
            for v in candidates[i+1:]:
                w=X-u-v
                if w<=v:break
                if w<=hi and w in prime:
                    return (u,v,w),max(abs(3*t-X) for t in (u,v,w))
    return None,0

def source_masks(E,h,J,Q,P):
    # Direct clipped guarded source progressions in the lag coordinate.
    # All donors are below E/2; prime-self events cannot be marked.
    hi=E+h*(J-1);counts=Counter();masks={}
    ps=P[:bi.bisect_right(P,math.isqrt(hi))]
    full=(1<<J)-1
    for a in Q:
        m=0
        for p in ps:
            # earliest permitted t: E+ht-a >= p^2
            L=max(0,(p*p+a-E+h-1)//h)
            if L>=J:continue
            if h%p==0:
                if (E-a)%p==0:m|=full^((1<<L)-1)
            else:
                r=(a-E)*pow(h,-1,p)%p
                t=L+(r-L)%p
                while t<J:
                    m|=1<<t;t+=p
            if m==full:break
        masks[a]=m;counts[m]+=1
    return masks,counts

def moments(counts,J,n):
    # No load-column scan: aggregate intersections of identical progression unions.
    items=list(counts.items());S=sum(m.bit_count()*c for m,c in items)
    T=sum(m.bit_count()*c*c for m,c in items)
    for i,(m,c) in enumerate(items):
        for k,d in items[:i]:T+=2*(m&k).bit_count()*c*d
    V=J*T-S*S;assert V>=0
    K=min(n,(S+math.isqrt((J-1)*V))//J)
    return S,T,max(0,n-K)

def window_degree(xs,D):
    xs=sorted(xs);i=0;best=0
    for j,x in enumerate(xs):
        while x-xs[i]>2*D:i+=1
        best=max(best,j-i+1)
    return best

def exact_small(E,P,prime):
    out=[]
    for a,p,q in original(E,P,prime):
        X=p*q;Y=X-p-q;c,d=anchors(a,p,q)
        valid=lambda x:3<=x<=X-6 and x%2 and x in prime
        bad1=set();bad2=set();bad=set();total=0;novel=0;mod3=0
        for i,u in enumerate(P):
            if u<3:continue
            if 3*u>X:break
            for v in P[i:]:
                w=X-u-v
                if w<v:break
                if w not in prime or v<3 or w<3 or v%2==0 or w%2==0:continue
                t=(u,v,w);total+=1
                if Y not in prime:
                    assert len(set(t)-{p,q})>=2
                if min(t)>3 and a>3:
                    assert sum((E-r)%3!=0 for r in t)==(3 if E%3==0 else 2);mod3+=1
                allbad=all(inherited(a,p,q,r) for r in t)
                if allbad:bad.add(t)
                if c in t:
                    other=list(t);other.remove(c)
                    if valid(c) and all(r%p==a%p for r in other):bad1.add(t)
                if d in t:
                    other=list(t);other.remove(d)
                    if valid(d) and all(r%q==a%q for r in other):bad2.add(t)
                if any(not inherited(a,p,q,r) and r not in {p,q} for r in t):novel+=1
        assert bad==bad1|bad2
        both=bool(valid(c) and valid(d))
        if both:assert c+d==X-a and tuple(sorted((a,c,d))) in bad1&bad2
        assert len(bad1&bad2)==int(both)
        # Prefix-free integer AP pair cap: x<=y, x≡a mod p, x odd, x>=3.
        def apcap(w,p):
            if not valid(w):return 0
            r=a%p;r+=p if r%2==0 else 0
            lo=3+(r-3)%(2*p);hi=(X-w)//2
            return max(0,(hi-lo)//(2*p)+1)
        cap=apcap(c,p)+apcap(d,q)-int(both)
        assert len(bad)<=cap
        out.append(dict(E=E,a=a,p=p,q=q,X=X,Y=Y,Yprime=int(Y in prime),anchor_p=c,anchor_q=d,valid_anchors=int(bool(valid(c)))+int(bool(valid(d))),triples=total,bad=len(bad),bad_cap=cap,shared=int(both),external_clear_triples=novel,mod3_checks=mod3))
    return out

def cell(row,E,J,depth,P,prime,parent=()):
    N=int(row['N']);h=420;E1=E+h*(J-1);M=E//2;z=math.isqrt(E1//2)+1;b=(E-3)//z
    Q=set(P[bi.bisect_left(P,z):bi.bisect_right(P,b)])
    assert min(Q)>=z and max(Q)<M
    A=math.factorial(N);W=math.prod(p for p in P if p<=N)
    G=W*math.prod(p*p for p in P if p*p<=N);C=G*math.prod(p**3 for p in P if p**3<=N)
    ofs=lambda x,m:(lambda r:r if 2*r<=m else r-m)(x%m)
    events=[];new=set(parent);xs=[];D=0;inc=0;extclear=set();canonical=0;noanchor=0;bothanchor=0;missing=0
    for a,p,q in original(E,P,prime):
        X=p*q;Y=X-p-q;c,d=anchors(a,p,q)
        valid=lambda x:3<=x<=X-6 and x%2 and x in prime
        validn=sum(bool(valid(x)) for x in (c,d));noanchor+=validn==0;bothanchor+=validn==2
        canonical+=Y in prime
        triple,rad=balanced(X,P,prime,b,M-1)
        if triple is None:missing+=1;continue
        assert len(set(triple))==3 and sum(triple)==X and all(x>b and x<M for x in triple)
        xs.append(X);D=max(D,rad);new.update(triple)
        clear=[x for x in triple if not inherited(a,p,q,x)]
        inc+=len(clear);extclear.update(clear)
        if len(clear)==0:assert (c in triple and valid(c)) or (d in triple and valid(d))
        if a>3:assert sum((E-x)%3!=0 for x in triple)==(3 if E%3==0 else 2)
        # Exact RSC for X and additive prime addresses; source-depth clocks remain independent of the additive witness.
        events.append(dict(N=N,E=E,depth=depth,phase=E%420,a=a,p=p,q=q,X=X,Y=Y,Yprime=int(Y in prime),anchor_p=c,anchor_q=d,valid_anchors=validn,u=triple[0],v=triple[1],w=triple[2],radius3=rad,external_inherited_clear=len(clear),R=X,S=1,C_RSC=1,D_abs=X,T_abs=1,pseudo='PS_PB',rankA=2,rankB=2,quotient=X//A,residual=X%A,graded_offset=ofs(X,G),full_squareorial_offset=ofs(X,W*W),cubeorial_offset=ofs(X,C),p_e1_period=p//math.gcd(p,h),p_e2_period=p*p//math.gcd(p*p,h),q_e1_period=q//math.gcd(q,h),q_e2_period=q*q//math.gcd(q*q,h)))
    assert all(3<=x<M for x in new)
    new-=Q;degree=window_degree(xs,D) if xs else 0
    assert degree==0 or len(new)*degree>=3*len(xs)
    assert degree==0 or len(extclear)*degree>=inc
    mq,cq=source_masks(E,h,J,Q,P);ma,ca=source_masks(E,h,J,new,P)
    S,T,Fq=moments(cq,J,len(Q));s,t,Fa=moments(ca,J,len(new));_,_,Fc=moments(cq+ca,J,len(Q)+len(new))
    floor=max(Fq+Fa,Fc)
    # Independent audit only after freezing all selection and capacity calculations.
    actual=[];actq=[];acta=[]
    for lag in range(J):
        et=E+h*lag
        for m in (mq,ma):
            assert all(((bmask>>lag)&1)==int(et-x not in prime) for x,bmask in m.items())
        actq.append(sum(et-x in prime for x in Q));acta.append(sum(et-x in prime for x in new));actual.append(actq[-1]+acta[-1])
    assert floor<=min(actual)
    return dict(N=N,subframe=row['subframe'],phase=E%420,E0=E,E1=E1,depth=depth,J=J,narrow=len(Q),additive=len(new),original_events=len(events)+missing,balanced=len(events),missing=missing,Yprime=canonical,no_anchor=noanchor,both_anchors=bothanchor,D=D,degree=degree,spacing_floor=(3*len(xs)+degree-1)//degree if degree else 0,inherited_clear_inc=inc,distinct_inherited_clear=len(extclear),narrow_floor=Fq,additive_floor=Fa,combined_floor=Fc,portfolio=floor,actual_narrow=min(actq),actual_additive=min(acta),actual_combined=min(actual)),events,new

def save(name,rows):
    with (HERE/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--N',nargs='+',type=int,default=[9]);ap.add_argument('--depth',type=int,default=1);a=ap.parse_args()
    src=[r for r in csv.DictReader((HERE/'v15_cells.csv').open()) if int(r['N']) in a.N];maxE=max([1018]+[int(r['E0'])+420*(int(r['lags'])-1) for r in src]);P=wave_horizon_primes(maxE);prime=set(P)
    small=[r for E in range(1008,1020,2) for r in exact_small(E,P,prime)];save('small_exhaustive.csv',small)
    rows=[];events=[]
    for r in src:
        def rec(E,J,d,parent=()):
            row,ev,new=cell(r,E,J,d,P,prime,parent);rows.append(row);events.extend(ev)
            if d<a.depth and J>1:
                k=J//2;rec(E,k,d+1,new);rec(E+420*k,J-k,d+1,new)
        rec(int(r['E0']),int(r['lags']),0)
        print(r['N'],r['subframe'],r['phase'],rows[-1]['portfolio'],flush=True)
        save('cells.csv',rows);save('events.csv',events)
    print('done',len(small),len(rows),len(events))
if __name__=='__main__':main()
