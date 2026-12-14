"""Pure integer reference for marked Fuss-Geodes and physical species cells.
No external factor tables, no destination primality queries in producer.
All finite counts are census evidence, not uniform closure.
"""
from collections import Counter, defaultdict
from itertools import product
from hashlib import sha256
import json


def ipow(n,e):
    assert e>=0
    r=1
    while e:
        if e%2:r*=n
        e//=2;n*=n
    return r


def iroot(n,k):
    assert n>=0 and k>=1
    lo,hi=0,1<<((n.bit_length()+k-1)//k)
    while lo<hi:
        m=(lo+hi+1)//2
        if ipow(m,k)<=n:lo=m
        else:hi=m-1
    return lo


def choose(n,k):
    if k<0 or n<k:return 0
    v=1
    for i in range(1,k+1):v=v*(n-i+1)//i
    return v


def factorial(n):
    v=1
    for i in range(2,n+1):v*=i
    return v


def ceil_div(a,b):
    assert b>0
    return -((-a)//b)


def marked_coeff(ms):
    d=sum((i+1)*m for i,m in enumerate(ms))
    num=factorial(sum((i+2)*m for i,m in enumerate(ms)))
    den=factorial(d+1)
    for m in ms:den*=factorial(m)
    q,r=divmod(num,den)
    assert r==0
    return q


def profiles(K,D):
    def rec(k,remaining,ms):
        if k>K:
            yield tuple(ms);return
        for m in range(remaining//(k-1)+1):
            yield from rec(k+1,remaining-(k-1)*m,ms+[m])
    yield from rec(2,D,[])


def weight(ms):return sum((i+1)*m for i,m in enumerate(ms))


def poly_mul(A,B,D):
    C=defaultdict(int)
    for a,v in A.items():
        for b,w in B.items():
            if weight(a)+weight(b)<=D:
                c=tuple(x+y for x,y in zip(a,b));C[c]+=v*w
    return dict(C)


def formal_inverse(K,D):
    """Independent ordered-tree recursion vs closed marked coefficients."""
    zero=(0,)*(K-1); W={zero:1}
    # Iterating D times fills all coefficients of weighted order <= D.
    for _ in range(D):
        V={zero:1}; powerW=W
        for k in range(2,K+1):
            powerW=poly_mul(powerW,W,D-(k-1))
            # powerW must not inherit narrower truncation that removes terms needed later;
            # degrees only decrease with k, so this is safe.
            for ms,v in powerW.items():
                if weight(ms)+k-1>D:continue
                ns=list(ms);ns[k-2]+=1;ns=tuple(ns)
                V[ns]=V.get(ns,0)+v
        W=V
    formula={ms:marked_coeff(ms) for ms in profiles(K,D)}
    assert W==formula
    return W


def poly1_mul(A,B):
    out=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):out[i+j]+=a*b
    return out


def signed_residual_order(coeffs,D):
    """h = h0 + sum c_k h^k, h0 is formal variable; polynomial residual exactly."""
    K=len(coeffs)+1
    H=[0]*(D+2)
    for ms in profiles(K,D):
        a=marked_coeff(ms)
        for c,m in zip(coeffs,ms):a*=ipow(c,m)
        H[weight(ms)+1]+=a
    res=[0]*(K*(D+1)+1);res[1]=1
    for j,a in enumerate(H):res[j]-=a
    cur=H
    for c in coeffs:
        cur=poly1_mul(cur,H)
        for j,a in enumerate(cur):res[j]+=c*a
    assert all(x==0 for x in res[:D+2])
    return H,res


def normalized_root_bracket(k,zn,zd,bits):
    """Small branch of w=1+z*w^k on [1,k/(k-1)], z>=0.
    Integer sign at dyadic points; critical rational point included."""
    assert k>=2 and 0<=zn and zd>0 and bits>=0
    assert ipow(k,k)*zn<=ipow(k-1,k-1)*zd
    den=(k-1)*(1<<bits)
    lo,hi=den,k*(1<<bits)
    def sign(m):return (m-den)*zd*ipow(den,k-1)-zn*ipow(m,k)
    assert sign(lo)<=0<=sign(hi)
    steps=0
    if sign(lo)==0:return lo,lo,den,steps
    if sign(hi)==0:return hi,hi,den,steps
    while hi-lo>1:
        m=(lo+hi)//2;s=sign(m);steps+=1
        if s==0:return m,m,den,steps
        if s<0:lo=m
        else:hi=m
    assert sign(lo)<0<sign(hi)
    return lo,hi,den,steps


def series_bracket(k,zn,zd,D,bits):
    """Original uniform geometric Fuss tail; exact rational sum and tail.
    At critical no finite ratio bound; explicit unresolved instead of fake zero.
    Return outward integer ticks at 2^bits."""
    assert k>=2 and 0<=zn and zd>0
    rn=ipow(k,k)*zn;rd=ipow(k-1,k-1)*zd
    if rn>=rd:return None
    numerator=0;den=1;zn_power=1
    for n in range(D+1):
        F,rem=divmod(choose(k*n,n),(k-1)*n+1);assert rem==0
        if n:
            zn_power*=zn;den*=zd;numerator*=zd
        numerator+=F*zn_power
    F,rem=divmod(choose(k*(D+1),D+1),(k-1)*(D+1)+1);assert rem==0
    tailn=F*zn_power*zn*rd;taild=den*zd*(rd-rn)
    scale=1<<bits
    lo=numerator*scale//den
    hi=ceil_div((numerator*(zd*(rd-rn))+tailn)*scale,taild)
    return lo,hi,scale


def symmetric_signature(roots):
    """Elementary symmetric coefficients via product of shifted factors."""
    P=[1]
    for p in roots:P=poly1_mul(P,[p,1])
    return P


def cubic_signature(a,b,c):
    n=a*b*c
    plus=(a+1)*(b+1)*(c+1)
    minus=(a-1)*(b-1)*(c-1)
    e1,r=divmod(plus+minus-2*n,2);assert r==0
    e2,r=divmod(plus-minus-2,2);assert r==0
    assert e1==a+b+c and e2==a*b+a*c+b*c
    return e1,e2,n


def cubic_value(e1,e2,n,x):return ((x-e1)*x+e2)*x-n


def decode_integer_cubic(e1,e2,n):
    """Integer-root receiver for the three-real-root characteristic cubic.
    Rejects when the coefficients do not produce three integer roots.
    No prime tests or root bank. Retains center branch and quadratic deflation.
    """
    D2=e1*e1-3*e2
    D3=2*e1*e1*e1-9*e1*e2+27*n
    if D2<0 or 4*ipow(D2,3)<D3*D3:return None
    if D2==0:
        if e1%3:return None
        a=e1//3
        return (a,a,a) if cubic_value(e1,e2,n,a)==0 and e2==3*a*a else None
    if D3==0:
        if e1%3:return None
        mid=e1//3
    else:
        # Center Y=3x-e1, t=-D3/(3D2), z=t^2/(3D2).
        tn,td=-D3,3*D2
        zn,zd=tn*tn,3*D2*td*td
        # Precision chosen by t magnitude, ensures X interval width < 1.
        bits=max(2,abs(tn).bit_length()-td.bit_length()+4)
        l,u,den,_=normalized_root_bracket(3,zn,zd,bits)
        low,high=sorted((tn*l,tn*u))
        bot=3*td*den
        xl=ceil_div(e1*td*den+low,bot)
        xu=(e1*td*den+high)//bot
        if xl!=xu:return None
        mid=xl
    if cubic_value(e1,e2,n,mid)!=0:return None
    # (x-mid)(x^2 - S*x + P); works even mid=0, repeated roots.
    S=e1-mid;P=e2-mid*S
    if mid*P!=n:return None
    disc=S*S-4*P
    if disc<0:return None
    v=iroot(disc,2)
    if v*v!=disc or (S-v)%2:return None
    out=tuple(sorted(((S-v)//2,mid,(S+v)//2)))
    if symmetric_signature(out)!=[n,e2,e1,1]:return None
    return out


def prime_bank(limit):
    """Native pure-addition square-onset source prefix, derived from requested U."""
    comp=bytearray(limit+1)
    for p in range(2,iroot(limit,2)+1):
        if not comp[p]:
            for x in range(p*p,limit+1,p):comp[x]=1
    return [p for p in range(2,limit+1) if not comp[p]]


def next_prime(z):
    # Certify complete prefix to a dynamically grown horizon, not last-prime heuristic.
    hi=max(4,z+1)
    while True:
        for p in prime_bank(hi):
            if p>z:return p
        hi*=2


def clipped_products(lo,hi,power,minimum=1,excluded=()):
    """physical positions produced by full quotient window; retains p^e times u."""
    for u in range(max(minimum,ceil_div(lo,power)),ceil_div(hi,power)):
        if u not in excluded:yield power*u,u


def rsc(f):
    R=S=C=1;k=j=l=s=B=0
    for p,e in f:
        cb=int(e>=3 and e%2==1);lin=int(e==1);sq=e//2-cb
        assert lin+2*sq+3*cb==e
        R*=ipow(p,lin);S*=ipow(p,sq);C*=ipow(p,cb)
        k+=lin;j+=int(sq>0);l+=cb;s+=int(sq>0 and cb>0);B+=sq
    return (R,S,C,R*C,S*C,k,j-s,l,s,B)


def witness(x,A,p):
    t,r=divmod(x,A);u,rem=divmod(x,p)
    assert A*t+r==p*u+rem==x and r<A and rem<p
    return (t,r,u,rem)


def anchor_for(z,cap):
    """Growing 4-aligned prefix anchor; other head sources remain active.
    cap controls coordinate tile storage only, never source completeness.
    """
    A=4;used=[2] if z>=2 else []
    for p in prime_bank(z):
        if p==2:continue
        if A*p>max(4,cap):break
        A*=p;used.append(p)
    return A,used


def proper_support(lo,hi,z,bank,live,E=None):
    """Source-side exact support and square-marked Q. Physical key always lower x.
    For reflected side, p*u is E-x. No destination labels.
    """
    if E is None:aa,bb=lo,hi
    else:aa,bb=E-hi+1,E-lo+1
    sources={};qs=set();qoffers=[];ranks=defaultdict(list)
    for p in bank:
        if p<=z:continue
        if p*p>=bb:break
        hit=set()
        for n,u in clipped_products(aa,bb,p,p):
            x=n if E is None else E-n
            if x in live:
                hit.add(x);ranks[x].append(p)
        if hit:sources[p]=hit
        # Q = repeated triprime set on fourth-root rough cells: p²*k with k>1, k!=p.
        for n,u in clipped_products(aa,bb,p*p,2,(p,)):
            x=n if E is None else E-n
            if x in live:
                assert x not in qs, (x,p,u)
                qs.add(x);qoffers.append((x,p,u))
    return ranks,qs,sources,qoffers


def live_carrier(lo,hi,z,bank,E=None):
    assert 2<=lo<=hi
    live=set(range(lo,hi))
    for p in bank:
        if p>z:break
        live.difference_update(n for n,u in clipped_products(lo,hi,p,p))
        if E is not None:
            live.difference_update(E-n for n,u in clipped_products(E-hi+1,E-lo+1,p,p))
    return live


def factors_from_sources(n,ps):
    f=[];u=n
    for p in ps:
        e=0
        while u%p==0:u//=p;e+=1
        assert e>0;f.append((p,e))
    if u>1:f.append((u,1))
    return tuple(sorted(f))


def verify_factor(n,bank):
    # Independent scalar control, only called after source support has been computed.
    u=n;f=[]
    for p in bank:
        if p*p>u:break
        e=0
        while u%p==0:u//=p;e+=1
        if e:f.append((p,e))
    if u>1:f.append((u,1))
    return tuple(f)


def A2(r):return 3-3*r+2*choose(r,2)


def bonf(d,r):return 1 if r==0 else (-1 if d%2 else 1)*choose(r-1,d)


def triangular(d,r):
    if r==0:return d*(d+1)//2
    return (-1 if d%2 else 1)*choose(r-1,d-2)*(r-d)*(r-d-1)//2


def pdiag(m,a,b):
    d=2*m+1;den=(m+1)*(m+1);r=a+b
    return den*bonf(d,r)+choose(a,m)*choose(b,m)*(r-d)


def support_moments(sources,live,degree):
    """Nonempty source-intersection recursion: no target rank or labels input.
    Returns actual support moment sums; excludes empty intersections early.
    """
    arr=list(sources.values());M=[len(live)]+[0]*degree;visits=0
    def walk(start,S,d):
        nonlocal visits
        for i in range(start,len(arr)):
            T=S&arr[i];visits+=1
            if not T:continue
            M[d]+=len(T)
            if d<degree:walk(i+1,T,d+1)
    if degree:walk(0,live,1)
    return M,visits


def stream_cells(lo,hi,z,E=None,chunk=720*64):
    """All carrier outputs clipped into anchored full-period blocks and terminal sliver.
    The anchor contains a growing prefix; all other head sources are still active."""
    U=max(hi-1, E-lo if E is not None else hi-1)
    bank=prime_bank(max(z,iroot(U,2)));u=next_prime(z)
    assert U<ipow(u,4) and lo>z and (E is None or E-hi+1>z)
    A,anchor_sources=anchor_for(z,min(chunk,hi-lo))
    chunk=max(A,(chunk//A)*A)
    assert chunk%A==0
    H=Counter();pairs=Counter();M=Counter();dig=sha256();qc=[];samples=[];checked=0;count=0;mom_check=None
    # Each cell is anchored to lo; preserve absolute wave coordinates as well.
    for a in range(lo,hi,chunk):
        b=min(hi,a+chunk);live=live_carrier(a,b,z,bank,E)
        ranks,Q,src,qoffers=proper_support(a,b,z,bank,live)
        if E is not None:r2,Q2,src2,qoffers2=proper_support(a,b,z,bank,live,E)
        else:r2,Q2,src2,qoffers2={},set(),{},[]
        if mom_check is None:
            M0,v0=support_moments(src,live,3)
            assert M0==[sum(choose(len(ranks.get(x,())),j) for x in live) for j in range(4)]
            mom_check={'first_tile_moments':M0,'source_intersection_visits':v0}
        for x in sorted(live):
            ps=ranks.get(x,());a1=len(ps);q=int(x in Q)
            assert a1<=3 and A2(a1)+q==3*int(a1==0)
            f=factors_from_sources(x,ps);sig=rsc(f);R,S,C,As,T,*_=sig
            assert R*S*S*C*C*C==As*T*T==x
            assert sum(e for p,e in f)<=3
            assert q==int(sum(e for p,e in f)==3 and len(f)==2)
            assert (not a1)==(len(f)==1 and f[0][1]==1)
            row=[x,f,sig,witness(x,A,f[0][0])]
            H[(a1,q)]+=1
            if E is not None:
                y=E-x;ps2=r2.get(x,());b1=len(ps2);q2=int(x in Q2)
                assert b1<=3 and A2(b1)+q2==3*int(b1==0)
                f2=factors_from_sources(y,ps2);sig2=rsc(f2);R,S,C,As,T,*_=sig2
                assert R*S*S*C*C*C==As*T*T==y and sum(e for p,e in f2)<=3
                assert q2==int(sum(e for p,e in f2)==3 and len(f2)==2)
                row += [y,f2,sig2,witness(y,A,f2[0][0])]
                pairs[(a1,b1)]+=1
                for i in range(3):
                    for j in range(3):M[(i,j)]+=choose(a1,i)*choose(b1,j)
                for i in range(3):
                    M[('LQ',i)]+=q*choose(b1,i)
                    M[('UQ',i)]+=q2*choose(a1,i)
                M['QQ']+=q*q2
                # Independent scalar factor check on predetermined sparse subset (and small full frames).
                if U<=30030 or count%127==0:
                    assert f2==verify_factor(y,bank);checked+=1
            if U<=30030 or count%127==0:
                assert f==verify_factor(x,bank);checked+=1
            dig.update((json.dumps(row,separators=(',',':'))+'\n').encode())
            if len(samples)<5:samples.append(row)
            count+=1
        if len(qc)<8:
            qc.extend((x,p,k,'L') for x,p,k in qoffers[:8-len(qc)])
            qc.extend((x,p,k,'U') for x,p,k in qoffers2[:8-len(qc)])
    h=[sum(v for (a,q),v in H.items() if a==i) for i in range(4)]
    M1=sum(i*v for i,v in enumerate(h));M2=sum(choose(i,2)*v for i,v in enumerate(h));Q=sum(q*v for (a,q),v in H.items())
    K=h[0];assert 3*K==3*count-3*M1+2*M2+Q
    # Cubic G1 loss is exactly rank 2 under this cap.
    tri3=sum(v*triangular(3,i) for i,v in enumerate(h));assert tri3==6*K-Q
    out=dict(lo=lo,hi=hi,z=z,next_prime=u,U=U,anchor=A,anchor_sources=anchor_sources,remaining_head_sources=[p for p in bank if p<=z and p not in anchor_sources],full_tiles=(hi-lo)//A,terminal_sliver=(hi-lo)%A,live=count,rank_hist=h,M1=M1,M2=M2,Q=Q,exact_prime_left=K,G1_cubic_lower=ceil_div(tri3,6),G1_quadratic_typed_exact=(3*count-3*M1+2*M2+Q)//3,unmarked_quadratic_floor=max(0,ceil_div(3*count-3*M1+2*M2,3)),sha256_rows=dig.hexdigest(),independent_factor_checks=checked,sample_rows=samples,square_credit_witnesses=qc,first_tile_control=mom_check)
    if E is not None:
        coef=[3,-3,2];Aprod=sum(coef[i]*coef[j]*M[(i,j)] for i in range(3) for j in range(3))
        AQ=sum(coef[i]*(M[('LQ',i)]+M[('UQ',i)]) for i in range(3));QQ=M['QQ']
        W=pairs[(0,0)];assert Aprod+AQ+QQ==9*W
        p5=sum(v*pdiag(2,a,b) for (a,b),v in pairs.items());p7=sum(v*pdiag(3,a,b) for (a,b),v in pairs.items());assert p5+QQ==9*W and p7+pairs[(3,3)]==16*W
        # Aprod - QQ is a lower minorant without mixed Q moments; compare with actual.
        assert Aprod-QQ<=9*W
        out.update(E=E,paired_hist={f'{a},{b}':v for (a,b),v in sorted(pairs.items())},mixed_moments={str(k):v for k,v in M.items()},W=W,P5_floor=max(0,ceil_div(p5,9)),P7_floor=max(0,ceil_div(p7,16)),P5_num=p5,P7_num=p7,P5_repair=QQ,typed_degree4_num=Aprod+AQ+QQ,typed_partial_floor=max(0,ceil_div(Aprod-QQ,9)),typed_Aprod=Aprod,typed_AQ=AQ,typed_QQ=QQ)
        if U<ipow(u,3):
            assert all(a<=1 and b<=1 for a,b in pairs)
            exact2=M[(0,0)]-M[(1,0)]-M[(0,1)]+M[(1,1)]
            assert exact2==W;out['cubic_rough_exact_degree2']=exact2
    return out


def marked_coeff_table(K,D):
    """Weighted-layer recurrence, avoids repeated factorials.
    The parent is guaranteed to occur at smaller weighted degree.
    """
    zero=(0,)*(K-1);T={zero:1}
    for ms in sorted(profiles(K,D),key=lambda x:(weight(x),x)):
        if ms==zero:continue
        j=next(i for i,m in enumerate(ms) if m>0);k=j+2
        par=list(ms);par[j]-=1;par=tuple(par)
        A=sum((i+2)*m for i,m in enumerate(par));L=1+weight(par)
        num=T[par];den=ms[j]
        for v in range(1,k+1):num*=A+v
        for v in range(1,k):den*=L+v
        T[ms],rem=divmod(num,den);assert rem==0
    return T
