"""Directed fixed-point Mellin-theta jets, no zero input; all interval endpoints integer ticks.
Gauss-Legendre roots independently isolated by sign changes, weights outward rounded.
Analytic proof and Cauchy error constants in report. Source coefficients generated from prime bank.
"""
from math import comb, factorial
from collections import Counter
Q=1<<768

def ceil(a,b): return -((-a)//b)
class I:
    __slots__=('l','h')
    def __init__(self,l,h):
        assert l<=h,(l,h);self.l=l;self.h=h
    @staticmethod
    def rat(n,d=1):
        assert d>0;return I(n*Q//d,ceil(n*Q,d))
    def __add__(a,b):return I(a.l+b.l,a.h+b.h)
    def __neg__(a):return I(-a.h,-a.l)
    def __sub__(a,b):return a+-b
    def __mul__(a,b):
        v=(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h);return I(min(v)//Q,ceil(max(v),Q))
    def scale(a,n,d=1):
        assert d>0;x,y=sorted((a.l*n,a.h*n));return I(x//d,ceil(y,d))
    def inv(a):
        if a.h<0:return -(-a).inv()
        assert a.l>0;return I(Q*Q//a.h,ceil(Q*Q,a.l))
    def sq(a):
        lo=0 if a.l<=0<=a.h else min(a.l*a.l,a.h*a.h);hi=max(a.l*a.l,a.h*a.h);return I(lo//Q,ceil(hi,Q))
    def widen(a,e):return I(a.l-e,a.h+e)
    def pair(a):return [a.l,a.h]
    def sign(a):return 1 if a.l>0 else -1 if a.h<0 else 0
    def maxabs(a):return max(abs(a.l),abs(a.h))
    def intersect(a,b):return max(a.l,b.l)<=min(a.h,b.h)
ZERO=I(0,0);ONE=I(Q,Q)

def atan_inv(n):
    s=ZERO;j=0;power=n
    while True:
        v=I.rat(1,(2*j+1)*power)
        if v.h<=1:return s.widen(1)
        s=s+v.scale(1 if j%2==0 else -1);j+=1;power*=n*n
PI=atan_inv(5).scale(16)-atan_inv(239).scale(4)
assert PI.l>3*Q and PI.h<4*Q

def ex(x,negative=False):
    assert x.l>=0
    # e>2, for argument >= Q-bit count the output is below one tick.
    if negative and x.l>=Q*Q.bit_length():return I(0,1)
    k=0
    while x.h>Q//8:x=x.scale(1,2);k+=1
    total=ONE;term=ONE;j=0
    while True:
        j+=1;term=(term*x).scale(-1 if negative else 1,j);total=total+term
        if term.maxabs()<=2:total=total.widen(3);break
        assert j<400
    for _ in range(k):total=total.sq()
    return total

def p_approx(x,n,unit):
    a,b=unit,x
    for k in range(2,n+1):a,b=b,((2*k-1)*x*b//unit-(k-1)*a)//k
    return a,b

def p_interval(x,n):
    a,b=ONE,x
    for k in range(2,n+1):a,b=b,((x*b).scale(2*k-1)-a.scale(k-1)).scale(1,k)
    return a,b

def quadrature(n):
    # scan merely proposes roots; each final bracket has certified opposite signs.
    # n disjoint sign changes for a degree-n polynomial certify all roots.
    S=1<<64;grid=8192;oldx=-S;old=p_approx(oldx,n,S)[1];brackets=[]
    for j in range(1,grid+1):
        x=-S+2*S*j//grid;val=p_approx(x,n,S)[1]
        if old*val<0:brackets.append((oldx,x))
        oldx=x;old=val
    assert len(brackets)==n,(n,len(brackets))
    roots=[]
    for a,b in brackets:
        x=(a+b)*Q//(2*S)
        for j in range(25):
            pn1,pn=p_approx(x,n,Q);der=n*(pn1-x*pn//Q)*Q//(Q-x*x//Q);dx=pn*Q//der;x-=dx
            if abs(dx)<1<<175:break
        rad=1<<185
        lo,hi=x-rad,x+rad
        pl=p_interval(I(lo,lo),n)[1];ph=p_interval(I(hi,hi),n)[1]
        assert pl.sign()*ph.sign()==-1,(n,j,pl.sign(),ph.sign())
        rt=I(lo,hi);pp,px=p_interval(rt,n)
        der=(pp-rt*px).scale(n)*(ONE-rt.sq()).inv()
        weight=((ONE-rt.sq())*der.sq()).inv().scale(2)
        assert weight.l>0
        roots.append((rt,weight))
    assert all(a[0].h<b[0].l for a,b in zip(roots,roots[1:]))
    sm=ZERO
    for _,v in roots:sm=sm+v
    assert sm.l<=2*Q<=sm.h
    return roots

def chi(n,D):
    if D==8:return 0 if n%2==0 else 1 if n%8 in (1,3) else -1
    if D==4:return 0 if n%2==0 else 1 if n%4==1 else -1
    r=n%D
    return 0 if r==0 else 1 if r in {k*k%D for k in range(1,D)} else -1

def generate_bank(N):
    bank={2};M=2
    while M<N:
        U=min(N,(M+1)**2-1);strike=set()
        for p in sorted(bank):
            if p*p>U:break
            strike.update(range(max(p*p,ceil(M+1,p)*p),U+1,p))
        bank|=set(range(M+1,U+1))-strike;M=U
    return sorted(bank)

def coefficients(D,nmax=64):
    if D==1:return [0]+[1]*nmax
    B=generate_bank(nmax);a=[0,1]+[0]*(nmax-1)
    for n in range(2,nmax+1):
        p=next(p for p in B if n%p==0);a[n]=a[n//p]*chi(p,D)
    assert all(a[n]==chi(n,D) for n in range(1,nmax+1))
    assert sum(chi(n,D) for n in range(1,D+1))==0 and chi(D-1,D)==-1
    return [n*a[n] for n in range(nmax+1)]

def theta(base,cf):
    b2=base.sq();delta=b2*base;term=base;s=ZERO
    for n in range(1,len(cf)):
        if term.h<=1:
            # base is in [0,1], later powers no larger; finite omitted terms bounded in ticks.
            return s.widen(sum(abs(c) for c in cf[n:]))
        if cf[n]:s=s+term.scale(cf[n])
        term=term*delta;delta=delta*b2
    return s

def poly_jet(order=96,panels=32,J=72):
    assert panels==32
    Ds=(1,3,4,7,8,11);cf={D:coefficients(D) for D in Ds}
    g=quadrature(order);acc={D:[ZERO]*(J+1) for D in Ds}
    for panel in range(panels):
        for x,w in g:
            t=(I.rat(2*panel+1)+x).scale(1,16);wt=w.scale(1,16) # [panel/8,(panel+1)/8]
            ex2=ex(t.scale(2));eh=ex(t.scale(1,2));e3=eh*ex2*ex(t,True) # e^{3t/2}, positive
            # simpler e^{3t/2} = e^{t/2} * e^t; above interval product exact.
            m=t.sq().scale(1,4);v=ONE;weights=[wt]
            for j in range(1,J+1):v=(v*m).scale(-1,(2*j-1)*(2*j));weights.append(wt*v)
            for D in Ds:
                base=ex((PI*ex2).scale(1,D),True)
                if base.h<=1: # all n contributions within finite coefficient sum ticks
                    ker=I(-sum(abs(c) for c in cf[D]),sum(abs(c) for c in cf[D]))*(eh if D==1 else e3)
                else:ker=theta(base,cf[D])*(eh if D==1 else e3)
                for j,wj in enumerate(weights):acc[D][j]=acc[D][j]+ker*wj
    # Cauchy on radius 1/4 in t and radius 1 in w: sup <= 2^32; positive Gauss weights,
    # 2*length/(1-1/4) < 16, ratio 1/4 raised to 2*order => bound 2^(36-4*order).
    error=ceil(Q,1<<(4*order-36))
    # t>4 and n>64 bounds below 2^-700 for all w disks; combined tail.
    tail=ceil(Q,1<<700)*2
    # Shift tail on quadrature nodes <= 2^20 * 2 * 8^(J+1)/(2J+2)!, <=2^-500.
    assert (1<<521)*8**(J+1)<factorial(2*J+2)
    shift_tail=ceil(Q,1<<500)
    out={}
    for D in Ds:
        mid=[v.widen(error+tail) for v in acc[D][:26]]
        end=[]
        for k in range(26):
            s=ZERO
            for j in range(k,J+1):s=s+acc[D][j].scale(comb(j,k)*(-1)**(j-k))
            end.append(s.widen(error+tail+shift_tail))
        # xi(s)=1/2 - w/2 J(w). For D odd real primitive root sign +1: Lambda=4J(w).
        def completed(jet,center):
            if D!=1:return [v.scale(4) for v in jet]
            return [(I.rat(1,2) if i==0 else ZERO)-(jet[i].scale(center)+ (jet[i-1] if i else ZERO)).scale(1,2) for i in range(len(jet))]
        out[D]=(completed(end,0),completed(mid,1))
    return out

def run(order=96):
    out=poly_jet(order);rows=[]
    for D,(a,b) in out.items():
        assert a[0].l>0 and b[0].l>0
        if D==1:assert a[0].l<=Q//2<=a[0].h
        norm=[v*a[0].inv() for v in a];norm[0]=ONE
        M=[ZERO]
        for n in range(1,26):
            s=norm[n].scale(-n)
            for j in range(1,n):s=s-norm[j]*M[n-j]
            M.append(s)
        H=[];signs=Counter()
        for n in range(25):
            line=[]
            for k in range(n+1):
                v=ZERO
                for r in range(n-k+1):v=v+M[k+r+1].scale((-1)**r*comb(n-k,r))
                v=v.scale(comb(n,k));line.append(v.pair());signs[str(v.sign())]+=1
            H.append(line)
        rows.append({'D':D,'kind':'xi' if D==1 else 'primitive_quadratic_negative_discriminant','root_sign':1,'central_order':0,'coeff_w0':[v.pair() for v in a],'coeff_w1':[v.pair() for v in b],'normalized_coeff_w0':[v.pair() for v in norm],'M_1_to_25':[v.pair() for v in M[1:]],'H_0_to_24':H,'H_sign_counts':dict(signs),'quadrature_order':order})
    return {'tick_denominator':Q,'quadrature_panels':32,'theta_nmax':64,'height_cut':4,'shift_terms':73,'rows':rows,'zero_table_queries':0,'analytic_scope':'actual completed Mellin-theta jets; no zero-side input; all-degree positivity not inferred'}
if __name__=='__main__':
    import json,sys
    n=int(sys.argv[1]) if len(sys.argv)>1 else 96
    print(json.dumps(run(n),sort_keys=True,indent=2))
