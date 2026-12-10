"""Directed integer ticks for nonprincipal periodic character series.
Finite-point only. No floating arithmetic, no special-function black box.
"""
from math import isqrt
from fractions import Fraction as F
from collections import Counter
Q=1<<96

def ceil(a,b):return -((-a)//b)
class I:
    __slots__=('l','h')
    def __init__(self,l,h):
        if l>h:raise ValueError('inverted interval')
        self.l=l;self.h=h
    @staticmethod
    def rat(n,d=1):
        if d<=0:raise ValueError('denominator')
        return I(n*Q//d,ceil(n*Q,d))
    def __add__(a,b):return I(a.l+b.l,a.h+b.h)
    def __neg__(a):return I(-a.h,-a.l)
    def __sub__(a,b):return a+-b
    def __mul__(a,b):
        v=(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h)
        return I(min(v)//Q,ceil(max(v),Q))
    def scale(a,n,d=1):
        x,y=sorted((a.l*n,a.h*n));return I(x//d,ceil(y,d))
    def inv(a):
        if a.l<=0:raise ValueError('positive reciprocal required')
        return I(Q*Q//a.h,ceil(Q*Q,a.l))
    def sqroot(a):
        if a.l<0:raise ValueError('negative root enclosure')
        lo=isqrt(a.l*Q);hi=isqrt(a.h*Q)
        return I(lo,hi+(hi*hi<a.h*Q))
    def sq(a):
        lo=0 if a.l<=0<=a.h else min(a.l*a.l,a.h*a.h)
        hi=max(a.l*a.l,a.h*a.h)
        return I(lo//Q,ceil(hi,Q))
    def pow(a,n):
        b=ONE
        while n:
            if n&1:b=b*a
            n>>=1
            if n:a=a*a
        return b
    def widen(a,h):return I(a.l-h,a.h+h)
    def pair(a):return [a.l,a.h]
    def maxabs(a):return max(abs(a.l),abs(a.h))
    def contains(a,b):return a.l<=b<=a.h
ZERO=I(0,0);ONE=I(Q,Q)

def log_ratio(n,d):
    # n/d in [1,2], atanh series, z in [0,1/3].
    if not d<=n<=2*d:raise ValueError('log range')
    z=I.rat(n-d,n+d);z2=z.sq();term=z;total=ZERO
    for k in range(28):
        total=total+term.scale(2,2*k+1);term=term*z2
    # positive geometric remainder 2*z^57/(57*(1-z^2)).
    error=(term.scale(2,57)*(ONE-z2).inv()).h
    return I(total.l,total.h+error)
LOG2=log_ratio(2,1)
def logn(n):
    j=n.bit_length()-1;return LOG2.scale(j)+log_ratio(n,1<<j)

def sincos(x):
    # x>=0, Taylor with Lagrange remainder, then exact double-angle transport.
    if x.l<0:raise ValueError('nonnegative argument')
    k=0
    while x.h>Q//2:x=x.scale(1,2);k+=1
    x2=x.sq();c=ONE;ct=ONE;s=x;st=x
    for j in range(1,13):
        ct=(ct*x2).scale(-1,(2*j-1)*(2*j));c=c+ct
        st=(st*x2).scale(-1,(2*j)*(2*j+1));s=s+st
    # Alternating Taylor remainder (decreasing magnitudes on [0,1/2]).
    ce=(ct*x2).scale(1,25*26).maxabs()
    se=(st*x2).scale(1,26*27).maxabs()
    c=c.widen(ce);s=s.widen(se)
    for _ in range(k):c,s=c.sq()-s.sq(),(c*s).scale(2)
    return c,s

def cmul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def cadd(a,b):return (a[0]+b[0],a[1]+b[1])
def cscale(a,n):return (a[0].scale(n),a[1].scale(n))
def normsq(a):return a[0].sq()+a[1].sq()
def midpoint(a):return (a.l+a.h)//2

def chi(n,m):
    # primitive odd real characters modulo 3 and 4. A(n) in {0,1}.
    r=n%m
    return 1 if r==1 else (-1 if r==m-1 else 0)

def bound_tail(j,t,N,amp):
    # For N divisible by modulus and A(N)=0, Abel gives |s|/sigma * N^-sigma.
    sr=I.rat(j,8);ti=I.rat(t)
    return ((sr.sq()+ti.sq()).sqroot()*sr.inv()*amp).h

def compute_cases(B,N,heights):
    # bank and amplitudes computed independently of destination labels.
    primes=sorted(p for p in B if p<=97)
    logs=[ZERO]+[logn(n) for n in range(1,N+1)]
    amps={}
    for n in range(1,N+1):
        root=I.rat(n).sqroot().sqroot().sqroot().inv()
        amps[n]=[root.pow(j) for j in (5,6,7)]
    cells=[]
    for t in heights:
        trig=[(ONE,ZERO)]+[sincos(logs[n].scale(t)) for n in range(1,N+1)]
        for j,idx in ((5,0),(6,1),(7,2)):
            powers=[(ZERO,ZERO)]+[(amps[n][idx]*trig[n][0],-(amps[n][idx]*trig[n][1])) for n in range(1,N+1)]
            err=bound_tail(j,t,N,amps[N][idx])
            for m in (3,4):
                if N%m:raise ValueError('Abel seam')
                S=(ZERO,ZERO)
                for n in range(1,N+1):
                    h=chi(n,m)
                    if h:S=cadd(S,cscale(powers[n],h))
                c=(midpoint(S[0]),midpoint(S[1]))
                # Euclidean ball radius bounded by L1 rounding enclosure + analytic disk remainder.
                rad=err+sum(max(abs(a.l-x),abs(a.h-x)) for a,x in zip(S,c))
                r2=c[0]**2+c[1]**2
                ball_pass=r2>rad*rad
                L=(S[0].widen(err),S[1].widen(err))
                E=(ONE,ZERO);pidx=0
                for b in (0,7,19,47,97):
                    while pidx<len(primes) and primes[pidx]<=b:
                        p=primes[pidx];a=chi(p,m)
                        if a:E=cmul(E,cadd((ONE,ZERO),cscale(powers[p],-a)))
                        pidx+=1
                    # installed finite Euler filter times L, not an extrapolated Euler product.
                    T=cmul(E,L)
                    D=normsq((T[0]-ONE,T[1]))
                    old=D.h<Q;old_false=D.l>=Q
                    re=T[0].l>0;re_false=T[0].h<=0
                    rect=normsq(T).l>0
                    # Co-moving disk ratio is identical under exact nonzero Euler filter.
                    # Numeric rectangle is a separate independent certificate.
                    cells.append({'modulus':m,'sigma_num':j,'sigma_den':8,'t':t,'B':b,'N':N,'prefix_sum':[a.pair() for a in S],'tail_radius_ticks':err,'L_ball_center_ticks':list(c),'L_ball_radius_ticks':rad,'L_ball_strict_squared_margin':r2-rad*rad,'Euler_filter':[a.pair() for a in E],'tail_box':[a.pair() for a in T],'unit_ball_pass':old,'unit_ball_certified_failure':old_false,'positive_real_pass':re,'positive_real_certified_failure':re_false,'rectangle_nonzero_pass':rect,'phase_covariant_ball_pass':ball_pass})
    return cells

def sweep(B):
    heights=(0,1,2,3,4,6,8,12,16,24)
    # Independent truncation lengths; all bounds outward, no empirical stopping criterion.
    full=compute_cases(B,3072,heights);short=compute_cases(B,1536,heights)
    checks=Counter();examples=[];patches=[]
    for a,b in zip(full,short):
        assert all(a[k]==b[k] for k in ('modulus','sigma_num','sigma_den','t','B'))
        for x,y in zip(a['tail_box'],b['tail_box']):
            if max(x[0],y[0])>min(x[1],y[1]):raise AssertionError('truncation enclosures disagree')
        # If the larger run and smaller run each certifies a value's sign, contradictory signs are impossible.
        checks['two_truncation_intersections']+=1
        for key in ('unit_ball_pass','unit_ball_certified_failure','positive_real_pass','positive_real_certified_failure','rectangle_nonzero_pass','phase_covariant_ball_pass'):
            checks[key]+=int(a[key])
        if a['phase_covariant_ball_pass'] and a['unit_ball_certified_failure']:
            checks['phase_ball_gain_over_proven_unit_ball_failure']+=1
            if len(examples)<8:examples.append({k:a[k] for k in ('modulus','sigma_num','sigma_den','t','B','tail_box','positive_real_pass','positive_real_certified_failure','L_ball_strict_squared_margin')})
        if a['phase_covariant_ball_pass'] and a['positive_real_certified_failure']:checks['phase_ball_gain_over_proven_real_failure']+=1
        if a['B']==0 and a['phase_covariant_ball_pass']:
            # Entire square patch |Re delta|,|Im delta| <= r in open half-strip.
            # Abel derivative bound K=1/a + (sigma0+r+|t0|+r)/a^2, a=sigma0-r.
            sig=F(a['sigma_num'],8);t=F(a['t']);rad=F(a['L_ball_radius_ticks'],Q)
            norm2=F(sum(x*x for x in a['L_ball_center_ticks']),Q*Q)
            for k in range(1,80):
                r=F(1,1<<k);lo=sig-r
                if lo<=F(1,2) or sig+r>=1:continue
                K=1/lo+(sig+abs(t)+2*r)/(lo*lo)
                R=rad+2*r*K
                if R*R<norm2:
                    patches.append({'modulus':a['modulus'],'sigma_num':a['sigma_num'],'sigma_den':8,'t':a['t'],'halfwidth':r,'squared_margin':norm2-R*R});break
            else:raise AssertionError('finite patch search exhausted')
    # Separate t=0 reference: exact integer eighth-root bracketing and
    # alternating positive/negative nonzero character terms, not the trig engine.
    for j in (5,6,7):
        amp=[]
        for n in range(1,3074):
            v=isqrt(isqrt(isqrt(Q**8//n**j)))
            amp.append(I(v,v+(v**8*n**j<Q**8)))
        for m in (3,4):
            total=ZERO
            for n in range(1,3073):
                v=chi(n,m)
                if v:total=total+amp[n-1].scale(v)
            alt=I(total.l,total.h+amp[3072].h)
            row=next(a for a in full if a['modulus']==m and a['sigma_num']==j and a['t']==0 and a['B']==0)
            assert max(alt.l,row['tail_box'][0][0])<=min(alt.h,row['tail_box'][0][1])
            assert row['tail_box'][1][0]<=0<=row['tail_box'][1][1]
            checks['independent_real_alternating_series']+=1
    return {'tick_denominator':Q,'cells':full,'summary':dict(checks),'examples':examples,'local_abel_patches':patches,'scope':'finite point Dirichlet L for real nonprincipal characters mod 3,4; no uniform bound or continuum proof','independent_truncations_not_independent_transcendental_engine':True}
