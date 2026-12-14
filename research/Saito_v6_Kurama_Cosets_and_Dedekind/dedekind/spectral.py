"""Undivided imaginary-quadratic Weil form on the Run 37 15-shift Basis A."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt

S = 1 << 96
DS = (163,427,1007,1483,2683,4027,5923)
HS = (F(1,4),F(1,3),F(2,5),F(1,2),F(3,4))
Z = (0,0)
def ceil(a,b): return -((-a)//b)
def iv(x):
    x=F(x)*S
    return x.numerator//x.denominator,ceil(x.numerator,x.denominator)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[1],a[1]-b[0]
def times(a,b):
    p=[x*y for x in a for y in b]
    return min(p)//S,ceil(max(p),S)
def scale(a,x):
    x=F(x)
    if x<0:return scale((-a[1],-a[0]),-x)
    return a[0]*x.numerator//x.denominator,ceil(a[1]*x.numerator,x.denominator)
def inv(a):
    assert a[0]>0
    return S*S//a[1],ceil(S*S,a[0])
def dot(A,B):
    u=Z
    for a,b in zip(A,B):u=add(u,times(a,b))
    return u
def trans(a,op):
    # A dyadic endpoint divided by 2^96 has at most 96 fractional decimal
    # digits. At 140 digits these inputs and the outward conversion are exact
    # apart from the correctly rounded transcendental and multiplication.
    with localcontext() as c:
        c.prec=140
        aa=getattr(Decimal(a[0])/Decimal(S),op)()
        bb=getattr(Decimal(a[1])/Decimal(S),op)()
        l=(aa.next_minus()*S).next_minus()
        u=(bb.next_plus()*S).next_plus()
        return int(l.to_integral_value(rounding='ROUND_FLOOR')),int(u.to_integral_value(rounding='ROUND_CEILING'))
def ln(a):return trans(a,'ln')
def exp(a):return trans(a,'exp')
def kappa(a):
    e=exp(scale(a,-F(1,2)))
    return scale(ln(times(add(iv(1),e),inv(sub(iv(1),e)))),2)
def jacobi(a,n):
    r=1;a%=n
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):r=-r
        if a%4==n%4==3:r=-r
        a,n=n%a,a
    return r if n==1 else 0

def constants():
    def atan(k):
        a=sum((F((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(40)),F())
        return iv(a)[0],iv(a+F(1,81*k**81))[1]
    pi=sub(scale(atan(5),16),scale(atan(239),4))
    n=100
    em=sum((F(1,i) for i in range(1,n+1)),F())-F(1,2*n)
    for k,b in enumerate((F(1,6),-F(1,30),F(1,42),-F(1,30),F(5,66),-F(691,2730)),1):
        em+=b/(2*k*n**(2*k))
    # Digamma expansion for H_n has alternating remainder bounded by first omitted term.
    g=sub(iv(em),ln(iv(n)))
    gamma=g[0],g[1]+iv(F(7,6*14*n**14))[1]
    return scale(add(gamma,ln(scale(pi,8))),-2)

@lru_cache(None)
def kernel_poly(s,h):
    if s < -4 or s >= 4:return (F(),)*8
    raw=[F(comb(7,i)*sum((-1)**j*comb(8,j)*(s+4-j)**(7-i) for j in range(s+5)),5040) for i in range(8)]
    # Coefficients in the local variable v on x/h=s+v.
    return tuple(h*raw[i]/16-
                 (raw[i+2]*(i+1)*(i+2)/(2*h) if i<=5 else 0)+
                 (raw[i+4]*factorial(i+4)/factorial(i)/h**3 if i<=3 else 0)
                 for i in range(8))

def shape(s,k,h):return tuple((x+y)/2 for x,y in zip(kernel_poly(s-k,h),kernel_poly(s+k,h)))
@lru_cache(None)
def quadrature(deg=20,panels=16):
    weights=[]
    for i in range(deg+1):
        a=[1];b=1
        for j in range(deg+1):
            if i==j:continue
            a=[-j*a[0]]+[a[k-1]-j*a[k] for k in range(1,len(a))]+[a[-1]]
            b*=i-j
        weights.append(sum((F(t*deg**k,(k+1)*b) for k,t in enumerate(a)),F()))
    assert sum(weights)==1
    w=[F()]*(panels*deg+1)
    for j in range(panels):
        for i,c in enumerate(weights):w[j*deg+i]+=c/panels
    err=F(24)*(1+sum(map(abs,weights)))*F(1,8)**(deg+1)/F(7,8)
    return [(F(i,panels*deg),wi) for i,wi in enumerate(w)],iv(err)[1]

def arch_and_triangle(h):
    # All arch integrals share eight moments on each spline limb.
    nodes,err=quadrature()
    moments=[]
    for s in range(18):
        acc=[Z]*8
        for v,w in nodes:
            x=iv(h*(s+v))
            if s==0 and v==0:
                f=iv(2)
            else:
                e=exp(scale(x,-F(1,2)))
                f=times(scale(e,2*h),inv(sub(iv(1),times(e,e))))
                if s==0:f=scale(f,v)
            f=scale(f,w)
            for k in range(8):
                acc[k]=add(acc[k],f)
                f=scale(f,v)
        moments.append([(v[0]-err,v[1]+err) for v in acc])
    tail=kappa(iv(18*h)); arch=[]; tri=[]; g0=[]
    for k in range(15):
        K=shape(0,k,h)[0]
        base=times(iv(K),tail)
        for s in range(18):
            c=list(shape(s,k,h));c=[-q for q in c];c[0]+=K
            if s==0:
                assert c[0]==0
                c=c[1:]+[F()]
            base=add(base,dot([iv(q) for q in c],moments[s]))
        arch.append(base);g0.append(iv(K))
        tri.append(iv(2*sum((a/F((i+1)*(i+2)) for i,a in enumerate(shape(0,k,h))),F())))
    return arch,tri,g0

def prime_list(limit):
    bank=bytearray(b'\1')*(limit+1)
    bank[:2]=b'\0\0'
    for n in range(2,isqrt(limit)+1):
        if bank[n]:
            bank[n*n::n]=bytes((limit-n*n)//n+1)
    assert isqrt(limit)<=len(bank)-1
    return [n for n in range(2,limit+1) if bank[n]]

def prime_lags(h,ds):
    cut=exp(iv(18*h));top=cut[0]//S
    assert cut[1]//S==top
    primes=prime_list(top)
    # Group by sign and physical spline segment before expanding powers.
    moments={d:[[list(Z) for deg in range(8)] for seg in range(18)] for d in ds}
    number=0
    for p in primes:
        lp=ln(iv(p));m=1;n=p
        ch={d:jacobi(p,d) for d in ds}
        while n<=top:
            number+=1
            y=scale(lp,m/h);s=y[0]//S
            assert y[1]//S==s and 0<=s<18
            v=sub(y,iv(s))
            # Fully integer enclosure of 1/sqrt(n).
            w=times(lp,(isqrt((S*S)//n),isqrt((S*S)//n)+1))
            terms=[]
            for j in range(8):
                terms.append(w)
                w=times(w,v)
            for d in ds:
                k=1+ch[d]**m
                if not k:continue
                row=moments[d][s]
                for j,(lo,hi) in enumerate(terms):
                    row[j][0]+=k*lo;row[j][1]+=k*hi
            m+=1;n*=p
    kernels=[[[iv(2*c) for c in shape(s,k,h)] for s in range(18)] for k in range(15)]
    out={}
    for d in ds:
        R=[]
        for kernel in kernels:
            q=Z
            for s,coeff in enumerate(kernel):
                q=sub(q,dot(coeff,moments[d][s]))
            R.append(q)
        out[d]=R
    return top,number,out

def sector(lags,parity):
    # Reflection about the middle of nodes -7,...,+7. Integer congruences
    # with basis e_i +/- e_-i, and e_0 in the even sector.
    a=0 if parity==1 else 1
    nodes=range(a,8);M=[]
    for i in nodes:
        row=[]
        for j in nodes:
            if not i and not j:v=lags[0]
            elif not i or not j:v=scale(lags[i+j],2)
            else:v=scale(add(lags[abs(i-j)],scale(lags[i+j],parity)),2)
            row.append(v)
        M.append(row)
    return M

def pd_int(mat):
    a=[list(r) for r in mat];d=1
    for k in range(len(a)):
        q=a[k][k]
        if q<=0:return False
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                x=q*a[i][j]-a[i][k]*a[j][k]
                a[i][j]=a[j][i]=x//d
        d=q
    return True

def definite(lags,parities):
    status=True
    for p in parities:
        m=sector(lags,p)
        mid=[[(a+b)//2 for a,b in rr] for rr in m]
        err=[sum(max(c-a,b-c) for (a,b),c in zip(rr,rs)) for rr,rs in zip(m,mid)]
        def side(sign):
            return [[v+(sign*err[i] if j==i else 0) for j,v in enumerate(row)] for i,row in enumerate(mid)]
        if not pd_int(side(-1)):
            if not pd_int(side(1)):return False
            status=None
    return status
def comb_lag(a,b,factor=1):
    return [add(v,scale(w,factor)) for v,w in zip(a,b)]
def radius(d,r,parities):
    status=definite(d,parities)
    if status is None:raise ArithmeticError('reference metric definiteness unresolved')
    if status is False:return None
    def fits(k):
        q=[scale(y,F(k,4096)) for y in d]
        checks=[definite(comb_lag(q,r,s),parities) for s in (1,-1)]
        if False in checks:return False
        if None in checks:raise ArithmeticError('inconclusive spectral pincer')
        return True
    lo,hi=0,4096
    while not fits(hi):hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if fits(m):hi=m
        else:lo=m
    return [lo,hi]

def boost_threshold(diag, r, bump, preserve):
    # Minimum nonnegative multiplier of the prescribed gamma-tail Fejer
    # bump. This prices any wider-band success in units fixed before use.
    def succeeds(k):
        D=comb_lag(diag,bump,F(k,1024))
        checks=[definite(comb_lag(comb_lag(diag,r,-1),bump,F(2*k,1024)),(1,-1))] if preserve else [
            definite(comb_lag(D,r,z),(1,-1)) for z in (-1,1)]
        if False in checks:return False
        if None in checks:raise ArithmeticError('ambiguous multiplier threshold')
        return True
    if succeeds(0):return [0,0]
    lo,hi=0,1024
    while not succeeds(hi):hi*=2
    while hi-lo>1:
        m=(lo+hi)//2
        if succeeds(m):hi=m
        else:lo=m
    return [lo,hi]

def run():
    c=constants();rows=[]
    for h in HS:
        arch,tri,g=arch_and_triangle(h);top,count,prime=prime_lags(h,DS)
        for d in DS:
            diag=comb_lag(arch,[times(add(c,ln(iv(d))),z) for z in g])
            r=prime[d];w=comb_lag(diag,r)
            bump=[times(kappa(iv(h)),k) for k in tri]
            kor=comb_lag(diag,bump);res=comb_lag(r,bump,-1)
            row=dict(D=d,h=str(h),max_target=top,prime_bank_max=top,prime_powers=count,full_carrier=True,prefix_cap_used=False,
                     full_Weil_PD=definite(w,(1,-1)),bare_complement_PD=definite(comb_lag(diag,r,-1),(1,-1)),
                     bare_even=radius(diag,r,(1,)),bare_odd=radius(diag,r,(-1,)),
                     fejer_same_R=radius(kor,r,(1,-1)),fejer_preserve_W=radius(kor,res,(1,-1)))
            assert row['full_Weil_PD'] is True
            row['keep_R_strict_unit']=definite(comb_lag(kor,r),(1,-1)) and definite(comb_lag(kor,r,-1),(1,-1))
            row['keep_W_strict_unit']=definite(comb_lag(kor,res,-1),(1,-1))
            row['least_gamma_tail_multiples_keep_R']=boost_threshold(diag,r,bump,False)
            row['least_gamma_tail_multiples_keep_W']=boost_threshold(diag,r,bump,True)
            double_kor=comb_lag(kor,bump)
            row['fejer_2_preserve_W']=radius(double_kor,comb_lag(res,bump,-1),(1,-1))
            row['fejer_4_same_R']=radius(comb_lag(diag,bump,4),r,(1,-1))
            rows.append(row)
    return dict(denominator=4096,multiplier_denominator=1024,full_carrier=True,prefix_cap_used=False,rows=rows)
