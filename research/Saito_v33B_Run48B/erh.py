"""Directed principal-integral replay. Ordinary coefficient O=1*sq P.
Finite-point certification only. Cauchy derivative bounds use radius 1/2.
"""
from directed import I,Q,OPS,ZERO,ONE,isum,pi,exp_pos,exp_neg,factorial,ceil
from common import bank,fact,root,prod
DS=(656755,991027,1333963,2055307,2127283,2215987,3016843,3247003)

def chi(D,p):
    if p==2:return -1 if D%8 in (3,5) else 1
    if D%p==0:return 0
    a=pow((-D)%p,(p-1)//2,p)
    assert a in (1,p-1)
    return 1 if a==1 else -1

def classnum(D):
    assert D%4==3
    h=0
    for a in range(1,root(D//3)+1):
        for b in range(-a,a+1):
            if (b*b+D)%(4*a):continue
            c=(b*b+D)//(4*a)
            if c<a or (abs(b)==a or c==a) and b<0:continue
            # squarefree discriminant => primitive form.
            h+=1
    return h

def coeffs(D,U,ps):
    O=[0]*(U+1);P=O.copy();O[1]=P[1]=1
    for n in range(2,U+1):
        f=fact(n,ps);oo=pp=1
        for p,e in f.items():
            ch=chi(D,p)
            oo*=sum(ch**j for j in range(e+1))
            pp*=1+ch if e==1 else ch**(e-1)+ch**e
        O[n]=oo;P[n]=pp;assert 0<=pp<=oo<=n
    sq=[0]*(U+1)
    for d in range(1,root(U)+1):
        for m in range(1,U//(d*d)+1):sq[d*d*m]+=P[m]
    assert sq==O
    # Coefficientwise exact finite Abel identity. A_n-A_(n-1)=O_n.
    acc=0;A=[0]
    for n in range(1,U+1):acc+=O[n];A.append(acc)
    assert [A[n]-A[n-1] for n in range(1,U+1)]==O[1:]
    # At z=1/2, multiply through by 2^U. Boundary term A_U must remain.
    assert sum(O[n] << (U-n) for n in range(1,U+1)) == A[U]+sum(A[m] << (U-m-1) for m in range(1,U))
    return O,P

def poly_pair(z,O,P,N):
    # Shared exponential power, clipped using a certified positive tail.
    # Horner on sparse signed-character-derived O/P (nonnegative here).
    zo,zp=0,0;yo,yp=0,0
    zl,zh=z.l,z.h
    for n in range(N,0,-1):
        zo=(zo+O[n]*Q)*zl//Q;yo=ceil((yo+O[n]*Q)*zh,Q)
        zp=(zp+P[n]*Q)*zl//Q;yp=ceil((yp+P[n]*Q)*zh,Q)
    return I(zo,yo),I(zp,yp)

def sum_tail(z,N):
    # sum_{n>N} n z^n <= (N+1) z^(N+1)/(1-z)^2
    return z.pow(N+1).scale(N+1)/(ONE-z).pow(2)

def run_one(D,ps,PI):
    f=fact(D,ps);assert all(e==1 for e in f.values()) and D%8==3
    h=classnum(D);c=PI.scale(2)/I.rat(D).sqroot();U=ceil(40*Q,c.l)
    L1=PI.scale(h)/I.rat(D).sqroot()
    e=exp_pos(ONE)
    rhs1=PI.sqroot().scale(9,2)/(e*L1*c.sqroot())
    rhs2=(PI.sqroot().scale(9,2)*((I.rat(2)/e).pow(2)))/(L1*c*c.sqroot())
    K=0
    while 2**(2*K+1)*Q<=rhs1.h and 4**(2*K+1)*Q<=rhs2.h:K+=1
    KS=(0,2,4,6)
    # Verify the conductor-dependent threshold is not on an interval ambiguity.
    def threshold(lo1,lo2):
        k=0
        while 2**(2*k+1)*Q<=lo1 and 4**(2*k+1)*Q<=lo2:k+=1
        return k
    assert K==threshold(rhs1.l,rhs2.l)
    O,P=coeffs(D,U,ps); nodes={}; work=0
    Ao=[0];Ap=[0]
    for a,b in zip(O[1:],P[1:]):Ao.append(Ao[-1]+a);Ap.append(Ap[-1]+b)
    abel_checks=0
    # For t in [0,8], evaluate node using integer ticks. The cofactor clip varies with t
    # but omitted finite coefficients are bounded by a separate geometric tail.
    def node(j):
        nonlocal work,abel_checks
        if j in nodes:return nodes[j]
        t=I.rat(j,64);et=exp_pos(t);a=c*et;z=exp_neg(a)
        N=min(U,ceil(40*Q,a.l))
        # Load-bearing finite Abel boundary and weighted prefix.
        so,sp=poly_pair(z,Ao,Ap,N-1);end=z.pow(N)
        o=end.scale(Ao[N])+(ONE-z)*so;p=end.scale(Ap[N])+(ONE-z)*sp;work+=N
        if j in (0,64,512):
            oo,pp=poly_pair(z,O,P,N)
            assert max(o.l,oo.l)<=min(o.h,oo.h) and max(p.l,pp.l)<=min(p.h,pp.h)
            abel_checks+=2;work+=N
        tail=sum_tail(z,N) if N<U else ZERO
        o=I(o.l,o.h+tail.h);p=I(p.l,p.h+tail.h)
        fac=exp_pos(t.scale(1,2)).scale(2)
        nodes[j]=(o*fac,p*fac,t)
        return nodes[j]
    vals={k:[ZERO,ZERO,0] for k in KS}
    # Width 1/16, Boole step 1/64. Bound all derivatives of degree six via Cauchy's estimate.
    # Re(exp(z))>=exp(l-1/2)*cos(1/2)>=exp(l)/2*7/8, so weaker 7/16 safe.
    for j in range(0,8*64,4):
        ns=[node(j+i) for i in range(5)]
        l=I.rat(j,64);r=I.rat(j+4,64)
        zc=exp_neg((c*exp_pos(l)).scale(7,16))
        sm=zc/(ONE-zc).pow(2)
        common=exp_pos((r+I.rat(1,2)).scale(1,2))*sm
        # |f^6| <= 6!*2^6*2 * (r+1/2)^k/k! * exp((r+1/2)/2) * sum n zc^n.
        for k in KS:
            for arm in (0,1):
                panel=isum((n[arm]*n[2].pow(k)).scale(w,factorial(k)) for n,w in zip(ns,(7,32,12,32,7))).scale(2,64*45)
                vals[k][arm]=vals[k][arm]+panel
            M6=(common*(r+I.rat(1,2)).pow(k)).scale(720*64*2,factorial(k))
            err=M6.scale(8,945*64**7)
            vals[k][2]+=err.h
    # Total n-tail over [0,infty), using exp(t)>=1+t and n>=U+1.
    z0=exp_neg(c); nt=sum_tail(z0,U).scale(2);decay=c.scale(U+1)-I.rat(1,2)
    # t-tail after t=8; use exp(8+y)>=exp(8)*(1+y), and n>=1.
    a8=c*exp_pos(I.rat(8));z8=exp_neg(a8);base8=(z8/(ONE-z8).pow(2))*exp_pos(I.rat(4)).scale(2)
    dec8=a8-I.rat(1,2);assert decay.l>0 and dec8.l>0
    rows=[];pxlead=I.rat(6)/PI.pow(2)
    for k in KS:
        o,p,err=vals[k]
        n_tail=nt/decay.pow(k+1)
        t_tail=base8*isum(I.rat(8**(k-j),factorial(k-j))/dec8.pow(j+1) for j in range(k+1))
        def margin(v,lead):return (lead-I(max(0,v.l-err),v.h+err+n_tail.h+t_tail.h)).pair()
        lead=I.rat(2**(k+1)*h)
        rows.append({'k':k,'ordinary_margin_ticks':margin(o,lead),'primeEX_margin_ticks':margin(p,lead*pxlead),'finite_quadrature_error_ticks':err,'n_tail_upper_ticks':n_tail.h,'t_tail_upper_ticks':t_tail.h})
    first_non=next(p for p in ps if chi(D,p)!=-1);first_split=next(p for p in ps if chi(D,p)==1)
    # Finite principal margins, NOT all-k clearance or global zero-free theorem.
    return {'D':D,'factors':f,'class_number':h,'first_noninert':first_non,'first_split':first_split,'inert_through_31':first_non>31,'c_ticks':c.pair(),'U':U,'nodes':len(nodes),'horner_cofactor_steps':work,'square_absorber_identity':True,'coefficientwise_abel_identity':True,'direct_horner_overlap_checks':abel_checks,'rows':rows,'ordinary_positive_all_tested_k':all(r['ordinary_margin_ticks'][0]>0 for r in rows),'K':K,'delta1_RHS_ticks':rhs1.pair(),'delta2_RHS_ticks':rhs2.pair(),'finite_point_gate_arithmetic':all(r['ordinary_margin_ticks'][0]>0 for r in rows if r['k']<=2*K),'positive_L1_ticks':L1.pair()}

def run(ps):
    PI=pi();assert 3*Q<PI.l<PI.h<4*Q
    rows=[run_one(D,ps,PI) for D in DS]
    return {'tick_den':Q,'pi_ticks':PI.pair(),'conductors':rows,'all_8_ordinary_k0_to_k6_positive':all(r['ordinary_positive_all_tested_k'] for r in rows),'all_eight_finite_point_gate_arithmetic':all(r['finite_point_gate_arithmetic'] for r in rows),'all_D_uniform_symbolic_bound_closed':False,'unweighted_substitutions':0,'scope':'Principal integral finite point at v=1, even k=0,2,4,6 (no claim past sampled depths). Ordinary and PrimeEX separately. No full ERH conclusion.'}

def log_integer(n):
    # Directed atanh expansion for log2 and mantissa log, 48 terms; exact tail.
    def series(y):
        a=y*y;t=y;s=ZERO
        for i in range(48):s=s+t.scale(2,2*i+1);t=t*a
        tail=(t.scale(2,97))/(ONE-a)
        return I(s.l,s.h+tail.h)
    b=n.bit_length()-1;y=I.rat(n-(1<<b),n+(1<<b))
    return series(I.rat(1,3)).scale(b)+series(y)

def depth_summary(rows):
    out=[]
    for r in rows:
        rec=next((x['k'] for i,x in enumerate(r['rows']) if all(y['primeEX_margin_ticks'][0]>0 for y in r['rows'][i:])),None)
        lg=log_integer(r['D']);assert rec is not None
        out.append({'D':r['D'],'h':r['class_number'],'K':r['K'],'recovery_even_k_tested':rec,'log_D_ticks':lg.pair(),'K_over_logD_ticks':(I.rat(r['K'])/lg).pair(),'recovery_over_logD_ticks':(I.rat(rec)/lg).pair(),'K_over_h':[r['K'],r['class_number']],'recovery_over_h':[rec,r['class_number']]})
    return out
