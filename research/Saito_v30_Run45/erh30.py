"""Conductor-signed quotient-first square-absorber debit (41-M2a).
All discrete and analytic arithmetic is integer/rational directed ticks.
The frozen R44 integral engine is reused with an independent interval-safe
small-erfc implementation. No unweighted valuation parity substitution.
"""
from native import *
import sys
sys.path.insert(0,str(ROOT/'inputs'))
import peer_w3 as w
S=w.TICK_ONE

def prod(xs):
    v=1
    for x in xs:v*=x
    return v

def chiD(D,p):
    if p==2:return 0 if D%2==0 else 1 if (-D)%8 in (1,7) else -1
    r=pow((-D)%p,(p-1)//2,p);assert r in (0,1,p-1)
    return 0 if r==0 else 1 if r==1 else -1

def coeffs(D,U,bank):
    # Independent ordered-prime local factor recurrence. No target oracle.
    px=[0]*(U+1);ordc=px.copy();gpf=px.copy();px[1]=ordc[1]=gpf[1]=1
    chars={p:chiD(D,p) for p in bank if p<=U}
    for p,ch in chars.items():
        pe=p;e=1;ov=1+ch
        while pe<=U:
            pv=1+ch if e==1 else 2 if ch==1 else 0
            if e>1:ov+=ch**e
            for m in range(1,U//pe+1):
                if not 0<gpf[m]<p:continue
                n=pe*m;assert gpf[n]==0
                # Carries reconstructed from source/cofactor only.
                t,r=qrmul(24,grid(24,pe),grid(24,m));assert 24*t+r==n
                assert depth(p,n)==e and proper(p,n)==(n>=p*p)
                px[n]=px[m]*pv;ordc[n]=ordc[m]*ov;gpf[n]=p
            pe*=p;e+=1
    assert all(gpf[1:]);assert all(0<=px[n]<=ordc[n] for n in range(1,U+1))
    rec=[0]*(U+1)
    for d in range(1,root(U)+1):
        for m in range(1,U//(d*d)+1):rec[m*d*d]+=px[m]
    assert rec==ordc
    return px,ordc,chars

def hclass(D):
    # Primitive reduced positive forms; squarefree negative fundamental D.
    h=0
    for a in range(1,root(D//3)+1):
        for b in range(-a,a+1):
            if (b*b+D)%(4*a):continue
            c=(b*b+D)//(4*a)
            if c<a or ((abs(b)==a or a==c) and b<0):continue
            h+=1
    return h

def erfc_safe(y,y2,pairs=16):
    # Alternating series on the whole y/y^2 pincer. Each term has its own
    # outward endpoint pair; odd truncation lower, even truncation upper.
    assert 0<=y[0]<=y[1] and 0<=y2[0]<=y2[1]<=2*S
    term=y;l=h=0
    for i in range(2*pairs):
        a,b=term[0]//(2*i+1),ceildiv(term[1],2*i+1)
        if i%2:l-=b;h-=a
        else:l+=a;h+=b
        term=(term[0]*y2[0]//((i+1)*S),ceildiv(term[1]*y2[1],(i+1)*S))
    h+=ceildiv(term[1],4*pairs+1)
    erf=w.iv_mul_nn((max(0,l),max(0,h)),w.iv_div_pos((2*S,2*S),w.SQRT_PI_IV))
    return (max(0,S-erf[1]),min(S,S-erf[0]))

# Explicit override, original peer source remains byte-identical.
w.erfc_small_y_ticks=erfc_safe

def frac_ticks(x):
    return rat(ceildiv(x.numerator*10**18,x.denominator),10**18)

def quotient_bound(D,k,z,ordc,M=99):
    # I_k(y) <= exp(-y)/y^k, via erfc(sqrt(y e^t)) <= exp(-y e^t)
    # and e^t >= 1+t. For p0=z+1, p=p0+j, p^2 >= p0^2+2p0*j.
    sd=w.iv_sqrt((D*S,D*S));pref=w.iv_mul_nn(w.SQRT_2_IV,w.iv_sqrt(sd))
    c=Fraction(w.iv_div_pos((2*w.PI_IV[0],2*w.PI_IV[1]),sd)[0],S)
    F=Fraction(pref[1],S);p0=z+1;a=c*p0*p0;b=2*c*p0;K=a.numerator//a.denominator;assert K>0
    # exp(-a*m) <= 2^(-K*m). Keep 2^-K separate to avoid giant JSON.
    R=Fraction(1,2**min(K,64));total=Fraction(0)
    for m in range(1,M+1):
        # Geometric p-step factor exp(-b*m) <= 1/(1+b*m).
        # O_D(m) is the actual conductor-conditioned divisor sum.
        total+=Fraction(ordc[m],p0*root(m))*R**(m-1)*(1+1/(b*m))/(a*m)**k
    # O_D(m)/sqrt(m) <= 2; remaining m tail, still after exact absorption.
    remainder=Fraction(2,p0)*(1+1/b)*R**M/(1-R)/a**k
    UB=F*(total+remainder)
    # A coarse all-integer-address tail (without the square attachment constraint).
    baseline=2*F*(1+1/c)/a**k
    assert UB<baseline
    return {'z':z,'k':k,'cofactors_exact':M,'first_power':p0*p0,'binary_exponent':-K,'bound_mantissa_upper':frac_ticks(UB),'baseline_mantissa_upper':frac_ticks(baseline),'ratio_upper':frac_ticks(UB/baseline),'sign_interval':['0','+bound'], 'no_tail_prime_queries':True}

def main():
    plan=json.loads((ROOT/'PLAN.json').read_text());bank=prime_bank(30000);out=[];coefchecks=0;clipchecks=0
    for D in plan['erh_D']:
        fs=factor(D,bank);assert D%4==3 and all(e==1 for _,e in fs)
        h=hclass(D);assert h>0
        px,oc,chars=coeffs(D,30000,bank);coefchecks+=len(px)-1
        # Audit the partial absorber kernel against actual factor-depth local factors.
        tails={}
        for z in plan['erh_z']:
            # P_z=partial square removal; equivalently small-square factors
            # stripped, high-square factors retained. Disjoint precursor count.
            az=[0]*len(px);union=[0]*len(px)
            for d in range(2,root(len(px)-1)+1):
                f=factor(d,bank)
                if not any(p>z for p,e in f):continue
                for m in range(1,(len(px)-1)//(d*d)+1):az[d*d*m]+=px[m]
            for p in bank:
                if p<=z:continue
                if p*p>=len(px):break
                for m in range(1,(len(px)-1)//(p*p)+1):union[p*p*m]+=oc[m]
            for n in range(1,len(px)):
                assert 0<=az[n]<=union[n] and px[n]+az[n]<=oc[n];clipchecks+=1
            tails[str(z)]={'finite_exact_residual_coefficient_mass':sum(az),'finite_union_cap':sum(union),'bounds':[quotient_bound(D,k,z,oc) for k in plan['erh_k']]}
        # Finite v=1 signs, using pure-integer directed quadrature, independently
        # generated O and PX coefficients, including the n=1 term.
        ks=plan['erh_k'];pxrows,_=w.eval_iter_erfc_tower_pincer(D,h,px,ks,True,n_quad=32)
        ordrows,_=w.eval_iter_erfc_tower_pincer(D,h,oc,ks,False,n_quad=32)
        r={'D':D,'factors':fs,'h':h,'first_split':next(p for p,v in chars.items() if v==1),'character_counts':dict(Counter(chars.values())), 'px':pxrows,'ordinary':ordrows,'square_tail':tails,'U1e24_z1e11_cofactor_max':10**24//(10**11+1)**2}
        out.append(r);print('ERH',D,h,[(q['k'],q['M_val_pincer']['lo_dec'],q['M_val_pincer']['hi_dec']) for q in pxrows],flush=True)
    save('erh',{'rows':out,'coefficient_identity_checks':coefchecks,'clipped_absorber_checks':clipchecks,'scope':'finite v=1 directed repeated log-integral boundary; signed conductor local coefficients; high-square residual has a positive correction to lead-minus-debit with fixed full PX normalization; no all-D or strip claim'})
if __name__=='__main__':main()
