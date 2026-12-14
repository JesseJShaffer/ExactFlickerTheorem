"""Directed, aggregate conductor-signed principal integral.
All local factors use chi_D(p). The n and t tails are separate enclosures.
After sqrt(c*n)/sqrt(n) cancellation the entire debit is 2/k! times
integral t^k exp(t/2) P(exp(-c exp(t))) dt, c=2*pi/sqrt(D).
"""
from core import *
import sys
from collections import Counter
sys.path.insert(0,str(ROOT/'inputs'))
import peer_w3 as w
S=w.TICK_ONE
add=w.iv_add;sub=w.iv_sub;mul=w.iv_mul_nn;div=w.iv_div_pos;rat=w.iv_rat;power=w.iv_pow_nn

def pt(n):return (n*S,n*S)
def sc(x,n,d=1):
    assert n>=0 and d>0
    return (x[0]*n//d,ceildiv(x[1]*n,d))
def expneg(x):return w.exp_neg_ticks(x)
def exp(x):
    if x[0]>=0:return w.exp_pos_ticks(x)
    if x[1]<=0:return expneg((-x[1],-x[0]))
    return (expneg((-x[0],-x[0]))[0],w.exp_pos_ticks((x[1],x[1]))[1])

def chiD(D,p):
    if p==2:return 0 if D%2==0 else 1 if (-D)%8 in (1,7) else -1
    r=ipowmod((-D)%p,(p-1)//2,p);assert r in (0,1,p-1)
    return 0 if r==0 else 1 if r==1 else -1

def coeffs(D,U,bank):
    px=[0]*(U+1);ordc=px.copy();gpf=px.copy();px[1]=ordc[1]=gpf[1]=1
    chars={p:chiD(D,p) for p in bank if p<=U}
    for p,ch in chars.items():
        pe=p;e=1;ov=1+ch
        while pe<=U:
            pv=1+ch if e==1 else 2 if ch==1 else 0
            if e>1:ov+=ipow(ch,e)
            for m in range(1,U//pe+1):
                if not 0<gpf[m]<p:continue
                n=pe*m;assert gpf[n]==0
                t,r=qrmul(24,grid(24,pe),grid(24,m));assert 24*t+r==n
                assert depth(p,n)==e and proper(p,n)==(n>=p*p)
                px[n]=px[m]*pv;ordc[n]=ordc[m]*ov;gpf[n]=p
            pe*=p;e+=1
    assert all(gpf[1:]) and all(0<=px[n]<=ordc[n] for n in range(1,U+1))
    rec=[0]*(U+1)
    for d in range(1,root(U)+1):
        for m in range(1,U//(d*d)+1):rec[m*d*d]+=px[m]
    assert rec==ordc
    return px,ordc,chars

def hclass(D):
    h=0
    for a in range(1,root(D//3)+1):
        # D=3 mod4 -> odd b only.
        for b in range(-a+(1-a)%2,a+1,2):
            if (b*b+D)%(4*a):continue
            c=(b*b+D)//(4*a)
            if c<a or ((abs(b)==a or a==c) and b<0):continue
            h+=1
    return h

def sparse(cs):
    arr=[(n,v) for n,v in enumerate(cs) if v]
    out=[];last=0
    for n,v in arr:out.append((n-last,v));last=n
    return tuple(out)

def eval_poly(z,sp):
    # Positive sparse Horner in descending degrees. Every multiplication is
    # an outward tick product; no float or target primality evaluation.
    val=(0,0);cache={0:pt(1),1:z}
    for d,v in reversed(sp):
        if d not in cache:cache[d]=power(z,d)
        val=mul(add(val,pt(v)),cache[d])
    return val

def principal(D,h,px,oc):
    sd=w.iv_sqrt(pt(D));pref=mul(w.SQRT_2_IV,w.iv_sqrt(sd));c=div(sc(w.PI_IV,2),sd)
    T=10;U=len(px)-1;P=[sparse(px),sparse(oc)]
    # Use a common node grid for both coefficients and all k. Cache dyadic
    # nodes through refinement. All panels use Cauchy radius 1/2.
    from fractions import Fraction as F
    ks=(0,2,4);facts=(1,2,24);nodecache={};boundcache={};count=0
    def values(t):
        if t in nodecache:return nodecache[t]
        ti=rat(t.numerator,t.denominator);z=expneg(mul(c,exp(ti)));half=exp(sc(ti,1,2));pvals=[eval_poly(z,sp) for sp in P]
        out=[[mul(mul(half,power(ti,k)),p) for k in ks] for p in pvals];nodecache[t]=out;return out
    def bound(a,b):
        # |Im z|<=1/2, cos(Im z)>=7/8; Re z>=a-1/2.
        key=(a,b)
        if key in boundcache:return boundcache[key]
        l=a-F(1,2);u=b+F(1,2);lt=rat(l.numerator,l.denominator);ut=rat(u.numerator,u.denominator)
        zz=expneg(sc(mul(c,exp(lt)),7,8));half=exp(sc(ut,1,2));pval=eval_poly(zz,P[1])
        base=mul(half,pval);out=[mul(base,power(ut,k))[1] for k in ks];boundcache[key]=out;return out
    acc=[[[0,0] for k in ks] for z in P];rems=[0]*3;panels=[]
    def panel(a,b):
        hstep=(b-a)/4;M=bound(a,b)
        R=[ceildiv(8*720*64*m*ipow(hstep.numerator,7),945*ipow(hstep.denominator,7)) for m in M]
        # Per-panel error budget on *scaled debit*: at most 1/20000
        # per unit t for each k. Adaptive Cauchy envelope, not a magic
        # agreement tolerance: the certified error is always included.
        budget=ceildiv(S*(b-a).numerator,20000*(b-a).denominator)
        if max(ceildiv(2*r,f) for r,f in zip(R,facts))>budget and b-a>F(1,1024):
            m=(a+b)/2;panel(a,m);panel(m,b);return
        ws=(7,32,12,32,7);vs=[values(a+j*hstep) for j in range(5)]
        for i in range(2):
            for j in range(3):
                lo=sum(wt*v[i][j][0] for wt,v in zip(ws,vs));hi=sum(wt*v[i][j][1] for wt,v in zip(ws,vs));box=sc((lo,hi),2*hstep.numerator,45*hstep.denominator)
                acc[i][j][0]+=box[0];acc[i][j][1]+=box[1]
        for j in range(3):rems[j]+=R[j]
        panels.append([a.numerator,a.denominator,b.numerator,b.denominator,R])
    for i in range(20):panel(F(i,2),F(i+1,2))
    last=values(F(T));cet=mul(c,exp(pt(T)))[0]
    # Infinite n tail. erfc(sqrt(y))<=exp(-y), repeated-integral bound
    # exp(-y)/y^k, c_n <= 2 sqrt(n); geometric series over n>U.
    ncut=(U+1)*c[0];eg=expneg((ncut,ncut))[1];ec=expneg((c[0],c[0]))[1]
    geom=ceildiv(2*eg*S,S-ec);nT=[]
    for k in ks:
        powlo=power((ncut,ncut),k)[0];assert powlo>0
        nT.append(mul(pref,(0,ceildiv(geom*S,powlo)))[1])
    out=[]
    for i in range(2):
        lead0=pt(2*h) if i else mul(pt(2*h),w.INV_ZETA2_IV)
        rows=[]
        for j,k in enumerate(ks):
            rate=cet-ceildiv(k*S,T)-S//2;assert rate>0
            tt=ceildiv(last[i][j][1]*S,rate)
            debit=sc((max(0,acc[i][j][0]-rems[j]),acc[i][j][1]+rems[j]+tt),2,facts[j]);debit=(debit[0],debit[1]+nT[j]);lead=sc(lead0,1<<k);margin=sub(lead,debit)
            rows.append({'k':k,'lead_ticks':lead,'debit_ticks':debit,'margin_ticks':margin,'width_ticks':margin[1]-margin[0],'positive':margin[0]>0,'negative':margin[1]<0,'boole_remainder_ticks':ceildiv(2*rems[j],facts[j]),'t_tail_ticks':ceildiv(2*tt,facts[j]),'n_tail_ticks':nT[j]})
        out.append(rows)
    return {'D':D,'h':h,'c_ticks':c,'scale':S,'px':out[0],'ordinary':out[1],'panels':len(panels),'node_evaluations':len(nodecache),'bound_evaluations':len(boundcache),'max_panel_width_den':max(max(p[1],p[3]) for p in panels),'panel_receipts':panels,'cofactor_U':U,'primeEX_terms':len(P[0]),'ordinary_terms':len(P[1])}

def main():
    out=[];bank=prime_bank(30000);checks=0
    for D in PLAN['erh_D']:
        fs=factor(D,bank);assert D%4==3 and all(e==1 for _,e in fs)
        inert=all(chiD(D,p)==-1 for p in bank if p<=31);h=hclass(D);assert h>0
        if D in (2127283,2215987):assert inert
        # Cut based on c*(U+1)>=32; 40 chosen to make the n-tail negligible.
        sd=w.iv_sqrt(pt(D));c=div(sc(w.PI_IV,2),sd);U=ceildiv(40*S,c[0]);px,oc,chars=coeffs(D,U,bank);checks+=U
        row=principal(D,h,px,oc);row['factors']=fs;row['first_split']=next(p for p,v in chars.items() if v==1);row['inert_through31']=inert;row['signed_char_counts']=dict(Counter(chars.values()));out.append(row)
        print('ERH',D,h,row['panels'],[(z['k'],z['margin_ticks'],z['width_ticks']) for z in row['px']],flush=True)
    save('erh',{'rows':out,'coefficient_identity_checks':checks,'scope':'finite v=1 repeated log integral; exact conductor-local coefficients; adaptive Boole remainder + separate n and t tails; no strip-uniform result'})
if __name__=='__main__':main()
