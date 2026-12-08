"""Explicit Cauchy-sixth-derivative Boole remainder on Lane B1 pole/prime probes.
Finite contours only. No fixed numerical tolerance. Directed node intervals
come from frozen R44 primitives; derivative/tail envelopes below are new.
"""
from spectral30 import *

@lru_cache(maxsize=None)
def cos_sin_cached(iv):return w.tp_cos_sin_any_hi(iv)
@lru_cache(maxsize=None)
def mellin_cached(n,c,t):return w.eval_bl_mellin_phi_over_pi(n,c,t)

def tick(f):
    f=Fraction(f);return f.numerator*S//f.denominator,ceildiv(f.numerator*S,f.denominator)
def upper(iv):return Fraction(iv[1],S)
def expup(f):return upper(w.tp_exp_any_hi(tick(f),S))
def qbound(n,z2):return 1 if n==1 else 1+z2 if n==2 else (3+z2*z2)/2

def remainder(sig,n,T,N,prime_sup=None):
    # Boole panel error: (8/945) h^7 sup |f^(6)|.
    # On complex t-discs radius rho=1/4 or 1, Cauchy gives 6! M/rho^6.
    # All tested sigmas are at distance >=3/8 from both poles.
    c=abs(sig-Fraction(1,2));rho=Fraction(1,4) if prime_sup is None else Fraction(1);h=Fraction(T,N);su=Fraction(0)
    for j in range(0,N,4):
        l=j*h;u=(j+4)*h;z2=(c+rho)**2+(u+rho)**2
        env=expup(((c+rho)**2-max(0,l-rho)**2)/2)
        amp=(1/max(abs(sig-1)-rho,l-rho)+1/max(abs(sig)-rho,l-rho)) if prime_sup is None else prime_sup
        su+=qbound(n,z2)*env*amp
    return upper(tick(Fraction(8,945)*h**7*720/rho**6*su))

def tail(sig,n,T,prime_sup=None):
    c=abs(sig-Fraction(1,2));T=Fraction(T);g=expup((c*c-T*T)/2)
    m0=1/T;m2=T+m0;m4=T**3+3*T+3*m0
    v=m0 if n==1 else (1+c*c)*m0+m2 if n==2 else ((3+c**4)*m0+2*c*c*m2+m4)/2
    return upper(tick(g*v*(2/T if prime_sup is None else prime_sup)))

def integrate(sig,n,T,N,rows=None):
    c=tick(sig-Fraction(1,2));ws=w.boole_weights(N);acc=(0,0);sig0=tick(sig);sig1=tick(sig-1)
    if rows is not None:
        weights=[mul(lp,w.tp_exp_any_hi(sc(y,-sig.numerator,sig.denominator),S)) for _,_,_,lp,y,_ in rows]
        sup=sum((upper(v) for v in weights),Fraction(0));prime_sup=2*sup
        # Complex disc: |exp(-i z log m)| <= m^rho; use rho=1, hence factor B.
        B=max(r[0] for r in rows);amp=prime_sup*B
    else:prime_sup=amp=None
    for j,v in enumerate(ws):
        t=tick(Fraction(j*T,N));t2=mul(t,t);re,im=mellin_cached(n,c,t)
        if rows is None:
            d0=add(mul(sig0,sig0),t2);d1=add(mul(sig1,sig1),t2)
            mr=add(div(sig0,d0),div(sig1,d1));mi=w.tp_neg(add(div(t,d0),div(t,d1)))
            val=sub(mul(mr,re),mul(mi,im))
        else:
            mr=mi=(0,0)
            for row,wt in zip(rows,weights):
                co,si=cos_sin_cached(mul(row[4],t));mr=add(mr,mul(wt,co));mi=sub(mi,mul(wt,si))
            val=sc(sub(mul(mr,re),mul(mi,im)),-2)
        acc=add(acc,sc(val,v))
    z=sc(acc,2*T,45*N);r=remainder(sig,n,T,N,amp);b=tail(sig,n,T,prime_sup)
    rt=tick(r)[1];bt=tick(b)[1]
    return {'sigma':rat(sig),'n':n,'T':T,'subdivisions':N,'node_box':z,'derivative_remainder_ticks':rt,'vertical_tail_ticks':bt,'finite_integral_box':[z[0]-rt,z[1]+rt],'infinite_integral_box':[z[0]-rt-bt,z[1]+rt+bt]}

def direct(rows,n):
    g0=w.tp_sqrt_pincer(sc(w.PI_HI,1,2),S);tot=(0,0)
    for _,_,_,lp,y,wt in rows:
        y2=mul(y,y);f=mul(mul(g0,exneg(sc(y2,1,2))),w.eval_assoc_laguerre_1_hi(n-1,y2));tot=add(tot,sc(mul(wt,f),-2))
    return tot

def main():
    rows=[];comparisons=0
    for n in (1,2,3):
        for sig,T in [(Fraction(2),4),(Fraction(-1),4),(Fraction(2),6),(Fraction(-1),6),(Fraction(2),8),(Fraction(-1),8)]+[(Fraction(1,2)+sg*Fraction(1,d),8) for d in (8,16,32) for sg in (-1,1)]:
            r=integrate(sig,n,T,32*T);res=w.eval_bl_mellin_at_half(n);truth=res if sig>1 else w.tp_neg(res) if sig<0 else (0,0)
            b=r['infinite_integral_box'];r['residue_box']=truth;r['overlap']=max(b[0],truth[0])<=min(b[1],truth[1]);assert r['overlap'];comparisons+=1;rows.append(r)
    tab=w.build_prime_power_table(prime_bank(720),720);pr=[]
    for B in (60,720):
        P=[r for r in tab if r[0]<B]
        for sig in (Fraction(2),Fraction(5,8),Fraction(3,8)):
            for n in (1,2,3):
                r=integrate(sig,n,8,256,P);truth=direct(P,n);b=r['infinite_integral_box'];r['B']=B;r['Fourier_box']=truth;r['overlap']=max(b[0],truth[0])<=min(b[1],truth[1]);assert r['overlap'];comparisons+=1;pr.append(r)
    save('contour',{'pole_rows':rows,'prime_rows':pr,'comparisons':comparisons,'tick_scale':S,'scope':'Cauchy radii 1/4 (poles), 1 (prime sums) + composite Boole sixth derivative remainder and Gaussian polynomial tail; overlap of independently enclosed values, not a uniform contour theorem'})
    print('CONTOUR',len(rows),len(pr),max(r['derivative_remainder_ticks'] for r in rows),max(r['derivative_remainder_ticks'] for r in pr),flush=True)
if __name__=='__main__':main()
