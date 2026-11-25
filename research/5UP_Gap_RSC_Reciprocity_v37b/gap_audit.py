#!/usr/bin/env python3
"""Gap guard on real prime-anchor frames; separate finite one-sided gap certificate
from PA-PA outcome. No modeled first-incidence forecasts used as bounds."""
from v37 import *

def native_segment(l,h,P):
    a=np.ones(h-l+1,bool)
    for p in P:
        if p*p>h:break
        start=max(p*p,((l+p-1)//p)*p)
        if start<=h:a[start-l::p]=False
    a[:max(0,2-l)]=False
    return a

def rq_certificate(P,lo,hi,z):
    # Same raw budget as MaxPrimeGapGenerator on odd RQ. Native pulses.
    S=[n for n in range(lo|1,hi+1,2) if n>=2 and not any(p*p<=n and pulse(n,p) for p in P if 3<=p<=z)]
    T=sum(sum(p*p<=n and pulse(n,p) for n in S) for p in P if z<p<=math.isqrt(hi))
    return len(S),T,max(0,len(S)-T)

def main():
    H=math.factorial(12);P=seed(math.isqrt(H+10000)+1);bits=native_bits(20000,P);rows=[];seams=[];stats=Counter();controls=[('12fact',H,H+4320,math.factorial(11)//4,10000),('7fact_binding',25316042-120,25316042+120,720,600),('7fact_promoted',25316042-120,25316042+120,5040,4920)]
    for name,L,U,W,cap in controls:
        l=L-22000;h=U+1440;live=native_segment(l,h,P);pr=np.flatnonzero(live)+l;anchors=[(int(p),int(q)) for p,q in zip(pr,pr[1:]) if p+3<=U and q+1>=L]
        for p,q in anchors:
            g=q-p;z=root(p+720,3);G=None
            # Before reading the measured next gap in a prospective application,
            # test one-sided RQ budget with prescribed width ladder.
            for width in (120,240,360,720,1440):
                n,t,f=rq_certificate(P,p+1,p+width,z)
                if f:G=width;break
            assert G is not None and g<=G
            # W_adapt must exceed 3G to leave an interior wider than G
            # after the two actual gap trims. Round up to factorial quantum.
            Wg=120
            for k in range(6,14):
                if Wg>3*G:break
                Wg=math.factorial(k)
            assert Wg>3*G and Wg-2*g>g
            hh=p+1;odd=np.arange(g|1,min(W-g,cap),2);odd2=np.arange(g|1,min(Wg-g,20000),2)
            # strict A.7 clip, W is original nominal; Wg gap-only policy.
            for E in range(p+3,q+2,2):
                if not L<=E<=U or E%2:continue
                assert np.all((odd>=g)&(odd+g<W)&(E-odd<=p)&(odd<=E//2))
                assert np.all((odd2>=g)&(odd2+g<Wg)&(E-odd2<=p)&(odd2<=E//2))
                def count(A):
                    u=bits[A];v=live[E-A-l];w=int((u&v).sum());cc=int((~u&~v).sum());assert w==int(u.sum()+v.sum())-len(A)+cc
                    return w,int(u.sum()),int(v.sum()),cc
                w,pl,pu,cc=count(odd);wg,*_=count(odd2);s=(E-p-3)//2;j=(p-(E-odd))//2;assert np.all(j>=0) and np.all(3+2*(s+j)==odd)
                rows.append(dict(case=name,E=E,family=f'E{E%12:02}',P=p,Q=q,gap=g,shift=s,cert_gap_upper=G,head=z,RQ=n,TQ=t,RQ_floor=f,W=W,actual_clip_span=max(0,min(W-g,cap)-g),gap_sized_W=Wg,gap_sized_span=max(0,min(Wg-g,20000)-g),slots=len(odd),P_low=pl,P_up=pu,miss=pl-w,CC=cc,W_actual=w,gap_sized_actual=wg));stats['target_checks']+=1
            seams.append(dict(case=name,P=p,Q=q,gap=g,cert_gap_upper=G,RQ=n,TQ=t,floor=f,chosen_W=Wg,actual_shift_max=g//2-1));stats['gap_checks']+=1
        print(name,len(anchors),flush=True)
    write('gap_frames.csv',seams);write('gap_targets.csv',rows)
    out=[]
    for name,*_ in controls:
        rr=[x for x in rows if x['case']==name];out.append(dict(case=name,targets=len(rr),max_gap=max(x['gap'] for x in rr),max_cert_gap=max(x['cert_gap_upper'] for x in rr),original_holes=sum(x['W_actual']==0 for x in rr),gap_sized_holes=sum(x['gap_sized_actual']==0 for x in rr),min_original=min(x['W_actual'] for x in rr),min_gap_sized=min(x['gap_sized_actual'] for x in rr),original_span_gt_gap=sum(x['actual_clip_span']>x['gap'] for x in rr)))
    write('gap_summary.csv',out);print(out,stats)
if __name__=='__main__':main()
