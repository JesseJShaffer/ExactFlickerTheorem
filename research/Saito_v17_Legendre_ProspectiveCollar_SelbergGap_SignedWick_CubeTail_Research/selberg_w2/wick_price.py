"""Analytic aggregate majorant: a signed rough-survivor minorant prices small heads."""
from exact import *
from majorant import inputs, PRICE
import argparse

def cube_floor(t):
    u=1
    while (2*u)**3<=t:u*=2
    hi=2*u
    while hi-u>1:
        m=(hi+u)//2
        if m**3<=t:u=m
        else:hi=m
    return u

def rough_tree(s,z):
    q=s.Q;sp=list(range(q+1))
    for p in range(2,isqrt(q)+1):
        if sp[p]==p:
            for d in range(p*p,q+1,p):
                if sp[d]==d:sp[d]=p
    ps=primes(q);prev={p:ps[i-1] if i else 1 for i,p in enumerate(ps)}
    allowed=[False]*(q+1);sign=[1]*(q+1);score=[0]*(q+1);use=[False]*(q+1)
    allowed[1]=use[1]=True
    for d in range(2,q+1):
        p=sp[d];t=d//p
        if t%p==0 or not allowed[t] or (t==1 and p>z):continue
        sign[d]=-sign[t]
        if sign[d]>0 and d*prev[p]>q:continue
        allowed[d]=True;score[d]=sign[d]*s.row(d)
    for d in range(q,1,-1):
        if allowed[d] and (sign[d]<0 or score[d]>0):score[d//sp[d]]+=score[d]
    out={1:1}
    for d in range(2,q+1):
        if allowed[d] and use[d//sp[d]] and (sign[d]<0 or score[d]>0):
            use[d]=True;out[d]=sign[d]
    return out
def certificate(n,kind):
    s=Support(n);low,high=inputs(n,kind);z=cube_floor(high)
    law=rough_tree(s,z)
    # Any rough large head has at most two primes, since (z+1)^3>high.
    # As every head prime ≤n its smaller factor must exceed low/n.
    for p in primes(n):
        if p*n>low:law[p]=law.get(p,0)-1
    lei=sum(v*s.row(d) for d,v in law.items())
    for b in (1,2,6,30):
        den,aa,w,M,H=standard(s,b);unit=den**2*S
        c=(ln(high)[0]-ln(n)[1])*PRICE//S
        if lei<=0:c=0
        y={d:c*v for d,v in law.items() if c*v}
        ext=sum(v*s.row(d) for d,v in y.items())
        floor=F(M*(ln(s.l)[0]-ln(high)[1]),unit)+F(ext,PRICE)
        path=ROOT/'selberg_w2'/'certs'/f'N{n}-b{b}-{kind}-wick.json'
        dump(path,{'N':n,'base':b,'collar':kind,'price_unit':str(PRICE),'deficit_dual_ticks':[[j,str(v)] for j,v in sorted(y.items())],'primal':None})
        norm=H/den**2
        row={'N':n,'base':b,'collar':kind,'collar_open_low':low,'collar_closed_high':high,'max_period':s.max_period,'target_label_queries':s.target_label_queries,
             'certificate_file':str(path.relative_to(ROOT)),'B_safe_lower_ticks_2^-66':str(ticks(floor)),'B_safe_over_H_lower_ticks_2^-66':str(ticks(floor/norm)),
             'B_safe_over_H_optimum_upper_ticks_2^-66':None,'status':'certified_signed_tree_dual_only_optimum_open','rough_lower_after_semiprime_subtraction':lei,
             'trivial_M_logU_over_H_reference_ticks':str(ticks(F(M*ln(s.u)[1],S)/H)),'trivial_B_over_H_reference_ticks':str(ticks(F(M*(ln(s.l)[0]-ln(s.u)[1]),S)/H))}
        dump(ROOT/'selberg_w2'/'cells'/f'N{n}-b{b}-{kind}-wick.json',row)
        if kind=='buf1':print(n,b,float(floor/norm),flush=True)
if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('N',type=int,nargs='+');pa.add_argument('--kinds',nargs='+',default=['buf1'])
    args=pa.parse_args()
    for n in args.N:
        for k in args.kinds:certificate(n,k)
