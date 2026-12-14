"""Independent signed-theta Mellin check on critical-line zero contributions."""
from arch import F,S,Z,iv,inv,exp,scale,times,add,sub,constants,jacobi,ceil
from math import factorial,isqrt

def small_trig(x,odd=False):
    # |x| <= 1, with the alternating Taylor remainder.
    assert max(abs(x[0]),abs(x[1]))<=S
    r=iv(0); p=x if odd else iv(1); xx=times(x,x)
    for k in range(15):
        r=add(r,scale(p,F((-1)**k,factorial(2*k+int(odd)))))
        p=times(p,xx)
    e=ceil(max(abs(p[0]),abs(p[1])),factorial(30+int(odd)))
    return r[0]-e,r[1]+e

def spectral_weight(l,r,h):
    a=(iv(l*h/32)[0],iv(r*h/32)[1]); cs=small_trig(a); sn=small_trig(a,True)
    for _ in range(4):
        sn,cs=scale(times(sn,cs),2),sub(times(cs,cs),times(sn,sn))
    denom=iv(l*h)[0],iv(r*h)[1]
    z=times(scale(sn,2),inv(denom))
    for _ in range(3):
        z=times(z,z); z=max(0,z[0]),z[1]
    return scale(z,2*h*h)

def zero_check(D,lags):
    step=32; top=24; max_n=isqrt(30*D)+1
    pi=constants()[1]; samples=[]; weights=[n*jacobi(n,D) for n in range(1,max_n+1)]
    for j in range(12*step+1):
        y=F(j,step)
        g=exp(scale(times(pi,exp(iv(y))),-F(1,D)))
        g2=times(g,g); power=g; gap=times(g,g2); b=Z
        for weight in weights:
            b=add(b,scale(power,weight))
            power=times(power,gap);gap=times(gap,g2)
        samples.append(scale(times(b,exp(iv(3*y/4))),F(2 if j else 1,step)))
    def value(t):
        u=small_trig(iv(t/(2*step))); center=sum(u)//2; eps=max(center-u[0],u[1]-center)
        prev,cur=S,center; result=samples[0]
        for j in range(1,len(samples)):
            er=(2*eps+2)*j*(j+1)//2
            result=add(result,times((cur-er,cur+er),samples[j]))
            prev,cur=cur,(2*center*cur)//S-prev
        # Includes discretization, horizontal tail, n>100; see ENTIRE.md.
        return result[0]-(S>>55),result[1]+(S>>55)
    def sign(t):
        l,u=value(t)
        if l>0:return 1
        if u<0:return -1
        return 0
    roots=[]; prev=F(0); prevsign=sign(prev); assert prevsign
    for i in range(1,8*top+1):
        t=F(i,8); sig=sign(t); assert sig
        if sig!=prevsign:
            l,r=prev,t
            for _ in range(23):
                m=(l+r)/2;signm=sign(m)
                if not signm:break
                if signm==prevsign:l=m
                else:r=m
            roots.append((l,r))
        prev,prevsign=t,sig
    rows=[]
    for h,g in lags:
        partial=Z
        for l,r in roots:
            partial=add(partial,spectral_weight(l,r,h))
        rows.append({'h':str(h),'arithmetic_diagonal':g,'certified_partial':partial,'arithmetic_minus_partial':sub(g,partial)})
    assert len(roots)>=12
    # The unenumerated heights are allowed to contribute. Check agreement of
    # the raw scale where this finite sum nearly exhausts the diagonal.
    if D==163:assert max(map(abs,rows[-1]['arithmetic_minus_partial']))<S//10000
    return {'D':D,'grid_step':'1/8','max_height':top,'theta_cutoff_n':max_n,'theta_cutoff_abs_y':12,'sign_brackets':[[str(l),str(r)] for l,r in roots], 'diagonal_comparison':rows}
