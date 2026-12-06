"""Finite split-prefix credits and real-pair exclusion on the 1+c/log D scale."""
from fractions import Fraction as F
from math import isqrt
from intervals import S,Z,DS,iv,ln,exp,times,inv,scale,add,sub
B=1024
def first_split_above_square(D,ps,tab):
    lo=D*D+1;step=512;upper=2*D*D;prime_bank_max=isqrt(upper)
    assert isqrt(upper)<=prime_bank_max and ps[-1]>=prime_bank_max
    while lo<=upper:
        hi=min(upper,lo+step-1);flags=bytearray([1])*(hi-lo+1)
        for p in ps:
            if p>prime_bank_max:break
            n=max(p*p,-(-lo//p)*p)
            while n<=hi:flags[n-lo]=0;n+=p
        for j,v in enumerate(flags):
            if v and tab[(lo+j)%D]==1:return lo+j
        lo=hi+1
    raise ArithmeticError('no split prime in this triangle')
def lower_width(s,H):
    L=F(s[0],S);U=F(s[1],S);H=F(H,S);assert H>0
    cutoff=(2*L-1)/H-U*(U-1)
    if cutoff<=0:return 0
    if cutoff>=F(1,4):return 500000000000
    x=(1-4*cutoff)*10**24
    r=isqrt(x.numerator//x.denominator)+1
    return max(0,(10**12-r)//2)
def run(atoms,logs):
    from run import char_table
    ps=[p for p,_ in atoms];pi_lo=F(628318,100000)
    rows=[]
    for i,D in enumerate(DS):
        L=ln(iv(D));tab=char_table(D,ps);top=first_split_above_square(D,ps,tab)
        A=30*D
        def addresses(p):
            out=[]
            for y in (p,p*p,p*p*p):
                t,r=divmod(y,A);T,s=divmod(t,p)
                cof=T*A+(A*s+r)//p;rem=(A*s+r)%p
                assert rem==0 and y==p*cof==T*A*p+s*A+r
                out.append([y,T,s,r,cof,rem])
            return out
        for c in (F(1,4),F(1,2),F(1),F(2),F(3)):
            s=add(iv(1),scale(inv(L),c))
            sig=F(s[1],S);x=sig+128
            psi=F(ln(iv(x))[1],S)-sum(1/(sig+j) for j in range(128))
            lhs=F(S,s[0])+F(S,s[0]-S)+F(L[1],2*S)-F(ln(iv(pi_lo))[0],S)+psi
            upper=-(-lhs.numerator*S//lhs.denominator);inert=0;splits=[]
            def mass(p,lp):
                a=exp(times(s,lp));sq=times(a,a)
                weak=times(scale(lp,2),inv(sub(sq,iv(1))))
                strong=times(scale(lp,2),inv(sub(a,iv(1))))
                bonus=times(scale(times(a,lp),2),inv(sub(sq,iv(1))))
                return weak[0],strong[0],bonus[0]
            for p,chars in atoms:
                if p>B:break
                v,_,delta=mass(p,logs[p]);inert+=v
                if p>5 and chars[i]==1:splits.append([p,delta])
            counts=[0,1,2,4,8,16,len(splits)];stages=[]
            assert len(splits)>=16
            for k in counts:
                gain=sum(val for _,val in splits[:k]);H=upper-inert-gain
                stages.append(dict(r=k,credit_ticks=gain,H_upper_ticks=H,
                    width_lower_trillionths=lower_width(s,H)))
            _,far,_=mass(top,ln(iv(top)))
            stages.append(dict(r='all+first_above_D_squared',credit_ticks=gain+far,H_upper_ticks=H-far,
                    width_lower_trillionths=lower_width(s,H-far)))
            rows.append(dict(D=D,c=str(c),sigma_ticks=s,full_carrier=False,prefix_cap_used=True,
                       max_small_source=B,all_inert_baseline_lower_ticks=inert,
                       near_split_source_and_bonus=splits,first_near_peeled_addresses=addresses(splits[0][0]),far_peeled_addresses=addresses(top),far_split_source=top,far_credit_ticks=far,stages=stages))
    return rows
