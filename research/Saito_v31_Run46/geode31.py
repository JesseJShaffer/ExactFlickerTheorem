"""G8 exact integer verification. Distinguish formal-series Geode from rank response.
The rational inversion application is to the native atanh/FLog chart only.
No assertion that an arbitrary physical prime carrier satisfies a fixed point.
"""
from core import *
from geode_tree import main as tree_checks, factorial, choose, comps
from collections import Counter

Q=1<<100

def mul(a,b):
    xs=[x*y for x in a for y in b];return min(xs)//Q,ceildiv(max(xs),Q)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def rat(a,b=1):return a*Q//b,ceildiv(a*Q,b)
def div(a,b):
    assert b[0]>0
    return min(x*Q//y for x in a for y in b),max(ceildiv(x*Q,y) for x in a for y in b)
def power(a,k):
    x=(Q,Q)
    for _ in range(k):x=mul(x,a)
    return x

def signed_stride(H,b,D,F):
    assert D>0 and F>=1
    z=b
    for j in range(1,F):z*=H+b-j*D
    return z

def mane_compiler():
    tests=0;rows=[]
    for hs,D,b,zs,lim in [(tuple(range(2,8)),1,1,(1,-2,3,1,-1,2),20),((-3,1,2,5,8,11),3,-2,(2,1,-1,3,1,-2),18),((-8,-2,1,4,7,10),4,3,(1,1,-2,3,-1,2),18)]:
        p={0:1}
        for F in range(1,lim+1):
            nxt=Counter()
            for h,v in p.items():
                for j,a in zip(hs,zs):nxt[h+j]+=v*a
            p=dict(nxt);val=sum(v*signed_stride(h,b,D,F) for h,v in p.items());ref=0;cnt=0
            for m in comps(F,len(hs)):
                h=sum(k*u for k,u in zip(hs,m));den=1;weight=1
                for u,z in zip(m,zs):den*=factorial(u);weight*=ipow(z,u)
                ref+=factorial(F)//den*weight*signed_stride(h,b,D,F);cnt+=1
                if D==1 and F>=2:
                    X=h+b-1;v=1
                    for j in range(F-1):v*=X-j
                    assert b*v==signed_stride(h,b,D,F)
            assert val==ref;tests+=cnt
            if F==lim:rows.append({'h':hs,'D':D,'b':b,'F':F,'profiles':cnt,'grades':len(p),'scaled_numerator':val,'denominator':factorial(F)*ipow(D,F)})
    # Marked carrier: scalar H projection loses distinct physical source
    # signatures; tagged coefficient convolution preserves them exactly.
    pts=[(175,2),(245,2),(35,3),(385,4)];terms=[];bank=prime_bank(100)
    for x,k in pts:
        f=factor(x,bank);r,s,c=species(f);assert r*s*s*c*c*c==x
        terms.append((k,chi(x),(grid(24,x),f)))
    agg=Counter();tag=Counter()
    for k,c,m in terms:agg[k]+=c;tag[(k,m)]+=c
    assert agg[2]==0 and len([x for x in tag if x[0]==2])==2
    # Higher-order marked convolution retains physical word rather than just sum.
    marked={(0,()):1};scalar={0:1}
    for F in range(1,5):
        mm=Counter();ss=Counter()
        for (h,marks),v in marked.items():
            for k,c,m in terms:mm[h+k,marks+(m,)]+=v*c
        for h,v in scalar.items():
            for k,c,m in terms:ss[h+k]+=v*c
        marked=mm;scalar=ss;proj=Counter()
        for (h,_),v in marked.items():proj[h]+=v
        assert proj==scalar
    return {'profile_checks':tests,'rows':rows,'tagged_projection_0_viol':True,'unmarked_information_loss':True,'tagged_states_degree4':len(marked),'scalar_states_degree4':len(scalar)}

def centered():
    # d=12/25, T=1/100; exact W coefficients from clearing the Taylor expansion.
    T=(1,100);d=(12,25);a=(101,2304);b=(25,55296)
    # Original coefficients (-49/100,1/2), M2=101/100,M3=1/2.
    assert a[0]*100*100*144==a[1]*101*625
    assert b[0]*2*10000*1728==b[1]*15625
    lo=Q;hi=2*Q;checks=0
    # polynomial sign monotone in [1,2] because derivative <1.
    def f(x):return (x-Q)*a[1]*b[1]*Q*Q-a[0]*b[1]*x*x*Q-b[0]*a[1]*x*x*x
    assert f(lo)<0<f(hi)
    while hi-lo>1:
        m=(lo+hi)//2
        if f(m)<0:lo=m
        else:hi=m
        checks+=1
    # Explicit guarded branch: R=2, lambda=2.
    # 2*(a*4+b*8)<1; hence degree truncation bound (R-1)/2^(N+1).
    assert 2*(4*a[0]*b[1]+8*b[0]*a[1])<=a[1]*b[1]
    assert 4*a[0]*b[1]+12*b[0]*a[1]<a[1]*b[1]
    s=add((Q,Q),mul(rat(1,48),(lo,hi)))
    assert s[1]-s[0]<=Q>>50
    # Check normalization by polynomial clearing at many signed rational points.
    alg=0
    for t2 in range(-12,13):
        for t3 in range(-8,9):
            t=t2+t3;dd=31-2*t2-3*t3
            if dd==0:continue
            for w in (-2,-1,0,1,2):
                # 31*(S-1) - t2*S^2 - t3*S^3; S=(dd+t*w)/dd.
                x=dd+t*w;lhs=31*t*w*dd*dd-t2*x*x*dd-t3*x*x*x
                rhs=t*((w-1)*dd*dd*dd-(t2+3*t3)*t*w*w*dd-t3*t*t*w*w*w)
                assert lhs==rhs;alg+=1
    return {'W_ticks':[lo,hi],'S_ticks':s,'scale':Q,'width_le_2m50':True,'bisections':checks,'signed_recenter_checks':alg,'positive_tree_majorant_R':2,'lambda':2,'branch_local_only':True}

def chart_and_flog():
    l=Q;h=2*Q
    while h-l>1:
        m=(l+h)//2
        if ipow(m,5)+m*ipow(Q,4)<32*ipow(Q,5):l=m
        else:h=m
    assert ipow(l,5)+l*ipow(Q,4)<=32*ipow(Q,5)<=ipow(h,5)+h*ipow(Q,4)
    rows=[]
    # Native within-wave log decomposition, inverse atanh chart. The desired
    # half-log increment s is rational. W=z/s solves the truncated mixed
    # odd-power inverse. A posteriori residual against full atanh pins z.
    for A in (24,210,2310,30030,510510,9699690):
        s=rat(1,2*A);z=s;ops=0
        # 3-term atanh inverse: W=1-s^2 W^3/3-s^4 W^5/5.
        # Use 5 fixed-point evaluations, then bound residual in z itself.
        for _ in range(5):
            z=sub(s,add(div(power(z,3),rat(3)),div(power(z,5),rat(5))));ops+=2
        z=(max(0,z[0]),z[1]);assert z[1]<=s[1]
        resid=sub(add(z,add(div(power(z,3),rat(3)),div(power(z,5),rat(5)))),s);ops+=2
        tail=div(power(s,7),mul(rat(7),sub(rat(1),power(s,2))))[1];ops+=1
        err=max(abs(resid[0]),abs(resid[1]))+tail
        zbox=(max(0,z[0]-err),min(s[1],z[1]+err))
        ratio=div(add(rat(1),zbox),sub(rat(1),zbox))
        # Independent 16-term direct atanh enclosure at both inverse endpoints.
        def logbox(y):
            z=div(sub(y,rat(1)),add(y,rat(1)));zz=power(z,2);v=z;res=rat(0)
            for j in range(16):res=add(res,div(v,rat(2*j+1)));v=mul(v,zz)
            t=div(v,mul(rat(33),sub(rat(1),zz)))[1];return res[0],res[1]+t
        lo=logbox((ratio[0],ratio[0]));hi=logbox((ratio[1],ratio[1]));assert lo[0]<=s[1] and hi[1]>=s[0]
        rows.append({'A':A,'target_half_log':s,'ratio_ticks':ratio,'width_ticks':ratio[1]-ratio[0],'meets_1e18':(ratio[1]-ratio[0])*ipow(10,18)<=Q,'geode_polynomial_term_evals':ops,'reference_forward_atanh_terms_per_eval':16,'same_inverse_cost_comparison':False})
    return {'quintic_x_ticks':[l,h],'S_branch_ticks':div(power((l,h),5),rat(32)), 'flog_rows':rows,'scope':'inverse chart for rational within-wave log increments, not arbitrary fLog inversion; forward atanh cost is not same task'}

def chiral_shadow():
    bank=prime_bank(200);rows=[];shadow=[]
    for A in (24,210,2310):
        t=Counter();counts=Counter()
        for x in range(1,4*A+1):
            if not chi(x):continue
            f=factor(x,bank);r,s,c=species(f);assert r*s*s*c*c*c==x
            k=2+sum(e for _,e in f);t[k]+=chi(x);counts[(k,chi(x))]+=1
            assert sum(grid(A,x)[i]*(A if i==0 else 1) for i in (0,1))==x
        T=sum(t.values());M=sum(k*v for k,v in t.items());assert T==0
        rows.append({'A':A,'T':T,'M1':M,'signed_arity_masses':dict(t),'mapping':'arity=2+Omega; explicit diagnostic, no physical fixed-point theorem'})
        for p in (3,5,7):
            head=tuple(q for q in bank if q<p);W=p
            for q in head:W*=q
            # Newton O_p proper owner pulse. Over a full W period above onset,
            # both endpoints retain ownership, but depth grades may differ.
            tt=Counter()
            for x in range(p*p,p*p+W):
                if proper(p,x) and all(x%q for q in head):
                    assert proper(p,x+W) and all((x+W)%q for q in head)
                    tt[depth(p,x+W)+2]+=1;tt[depth(p,x)+2]-=1
            assert sum(tt.values())==0
            shadow.append({'A':A,'p':p,'stride':W,'T':sum(tt.values()),'M1':sum(k*v for k,v in tt.items()),'signed_arity_masses':dict(tt)})
    return {'chiral':rows,'shadow':shadow,'M1_discriminates':any(x['M1'] for x in rows+shadow),'genuine_arithmetic_fixed_point_proved':False}

def main():
    x={'trees':tree_checks(),'compiler':mane_compiler(),'centered':centered(),'charts':chart_and_flog(),'live':chiral_shadow(),'rank_response_separate':True}
    save('geode',x);print('GEODE',x['trees'],x['compiler']['profile_checks'],x['centered']['S_ticks'],[(r['A'],r['meets_1e18']) for r in x['charts']['flog_rows']],[(r['A'],r['M1']) for r in x['live']['chiral']],flush=True)
if __name__=='__main__':main()
