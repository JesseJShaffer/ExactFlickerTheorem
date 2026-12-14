"""Source-only majorants tested on k=m/p^e, including the signed basis expansion."""
import sys
from forecast import WGRID,HERE
from arithmetic import *

def independent_log(n):
    """Scale 2^160, using rational atanh tails and integer outward operations."""
    scale=1<<160
    def log_ratio(num,div):
        an=(num-div);ad=(num+div);a2=an*an;b2=ad*ad
        l=scale*an//ad;u=up(scale*an,ad);lo=hi=0
        for j in range(45):
            lo+=2*l//(2*j+1);hi+=up(2*u,2*j+1)
            l=(l*a2)//b2;u=up(u*a2,b2)
        return lo,hi+up(2*u*b2,91*(b2-a2))
    exp=n.bit_length()-1
    if not hasattr(independent_log,'two'):independent_log.two=log_ratio(2,1)
    a,b=log_ratio(n,1<<exp)
    l,u=independent_log.two
    return a+exp*l,b+exp*u
def per_case(n,b):
    Q=2*n;L=n*n;U=L+Q;z=isqrt(Q//b);den,A=weights(z,b);it=rough_terms(b)
    full=expanded(z,b)[1];ps=primes(n)
    min_witness=None;unsafe_clock=0;maxd=0;debits=[[],[],[]]
    def source(d):
        nonlocal maxd
        assert 1<=d<=Q;maxd=max(maxd,d)
        return count(L,U,d)
    @lru_cache(None)
    def conditioned(p):
        # Sum coefficient by its ACTUAL quotient divisor, with p=1 sentinel.
        def fold(a):
            ret={}
            for j,v in a:
                key=j//p if p!=1 and j%p==0 else j
                ret[key]=ret.get(key,0)+v
            return {j:v for j,v in ret.items() if v}
        co=fold(full)
        # For j>Q/pe, length alone bounds an unsigned count by 1.
        ks=sorted(co);pos=[0]
        for j in ks:pos.append(pos[-1]+max(0,co[j]))
        return fold(A.items()),ks,co,pos
    @lru_cache(None)
    def short_dom(p,t):
        orig=conditioned(p)[0];s,B=weights(t,b) if t else (1,{})
        keys=B.keys()|orig.keys()
        dif=[s*orig.get(j,0)-den*B.get(j,0) for j in keys]
        pos=[0];neg=[0]
        for x in sorted((j for j in dif if j>0),reverse=True):pos.append(pos[-1]+x)
        for x in sorted((-j for j in dif if j<0),reverse=True):neg.append(neg[-1]+x)
        return s,B,pos,neg
    for p in ps:
        pe=p;acc=[0,0,0]
        while rough(p,b) and pe<=U:
            pp=p if p<=z else 1;orig,ks,co,pos=conditioned(pp)
            lim=Q//(b*pe);t=isqrt(lim)
            s,B,vv,ww=short_dom(pp,t)
            rem=U//pe;nu=0
            for r in primes(z):
                if not rough(r,b):continue
                if r>rem:break
                rem//=r;nu+=1
            ns=1<<nu
            err=max(vv[min(ns,len(vv)-1)],ww[min(ns,len(ww)-1)])
            def rough_row(j):
                assert b*pe*j<=Q
                return sum(sg*source(pe*j*u) for u,sg in it)
            nt=rough_row(1) if lim else (source(pe) if pe<=Q else up(Q,pe))
            Z=sum(k*rough_row(j) for j,k in expanded(t,b)[1]) if t else 0
            assert Z>=0
            corrected=up(Z*den*den+nt*err**2+2*ceiling_root(Z*nt)*err*den,s*s)
            signed=0;idx=0
            # Evaluate permitted signed terms. At unsupported periods, a positive
            # term costs a length-only upper; a negative term can be omitted.
            for j in ks:
                if j>Q//pe:break
                if j<=lim:signed+=co[j]*rough_row(j)
                elif co[j]>0:signed+=co[j]*up(Q,pe*j)
                idx+=1
            signed+=pos[-1]-pos[idx]
            assert signed>=0
            acc[0]+=corrected;acc[1]+=signed;acc[2]+=min(corrected,signed)
            if min_witness is None and t and p<=z:
                for k in range(L//pe+1,min(U//pe,L//pe+48)+1):
                    if not rough(k,b):continue
                    x=sum(v for j,v in orig.items() if k%j==0)
                    y=sum(v for j,v in B.items()if k%j==0)
                    if x*x*s*s>y*y*den*den:
                        min_witness=dict(m=pe*k,pe=pe,k=k,t=t,full_amplitude=fpair(F(x,den)),quotient_amplitude=fpair(F(y,s)))
                        break
            unsafe_clock+=int(pe>Q)
            pe*=p
        for j in range(3):debits[j].append(acc[j])
    return dict(N=n,W=b,max_period=maxd,long_periods_bounded_by_length=unsafe_clock,
                upper_numerators=[[str(x) for x in row] for row in debits],
                quotient_counterexample=min_witness)
def main():
    sys.set_int_max_str_digits(0)
    prior=json.loads((HERE/'prospective.json').read_bytes())
    rows=[]
    for q in prior['rows']:
        n,b=q['N'],q['W'];a=per_case(n,b);den=int(q['weight_common_den']);unit=QLOG*den*den
        upper=[two(primes(n),[int(v) for v in row])[1] for row in a.pop('upper_numerators')]
        M=F(*map(int,q['M']));H=F(*map(int,q['H']));mnum=int(M*den*den)
        best=min(upper+[mnum*logtick(n*n+2*n)[1]])
        a['K_quotient_upper']=[box(v,v,unit)[1] for v in upper]
        a['B_safe_over_H_lower']=ratio(mnum*logtick(n*n)[0]-best,mnum*logtick(n*n)[0]-best,unit,H)[0]
        assert min(a['K_quotient_upper'])>=q['K'][0]
        a['best_safe_over_H_lower']=max(a['B_safe_over_H_lower'],q['safe_B_lower_over_H'])
        rows.append(a)
    alln=sorted(set(range(1,32769))|{x for n,b in WGRID for x in (n*n,n*n+2*n)})
    for n in alln:
        l,u=logtick(n);lo,hi=independent_log(n)
        assert l*(1<<64)<=lo<=hi<=u*(1<<64),(n,l,u,lo,hi)
    data=dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,scale=SHOW,
              independently_enclosed_logs=len(alln),
              methods=['corrected_quotient_square','signed_upper','per_power_minimum'],rows=rows)
    (HERE/'quotient_audit.json').write_text(json.dumps(data,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
