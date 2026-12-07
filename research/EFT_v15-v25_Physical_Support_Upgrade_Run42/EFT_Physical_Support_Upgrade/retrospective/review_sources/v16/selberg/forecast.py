"""Source-only Selberg masses, supported charge upper bounds and mixed-source caps."""
import sys,json
from pathlib import Path
from functools import lru_cache
from arithmetic import *
HERE=Path(__file__).resolve().parent
WGRID=[(n,b) for n in (128,256,512,1024,2048,4096,8192,16384,32768) for b in ((1,2,6) if n<=4096 else (1,2))]

def full_source(n,b,z,ps):
    L=n*n;U=L+2*n;Q=2*n
    den,ar=amplitudes(L,U,z,b)
    mass=[s*s for s in ar]
    M=sum(mass);dm,terms=expanded(z,b)
    it=rough_terms(b)
    assert M==sum(cnt*coef*count(L,U,j*u) for j,coef in terms for u,cnt in it)
    assert max(j*u for j,_ in terms for u,_ in it)<=Q and dm==den
    vals=[]
    for p in ps:
        j=p;ac=0
        if rough(p,b):
            while j<=U:
                ac+=sum(mass[(-L-1)%j::j])
                j*=p
        vals.append(ac)
    return den,M,vals

def safe_charges(n,b,z,ps):
    L=n*n;Q=2*n;U=L+Q;den,orig=weights(z,b);it=rough_terms(b)
    witnessed={};greatest=0;events=oversize=0
    def rows(f):
        nonlocal greatest
        assert 1<=f<=Q;greatest=max(greatest,f)
        return count(L,U,f)
    # For a source on p^e, the other distinct head primes multiply to <=U/p^e.
    # This bounds how many nonzero selector coefficients could occur at once.
    def card(p,pe):
        rem=U//pe;k=int(p<=z)
        for q in primes(z):
            if q==p or not rough(q,b):continue
            if q>rem:break
            rem//=q;k+=1
        return 1<<k
    @lru_cache(None)
    def profile(t,direct):
        if not t:return 1,{},([0],[0])
        if direct:
            zz,cmp=weights(t,b)
        else:
            zz=den;cmp={r:v for r,v in orig.items()if r<=t}
        diff=[v*zz-cmp.get(r,0)*den for r,v in orig.items()]
        pos=[0];neg=[0]
        for k in sorted((x for x in diff if x>0),reverse=True):pos.append(pos[-1]+k)
        for k in sorted((-x for x in diff if x<0),reverse=True):neg.append(neg[-1]+k)
        return zz,cmp,(pos,neg)
    @lru_cache(None)
    def expand(t,direct):
        if direct:return expanded(t,b)[1]
        _,coef,_=profile(t,False)
        co={}
        for r,x in coef.items():
            for s,y in coef.items():
                j=joint(r,s);co[j]=co.get(j,0)+x*y
        return tuple(co.items())
    @lru_cache(None)
    def sup0(q):
        ps0=sorted((x for x in orig.values() if x>0),reverse=True)
        ns0=sorted((-x for x in orig.values() if x<0),reverse=True)
        return max(sum(ps0[:q]),sum(ns0[:q]))
    vv=[[],[],[]]
    for p in ps:
        costs=[0,0,0];pe=p
        while rough(p,b) and pe<=U:
            events+=1
            cc=card(p,pe);t=isqrt(Q//(b*pe))
            if t==0:
                # Count bound uses the interval LENGTH only for every pe>Q.
                nt=rows(pe) if pe<=Q else up(Q,pe)
                oversize+=int(pe>Q)
                cand=[nt*sup0(cc)**2]*2
            else:
                nt=sum(s*rows(pe*u) for u,s in it)
                cand=[]
                for direct in (True,False):
                    small,cmp,(pos,neg)=profile(t,direct)
                    te=sum(v*sg*rows(joint(pe,j)*u) for j,v in expand(t,direct) for u,sg in it)
                    assert te>=0
                    diff=max(pos[min(cc,len(pos)-1)],neg[min(cc,len(neg)-1)])
                    # A(m)=B(m)+E(m), |E|<=diff/(den*small).
                    # Cauchy over supported physical rows bounds the cross term.
                    cross=ceiling_root(te*nt)*2*den*diff
                    upper=up(te*den**2+nt*diff**2+cross,small**2)
                    cand.append(min(upper,nt*sup0(cc)**2))
                    if direct and str(p) not in witnessed and len(witnessed)<8:
                        # A universal counterexample to the bare shrunken square.
                        # Use a free integer <=U, outside I_N.
                        for k in range(1,min(128,L//pe)+1):
                            m=k*pe
                            if not rough(m,b):continue
                            va=sum(v for r,v in orig.items()if m%r==0)
                            vb=sum(v for r,v in cmp.items()if m%r==0)
                            if va*va*small**2>vb*vb*den**2:
                                witnessed[str(p)]=[pe,t,m,str(va),str(den),str(vb),str(small)];break
            costs[0]+=cand[0];costs[1]+=cand[1];costs[2]+=min(cand)
            pe*=p
        for lst,x in zip(vv,costs):lst.append(x)
    return vv,dict(maximum_period=greatest,active_events=events,greater_than_Q_events=oversize,
                   shrink_counterexamples=witnessed)

def cap_sources(n,b,z,den,dw,ps):
    L=n*n;Q=2*n;U=L+Q;pr=set(ps)
    # Four bands distinguish the semiprime-prime arm from its complement.
    def group(d):return 0 if d<=z else 2 if d in pr else 1
    h=[[] for _ in range(3)]
    costs={k:[[0,0] for _ in range(3)]for k in ('BT_real','BT_integer','slice','joint')}
    def accum(tag,g,v,w=1):
        for j in (0,1):costs[tag][g][j]+=v[j]*w
    def quotient_rows(d,k):
        assert d*k<=Q
        return count(L,U,d*k)
    def price(cnt,deno,lo,hi):
        return [lo*cnt//deno,up(hi*cnt,deno)]
    def sel(d,t):
        k,exp=expanded(t,1)
        assert d*max(j for j,c in exp)<=Q
        return sum(v*quotient_rows(d,j) for j,v in exp),k*k
    eligible=[]
    for d in range(2,n+1):
        w=dw[d];g=group(d)
        if not w:continue
        h[g].append(F(w*Q,d))
        ell=logquot(L,d);ly=logquot(Q,d)
        assert ly[0]>0
        # Exact MV upper for all y=Q/d>1. Integer x_d may be rounded down.
        mvx_num=2*Q*QLOG;mvx_den=d*ly[0]
        accum('BT_real',g,price(mvx_num,mvx_den,*ell),w)
        available=quotient_rows(d,1)-quotient_rows(d,2)
        bv=min(available,mvx_num//mvx_den)
        accum('BT_integer',g,[bv*j for j in ell],w)
        t=isqrt(Q//d)
        numer,dd=sel(d,t);sv=min(available,numer//dd)
        accum('slice',g,[sv*j for j in ell],w)
        if g!=2:accum('joint',g,[sv*j for j in ell],w)
        else:eligible.append(d)
    # Joint reverse-placement. For q>N at most one Pven prime d>z can occupy
    # (L/q,U/q]. In each band replace its log weight by the band maximum.
    # Evaluate the same nonnegative quotient square over the disjoint union,
    # floor the total only once, and also bound by the encompassing rectangle.
    blocks=[]
    for k in sorted(set(isqrt(Q//d) for d in eligible)):
        band=[d for d in eligible if isqrt(Q//d)==k]
        small=min(band);large=max(band);s,exp=expanded(k,1)
        assert large*max(j for j,v in exp)<=Q
        union=0
        for d in band:union+=sum(v*quotient_rows(d,j) for j,v in exp)
        glob=sum(v*count(L//large,U//small,j)for j,v in exp)
        assert 0<=union<=glob
        # Even quotient removal via period 2d, valid for all d<=N.
        rail=sum(quotient_rows(d,1)-quotient_rows(d,2)for d in band)
        cap=min(rail,union//(s*s),glob//(s*s))
        lo,hi=logquot(L,small);accum('joint',2,[lo*cap,hi*cap],den*den)
        blocks.append([k,small,large,len(band),cap,union//(s*s),glob//(s*s)])
    h=[balanced(t)/(den*den) for t in h]
    return h,costs,blocks

def one(n,b):
    Q=2*n;L=n*n;U=L+Q;z=isqrt(Q//b);ps=primes(n)
    den,M,vals=full_source(n,b,z,ps)
    dk,di=amplitudes(0,n,z,b);assert dk==den
    dw=[0]+[x*x for x in di]
    h,caps,blocks=cap_sources(n,b,z,den,dw,ps);H=sum(h);unit=den*den*QLOG
    K=two(ps,vals);sm=two((p for p in ps if p<=z),vals[:len(primes(z))])
    lg=two(ps[len(primes(z)):],vals[len(primes(z)):])
    B=[M*logtick(L)[0]-K[1],M*logtick(L)[1]-K[0]]
    sv,audit=safe_charges(n,b,z,ps);Ksafe=[two(ps,vs)[1] for vs in sv]
    # A second supported upper uses log(small part of m)<=log U slotwise.
    # The only data-dependent factor is M, entirely supported by periods <=Q.
    archive=Ksafe+[M*logtick(U)[1]]
    Ks=min(archive);Bs=M*logtick(L)[0]-Ks
    assert Ks>=K[0] and Bs<=B[1]
    def readings(v):return box(v[0],v[1],unit)
    co={}
    for k,by in caps.items():
        c=[sum(y[i] for y in by) for i in range(2)]
        co[k]=dict(over_H=ratio(*c,unit,H),by_band=[readings(v) for v in by],
                   full_gap_over_H=ratio(B[0]-c[1],B[1]-c[0],unit,H),
                   safe_margin_lower_over_H=ratio(Bs-c[1],Bs-c[1],unit,H)[0])
    _,aa=weights(z,b)
    return dict(N=n,W=b,z=z,weight_common_den=str(den),lambda_numerators=[[r,str(v)] for r,v in aa.items()],
        M=fpair(F(M,den**2)),H=fpair(H),H_groups=[fpair(p) for p in h],K=readings(K),K_le_z=readings(sm),K_gt_z=readings(lg),
        K_log_numerators=[str(v) for v in vals],B=readings(B),B_over_H=ratio(*B,unit,H),
        safe_upper_K=[box(v,v,unit)[1] for v in archive],safe_upper_K_method=['corrected_shrink','truncated_Cauchy','per_event_minimum','supported_total_log'],
        safe_B_lower_over_H=ratio(Bs,Bs,unit,H)[0],safe_B_lower=box(Bs,Bs,unit)[0],safe_audit=audit,
        mixed_caps=co,reverse_blocks=blocks)
def main():
    sys.set_int_max_str_digits(0)
    data=dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,display_scale=SHOW,
              bands=['d_le_z','composite_d_gt_z','prime_d_gt_z'],rows=[one(n,b)for n,b in WGRID])
    (HERE/'prospective.json').write_text(json.dumps(data,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
