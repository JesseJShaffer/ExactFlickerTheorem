"""Exact species credit controls and a genuinely cofactor-only weighted bound."""
from receiver import *
F=json.loads((ROOT/'FOLLOWUP_PLAN.json').read_text());assert sha256((ROOT/'FOLLOWUP_PLAN.json').read_bytes()).hexdigest()==(ROOT/'FOLLOWUP_COMMITMENTS.txt').read_text().split()[0]

def rank_controls():
    out=[]
    for a,U,q0 in F['rank_controls']:
        assert U<q0**4
        h=prime_bank(q0-1);R=Mask.full(840,a,U)
        for p in h:R=R.diff(R.phase(p,0))
        rep=repeated_counts(840,a,U,q0,h);b=prime_bank(root(U));Q=C=SQ=RL=RG=T=M1=P=0
        for n in R.values():
            fs=factor(n,b);rr=record(840,n,fs);assert all(p>=q0 for p,e in fs)
            assert sum(e for _,e in fs)<=3
            s=rr[4];P+=s=='P_A';SQ+=s=='SQ_A';C+=s=='C_A';Q+=s=='P_SQ';T+=s=='P_3'
            if s=='P_SQ':
                RL+=fs[0][1]==2;RG+=fs[-1][1]==2
            M1+=sum(proper(p,n) for p,e in fs)
        assert (Q,C,SQ,RL,RG)==tuple(rep[k] for k in ('Q','C','SQ','repeated_LPF','repeated_GPF'))
        assert P==R.count()-M1+Q+2*T
        out.append({'a':a,'U':U,'q0':q0,'R':R.count(),'PA':P,'M1':M1,'Q':Q,'C':C,'SQ':SQ,'T':T,'repeat_LPF':RL,'repeat_GPF':RG,'support':rep['clipped_nonempty_fibers']})
    return out

def triprime_credit():
    out=[]
    prior={r['N']:r for r in json.loads((ROOT/'results/pronic.json').read_text())}
    for N in F['distinct_triprime_N']:
        a,U,L=geom(N);q0=L+1;h=prime_bank(L);A=840
        assert U<q0**4
        # All nonunit cofactors of two distinct source factors lie below q0^2.
        pmax=root(U,3);qmax=root(U//q0);rmax=U//(q0*q0)
        assert max(pmax,qmax,rmax)<q0*q0
        prime_bases=mask_raw(q0,max(qmax,rmax),h)
        ps=[q0+i for i,v in enumerate(prime_bases[:max(0,qmax-q0+1)]) if v]
        prefix=[0]
        for v in prime_bases:prefix.append(prefix[-1]+v)
        pairs=0;credit=0;supports=[]
        for i,p in enumerate(ps):
            if p>pmax:break
            for q in ps[i+1:bisect_right(ps,root(U//p))]:
                pairs+=1;lo=max(q+1,ceildiv(a,p*q));hi=U//(p*q)
                if lo>hi:continue
                n=prefix[hi-q0+1]-prefix[lo-q0]
                if n:
                    credit+=n;supports.append({'p_grid':grid(A,p),'q_grid':grid(A,q),'r_interval':[lo,hi],'r_lo_grid':grid(A,lo),'r_hi_grid':grid(A,hi),'count':n})
        # Counts only, no destination product enumeration in this receiver.
        row=prior[N];v=row['post_open_total'];assert credit==v['T'];floor=row['R']-row['advance']['full_head_incidence_cap']+row['repeated']['Q']+2*credit
        assert floor==v['PA'];out.append({'N':N,'factor_pair_iterations':pairs,'T':credit,'Q':row['repeated']['Q'],'R':row['R'],'M1':v['M1'],'exact_head_derived_PA':floor,'support':supports,'scope':'post-initial-run exact factor-coordinate census; no destination labels, no tail prime bank, not strict compressed proof'})
    return out

def ordinary_coeffs(D,mmax):
    """Compute O_D only on the shortened cofactor prefix."""
    ps=prime_bank(mmax);gp=[0]*(mmax+1);c=[0]*(mmax+1)
    if mmax:gp[1]=1;c[1]=1
    for p in ps:
        ch=character(D,p);pe=p;e=1
        while pe<=mmax:
            weight=sum(ch**j for j in range(e+1))
            for m in range(1,mmax//pe+1):
                if 0<gp[m]<p:
                    n=pair_support(840,p,e,m,1,mmax);assert not gp[n];gp[n]=p;c[n]=c[m]*weight
            pe*=p;e+=1
    assert all(gp[1:]);return c

def inverse_power_cap(w,l,h,d):
    if l>h:return Fraction(0)
    assert l>=2 and d>1
    # Count all head-clear possible bases (not only primes), and rational telescope.
    cap_count=Fraction(w.count(l,h),l**d)
    cap_sum=(Fraction(1,(l-1)**(d-1))-Fraction(1,h**(d-1)))/(d-1)
    return min(cap_count,cap_sum)

def clipped_weighted_bound(D,a,U,z,s):
    mmax=U//(z+1)**2;cof=ordinary_coeffs(D,mmax);w=Wheel(prime_bank(min(z,11)));A=4*w.W
    B=Fraction(0);mass=Fraction(0);supports=[]
    for m in range(1,mmax+1):
        if not cof[m]:continue
        weight=Fraction(cof[m],m**s);mass+=weight
        l=max(z+1,first_root(ceildiv(a,m),2));h=root(U//m)
        if l>h:continue
        # Refine the source interval into dyadic bands, retaining the geometry.
        l0=l;sub=Fraction(0);boxes=[]
        while l<=h:
            h0=min(h,2*l-1);b=inverse_power_cap(w,l,h0,2*s);sub+=b
            boxes.append({'p_lo_grid':grid(A,l),'p_hi_grid':grid(A,h0),'admissible_bases':w.count(l,h0),'power_cap':rat(b)})
            l=h0+1
        B+=weight*sub
        supports.append({'m_grid':grid(A,m),'m_weight':rat(weight),'source_interval':[l0,h],'boxes':boxes,'contribution_cap':rat(weight*sub)})
    C=mass/Fraction((2*s-1)*z**(2*s-1));S=1<<60
    def ticks(x):return ceildiv(x.numerator*S,x.denominator)
    return {'D':D,'a':a,'U':U,'z':z,'s':s,'cofactor_horizon':mmax,'cofactor_positive':sum(v>0 for v in cof),'subwheel':w.W,'quotient_first_cap_ticks':ticks(B),'uniform_prefix_cap_ticks':ticks(C),'best_cap_ticks':ticks(min(B,C)),'scale':S,'best_cap_ticks_192':ceildiv(min(B,C).numerator*(1<<192),min(B,C).denominator),'scale_192':1<<192,'support':supports,'tail_prime_queries':0,'destination_products_generated':0,'scope':'cofactor-prefix upper bound, exact rational and head-clear source interval caps; not a target analytic functional'}

def weighted_extension():
    prior={(r['D'],r['U'],r['a'],r['z'],r['s']):r for r in json.loads((ROOT/'results/weighted.json').read_text())['rows']}
    out=[]
    for U in F['cofactor_weighted_prefix_U']:
        for z in F['cofactor_cutoffs'][str(U)]:
            for D in PLAN['conductors']:
                for s in F['weights']:
                    for a in (1,U//2+1):
                        r=clipped_weighted_bound(D,a,U,z,s);key=(D,U,a,z,s)
                        if key in prior:
                            old=prior[key];assert r['best_cap_ticks']>=old['debit_ticks'][1]
                            r['post_open_debit_ticks']=old['debit_ticks'];r['post_open_union_ticks']=old['quotient_union_cap_ticks']
                        out.append(r)
    return out
if __name__=='__main__':
    save('rank_controls',rank_controls());print('rank controls passed',flush=True)
    save('triprime_credit',triprime_credit());print('triprime credit passed',flush=True)
    save('weighted_cofactor',weighted_extension());print('cofactor caps passed',flush=True)
