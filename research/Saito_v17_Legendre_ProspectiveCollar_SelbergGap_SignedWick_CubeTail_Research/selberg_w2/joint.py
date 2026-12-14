"""Joint hyperbola packing with shared, supported Selberg-square resource rows."""
from exact import *
from caps import *
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import numpy as np

def joint(n,adaptive_rounds=0):
    s=Support(n);q=2*n;l=n*n;cap,sc=caps(n);out=[]
    # For each t, use a quotient Selberg square on m/t over all raw t-multiples.
    # On a mixed m=d*q' with q'>N, all visible basis entries agree with d/t.
    # Raw charges couple ALL slices d divisible by t. No shell factorization occurs.
    shared=[]
    for t in range(1,min(isqrt(q),128)+1):
        z=isqrt(q//t);den,w=fit(z,1);dd,exp=expanded(z,1)
        price=sum(cc*s.row(t*e) for e,cc in exp.items());assert price>=0
        amp=[0]*(n//t+1)
        for e,val in w.items():
            for d in range(e,len(amp),e):amp[d]+=val
        coeff={t*d:val*val for d,val in enumerate(amp) if d and t*d>=2 and val and cap[t*d]}
        shared.append((den,price,coeff))
    for b in [1,2,6,30]:
        den,lam,law,M,Hraw=standard(s,b);norm=Hraw/(den**2)
        wt=[0]*(n+1)
        for e,val in lam.items():
            for d in range(e,n+1,e):wt[d]+=val
        ds=[d for d in range(2,n+1) if gcd(d,b)==1 and cap[d] and wt[d]]
        ix={d:i for i,d in enumerate(ds)}
        # Keep a b-specific global square on the m rail, in addition to the shared b=1 rows.
        rows=shared+[(den,M,{d:wt[d]**2 for d in ds})]
        js=[];vs=[];ptr=[0]
        rowden=[];rawcap=[];rawcoeff=[]
        for u,Y,cs in rows:
            cs={d:v for d,v in cs.items() if d in ix}
            rowden.append(u*u);rawcap.append(Y);rawcoeff.append(cs)
            for d,cc in cs.items():js.append(ix[d]);vs.append(cc/(u*u))
            ptr.append(len(js))
        A=csr_matrix((vs,js,ptr),shape=(len(rows),len(ds)))
        Y=np.array([v/denom for v,denom in zip(rawcap,rowden)])
        lower={d:wt[d]**2*(ln(l)[0]-ln(d)[1]) for d in ds}
        upper={d:wt[d]**2*(ln(l)[1]-ln(d)[0]) for d in ds}
        unit=S*den**2
        c=[upper[d]/unit for d in ds];per=F(sum(cap[d]*upper[d] for d in ds),unit)
        res=linprog(-np.array(c),A_ub=A,b_ub=Y,bounds=[(0,cap[d]) for d in ds],method='highs')
        assert res.success
        cut_vectors=[]
        if adaptive_rounds:
            from scipy.sparse import vstack
            from scipy.linalg import eigh
            es=list(lam);we=mobwheel(b)
            rawmat=[[sum(sg*s.row(t*lcm(e,f)) for t,sg in we) for f in es] for e in es]
            mat=np.array(rawmat,dtype=float)
            dptr=[0];dind=[]
            for e in es:
                dind.extend(ix[d] for d in range(e,n+1,e) if d in ix)
                dptr.append(len(dind))
            V=csr_matrix((np.ones(len(dind)),dind,dptr),shape=(len(es),len(ds)))
            for iteration in range(adaptive_rounds):
                gap=mat-(V.multiply(res.x)@V.T).toarray()
                ev,evector=eigh(gap,subset_by_index=[0,min(3,len(es)-1)])
                cuts=[];right=[]
                for j,lammin in enumerate(ev):
                    if lammin>=-1e-6:continue
                    coef=[int(round(v*8192)) for v in evector[:,j]]
                    orientation=next((v for v in coef if v),1)
                    if orientation<0:coef=[-v for v in coef]
                    Mnew=sum(coef[i]*row[k]*coef[k] for i,row in enumerate(rawmat) for k in range(len(es)))
                    amp=np.rint(V.T@np.array(coef)).astype(np.int64)
                    ac={d:int(amp[ix[d]])**2 for d in ds if amp[ix[d]]}
                    # The binary64 E-mat product is exactly representable here, and
                    # direct divisor summation independently confirms all coefficients.
                    exactamp=[0]*(n+1)
                    for e,cc in zip(es,coef):
                        for d in range(e,n+1,e):exactamp[d]+=cc
                    assert all(ac.get(d,0)==exactamp[d]**2 for d in ds) and Mnew>=0
                    if not ac:continue
                    scale=8192**2
                    cut_vectors.append(coef);rowden.append(scale);rawcap.append(Mnew);rawcoeff.append(ac)
                    cuts.append([ac.get(d,0)/scale for d in ds]);right.append(Mnew/scale)
                if not cuts:break
                A=vstack([A,csr_matrix(cuts)],format='csr');Y=np.concatenate([Y,right])
                res=linprog(-np.array(c),A_ub=A,b_ub=Y,bounds=[(0,cap[d]) for d in ds],method='highs')
                assert res.success
        ytick=1<<66
        mu=[max(0,int(round(-float(v)*ytick))) for v in res.ineqlin.marginals]
        # Give every row price and column cost the same exact denominator.
        com=1
        for row_d in rowden:com=lcm(com,row_d)
        total=sum(a*budget*(com//dr) for a,budget,dr in zip(mu,rawcap,rowden));charge={d:0 for d in ds}
        for m0,dr,cs in zip(mu,rowden,rawcoeff):
            if not m0:continue
            agg=m0*(com//dr)
            for d,val in cs.items():charge[d]+=agg*val
        total*=unit
        for d in ds:total+=cap[d]*max(0,upper[d]*com*ytick-charge[d]*unit)
        joint_hi=F(total,unit*com*ytick)
        # Scaled, downward quantized primal; all shared-square rows have nonnegative coefficients.
        xv={d:max(0,min(cap[d]*ytick,int(float(res.x[ix[d]])*ytick))) for d in ds}
        eta=F(1)
        for rr,cs in enumerate(rawcoeff):
            v=sum(k*xv[d] for d,k in cs.items())
            if v:eta=min(eta,F(rawcap[rr]*ytick,v))
        joint_lo=eta*F(sum(lower[d]*xv[d] for d in ds),unit*ytick)
        assert 0<=joint_lo<=joint_hi
        # Single shared-budget LP has a direct fractional knapsack solution.
        remaining=F(M);knap=F(0)
        for d in ds:
            use=min(remaining,wt[d]**2*cap[d]);knap+=use*(ln(l)[1]-ln(d)[0]);remaining-=use
            if not remaining:break
        knap/=unit
        # A supported reference B_safe is used only when separately certified.
        # Keep exact unrestricted physical budgets in the post receipt.
        out.append({'N':n,'base':b,'evidence_class':'CERTIFIED_FINITE','target_label_queries':s.target_label_queries,
            'max_period':max(s.max_period,sc.max_period),'resource_rows':len(rowden),'adaptive_gram_cuts':cut_vectors,'positive_slice_caps':len(ds),
            'slice_cost_over_H_upper_ticks_2^-66':str(-ticks(-per/norm)),
            'global_resource_only_over_H_upper_ticks_2^-66':str(-ticks(-knap/norm)),
            'joint_cost_over_H_ticks_2^-66':[str(ticks(joint_lo/norm)),str(-ticks(-joint_hi/norm))],
            'LP_primal_scale':pair(eta),'LP_primal_density_unit':str(ytick),
            'LP_primal_capacity_deficits':[[d,str(cap[d]*ytick-xv[d])] for d in ds if xv[d]!=cap[d]*ytick],
            'LP_nonzero_dual_resource_ticks':[[j,str(price)] for j,price in enumerate(mu) if price]})
        print(n,b,float(per/norm),float(joint_hi/norm),flush=True)
    return out
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--adaptive',type=int,default=0);ap.add_argument('N',type=int,nargs='*');args=ap.parse_args()
    rows=[]
    for n in args.N or [128,256,512,1024,2048,4096,8192,16384,32768]:rows.extend(joint(n,args.adaptive))
    dump(ROOT/'receipts'/('selberg_joint_adaptive.json' if args.adaptive else 'selberg_joint.json'),{'evidence_class':'CERTIFIED_FINITE','design_chronology':'post-seal; inputs restricted to source rows; no physical labels','rows':rows})
