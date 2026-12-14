"""Aggregate forbidden-gap majorant in its equivalent nonnegative log-deficit coordinates."""
import argparse, array, hashlib, math, os
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
from exact import *
PRICE=1<<86

def inputs(n,kind):
    l=n*n;u=l+2*n
    if kind.startswith('buf'):
        k=int(kind[3:]);lo=l-2*k*n;upper=u+2*k*n
    else:
        v=int(kind[3:]);lo=(v-1)*l//v;upper=max(u,((v+1)*l)//v)
    return lo,upper

def assemble(n,kind):
    low,high=inputs(n,kind);q=2*n
    ids=[];starts=array.array('i',[0]);indices=array.array('i');logs=[]
    for zone in [(1,n),(max(n+1,low+1),high)]:
        for h,fs in domain(n,*zone):
            ids.append(h)
            ds=divisors(fs,q)
            indices.extend(j-1 for j in ds);starts.append(len(indices))
            logs.append((sum(ln(p)[0] for p in fs),sum(ln(p)[1] for p in fs)))
    ix=np.frombuffer(indices,dtype=np.int32);st=np.frombuffer(starts,dtype=np.int32)
    a=csc_matrix((np.ones(len(ix),dtype=np.float64),ix,st),shape=(q,len(ids)))
    return low,high,ids,logs,a

def coeff(s,b,ids,logs,a,high,unit_rail=False):
    den,aa,law,M,H=standard(s,b,unit_rail)
    vv=[0]*s.Q
    for d,v in aa.items():vv[d-1]=v
    lo,hi=ln(high)
    am=[];costs=[]
    for j,h in enumerate(ids):
        sw=sum(vv[int(d)] for d in a.indices[a.indptr[j]:a.indptr[j+1]]) if gcd(h,b)==1 else 0
        w=sw*sw;am.append(w)
        costs.append((w*(lo-logs[j][1]),w*(hi-logs[j][0])))
    return den,law,M,H,am,costs

def solve(n,b,kind,payload,method='highs-ds',unit_rail=False):
    low,high,ids,logs,a=payload
    s=Support(n);q=s.Q;den,law,M,H,ams,costs=coeff(s,b,ids,logs,a,high,unit_rail)
    unit=den*den*S
    rhs=np.array([s.row(d) for d in range(1,q+1)],dtype=np.int32)
    active=np.diff(a.tocsr().indptr)>0
    omitted=np.flatnonzero(~active)+1
    assert all(int(d) in set(primes(q))-set(primes(n)) for d in omitted)
    obj=np.array([v/unit for v,_ in costs])
    res=linprog(obj,A_eq=a[active,:],b_eq=rhs[active],bounds=(0,None),method=method,options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
    if not res.success:raise ValueError(res.message)
    # Proposal is quantized before it is used. Each full-domain constraint is repriced.
    y=[0]*q
    for j,v in zip(np.flatnonzero(active),res.eqlin.marginals):
        y[int(j)]=int(round(float(v)*PRICE))
    worst=0
    for j,(c,_) in enumerate(costs):
        price=sum(y[int(d)] for d in a.indices[a.indptr[j]:a.indptr[j+1]])
        worst=max(worst,price*unit-c*PRICE)
    fix=ceildiv(worst,unit);y[0]-=fix
    ext=sum(v*int(r) for v,r in zip(y,rhs))
    mref=F(M,den*den)
    floor=(F((ln(s.l)[0]-ln(high)[1])*M,unit)+F(ext,PRICE))
    norm=H/(den*den)
    # A float-proposed primal can only be printed after exact row-by-row rational checking.
    witness=None
    nonzero=np.flatnonzero(res.x>1e-10)
    for maxden in (16,256,4096,65536,1000000):
        pm={int(j):F(float(res.x[j])).limit_denominator(maxden) for j in nonzero}
        if any(v<=0 for v in pm.values()):continue
        marks=[0]*q
        for j,f in pm.items():
            for d in a.indices[a.indptr[j]:a.indptr[j+1]]:marks[int(d)]+=f
        if all(marks[j]==int(rhs[j]) for j in np.flatnonzero(active)):
            witness=pm;break
    if witness is None and n<=1024:
        from basis import solve_sparse
        eq=a[active,:][:,nonzero].tocsr()
        eqrows=[{int(c):1 for c in eq.indices[eq.indptr[i]:eq.indptr[i+1]]} for i in range(eq.shape[0])]
        rv=[int(v) for v in rhs[active]]
        xexact=solve_sparse(eqrows,rv,len(nonzero))
        if xexact and min(xexact)>0 and all(sum(xexact[j] for j in r)==h for r,h in zip(eqrows,rv)):
            witness=dict(zip(map(int,nonzero),xexact))
    optupper=None
    if witness is not None:
        primal=sum(x*costs[j][1] for j,x in witness.items())/unit
        optupper=F(M*(ln(s.l)[1]-ln(high)[0]),unit)+primal
        assert floor<=optupper
    name=f'N{n}-b{b}-{kind}'+('-unit' if unit_rail else '')
    cert={'unit_rail':unit_rail,'N':n,'base':b,'collar':kind,'price_unit':str(PRICE),'deficit_dual_ticks':[[j+1,str(v)] for j,v in enumerate(y) if v],
          'primal':None if witness is None else [[ids[j],*pair(x)] for j,x in sorted(witness.items())]}
    dpath=ROOT/'selberg_w2'/'certs'/f'{name}.json'
    dump(dpath,cert)
    return {'unit_rail':unit_rail,'N':n,'base':b,'collar':kind,'collar_open_low':low,'collar_closed_high':high,'head_profiles':len(ids),
          'certificate_file':str(dpath.relative_to(ROOT)),'active_rows':int(sum(active)),'max_period':s.max_period,'target_label_queries':s.target_label_queries,
          'repaired_dual_ticks':str(fix),'denominator_for_price_repair':str(PRICE),
          'supports_irrational_log_objective':True,'B_safe_lower_ticks_2^-66':str(ticks(floor)),
          'B_safe_over_H_lower_ticks_2^-66':str(ticks(floor/norm)),
          'B_safe_over_H_optimum_upper_ticks_2^-66':None if optupper is None else str(-ticks(-optupper/norm)),
          'status':'certified_primal_dual_bracket' if witness is not None else 'certified_dual_only_optimum_open',
          'trivial_M_logU_over_H_reference_ticks':str(ticks(mref*F(ln(s.u)[1],S)/norm)),
          'trivial_B_over_H_reference_ticks':str(ticks(mref*F(ln(s.l)[0]-ln(s.u)[1],S)/norm))}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('N',type=int);p.add_argument('kind');p.add_argument('base',type=int,nargs='+')
    p.add_argument('--unit',action='store_true');p.add_argument('--method',default='highs-ds');args=p.parse_args()
    payload=assemble(args.N,args.kind)
    for b in args.base:
        row=solve(args.N,b,args.kind,payload,args.method,args.unit)
        dump(ROOT/'selberg_w2'/'cells'/(f'N{args.N}-b{b}-{args.kind}'+('-unit' if args.unit else '')+'.json'),row)
        print(args.N,b,args.kind,int(row['B_safe_over_H_lower_ticks_2^-66'])/T,row['status'],flush=True)
