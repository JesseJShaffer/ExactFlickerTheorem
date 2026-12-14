"""Verify all cap cases and residual endpoint witnesses using exact arithmetic only."""
from fractions import Fraction as F
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import json,sys
from model import Model,Full,DEN,price,floor
from check import finite,cert_ray,bounds,solve,T,pricing
HERE=Path(__file__).resolve().parent
def positive(m,doc):
    keys=[(t,int(d))for t,d in doc['basis']]
    assert len(keys)==len(set(keys))==m.nr
    smooth=set(m.prof)
    assert all((t=='x' and d in m.band) or (t=='s' and d in smooth) or (t=='t' and d==0) or (t=='C' and d==0) or (t=='r' and 0<=d<m.nr) for t,d in keys)
    cols=[m.col(k)for k in keys];A=[{}for _ in range(m.nr)]
    for j,col in enumerate(cols):
        for i,v in col.items():A[i][j]=v
    b=m.rhs();x=[v.get(0,F())for v in solve(A,[{0:v} if v else {} for v in b])]
    assert all(y>=0 and (y==0 or t!='r' or d>m.lrow) for (t,d),y in zip(keys,x))
    check=[F()for _ in b]
    for col,xx in zip(cols,x):
        if xx:
            for i,v in col.items():check[i]+=v*xx
    assert check==b
    pp=1+sum(xx for (t,d),xx in zip(keys,x) if t=='t')
    charges=[F() for _ in m.h]
    for (t,d),xx in zip(keys,x):
        if t=='x':
            charges[m.band[d]]+=xx*(m.cost[d]+F(4,DEN))
    maxscaled=max(g/h for g,h in zip(charges,m.h))
    assert pp>=1 and F(4,DEN)*m.b[0]<m.true_error
    # The mathematical two-parameter test uses global nonprime species.
    from groups16 import partition
    actual={d:charges[m.band[d]] for d in m.band}
    global_load={tag:sum(actual[d] for d in ds)/sum(F(2*m.n,d) for d in ds) for tag,ds in partition(m.n,m.w,'Global').items()}
    per_point=max(actual[d]*d/(2*m.n) for d in actual)
    assert max(global_load.values())<2
    # The optional wider calibration supplies an additional pointwise witness.
    if not getattr(m,'wide',False):assert all(v<F(21,20) for tag,v in global_load.items() if tag!='P_pven')
    assert per_point<2 or (m.n,m.w)==(144,2)

    return {'target_mass_lower_ticks':floor(pp*T),'cap_scale_upper_ticks':-floor(-maxscaled*T),'pointwise_C_upper_ticks':-floor(-per_point*T),'global_upper_ticks':{k:-floor(-v*T)for k,v in global_load.items()},'true_rhs_side':m.endpoint}
def verify_one(pair):
    n,w=pair
    result=[];full=[];unbounded=None
    for p in sorted((HERE/'witnesses').glob(f'{n}_{w}_*.json'),key=lambda p:(not ('Charge_unit' in p.name),p.name)):
        _,_,f,c=p.stem.split('_');fix=None if c=='unit' else F(int(c),100)
        d=json.loads(p.read_bytes())
        if f.startswith('Full'):
            model=Full(n,w,f[4:]);model.wide='wide' in f
            row=positive(model,d);row['witness_kind']='pointwise_control' if model.wide else 'pointwise_and_pareto';full.append(row);continue
        m=Model(n,w,f,fix)
        if unbounded is not None:
            v={'Cstar':'infinity','zero_target':'infeasible_without_cap','source_ray':unbounded}
        elif d['status'] in ('Optimal','Restricted'):v=finite(m,d)
        else:
            ray={int(i):F(y)for i,y in d['ray'].items()};y=[ray.get(i,F()) for i in range(m.nr)]
            yy,h,ww,num=pricing(m,y)
            assert all(v==0 for v,fr in zip(ww,m.free) if fr)
            loss=sum(a*h*m.fixed for a,h,f in zip(ww,m.h,m.free) if not f)
            assert num>loss,(n,w,f,c,'bad separator')
            v={'Cstar':'infinity','zero_target':'infeasible_without_cap' if not any(ww) else 'infeasible_fixed_other','separation_floor_ticks':floor((num-loss)*T),'uses_charge':bool(h),'uses_caps':any(ww)}
            if not any(ww):unbounded=p.name
        result.append({'family':f,'other':None if fix is None else str(fix),**v})
    m=Model(n,w,'Global')
    return dict(N=n,W=w,M=m.b[0].numerator,Q=2*n,divisor_rows=m.nb,smooth_profiles=(len(m.prof)if n<=2584 else None),B_over_H_ticks=bounds((m.B-m.true_error)/sum(m.h),(m.B+m.true_error)/sum(m.h)),cases=result,
      positive_target_endpoints=full,R_upper=str(m.R))
def main():
    cases=sorted(set(tuple(map(int,p.stem.split('_')[:2]))for p in (HERE/'witnesses').glob('*.json')))
    with ProcessPoolExecutor(max_workers=3) as pool:
        data=list(pool.map(verify_one,cases))
    out={'evidence_class':'CERTIFIED_FINITE','target_label_queries':0,'denominator':T,'rows':data}
    (HERE/'prospective.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
