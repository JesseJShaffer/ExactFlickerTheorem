"""Optional numeric basis proposal. Every proposed solution needs exact validation."""
import glob,json,sys,os
from math import prod
from pathlib import Path
import numpy as np
from scipy.sparse import csc_matrix,csr_matrix,hstack,vstack,coo_matrix,eye
from scipy.optimize._highspy._core import _Highs,HighsLp,MatrixFormat
from scipy.optimize import linprog
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT/'hybrid_phys'))
from model import Model,abstract_max
from compact import Compact

def abstract(m):
    cm=Compact(m.n,m.mode);sz=cm.A.shape[1];n=m.n;nd=n-1
    A=hstack([vstack([cm.A,csr_matrix(np.r_[cm.log,np.zeros(sz-nd)])]),csr_matrix((m.nb+1,1))])
    G=vstack([hstack([cm.G,csr_matrix((cm.G.shape[0],1))]),coo_matrix(([float(m.f[d]) for d in m.cost]+[-float(x) for x in m.h],([m.band[d] for d in m.cost]+list(range(m.cap_count)),list(range(nd))+[sz]*m.cap_count)),shape=(m.cap_count,sz+1))])
    res=linprog(np.r_[np.zeros(sz),1],A_eq=A,b_eq=list(map(float,m.b))+[float(m.B)],A_ub=G,b_ub=np.zeros(G.shape[0]),bounds=(0,None),method='highs')
    if res.success:cm.decomposition(res.x)
    return set(cm.patterns)

def proposal(m,pats):
    ds=m.D;n=m.n;rownum=m.nr
    keys=[('x',d) for d in m.cost]+[('s',s)for s in sorted(pats)]+[('C',0)]
    ks=[];r=[];v=[];st=[0]
    # An efficient column index by divisors for physical patterns.
    if m.track!='T0':
        index={d:i for i,d in enumerate(ds)};largest=max(pats,default=1);lookup={}
        for j in ds:
            for d in range(j,largest+1,j):
                if d in pats:lookup.setdefault(d,[]).append(index[j])
    for tg,d in keys:
        if tg=='s' and m.track!='T0':inds=lookup[d];r.extend(inds);v.extend([1.]*len(inds))
        else:
            for i,x in m.col((tg,d)).items():r.append(i);v.append(float(x))
        st.append(len(r))
    lp=HighsLp();lp.num_col_=len(keys);lp.num_row_=rownum;lp.col_lower_=np.zeros(len(keys));lp.col_upper_=np.full(len(keys),1e30);lp.col_cost_=np.r_[np.zeros(len(keys)-1),10000.]
    b=list(map(float,m.rhs()));lp.row_lower_=np.array(b[:m.nb+1]+[-1e30]*m.cap_count);lp.row_upper_=np.array(b)
    lp.a_matrix_.format_=MatrixFormat.kColwise;lp.a_matrix_.start_=st;lp.a_matrix_.index_=r;lp.a_matrix_.value_=v
    h=_Highs();h.setOptionValue('output_flag',False);h.setOptionValue('presolve','off');h.setOptionValue('dual_feasibility_tolerance',1e-10);h.setOptionValue('primal_feasibility_tolerance',1e-9);h.passModel(lp);h.run()
    status=h.modelStatusToString(h.getModelStatus())
    if status!='Optimal':
        A=csc_matrix((v,r,st),shape=(m.nr,len(keys)))
        for j in (m.nb,m.nb+1):
            dual=linprog(-np.array(b[:j]),A_ub=A[:j,:-1].T,b_ub=np.zeros(len(keys)-1),bounds=(-1,1),method='highs')
            if dual.success and -dual.fun>1e-7:break
        assert dual.success and -dual.fun>1e-7
        y=dual.x
        if m.track=='T0':
            extra=[p for z,p in abstract_max(m,y[:m.nb],True) if z>1e-7 and p not in pats]
            if extra:return proposal(m,pats|set(extra))
        scale=min((abs(x) for x in y if abs(x)>1e-6),default=1)
        from fractions import Fraction
        return {'status':'Infeasible','ray':{i:str(Fraction(float(x/scale)).limit_denominator(100000))for i,x in enumerate(y) if abs(x)>1e-8}}
    assert status=='Optimal',status
    if m.track=='T0':
        y=h.getSolution().row_dual
        extra=[p for z,p in abstract_max(m,y[:m.nb],True) if z>1e-7 and p not in pats]
        if extra:return proposal(m,pats|set(extra))
    b=h.getBasis();cols=[(t,str(d))for (t,d),s in zip(keys,b.col_status)if s.value==1];cols += [('r',str(i))for i,s in enumerate(b.row_status)if s.value==1]
    assert len(cols)==m.nr
    return {'status':status,'basis':cols,'proposal_objective':str(h.getObjectiveValue()/10000)}
def main():
    n=int(sys.argv[1]);dest=ROOT/'hybrid_phys'/'witnesses';dest.mkdir(exist_ok=True)
    for track in ('T2b','T1','T2','T0'):
        for mode in ('physical','canonical'):
            for cap in ('Theta','BandCnt','PW'):
                name=f'{n}_{mode}_{track}_{cap}';p=dest/(name+'.json')
                if p.exists():continue
                m=Model(n,mode,track,cap);pats=abstract(m)if track=='T0' else set(m.prof)
                sol=proposal(m,pats)
                p.write_text(json.dumps(sol,separators=(',',':'))+'\n')
                print(name,len(pats),sol['status'],sol.get('proposal_objective',''),flush=True)
if __name__=='__main__':main()
