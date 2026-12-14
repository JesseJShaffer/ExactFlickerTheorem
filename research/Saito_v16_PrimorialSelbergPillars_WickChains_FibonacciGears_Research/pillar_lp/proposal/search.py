"""Optional numerical basis proposal; the released checker verifies all columns exactly."""
import os,sys,json
from pathlib import Path
from functools import cache
import numpy as np
from scipy.sparse import coo_matrix,hstack,vstack,csc_matrix,eye
from scipy.optimize._highspy._core import _Highs,HighsLp,MatrixFormat
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from model import Model,Full
from model import profiles
from fractions import Fraction as F
OUT=ROOT/'witnesses'
def filename(n,mode,family,fixed):
    return f'{n}_{mode}_{family}_'+('unit' if fixed is None else str(int(100*F(fixed))))+'.json'

@cache
def full(n,w):
    m=Model(n,w,'Global')
    keys=np.asarray(m.prof,dtype=np.int64)
    pos=np.full(n*(n+2)+1,-1,dtype=np.int64);pos[keys]=np.arange(len(keys))
    ii=[];jj=[]
    for i,d in enumerate(m.D):
        a=pos[d::d];a=a[a>=0];ii.extend([i]*len(a));jj.extend(a.tolist())
    inc=coo_matrix((np.ones(len(ii)),(ii,jj)),shape=(m.nb,len(keys))).tocsc()
    return keys,pos,inc

def run(n,mode,family,fixed=None,seed=0):
    n=int(n);w=int(mode);out=OUT/filename(n,w,family,fixed)
    if out.is_file() and not seed:return
    m=Full(n,w,family[4:]) if family.startswith("Full") else Model(n,w,family,fixed)
    allkeys,pos,inc=full(n,w);seedset=[]
    gs=set(allkeys[:min(1200,len(allkeys))])|set(allkeys[::max(1,len(allkeys)//1800)])|set(seedset)
    old=ROOT.parent/'Saito_v14_Wick_PhysicalSupport_Binocular_Engine_Research'/'hybrid_phys'/'witnesses'
    for w in list(OUT.glob(f'{n}_{w}_*.json')):
        gs.update(int(d) for t,d in json.loads(w.read_text()).get('basis',[]) if t=='s')
    raw=[('x',d)for d in m.cost]+([('t',0)]if family.startswith('Full') else [])+[('C',0)];mu=m.nb+1
    ii=[];jj=[];vals=[]
    for j,key in enumerate(raw):
        for i,v in m.col(key).items():ii.append(i);jj.append(j);vals.append(float(v))
    core=coo_matrix((vals,(ii,jj)),shape=(m.nr,len(raw))).tocsc()
    A=vstack((inc,csc_matrix((1+m.cap_count,len(allkeys)))),format='csc')
    b=np.array(list(map(float,m.rhs())));objective_scale=[10000,100000,1000,50000][seed%4]
    def high(a,c):
        lp=HighsLp();lp.num_col_=a.shape[1];lp.num_row_=m.nr;lp.col_lower_=np.zeros(len(c));lp.col_upper_=np.full(len(c),1e30);lp.col_cost_=c
        lp.row_lower_=np.r_[b[:mu],np.full(m.cap_count,-1e30)];lp.row_upper_=b
        lp.a_matrix_.format_=MatrixFormat.kColwise;lp.a_matrix_.start_=a.indptr;lp.a_matrix_.index_=a.indices;lp.a_matrix_.value_=a.data
        h=_Highs();h.setOptionValue('output_flag',False);h.setOptionValue('presolve','off');h.setOptionValue('threads',1)
        h.setOptionValue('dual_feasibility_tolerance',1e-10);h.setOptionValue('primal_feasibility_tolerance',1e-9)
        if seed:h.setOptionValue('random_seed',seed)
        h.passModel(lp);h.run();return h
    for it in range(100):
        ix=np.array(sorted(pos[list(gs)]));pats=allkeys[ix];restrict=hstack((core,A[:,ix]),format='csc');cols=raw+[('s',int(v))for v in pats]
        cost=np.zeros(len(cols));cost[len(raw)-1]=objective_scale;h=high(restrict,cost);status=h.modelStatusToString(h.getModelStatus())
        if status!='Optimal':
            artificial=eye(m.nr,mu,format='csc');zz=hstack([restrict,artificial,-artificial],format='csc')
            h=high(zz,np.r_[np.zeros(len(cols)),np.ones(2*mu)])
            assert h.modelStatusToString(h.getModelStatus())=='Optimal'
        y=np.array(h.getSolution().row_dual);price=A.T@y;price[ix]=-1e30
        new=np.flatnonzero(price>5e-10)
        if not len(new):
            if status!='Optimal':
                solution=h.getSolution().row_dual
                doc={'status':'Infeasible','ray':{str(j):str(F(p).limit_denominator(10**7)) for j,p in enumerate(solution) if p}}
                tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(doc,separators=(',',':'))+'\n');tmp.replace(out)
                print(out.stem,it,'infeasible',h.getObjectiveValue(),flush=True);return
            bas=h.getBasis()
            sol=[(t,str(d))for (t,d),s in zip(cols,bas.col_status)if s.value==1]+[('r',str(j))for j,s in enumerate(bas.row_status)if s.value==1]
            assert len(sol)==m.nr
            doc={'status':'Optimal','basis':sol};tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(doc,separators=(',',':'))+'\n');tmp.replace(out)
            print(out.stem,it,h.getObjectiveValue()/objective_scale,flush=True);return
        new=new[np.argsort(price[new])[-700:]]
        gs.update(allkeys[new])
    raise RuntimeError('pricing did not converge')


if __name__=='__main__':
    import sys
    n,w=map(int,sys.argv[1:3])
    for fam in sys.argv[3:] or ['Charge','Global','Heron2','Heron3','Heron4','Fixed','PW','Fib','Lucas','Dyad']:
        run(n,w,'Global' if fam=='Fixed' else fam.removeprefix('Fixed'),'1.05' if fam.startswith('Fixed') else None)
