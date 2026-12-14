"""Optional numerical basis proposal; the released checker verifies all columns exactly."""
import os,sys,json
from pathlib import Path
from functools import cache
import numpy as np
from scipy.sparse import coo_matrix,hstack,vstack,csc_matrix,eye
from scipy.optimize._highspy._core import _Highs,HighsLp,MatrixFormat
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'species_lp'))
from specmodel import SpecModel
from model import profiles
from fractions import Fraction as F
OUT=ROOT/'species_lp'/'witnesses'
def filename(n,mode,family,fixed):
    return f'{n}_{mode}_{family}_'+('unit' if fixed is None else str(int(100*F(fixed))))+'.json'

@cache
def full(n):
    m=SpecModel(n,'physical','GlobalSpec')
    keys=np.asarray(m.prof,dtype=np.int64)
    pos=np.full(n*(n+2)+1,-1,dtype=np.int64);pos[keys]=np.arange(len(keys))
    ii=[];jj=[]
    for i,d in enumerate(m.D):
        a=pos[d::d];a=a[a>=0];ii.extend([i]*len(a));jj.extend(a.tolist())
    inc=coo_matrix((np.ones(len(ii)),(ii,jj)),shape=(m.nb,len(keys))).tocsc()
    return keys,pos,inc

def run(n,mode,family,fixed=None,seed=0):
    n=int(n);out=OUT/filename(n,mode,family,fixed)
    if out.is_file() and not seed:return
    m=SpecModel(n,mode,family,fixed)
    allkeys,pos,inc=full(n);seedset=profiles(n,'T2b')
    gs=set(allkeys[:min(1200,len(allkeys))])|set(allkeys[::max(1,len(allkeys)//1800)])|set(seedset)
    old=ROOT.parent/'Saito_v14_Wick_PhysicalSupport_Binocular_Engine_Research'/'hybrid_phys'/'witnesses'
    for w in list(old.glob(f'{n}_*_T2_*.json'))+list(OUT.glob(f'{n}_*.json')):
        gs.update(int(d) for t,d in json.loads(w.read_text()).get('basis',[]) if t=='s')
    raw=[('x',d)for d in m.cost]+[('C',0)];mu=m.nb+1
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
        cost=np.zeros(len(cols));cost[n-1]=objective_scale;h=high(restrict,cost);status=h.modelStatusToString(h.getModelStatus())
        if status!='Optimal':
            artificial=eye(m.nr,mu,format='csc');zz=hstack([restrict,artificial,-artificial],format='csc')
            h=high(zz,np.r_[np.zeros(len(cols)),np.ones(2*mu)])
            assert h.modelStatusToString(h.getModelStatus())=='Optimal'
        y=np.array(h.getSolution().row_dual);price=A.T@y;price[ix]=-1e30
        new=np.flatnonzero(price>5e-10)
        if not len(new):
            assert status=='Optimal',(it,status,h.getObjectiveValue())
            bas=h.getBasis()
            sol=[(t,str(d))for (t,d),s in zip(cols,bas.col_status)if s.value==1]+[('r',str(j))for j,s in enumerate(bas.row_status)if s.value==1]
            assert len(sol)==m.nr
            doc={'status':'Optimal','basis':sol};tmp=out.with_suffix('.tmp');tmp.write_text(json.dumps(doc,separators=(',',':'))+'\n');tmp.replace(out)
            print(out.stem,it,h.getObjectiveValue()/objective_scale,flush=True);return
        new=new[np.argsort(price[new])[-700:]]
        gs.update(allkeys[new])
    raise RuntimeError('pricing did not converge')

if __name__=='__main__':
    if len(sys.argv)>4:run(*sys.argv[1:5],seed=int(sys.argv[5]) if len(sys.argv)>5 else 0)
    else:
        n=int(sys.argv[1]);mode=sys.argv[2]
        for family in ('GlobalSpec','Dyad2Spec','Dyad5Spec','Heron3','Heron4'):
            if n!=1024 or family in ('GlobalSpec','Dyad2Spec'):run(n,mode,family)
        if n!=1024:
            for fixed in ('1.05','1.10','1.15','1.25','1.50','2.00'):
                for family in ('GlobalSpec','Dyad5Spec'):run(n,mode,family,fixed)
