"""Generate finite-support candidate bases by pricing all head-generated profiles."""
from search import *
from scipy.optimize._highspy._core import _Highs
import sys
def run(n,mode,tr,cap,out):
    m=Model(n,mode,tr,cap);allkeys=np.array(m.prof,dtype=np.int64);total=set(m.prof)
    guesses=set(allkeys[:2000])|set(allkeys[::max(1,len(allkeys)//3400)])|set(Model(n,mode,'T2b',cap).prof)&total
    for w in out.parent.glob(f'{n}_*.json'):
        for t,d in json.loads(w.read_text()).get('basis',[]):
            if t=='s' and int(d) in total:guesses.add(int(d))
    Q=2*n;lookup={d:i for i,d in enumerate(m.D)}
    # Dense integer-valued profiles are consumed through a sparse incidence matrix.
    pos=np.full(n*(n+2)+1,-1,dtype=np.int64);pos[allkeys]=np.arange(len(allkeys))
    ii=[];jj=[]
    for j,d in enumerate(m.D):
        a=pos[d::d];a=a[a>=0];ii.extend([j]*len(a));jj.extend(a.tolist())
    A=coo_matrix((np.ones(len(ii)),(ii,jj)),shape=(m.nr,len(allkeys))).tocsc()
    def matrix(keys):
        i=[];j=[];v=[]
        for k,key in enumerate(keys):
            for s,val in m.col(key).items():i.append(s);j.append(k);v.append(float(val))
        return coo_matrix((v,(i,j)),shape=(m.nr,len(keys))).tocsc()
    raw=[('x',d)for d in m.cost]+[('C',0)];core=matrix(raw); b=np.array(list(map(float,m.rhs())));mu=m.nb+1
    def high(a,c):
        lp=HighsLp();lp.num_col_=a.shape[1];lp.num_row_=m.nr;lp.col_lower_=np.zeros(len(c));lp.col_upper_=np.full(len(c),1e30);lp.col_cost_=c
        lp.row_lower_=np.r_[b[:mu],np.full(m.cap_count,-1e30)];lp.row_upper_=b
        lp.a_matrix_.format_=MatrixFormat.kColwise;lp.a_matrix_.start_=a.indptr;lp.a_matrix_.index_=a.indices;lp.a_matrix_.value_=a.data
        h=_Highs();h.setOptionValue('output_flag',False);h.setOptionValue('presolve','off');h.setOptionValue('dual_feasibility_tolerance',1e-10);h.setOptionValue('primal_feasibility_tolerance',1e-9)
        h.passModel(lp);h.run();return h
    for it in range(100):
        ix=np.array(sorted(pos[list(guesses)]));pats=allkeys[ix];restrict=hstack((core,A[:,ix]),format='csc');cols=raw+[('s',int(v))for v in pats]
        cost=np.zeros(restrict.shape[1]);cost[n-1]=10000
        h=high(restrict,cost);status=h.modelStatusToString(h.getModelStatus())
        if status!='Optimal':
            artificial=eye(m.nr,mu,format='csc');zz=hstack([restrict,artificial,-artificial],format='csc')
            h=high(zz,np.r_[np.zeros(len(cols)),np.ones(2*mu)]);assert h.modelStatusToString(h.getModelStatus())=='Optimal'
        y=np.array(h.getSolution().row_dual);price=A.T@y;price[ix]=-1e30
        new=np.flatnonzero(price>5e-10)
        if not len(new):
            assert status=='Optimal',(it,status,h.getObjectiveValue())
            bas=h.getBasis();sol=[(t,str(d))for (t,d),s in zip(cols,bas.col_status)if s.value==1]+[('r',str(j)) for j,s in enumerate(bas.row_status)if s.value==1]
            assert len(sol)==m.nr
            out.write_text(json.dumps({'status':'Optimal','basis':sol,'proposal_objective':str(h.getObjectiveValue()/10000)},separators=(',',':'))+'\n');print(out.stem,it,len(ix),h.getObjectiveValue()/10000,flush=True);return
        new=new[np.argsort(price[new])[-1200:]]
        guesses.update(allkeys[new])
    raise RuntimeError('pricing cap')
if __name__=='__main__':
    n=int(sys.argv[1]);mode=sys.argv[2]
    for tr in ('T1','T2'):
        for cap in ('Theta','BandCnt','PW'):
            out=ROOT/'hybrid_phys'/'witnesses'/f'{n}_{mode}_{tr}_{cap}.json'
            # Run all requested controls with numerically conditioned proposal bases.
            run(n,mode,tr,cap,out)
