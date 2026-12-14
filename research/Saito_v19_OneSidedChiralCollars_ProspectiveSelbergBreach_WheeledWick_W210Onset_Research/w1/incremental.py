"""Restricted-master proposal with exact pricing over the original full collar."""
import sys, time
from discover import *
from reuse import read,release,bounds,embed_primal,embed_dual
from reduce import mobius
class IncrementalMaster:
 def __init__(self,matrix,rhs,cost):
    from scipy.optimize._highspy import _core as hs
    self.hs=hs;self.matrix=matrix.tocsc();self.rhs=rhs.astype(float);self.cost=cost
    self.indices=[];self.opt=hs._Highs()
    self.opt.setOptionValue("output_flag",False);self.opt.setOptionValue("threads",1)
 def add_and_solve(self,indices):
    h=self.hs;opt=self.opt
    cols=self.matrix[:,indices].astype(float).tocsc();nr,nc=cols.shape
    first=not self.indices
    if first:
       lp=h.HighsLp();lp.num_row_=nr;lp.num_col_=nc;lp.col_cost_=self.cost[indices].astype(float)
       lp.col_lower_=np.zeros(nc);lp.col_upper_=np.full(nc,np.inf);lp.row_lower_=self.rhs;lp.row_upper_=self.rhs
       lp.a_matrix_.format_=h.MatrixFormat.kColwise;lp.a_matrix_.start_=cols.indptr;lp.a_matrix_.index_=cols.indices;lp.a_matrix_.value_=cols.data
       opt.passModel(lp)
    else:
       opt.addCols(nc,self.cost[indices].astype(float),np.zeros(nc),np.full(nc,np.inf),cols.nnz,cols.indptr,cols.indices,cols.data)
    self.indices.extend(indices.tolist())
    opt.setOptionValue("solver","ipm" if first or nc>400 else "simplex")
    opt.run()
    assert opt.getModelStatus()==h.HighsModelStatus.kOptimal
    sol=opt.getSolution()
    return np.asarray(sol.col_value),np.asarray(sol.row_dual),opt.getObjectiveValue()

def solve(case):
 if sealed_file(case).exists():return
 t=time.monotonic();d=geom(case);A,b,c,keys,rs,rows,meta=d;n,w,g,l,o,k,_=case
 lo,hi=bounds(case);cs=[]
 for p in (HERE/'certificates').glob(f'{n}_{w}_{g}_{l}_*_0.gz'):
    s=tuple(map(int,p.stem.split('_')));a,z=bounds(s)
    if lo<=a and z<=hi and s!=case:cs.append((z-a,s))
 if not cs:return None
 src=max(cs)[1];X,Y=read(release(src));x=embed_primal(case,d,src,X)
 # preferentially include severely underpriced columns introduced since narrower law;
 # eligible equality columns drawn deterministically without solving any label
 yv=np.zeros(A.shape[0]);yv[list(Y)]=list(map(float,Y.values()));rc=c-A.T@yv
 T=mobius(rows,n,w);eq=T@A;eq.eliminate_zeros();bh=T@b.astype('i8')
 pr=np.random.default_rng(2026).uniform(size=len(c))
 keep=np.zeros(len(c),bool);keep[list(x)]=True
 kmin=int(len(x)*.5);severe=np.flatnonzero(rc<-.00001);keep[severe]=True
 zero=np.flatnonzero((abs(rc)<1e-7)&~keep)
 if len(zero)>kmin:zero=zero[np.argpartition(pr[zero],kmin)[:kmin]]
 keep[zero]=True
 master=IncrementalMaster(eq,bh,c);add=np.flatnonzero(keep)
 for it in range(90):
    if sealed_file(case).exists():return
    xv0,vy,fun=master.add_and_solve(add)
    if abs(fun)<1e-8:
       xv=np.zeros(len(c));xv[master.indices]=xv0;xv[c>0]=0
       try:
          X,Y=reconstruct(case,d,xv,np.zeros(len(b)));packcert(case,X,Y)
          print('early exact zero',case,round(time.monotonic()-t,2),flush=True);return
       except AssertionError:pass
    yv=T.T@vy;rc=c-A.T@yv
    violations=np.flatnonzero((rc< -1e-6)&~keep)
    print('incremental',case,it,fun,len(violations),round(time.monotonic()-t,1),flush=True)
    if not len(violations):
       xv=np.zeros(len(c));xv[master.indices]=xv0;X,Y=reconstruct(case,d,xv,yv);packcert(case,X,Y);print('done incremental',case,fun,round(time.monotonic()-t,1),flush=True);return
    q=min(len(violations),int(len(x)*.3))
    s=violations if q==len(violations) else violations[np.argpartition(rc[violations]+1e-6*pr[violations],q)[:q]]
    keep[s]=True;add=s
if __name__=='__main__':
 cases=[tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
 with ProcessPoolExecutor(max_workers=int(sys.argv[2])) as ex:
    futures={ex.submit(solve,c):c for c in cases if not sealed_file(c).exists()}
    for f in as_completed(futures):
        try:f.result()
        except Exception as e:print("failed restricted master",futures[f],repr(e),flush=True)

