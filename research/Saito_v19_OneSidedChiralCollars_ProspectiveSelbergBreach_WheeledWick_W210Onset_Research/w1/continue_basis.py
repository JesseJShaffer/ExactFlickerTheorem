"""Extend a smaller optimal simplex basis by adding new donor columns."""
from discover import *
from reduce import mobius
from scipy.optimize._highspy import _core as hs
def run(old,new):
    d0=geom(old);d=geom(new)
    if sealed_file(new).exists():return
    A,b,c,keys,rr,rows,_=d; T=mobius(rows,*new[:2]);eq=(T@A).tocsc();eq.eliminate_zeros();bh=T@b.astype('i8')
    where={(int(k),int(r)):i for i,(k,r)in enumerate(zip(keys,rr))}
    fixed=np.array([where[int(k),int(r)]for k,r in zip(d0[3],d0[4])],dtype='i')
    remaining=np.ones(len(c),bool);remaining[fixed]=False;add=np.flatnonzero(remaining)
    opt=hs._Highs();opt.setOptionValue('output_flag',False);opt.setOptionValue('threads',1);opt.setOptionValue('solver','ipm')
    sub=eq[:,fixed].tocsc().astype(float);lp=hs.HighsLp();lp.num_col_=len(fixed);lp.num_row_=len(b)
    lp.col_cost_=c[fixed].astype(float);lp.col_lower_=np.zeros(len(fixed));lp.col_upper_=np.full(len(fixed),np.inf);lp.row_lower_=bh.astype(float);lp.row_upper_=bh.astype(float)
    lp.a_matrix_.format_=hs.MatrixFormat.kColwise;lp.a_matrix_.start_=sub.indptr;lp.a_matrix_.index_=sub.indices;lp.a_matrix_.value_=sub.data
    opt.passModel(lp);t=time.monotonic();opt.run();assert opt.getModelStatus()==hs.HighsModelStatus.kOptimal
    print('continuation seed',old,opt.getObjectiveValue(),round(time.monotonic()-t,1),flush=True)
    sub=eq[:,add].tocsc().astype(float)
    opt.addCols(len(add),c[add].astype(float),np.zeros(len(add)),np.full(len(add),np.inf),sub.nnz,sub.indptr,sub.indices,sub.data)
    opt.setOptionValue('solver','simplex');opt.setOptionValue('simplex_strategy',4);opt.setOptionValue('time_limit',700.0);opt.run()
    if opt.getModelStatus()!=hs.HighsModelStatus.kOptimal:
        print('continuation status',opt.getModelStatus(),round(time.monotonic()-t,1),flush=True);return
    s=opt.getSolution();xv=np.zeros(len(c));xv[np.r_[fixed,add]]=np.asarray(s.col_value);yv=T.T@np.asarray(s.row_dual)
    print('continuation candidate',new,opt.getObjectiveValue(),round(time.monotonic()-t,1),flush=True)
    x,y=reconstruct(new,d,xv,yv);packcert(new,x,y);print('continuation exact',new,round(time.monotonic()-t,1),flush=True)
if __name__=='__main__':
    n,w,g,l,o,k0,k=map(int,sys.argv[1:]);run((n,w,g,l,o,k0,0),(n,w,g,l,o,k,0))
