"""Price a homogeneous cap or sign from an interior dual before basis crossover."""
from discover_tau import *
from signs import proposal
from scipy.optimize._highspy import _core as hs
def price(case):
    a,b,c,keys,rails,rows,meta=d=geom(case)
    transform=mobius(rows,*case[:2]);eq=(transform@a).tocsc();eq.eliminate_zeros();eq=eq.astype(float)
    rhs=(transform@b.astype('i8')).astype(float)
    h=hs._Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
    h.setOptionValue('solver','ipm');h.setOptionValue('run_crossover','off')
    h.setOptionValue('ipm_optimality_tolerance',1e-6);h.setOptionValue('time_limit',300)
    p=hs.HighsLp();p.num_row_,p.num_col_=eq.shape
    p.col_cost_=c.astype(float);p.col_lower_=np.zeros(len(c));p.col_upper_=np.full(len(c),np.inf)
    p.row_lower_=rhs;p.row_upper_=rhs
    p.a_matrix_.format_=hs.MatrixFormat.kColwise;p.a_matrix_.start_=eq.indptr
    p.a_matrix_.index_=eq.indices;p.a_matrix_.value_=eq.data
    h.passModel(p);t=monotonic();h.run();s=h.getSolution()
    print('interior',case,h.getModelStatus(),h.getObjectiveValue(),round(monotonic()-t,1),flush=True)
    if len(s.row_dual)==len(b):
        y=transform.T@np.asarray(s.row_dual);v=proposal(case,d,y);print('exact lower saved',v,flush=True)
if __name__=='__main__':price(tuple(map(int,sys.argv[1:])))
