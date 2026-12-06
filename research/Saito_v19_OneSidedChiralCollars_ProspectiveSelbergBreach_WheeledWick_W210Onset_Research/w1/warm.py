"""Proposal-only shared-basis continuation along nested donor columns."""
from discover import *
from reuse import bounds
from scipy.optimize._highspy import _core as hs
def group(n,w,l,cases=None,workspace=None):
    jobs=cases or [(n,w,0,l,o,k,0) for o,ks in ((1,range(2,6)),(0,range(1,5)))for k in ks]
    work=max((c[5] if c[4]==0 else c[5]-1) for c in jobs)
    a,b,c,keys,rail,defs,meta=geom((n,w,0,l,0,max(1,work),0));A=a.astype(float).tocsc()
    lp=hs.HighsLp();lp.num_col_=a.shape[1];lp.num_row_=a.shape[0];lp.col_cost_=c.astype(float);lp.row_lower_=b.astype(float);lp.row_upper_=b.astype(float)
    lp.col_lower_=np.zeros(len(c));lp.col_upper_=np.full(len(c),float('inf'))
    lp.a_matrix_.format_=hs.MatrixFormat.kColwise;lp.a_matrix_.start_=A.indptr;lp.a_matrix_.index_=A.indices;lp.a_matrix_.value_=A.data
    opt=hs._Highs();opt.setOptionValue('output_flag',False);opt.setOptionValue('threads',1);opt.setOptionValue('solver','ipm');opt.passModel(lp)
    prev=np.ones(len(c),bool);first=True
    for case in jobs:
        if sealed_file(case).exists() and not workspace:continue
        t=time.monotonic();lo,hi=bounds(case);mask=(keys<0)|((keys>lo)&(keys<=hi));change=np.flatnonzero(mask!=prev).astype('i')
        if len(change):opt.changeColsBounds(len(change),change,np.zeros(len(change)),np.where(mask[change],float('inf'),0))
        prev=mask
        if not first:opt.setOptionValue('solver','simplex')
        opt.run();assert opt.getModelStatus()==hs.HighsModelStatus.kOptimal
        r=opt.getSolution();xv=np.asarray(r.col_value)[mask];yv=np.asarray(r.row_dual)
        sub=geom(case)
        assert np.array_equal(keys[mask],sub[3]) and np.array_equal(rail[mask],sub[4])
        first=False
        if not sealed_file(case).exists():
            x,y=reconstruct(case,sub,xv,yv);packcert(case,x,y)
        print('warm',case,opt.getObjectiveValue(),round(time.monotonic()-t,2),flush=True)
if __name__=='__main__':
    pairs=[tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
    with ProcessPoolExecutor(max_workers=int(sys.argv[2])) as ex:
        fs={ex.submit(group,*t):t for t in pairs}
        for j in as_completed(fs):
            try:j.result()
            except Exception as e:print('FAILED warm',fs[j],repr(e),flush=True)
