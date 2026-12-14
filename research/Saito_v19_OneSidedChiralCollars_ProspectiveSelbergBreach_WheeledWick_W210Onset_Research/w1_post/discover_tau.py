"""Unsealed discovery of critical cap numerators on the zero-prime face."""
from pathlib import Path
import sys,os
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'w1'))
import discover
from reduce import mobius
from solver import geom,np,linprog
from recover import reconstruct
from signs import proposal,spath
from time import monotonic
discover.WIT=HERE/'certificates'
def run(case):
    if discover.sealed_file(case).exists() or (case[6]==0 and spath(case).exists()):return
    t=monotonic();data=geom(case);a,b,c,keys,rails,rows,meta=data
    root=Path(os.environ.get('SAITO_W1_PROPOSAL_DIR','/tmp/v19_scope_checkpoints'))
    root.mkdir(exist_ok=True,parents=True);os.environ['SAITO_W1_PROPOSAL_DIR']=str(root)
    saved=root/('_'.join(map(str,case))+'.npz')
    if saved.exists():
        with np.load(saved) as p:x,y=p['x'],p['y']
    else:
        T=mobius(rows,*case[:2]);eq=T@a;eq.eliminate_zeros();rhs=T@b.astype('i8')
        r=linprog(c,A_eq=eq,b_eq=rhs,bounds=(0,None),method='highs-ipm',options={'threads':1,'time_limit':120})
        print('proposed',case,r.status,r.fun,round(monotonic()-t,1),flush=True)
        if not r.success:return
        x,y=r.x,T.T@r.eqlin.marginals
        np.savez_compressed(saved,x=x,y=y)
    priced_lower=proposal(case,data,y)
    if case[6]==0 and priced_lower:
        print('exact positive calibration-geometry sign',case,round(monotonic()-t,1),flush=True);return
    X,Y=reconstruct(case,data,x,y);discover.packcert(case,X,Y)
    print('priced',case,round(monotonic()-t,1),flush=True)
if __name__=='__main__':
    for s in Path(sys.argv[1]).read_text().splitlines():
        try:run(tuple(map(int,s.split())))
        except Exception as e:print('no cert',s,repr(e),flush=True)
