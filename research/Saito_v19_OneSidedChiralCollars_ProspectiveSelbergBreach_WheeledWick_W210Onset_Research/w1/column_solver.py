"""Restricted-master proposal with exact pricing over the original full collar."""
import sys, time
from discover import *
from reuse import read,release,bounds,embed_primal,embed_dual
from reduce import mobius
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
 if os.environ.get("SAITO_W1_WEAK_SUPPORT")=="1":
  # Add smooth donors of geometrically close weaker optimizers; lift along their
  # actual residue. This is source-only warm support; exact pricing retains all columns.
  by={int(v):j for j,v in enumerate(keys) if v>0}
  for level in range(l):
     schemes=[tuple(map(int,p.stem.split('_'))) for p in WIT.glob(f'{n}_{w}_{g}_{level}_{o}_*_0.gz')]
     for d0 in sorted(schemes,key=lambda f:abs(f[5]-k))[:2]:
         xp,_=read(release(d0));dd=geom(d0)
         for h in xp:
             key=int(dd[3][h])
             if key in by:keep[by[key]]=True
 for it in range(40):
    if sealed_file(case).exists():return
    ind=np.flatnonzero(keep)
    print('cg',case,it,'master',len(ind),'of',len(c),'elapsed',round(time.monotonic()-t,1),flush=True)
    res=linprog(c[ind],A_eq=eq[:,ind],b_eq=bh,bounds=(0,None),method='highs-ipm',options={'threads':1,'time_limit':60})
    if not res.success:print('halt',res.message,flush=True);return
    if abs(res.fun)<1e-8:
       xv=np.zeros(len(c));xv[ind]=res.x;xv[c>0]=0
       try:
          X,Y=reconstruct(case,d,xv,np.zeros(len(b)));packcert(case,X,Y)
          print('early exact zero',case,round(time.monotonic()-t,2),flush=True);return
       except AssertionError:pass
    yv=T.T@res.eqlin.marginals;rc=c-A.T@yv
    violations=np.flatnonzero((rc< -1e-6)&~keep)
    if not len(violations):
       xv=np.zeros(len(c));xv[ind]=res.x;X,Y=reconstruct(case,d,xv,yv);packcert(case,X,Y);print('done cg',case,res.fun,round(time.monotonic()-t,1),flush=True);return
    q=min(len(violations),int(len(x)*.3))
    s=violations if q==len(violations) else violations[np.argpartition(rc[violations]+1e-6*pr[violations],q)[:q]]
    keep[s]=True
if __name__=='__main__':
 cases=[tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
 with ProcessPoolExecutor(max_workers=int(sys.argv[2])) as ex:
    futures={ex.submit(solve,c):c for c in cases if not sealed_file(c).exists()}
    for f in as_completed(futures):
        try:f.result()
        except Exception as e:print("failed restricted master",futures[f],repr(e),flush=True)

