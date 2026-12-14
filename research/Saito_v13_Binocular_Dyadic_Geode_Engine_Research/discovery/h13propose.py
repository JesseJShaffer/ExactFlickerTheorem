"""Generate optional bases. Only exact certificates enter the release proof."""
from h13compact import Compact
import numpy as np,sys,json,glob
from math import prod
from pathlib import Path
from scipy.optimize._highspy._core import _Highs,HighsLp,MatrixFormat
from scipy.sparse import csc_matrix
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'dyadic'))
from predict import bank,count_sources
def sparse_dual(m,res):
 y=-res.eqlin.marginals[:len(m.D)];Y={d:v for d,v in zip(m.D,y)if abs(v)>1e-8}
 return {str(d):str(v)for d,v in Y.items()}

def basis(m,caps):
 pats=sorted(m.patterns);n=m.n;nd=n-1
 A=csc_matrix(np.column_stack((m.mixed,np.array([m.patterns[r]for r in pats]).T)));lp=HighsLp();lp.num_col_=A.shape[1];lp.num_row_=A.shape[0]
 lp.col_lower_=np.zeros(A.shape[1]);lp.col_upper_=np.r_[caps,np.full(len(pats),1e30)];lp.col_cost_=np.r_[-m.log,np.zeros(len(pats))];lp.row_lower_=m.b;lp.row_upper_=m.b
 lp.a_matrix_.format_=MatrixFormat.kColwise;lp.a_matrix_.start_=A.indptr;lp.a_matrix_.index_=A.indices;lp.a_matrix_.value_=A.data
 hi=_Highs(); hi.setOptionValue('output_flag',False);hi.passModel(lp);hi.run()
 assert hi.modelStatusToString(hi.getModelStatus())=='Optimal',hi.modelStatusToString(hi.getModelStatus())
 v=hi.getBasis();basic=[];upper=[]
 for i,s in enumerate(v.col_status):
  if s.value==1:basic.append(('x',i+2) if i<nd else ('s',str(pats[i-nd])))
  if s.value==2:
   assert i<nd
   if caps[i]>0:upper.append(i+2)
 for i,s in enumerate(v.row_status):
  if s.value==1:basic.append(('a',i))
 assert len(basic)==len(m.D)
 return basic,upper,-hi.getObjectiveValue()

def extract(m,kind,C,caps):
 if kind=='rate':cap=m.price*C
 else:cap=np.array(caps)
 v=m.compact_solve(cap);m.decomposition(v.x)
 b,u,cost=basis(m,cap)
 assert abs(cost+v.fun)<1e-5
 dy=sparse_dual(m,v)
 # Find tight smooth rows that determine the sparse optimal dual.
 y=np.array([-v0 for v0 in v.eqlin.marginals]);aa=[vv@y[js]for vv,js in zip(m.stacks,m.groups)]
 small,large=aa[0],np.array(aa[1:]);eq=[]
 for s in m.M:
  vals=large[:,s];inc=np.flatnonzero(vals < -1e-8)
  state=prod(p for j,p in enumerate(m.sm)if s>>j&1)*prod(m.bg[j]for j in inc)
  if state!=1 and abs(small[s]+sum(vals[inc]))<1e-7:eq.append(['s',str(state)])
  if abs(small[s]+sum(vals[inc]))<1e-7:
   for j in np.flatnonzero(abs(vals)<1e-8):eq.append(['s',str(state*m.bg[j])])
 for d in range(2,m.n+1):
  if cap[d-2]>0 and abs(m.log[d-2]-sum(y[i]for i,D in enumerate(m.D)if d%D==0))<1e-7:eq.append(['x',d])
 if kind!='rate':
  return {'basis':b,'upper':u,'rational_dual_ticks':{k:int(round(float(v)*10**9))for k,v in dy.items()}}
 # keep a full-rank subset of equations, and reduce runtime on replay
 from fractions import Fraction as F
 solved={};keep=[];keys=list(map(int,dy))
 for tag,st in eq:
  if not keys:break
  st=int(st);a=dict((j,F(1))for j,d in enumerate(keys)if st%d==0)
  while a:
   h=min(a);c=a[h]
   if h not in solved:
    solved[h]={k:v/c for k,v in a.items()};keep.append((tag,str(st)));break
   for k,v in solved[h].items():
    a[k]=a.get(k,0)-c*v
    if not a[k]:del a[k]
  if len(keep)==len(keys):break
 for i in range(len(keys)):
  if i not in solved:keep.append(('y',str(keys[i]),int(round(float(dy[str(keys[i])])*10**9))))
 assert len(keep)==len(keys)
 return {'basis':b,'upper':u,'dual_D':keys,'dual_equations':keep}

def compute(n,mode):
 m=Compact(n,mode)
 c,p,hd,src=bank(n);L=n*n;U=n*(n+2);raw=np.array([U//d-L//d for d in range(2,n+1)])
 forced=np.array([count_sources(L//d+1,U//d,c,p,hd,src)[2]for d in range(2,n+1)])
 def capacities(t):return np.where(np.arange(2,n+1)<=t,forced,raw)
 def value(t):return -m.compact_solve(capacities(t)).fun
 u=m.compact_solve();cstar=u.fun;m.decomposition(u.x)
 print('start',n,mode,cstar,flush=True)
 cert={'rate':extract(m,'rate',cstar,None)}
 lo,hi=1,n+1
 while lo+1<hi:
  z=(lo+hi)//2
  if value(z)<m.B:hi=z
  else:lo=z
 points=set([1,8,32,int(n**0.5),min(lo,n),min(hi,n),n])
 for t in sorted(points):
  cap=capacities(t);res=m.compact_solve(cap)
  cert[str(t)]=extract(m,'prefix',None,cap)
 print('finished',n,mode,hi,'support',len(m.patterns),flush=True)
 return {'cert':cert,'break':hi}
if __name__=='__main__':
 r=Path(sys.argv[1]);r.mkdir(exist_ok=True,parents=True)
 for n in (128,256,512):
  for mode in ('canonical','physical'):
   dest=r/f'proposal_{n}_{mode}.txt'
   if not dest.exists():dest.write_text(json.dumps(compute(n,mode),separators=(',',':'))+'\n')
