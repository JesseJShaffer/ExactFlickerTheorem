import sys,json,glob
from pathlib import Path
from math import log,floor
from fractions import Fraction as F
import numpy as np
from scipy.sparse import csc_matrix
from scipy.optimize._highspy._core import _Highs,HighsLp,MatrixFormat
R=Path(__file__).resolve().parents[1];outdir=Path(sys.argv[1]);outdir.mkdir(exist_ok=True,parents=True);sys.path.insert(0,str(R/'hybrid'));from run import Problem
for n in (128,256,512):
 for mode in ('canonical','physical'):
  pr=Problem(n,mode);f=R/'hybrid'/f'proposal_{n}_{mode}.txt';doc=json.loads(f.read_text())
  pats=sorted({int(s)for c in doc['cert'].values()for tag,s in c['basis']if tag=='s'})
  from h13compact import Compact
  from scipy.sparse import hstack,csr_matrix
  from scipy.optimize import linprog
  m=Compact(n,mode);out={}
  for key in ('rate_one','all_forced'):
   caps={d:(floor(1000000*2*n/(d*log(n*n/d))) if key=='rate_one' else pr.fixed[d])for d in pr.raw}
   cap=[caps[d]/1000000 if key=='rate_one' else caps[d] for d in range(2,n+1)]
   A=hstack((m.A,csr_matrix(np.r_[1.,np.zeros(len(pr.D)-1)][:,None])));G=hstack((m.G,csr_matrix((m.G.shape[0],1))))
   res=linprog(np.r_[-m.log,np.zeros(m.A.shape[1]-n+1),-log(n*n)],A_eq=A,b_eq=m.b,A_ub=G,b_ub=np.zeros(G.shape[0]),bounds=[(0,c)for c in cap]+[(0,None)]*(A.shape[1]-len(cap)),method='highs')
   assert res.success; m.decomposition(res.x);pats=sorted(m.patterns)
   cs=[('p',1)]+[('x',i)for i in range(2,n+1)]+[('s',i)for i in pats]
   A=csc_matrix(np.array([[int(a%d==0)for tag,a in cs] for d in pr.D]));lp=HighsLp();lp.num_col_=len(cs);lp.num_row_=len(pr.D);lp.col_lower_=np.zeros(len(cs));lp.col_cost_=np.array([-log(n*n/a)if tag!='s' else 0 for tag,a in cs]);lp.row_lower_=np.array(list(map(float,pr.b)));lp.row_upper_=lp.row_lower_;lp.a_matrix_.format_=MatrixFormat.kColwise;lp.a_matrix_.start_=A.indptr;lp.a_matrix_.index_=A.indices;lp.a_matrix_.value_=A.data
   lim=[(caps[a]/1000000 if key=='rate_one' else caps[a])if tag=='x' else 1e30 for tag,a in cs]
   lp.col_upper_=np.array(lim);opt=_Highs();opt.setOptionValue('output_flag',False);opt.passModel(lp);opt.run();B=sum(v*log(p)for p,v in pr.B.items())
   print(n,mode,key,opt.modelStatusToString(opt.getModelStatus()),-opt.getObjectiveValue()-B,flush=True)
   ba=opt.getBasis();basic=[];upper=[]
   for j,s in enumerate(ba.col_status):
    if s.value==1:basic.append([cs[j][0],str(cs[j][1])])
    if s.value==2 and lim[j]>0:upper.append(cs[j][1]);assert cs[j][0]=='x'
   for j,s in enumerate(ba.row_status):
    if s.value==1:basic.append(['a',str(j)])
   out[key]={'basis':basic,'upper':upper}
   if key=='rate_one':out[key]['capacity_millionths']=caps
  (outdir/f'extension_{n}_{mode}.txt').write_text(json.dumps(out,separators=(',',':'))+'\n')
