"""Polish a strictly positive dual proposal and export dyadic Gram factors for exact verification."""
from search_context import output
from mixed import *
from cone_plugin import info
from scipy.optimize import linprog
from scipy.sparse import hstack,vstack
import json,sys,mpmath as mp
def polish(n,b,sel):
 j=Mixed(n,b);v=j.stdv if sel=='std'else unpack(HERE/'seeds'/f'D{n}_{b}.bin')
 j,a=info(n,b,j,v)
 raw=json.load(open(output(f'saturated_{n}_{b}_{sel}.raw')));sd=raw[0];num=dict(raw[1]);N=len(j.dr)
 x=[F(num.get(k,0),sd)for k in range(N)]
 p=json.load(open(output(f'cone_dual_{n}_{b}_{sel}.json')));target=1<<210
 if p['worst']<1e-10:print('non-strict baseline');return
 rows=[i for i,z in p['rows']];y=[F.from_float(z)for i,z in p['rows']]
 params=y.copy();inc=[];rhs=[]
 for i in rows:
  r,d,co=j.raw[i];inc.append({h:F(v,d)for h,v in co.items()});rhs.append(F(r,d))
 bases=[]
 for B,Y in zip(a['blocks'],p['mats']):
  k=len(Y);base={};occ={}
  for col,ix in B['features']:
   for s in ix:
    for t in ix:
     if t<=s:occ.setdefault((s,t),[]).append(col)
  for s in range(k):
   for t in range(s+1):
    factor=1+(s!=t);base[s,t]=len(params);params.append(F.from_float(Y[s][t]))
    inc.append(dict.fromkeys(occ.get((s,t),[]),factor));rhs.append(B['M'][s][t]*factor)
  bases.append(base)
 ii=[];jj=[];vv=[]
 for i,co in enumerate(inc):
  for h,c in co.items():ii.append(h);jj.append(i);vv.append(float(c))
 A=coo_matrix((vv,(ii,jj)),shape=(N,len(inc))).tocsr()
 ci=[F(c,QPRICE)for c in a['price_hi']];goal=sum(z*x0 for z,x0 in zip(a['price_lo'],x))/QPRICE
 lo=[i for i in range(N) if x[i]>0];hi=[i for i in range(N)if x[i]<j.cap[i]]
 def residual(par):
  grad=[-c for c in ci];d=F()
  for i,u in enumerate(par):
   if u:
    for h,v in inc[i].items():grad[h]+=u*v
    d+=u*rhs[i]
  d+=sum(c*max(0,-s)for c,s in zip(j.cap,grad))
  return d-goal,grad
 for bp in (30,40,50,65,78,90,105):
  gap,z=residual(params);print('tick gap',bp,float(gap*(1<<66)),flush=True)
  if gap*(1<<66)<F(1,1000):break
  e=F(1,1<<bp);dn=[k for k in lo if z[k]>-e*4096];up=[k for k in hi if z[k]<e*4096]
  M=vstack([A[dn,:],-A[up,:]],format='csr');M=hstack([M,-np.ones((M.shape[0],1))],format='csr')
  bb=np.r_[[-float(z[k]/e)for k in dn],[float(z[k]/e)for k in up]]
  bounds=[(max(-32,-float(params[i]/e)),32)if i<len(rows)else(-32,32)for i in range(len(params))]+[(0,None)]
  opt=linprog([0]*len(params)+[1],A_ub=M,b_ub=bb,bounds=bounds,method='highs-ds',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
  if opt.status!=0:print(opt.message,flush=True);break
  pp=[u+e*F.from_float(v)for u,v in zip(params,opt.x)];pp[:len(rows)]=[max(F(0),u)for u in pp[:len(rows)]]
  ng,_=residual(pp)
  if ng<gap:params=pp
 out=dict(bits=210,x=[int(v*target)for v in x],y=[0]*len(j.raw),Y_factors=[])
 for i,k in enumerate(rows):out['y'][k]=int(target*params[i]*rhs[i])
 mp.mp.dps=105
 for B,base in zip(a['blocks'],bases):
  k=len(B['M']);Y=mp.matrix(k)
  for (s,t),i in base.items():u=params[i];Y[s,t]=Y[t,s]=mp.mpf(u.numerator)/u.denominator
  R=mp.cholesky(Y)
  out['Y_factors'].append([[int(R[h,s]*target)for h in range(k)]for s in range(k)])
 json.dump(out,open(output(f'cone_price_{n}_{b}_{sel}.json'),'w'))
if __name__=='__main__':polish(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
