"""Search the full dual stationary affine space and separate negative Gram directions."""
from search_context import output
from mixed import *
from cone_plugin import info
from scipy.optimize import linprog
from scipy.sparse import vstack,hstack
from pathlib import Path
import sys,json
def trial(n,b,sel):
 j=Mixed(n,b);v=j.stdv if sel=='std' else unpack(HERE/'seeds'/f'D{n}_{b}.bin')
 _,a=info(n,b,j,v);P=json.load(open(output(f'saturated_{n}_{b}_{sel}.raw')));sd=P[0];xx=dict(P[1])
 # Legal tight scalar prices and all free Gram matrix coefficients.
 rowids=[];ii=[];jj=[];vv=[]
 for i,(rhs,den,co)in enumerate(j.raw):
  if sum(xx.get(h,0)*c for h,c in co.items())!=rhs*sd:continue
  t=len(rowids);rowids.append(i)
  for h,c in co.items():ii.append(h);jj.append(t);vv.append(c/den)
 keys=[];idx=len(rowids);bases=[]
 for B in a['blocks']:
  k=len(B['M']);mat={}
  for h in range(k):
   for f in range(h+1):mat[h,f]=idx;keys.append((h,f));idx+=1
  for col,ix in B['features']:
   for h in ix:
    for f in ix:
     if f<=h:ii.append(col);jj.append(mat[h,f]);vv.append(1+(f!=h))
  bases.append(mat)
 N=len(a['caps'])
 A=coo_matrix((vv,(ii,jj)),shape=(N,idx+1)).tocsr();c=np.array([z/QPRICE for z in a['price_hi']])
 lo=[i for i in range(N)if xx.get(i,0)>0];hi=[i for i in range(N)if xx.get(i,0)<sd*j.cap[i]]
 ineq=vstack([A[lo,:],-A[hi,:]],format='csr');rhs=np.r_[c[lo],-c[hi]]
 rr=[];cc=[];dd=[];count=0
 def add(i,vec):
  nonlocal count;mat=bases[i]
  for (h,f),y in mat.items():
   if vec[h] and vec[f]:rr.append(count);cc.append(y);dd.append(-vec[h]*vec[f]*(1+(h!=f)))
  rr.append(count);cc.append(idx);dd.append(sum(z*z for z in vec));count+=1
 for i,B in enumerate(a['blocks']):
  k=len(B['M'])
  for h in range(k):
   w=np.zeros(k);w[h]=1;add(i,w)
   for f in range(h):
    for sg in [-1,1]:
     w[f]=sg;add(i,w)
    w[f]=0
 bound=[(0,100)]*len(rowids)+[(-5,5)]*(len(keys)+1);objective=[0]*idx+[-1]
 print('size',N,len(rowids),len(keys),len(hi),len(lo),flush=True)
 sums=None;mass=0
 for rep in range(70):
  G=coo_matrix((dd,(rr,cc)),shape=(count,idx+1)).tocsr()
  sol=linprog(objective,A_ub=vstack([ineq,G],format='csr'),b_ub=np.r_[rhs,np.zeros(count)],bounds=bound,method='highs-ds',options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
  if sol.status!=0:print('failure',sol.message,flush=True);return
  t=-sol.fun;mats=[];worst=100
  for i,B in enumerate(a['blocks']):
   k=len(B['M']);z=np.zeros((k,k));base=bases[i]
   for (h,f),l in base.items():z[h,f]=z[f,h]=sol.x[l]
   ee,U=np.linalg.eigh(z);worst=min(worst,ee[0])
   for h,val in enumerate(ee):
    if val<max(t,0)-1e-10:add(i,U[:,h])
   mats.append(z.tolist())
  sums=sol.x.copy() if sums is None else 0.82*sums+sol.x;mass=0.82*mass+1
  mid=sums/mass;means=[]
  for i,B in enumerate(a['blocks']):
   k=len(B['M']);R=np.zeros((k,k))
   for (h,f),l in bases[i].items():R[h,f]=R[f,h]=mid[l]
   means.append(R)
  avg=min(np.linalg.eigvalsh(R)[0] for R in means)
  if avg>worst:
   mats=[R.tolist()for R in means];worst=avg;vector=mid
  else:vector=sol.x
  print('check',rep,t,worst,count,flush=True)
  if t<-1e-7 or worst>1e-8 or abs(worst-t)<1e-9:
   json.dump(dict(rows=list(zip(rowids,vector[:len(rowids)].tolist())),mats=mats,t=t,worst=worst),open(output(f'cone_dual_{n}_{b}_{sel}.json'),'w'));return
if __name__=='__main__':trial(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
