from h13model import Model
import numpy as np
from math import prod
from scipy.sparse import coo_matrix,csr_matrix,hstack,vstack
from scipy.optimize import linprog
class Compact(Model):
 def __init__(self,n,mode):
  super().__init__(n,mode); self.mode=mode
  m=len(self.D); M=len(self.M); rows=[];cols=[];vals=[];br=[];bc=[];bv=[];self.parts=[]
  self.iSmall=n-1;self.iU=n-1+M
  for j,d in enumerate(self.D):
   for i in np.flatnonzero(self.mixed[j]):
    rows.append(j);cols.append(i);vals.append(1)
  for ri in self.groups[0]:
   d=self.D[ri];mask=sum(1<<j for j,p in enumerate(self.sm) if d%p==0)
   ids=np.where((self.M&mask)==mask)[0]
   rows.extend([ri]*len(ids));cols.extend(n-1+ids);vals.extend([1]*len(ids))
  ix=self.iU
  for p,group in zip(self.bg,self.groups[1:]):
   l=sum(q*p<=2*n for q in self.sm);w=1<<l
   self.parts.append((p,ix,w));off=ix-self.iU
   for z in range(w):
    br.append(off+z);bc.append(ix+z);bv.append(1)
   for A in self.M:
    br.append(off+(A%w));bc.append(self.iSmall+A);bv.append(-1)
   for ri in group:
    d=self.D[ri];mask=sum(1<<j for j,a in enumerate(self.sm)if d%a==0)
    for z in range(w):
     if z&mask==mask:rows.append(ri);cols.append(ix+z);vals.append(1)
   ix+=w
  br.extend([ix-self.iU]*(1+len(self.parts)));bc.extend([self.iSmall]+[i for p,i,w in self.parts]);bv.extend([1]+[-1]*len(self.parts))
  self.A=coo_matrix((vals,(rows,cols)),shape=(m,ix)).tocsr()
  self.G=coo_matrix((bv,(br,bc)),shape=(ix-self.iU+1,ix)).tocsr()
 def compact_solve(self,caps=None, allow_prime=False):
  n=self.n;m=len(self.D);sz=self.A.shape[1]
  if caps is None:
   A=vstack([self.A,csr_matrix(np.r_[self.log,np.zeros(sz-n+1)])])
   A=hstack([A,csr_matrix((m+1,1))]);b=np.r_[self.b,self.B]
   G=vstack([hstack([self.G,csr_matrix((self.G.shape[0],1))]),hstack([csr_matrix(np.eye(n-1)),csr_matrix((n-1,sz-(n-1))),csr_matrix(-self.price[:,None])])])
   res=linprog(np.r_[np.zeros(sz),1.],A_eq=A,b_eq=b,A_ub=G,b_ub=np.zeros(G.shape[0]),bounds=(0,None),method='highs')
  else:
   res=linprog(np.r_[-self.log,np.zeros(sz-n+1)],A_eq=self.A,b_eq=self.b,A_ub=self.G,b_ub=np.zeros(self.G.shape[0]),bounds=[(0,c)for c in caps]+[(0,None)]*(sz-n+1),method='highs')
  assert res.success,(n,res.status,res.message)
  return res
 def decomposition(self,x):
  n=self.n;s=x[self.iSmall:self.iU].clip(0)
  small=[prod(p for i,p in enumerate(self.sm) if A>>i&1)for A in self.M]
  intervals=[[] for _ in self.M]; ebase=0.
  for p,idx,w in self.parts:
   for T in range(w):
    u=max(0.,x[idx+T]);alist=list(range(T,len(s),w))
    if T==0 and s[0]>1e-12:
     empt=min(s[0],u)
     # arcs of consecutive coverage on zero small atom
     st=ebase%s[0];end=st+empt
     if end<=s[0]:intervals[0].append((st,end,p))
     else:intervals[0].extend([(st,s[0],p),(0,end-s[0],p)])
     ebase+=empt;u-=empt;alist=alist[1:]
    for A in alist:
     if u<=1e-10:break
     if s[A]<1e-10:continue
     v=min(u,s[A]);intervals[A].append((0,v,p));u-=v
    assert u<1e-5
  for A,arr in enumerate(intervals):
   if s[A]<1e-9:continue
   cuts=sorted(set([0,s[A]]+[v for l,h,p in arr for v in (l,h)]))
   for l,h in zip(cuts,cuts[1:]):
    if h-l<1e-10:continue
    mid=(l+h)/2;r=small[A]*prod(p for lo,hi,p in arr if lo<=mid<hi)
    if r>1:self.add(r)
if __name__=='__main__':
 import time
 for n in (128,256,512):
  for mode in ('canonical','physical'):
   m=Compact(n,mode);t=time.monotonic();r=m.compact_solve();m.decomposition(r.x)
   print(n,mode,m.A.shape,r.fun,time.monotonic()-t,len(m.patterns),flush=True)
