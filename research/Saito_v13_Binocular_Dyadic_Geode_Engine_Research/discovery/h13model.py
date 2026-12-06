import numpy as np,sys,glob,time,itertools
from math import isqrt,prod,log
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack,hstack,eye,csr_matrix
from scipy.optimize._highspy._core import _Highs,HighsLp
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'dyadic'))
from arithmetic import primes_to
class Model:
 def __init__(self,n,mode):
  self.n=n;self.ps=ps=primes_to(n);self.D=ds=[d for d in range(1,2*n+1) if prod(p for p in ps if d%p==0)==d]
  self.L=L=n*n;U=L+2*n
  self.b=np.array([2*n/d if mode=='canonical' else (U//d-L//d) for d in ds]);self.btrue=[str(2*n)+'/'+str(d) if mode=='canonical' else str(U//d-L//d) for d in ds]
  self.mixed=np.array([[int(d0%d==0) for d0 in range(2,n+1)]for d in ds])
  self.log=np.log(L/np.arange(2,n+1))
  self.price=2*n/(np.arange(2,n+1)*self.log)
  B=2*n*log(L);self.valuations=[]
  for p in ps:
   j=p;e=0
   while j<=U:e+=U//j-L//j;j*=p
   B-=(2*n/(p-1) if mode=="canonical" else e)*log(p);self.valuations.append(e)
  self.B=B
  sm=[p for p in ps if p<=isqrt(2*n)];bg=[p for p in ps if p>isqrt(2*n)]
  self.sm=sm;self.bg=bg;masks=np.arange(1<<len(sm));self.M=masks
  dsSmall=np.array([sum(1<<i for i,p in enumerate(sm) if d%p==0) for d in ds])
  scale=1<<len(sm);allg=[1]+bg
  self.groups=[np.array([i for i,d in enumerate(ds) if (g!=1 and d%g==0) or (g==1 and not any(d%p==0 for p in bg))],dtype=int)for g in allg]
  self.stacks=[((masks[:,None]&dsSmall[ids][None,:])==dsSmall[ids][None,:]).astype(np.int8) for ids in self.groups]
  self.patterns={};self.pextra=0
  for r in [*range(2,n+1),*[p*q for p in ps for q in ps if p<q and p*q<=2*n],prod(ps)]:self.add(r)
 def add(self,r):
  if r not in self.patterns:self.patterns[r]=[int(r%d==0) for d in self.D]
