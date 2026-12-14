"""Repair finite upper prices on a saturated law using nonnegative rational Gram rays."""
from search_context import output
from mixed import *
from scipy.optimize import linprog
from scipy.sparse import hstack, vstack
import json,sys
def work(n,b,sel):
 j=Mixed(n,b);base=len(j.raw);v=j.stdv
 path=HERE/'seeds'/f'R{n}_{b}.bin'
 if not path.exists():path=HERE/'seeds'/f'G{n}_{b}.bin'
 if sel=='opt':
  v=unpack(HERE/'seeds'/f'D{n}_{b}.bin')
  path=HERE/'seeds'/f'O{n}_{b}.bin'
 res,x,_,_=j.forecast(v,path,False)
 P=F(res['shrink']);xx=[x.get(k,F())*P for k in range(len(j.dr))]
 face=json.load(open(output(f'saturated_{n}_{b}_{sel}.json')))
 xx=[F(z,1<<face['bits']) for z in face['x']]
 cl,hi=j.costs(v);c=[F(a,QPRICE)for a in hi]
 oo,stored=unpack(path.with_suffix('.compact'));y={i:F(int(v,16),1<<122) for i,v in stored}
 # Canonical PSD directions enrich the active ray dictionary.
 for m,r,ix in j.blocklist:
  es=[j.matrices[m,r][0][h]for h in ix];l=len(ix)
  for s in range(l):
   for t in range(s,l):
    for sg in ((1,) if s==t else (1,-1)):
     w=[0]*l;w[s]=1;w[t]=sg;j.square(m,r,w,es)
 # Extend each small clique using primitive integer rays in all rational octants.
 import itertools
 for m,r,ix in j.blocklist:
  k=len(ix);es=[j.matrices[m,r][0][h]for h in ix]
  if k<=4:
   rr=2 if k<=3 else 1
   for vv0 in itertools.product(range(-rr,rr+1),repeat=k):
    if not any(vv0) or next(z for z in vv0 if z)<0 or gcd(*vv0)!=1:continue
    j.square(m,r,vv0,es)
 idx=[]
 for i,(rhs,den,co) in enumerate(j.raw):
  slack=F(rhs)-sum(xx[k]*h for k,h in co.items());assert slack>=0
  if i in y or slack/den< F(1,1<<55):idx.append(i)
 jmap={i:h for h,i in enumerate(idx)}
 ii=[];jj=[];vv=[]
 for a,i in enumerate(idx):
  r,den,row=j.raw[i]
  for k,vv0 in row.items():ii.append(k);jj.append(a);vv.append(vv0/den)
 A=coo_matrix((vv,(ii,jj)),shape=(len(j.dr),len(idx))).tocsr()
 lower=[i for i,x0 in enumerate(xx)if x0>F(1,1<<65)]
 upper=[i for i,x0 in enumerate(xx)if j.cap[i]-x0>F(1,1<<65)]
 print('nvars',len(xx),'active rows',len(idx),'pos',len(lower),'canincrease',len(upper),flush=True)
 def price(y):
  grad=[-c0 for c0 in c]
  dual=F(0)
  for i,cc in y.items():
   rhs,den,co=j.raw[i];z=cc/den
   dual+=rhs*z
   for k,h in co.items():grad[k]+=h*z
  dual+=sum(cap*max(0,-s) for cap,s in zip(j.cap,grad))
  low=sum(a*ww for a,ww in zip(cl,xx))/QPRICE
  return grad,low,dual
 def emit(y):
  scale=1<<210;blocks=[[]for _ in j.blocklist];P={'bits':210,'x':[int(s*scale) for s in xx], 'y':[0]*base,'Y_factors':blocks}
  # The base receiver accepts vectors of partial-Gram cliques and positive scalar prices.
  for i,vv in y.items():
   if not vv:continue
   rhs,den,co=j.raw[i];u=vv/den
   if i<base:P['y'][i]=int(u*rhs*scale);continue
   typ,m,r,sub,vec=j.tags[i];assert typ=='gram'
   for k,(mm,rr,ix)in enumerate(j.blocklist):
    ids=[j.matrices[mm,rr][0][i]for i in ix]
    if (m,r)==(mm,rr) and all(e in ids for e in sub):
     # Use 280 fractional bits internally to protect very large raw selectors.
     sq=isqrt((u.numerator<<(2*310))//u.denominator)
     w=[0]*len(ix)
     for e,c0 in zip(sub,vec):w[ids.index(e)]=sq*c0//(1<<100)
     blocks[k].append(w);break
   else:raise ValueError(('no legal block',sub))
  json.dump(P,open(output(f'rational_ray_price_{n}_{b}_{sel}.json'),'w'))
 for bpow in (-1,10,24,35,47,58,78,92,110):
  res,l,u=price(y);gap=u-l;print('base',bpow,'gap ticks',float(gap*(1<<66)),'absolute',float(gap),'changed',len(y),flush=True)
  if gap*(1<<66)<F(1,100):emit(y);return
  eps=F(1<<-bpow,1) if bpow<0 else F(1,1<<bpow)
  # cap remote RHS for numerical conditioning, certify resulting prices on every original column.
  down=[k for k in lower if res[k]>-4096*eps];up=[k for k in upper if res[k]<4096*eps]
  M=vstack([A[down,:],-A[up,:]],format='csr');M=hstack([M, -np.ones((len(up)+len(down),1))],format='csr')
  rr=[float(-res[k]/eps) for k in down]+[float(res[k]/eps)for k in up]
  bounds=[(max(-4096,-float(y.get(i,0)/eps)),4096)for i in idx]+[(0,None)]
  ans=linprog([0]*len(idx)+[1],A_ub=M,b_ub=rr,bounds=bounds,method='highs-ds',options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
  if ans.status!=0:print('fail',ans.message,flush=True);break
  cand=y.copy()
  for i,z in zip(idx,ans.x):
   c0=max(F(0),y.get(i,F(0))+F.from_float(z)*eps)
   if c0:cand[i]=c0
   elif i in cand:del cand[i]
  _,lc,uc=price(cand)
  if uc<u:y=cand;print('new tick width',float((uc-lc)*(1<<66)),'t',ans.fun,flush=True)
  else:print('no progress',float(uc-u),'t',ans.fun,flush=True)
 emit(y)
if __name__=='__main__':work(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]if len(sys.argv)>3 else 'std')
