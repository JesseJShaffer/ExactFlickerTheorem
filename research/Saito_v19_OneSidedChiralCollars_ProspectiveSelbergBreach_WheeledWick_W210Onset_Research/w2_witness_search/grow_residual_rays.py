"""Column-generate rational signed Gram rays and re-solve the final mixed population exactly."""
from search_context import output
from mixed import *
from cone_plugin import info
from scipy.optimize._highspy._core import _Highs
from scipy.sparse import csr_matrix
from itertools import product
import json,sys
def model(n,b,sel,strength):
 j=Mixed(n,b);v=j.stdv if sel=='std'else unpack(HERE/'seeds'/f'D{n}_{b}.bin')
 N=len(j.cap);cap=j.cap[:];_,lowhigh=j.costs(v);low,_=j.costs(v);rhs=[];den=[];rows=[];eq=[]
 for h,k,z in j.raw:rhs.append(h);den.append(k);rows.append(z)
 idxs={}
 def coords(m,r,h):
  key=(m,r,h)
  if key not in idxs:
   idx=j.by if m==1 else j.modby[m];ids=tuple(ii for d in range(h,n+1,h)for ii in idx.get(d if m==1 else(d,r),()))
   idxs[key]=ids
  return idxs[key]
 blocks=[];rays=[];blockinfo=[]
 for m,r,sub in j.blocklist:
  es,gr=j.matrices[m,r];k=len(sub);ref={};indices=[]
  for s in range(k):
   for t in range(s+1):
    h=lcm(es[sub[s]],es[sub[t]]);ref[s,t]=len(rows);row=dict.fromkeys(coords(m,r,h),1);den.append(1);rhs.append(gr[sub[s]][sub[t]]);eq.append(len(rows));rows.append(row)
  blockinfo.append((ref,[es[i]for i in sub],k));dirs=[]
  for s in range(k):
   w=[0]*k;w[s]=1;dirs.append(tuple(w))
   for t in range(s):
    for t0 in ((1,-1) if strength>=1 else ()):
     for mag,a in ((1,1),)+(((1,2),(2,1)) if strength>=2 else ()):
      w[t]=t0*mag;w[s]=a;dirs.append(tuple(w))
     w[t]=0
  if strength>=3 and k<=5:
   dirs.extend(w for w in product((-1,0,1),repeat=k) if any(w) and next(q for q in w if q)>0 and sum(u!=0 for u in w)>2)
  for w in dict.fromkeys(dirs):
   col=len(cap);cap.append(max(1,max(gr[sub[s]][sub[s]]for s in range(k))))
   for (s,t),a in ref.items():
    z=w[s]*w[t]
    if z:rows[a][col]=z
   indices.append(col);rays.append([len(blocks),list(w)])
  blocks.append(indices)
 ptr=[0];idx=[];val=[]
 for i,co in enumerate(rows):
  for h,z in co.items():idx.append(h);val.append(z/den[i])
  ptr.append(len(idx))
 A=csr_matrix((val,idx,ptr),shape=(len(rows),len(cap))).tocsc();u=np.array([r/s for r,s in zip(rhs,den)]);l=np.full(len(rows),-np.inf);l[eq]=u[eq]
 hi=lowhigh+[0]*(len(cap)-N);solver=_Highs()
 for k,s in [('output_flag',False),('threads',1),('primal_feasibility_tolerance',1e-9),('dual_feasibility_tolerance',1e-9)]:solver.setOptionValue(k,s)
 solver.addRows(len(rows),l,u,0,np.zeros(len(rows)+1,'i'),np.zeros(0,'i'),np.zeros(0))
 solver.addCols(len(cap),-np.array([c/QPRICE for c in hi]),np.zeros(len(cap)),np.array(cap,'d'),A.nnz,A.indptr,A.indices,A.data);solver.run()
 if solver.getModelStatus()!=MS.kOptimal:print('fail LP',solver.getModelStatus(),flush=True);return
 # Price unused rational PSD atoms against the current equality dual. This is the
 # primal column-generation form of full-cone separation.
 original=None;directions=[set()for _ in j.blocklist]
 for block,w in rays:directions[block].add(tuple(w))
 for it in range(100):
  primal=solver.getSolution();sol=primal.col_value;obj=sum(z*(c/QPRICE) for z,c in zip(sol,hi))
  if original is None:original=obj
  gain=obj-original
  if it%4==0:print('iter',it,'objective',obj,'improvement',gain,'vars',len(cap),flush=True)
  if gain>1e-6 or it==99:break
  additions=[]
  for bi,(ref,es,k) in enumerate(blockinfo):
   Y=np.zeros((k,k))
   for (s,t),eqi in ref.items():Y[s,t]=Y[t,s]=-primal.row_dual[eqi]/(1+(s!=t))
   ev,V=np.linalg.eigh(Y)
   for t in np.where(ev<-1e-9)[0]:
    for scaled in (8,32,128):
     w=np.rint(V[:,t]/max(abs(V[:,t]))*scaled).astype(np.int32).tolist()
     d=gcd(*w);w=tuple(x//d for x in w)
     if next(q for q in w if q)<0:w=tuple(-x for x in w)
     if w in directions[bi] or np.asarray(w)@Y@np.asarray(w)>-1e-8:continue
     directions[bi].add(w);rays.append([bi,list(w)]);col=len(cap);cap.append(2*max(rhs[eqi] for (s,t),eqi in ref.items()if s==t));hi.append(0)
     co={}
     for (s,t),eqi in ref.items():
      v0=w[s]*w[t]
      if v0:rows[eqi][col]=v0;co[eqi]=v0
     additions.append(co);break
  if not additions:break
  ix=[];va=[];pr=[0]
  for co in additions:
   for row,val in co.items():ix.append(row);va.append(val)
   pr.append(len(ix))
  how=len(additions);solver.addCols(how,np.zeros(how),np.zeros(how),np.array(cap[-how:],'d'),len(ix),np.array(pr,'i'),np.array(ix,'i'),np.array(va,'d'));solver.run()
  if solver.getModelStatus()!=MS.kOptimal:print('bad additional step',solver.getModelStatus(),flush=True);return
 sol=solver.getSolution().col_value;obj=sum(z*(c/QPRICE)for z,c in zip(sol,hi))
 print('final num',n,b,sel,strength,obj,'active atoms',sum(t>1e-9 for t in sol[N:]),flush=True)
 basis=solver.getBasis();rr=[i for i,z in enumerate(basis.row_status)if z!=BS.kBasic];cc=[i for i,z in enumerate(basis.col_status)if z==BS.kBasic];up={i for i,z in enumerate(basis.col_status)if z==BS.kUpper}
 dim=len(rr);assert dim==len(cc);ic={k:i for i,k in enumerate(cc)};parts=[f'{dim} {dim}']
 for i in rr:
  co=rows[i];a={ic[k]:z for k,z in co.items()if k in ic};b0=rhs[i]-sum(z*cap[k]for k,z in co.items()if k in up)
  parts.append(f'{len(a)} {b0} '+' '.join(f'{k} {z}'for k,z in a.items()))
 parts.append('0 '*dim);xx={k:F(cap[k])for k in up}
 vals=[F(s)for s in subprocess.check_output([native('signed')],input='\n'.join(parts),text=True).split()]
 xx.update((k,z)for k,z in zip(cc,vals) if z)
 if any(z<=0 or z>cap[k]for k,z in xx.items()):print('wrong basis masses',flush=True);return
 cd=common_den(xx.values());xn={k:int(v*cd)for k,v in xx.items()};E=set(eq)
 for i,co in enumerate(rows):
  cnt=sum(z*xn.get(k,0)for k,z in co.items());req=rhs[i]*cd
  if cnt>req or(i in E and cnt!=req):print('wrong basis eq',flush=True);return
 p=F(sum(low[k]*q for k,q in xn.items()if k<N),QPRICE*cd);print('CERT',n,b,sel,strength,'ticks',ticks(p),'nres',sum(k>=N for k in xn),'denbits',cd.bit_length(),flush=True)
 x=[[k,s]for k,s in xn.items()if k<N];da=[[rays[k-N][0],rays[k-N][1],s]for k,s in xn.items()if k>=N]
 json.dump([cd,x,da],open(output(f'signed_residual_{n}_{b}_{sel}_{strength}.raw'),'w'),separators=(',',':'))
if __name__=='__main__':model(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))
