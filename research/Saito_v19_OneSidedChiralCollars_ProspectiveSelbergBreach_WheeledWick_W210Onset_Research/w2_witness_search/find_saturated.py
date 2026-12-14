"""Find and exactly solve a basic feasible mixed population on the all-Gram-saturated face."""
from search_context import output
from mixed import *
from cone_plugin import info
import json,sys,os,time
def fullface(n,b,sel):
 j=Mixed(n,b);base=len(j.raw)
 v=j.stdv if sel=='std' else unpack(HERE/'seeds'/f'D{n}_{b}.bin')
 targets={};blockids=[];sets={}
 for m,r,sub in j.blocklist:
  es,full=j.matrices[m,r];bid=[]
  for s,ei in enumerate(sub):
   for ej in sub[:s+1]:
    d=lcm(es[ei],es[ej]);key=(m,r,d)
    if key not in sets:
     idx=j.by if m==1 else j.modby[m]
     sets[key]=tuple(ii for dd in range(d,j.n+1,d)for ii in idx.get(dd if m==1 else (dd,r),()))
    g=sets[key];rhs=full[ei][ej]
    if g in targets and targets[g]!=rhs:
     print(n,b,sel,'inconsistent saturated face',flush=True);return
    targets[g]=rhs;bid.append(g)
  blockids.append(bid)
 for k,(inds,rhs) in enumerate(targets.items()):
  if not inds:continue
  j.raw.append((rhs,1,dict.fromkeys(inds,1)))
  j.raw.append((-rhs,1,dict.fromkeys(inds,-1)))
 try:rr,cc,uu,xx=j.propose(v)
 except ArithmeticError as e:print(n,b,sel,'face reported infeasible',e,flush=True);return
 lo,hi=j.costs(v);ic={j:k for k,j in enumerate(cc)};m=len(cc);uu=set(uu);rows=[];pr=[];tr=[{}for _ in cc]
 for a,i in enumerate(rr):
  r,den,co=j.raw[i];A={ic[k]:w for k,w in co.items()if k in ic}
  for k,w in A.items():tr[k][a]=w
  rows.append(A);pr.append(r-sum(w*j.cap[k]for k,w in co.items()if k in uu))
 def solve(mat,bs):
  inp=[f'{m} {m}']+[f'{len(a)} {r} '+' '.join(f'{k} {w}'for k,w in a.items())for a,r in zip(mat,bs)]+['0 '*m]
  return [F(z)for z in subprocess.check_output([native('signed')],input='\n'.join(inp),text=True).split()]
 xbasic=solve(rows,pr)
 x=[F(0)]*len(j.cap)
 for k in uu:x[k]=F(j.cap[k])
 for k,z in zip(cc,xbasic):x[k]=z
 if any(s<0 or s>c for s,c in zip(x,j.cap)):
  print(n,b,sel,'basis has invalid nonnegative masses',flush=True);return
 for r,den,co in j.raw:
  if sum(w*x[k]for k,w in co.items())>r:
   print(n,b,sel,'violates exact resource',flush=True);return
 den=common_den(x)
 json.dump([den,[[k,int(z*den)]for k,z in enumerate(x)if z]],open(output(f'saturated_{n}_{b}_{sel}.raw'),'w'),separators=(',',':'))
 scale=1<<210
 out=dict(bits=210,x=[int(scale*s)for s in x],y=[0]*base,Y_factors=[[] for B in j.blocklist])
 path=output(f'saturated_{n}_{b}_{sel}.json');json.dump(out,open(path,'w'))
 yy=solve(tr,[hi[k]for k in cc]);yd={}
 for k,val in zip(rr,yy):
  if k<base:yd[k]=val/QPRICE
 dcost=F(sum(w*x[k]for k,w in enumerate(lo)),QPRICE)
 print(n,b,sel,'exact lower',ticks(dcost),'dimension',len(x),'basis',m,'supports',len(targets),flush=True)
 # Analyze each occurrence of a saturated Gram entry, with the unconstrained equality dual.
 vals={i:w/QPRICE for i,w in zip(rr,yy)if w}
 users=defaultdict(list)
 for i,bid in enumerate(blockids):
  k=len(j.blocklist[i][2]);ts=0
  for s in range(k):
   for t in range(s+1):users[bid[ts]].append((i,s,t));ts+=1
 mats=[np.zeros((len(B[2]),)*2)for B in j.blocklist]
 z=base
 for g in targets:
  if not g:continue
  coef=vals.get(z,0)-vals.get(z+1,0);z+=2
  for i,s,t in users[g]:
   y=float(coef)/(len(users[g])*(1+(s!=t)));mats[i][s,t]=mats[i][t,s]=y
 print('negative dual',sum(x<0 for x in yd.values()),'least aggregate PSD eigen',min(np.linalg.eigvalsh(Y)[0] for Y in mats),flush=True)
 # A compact physical-free starting point for a ratio-independent supporting hyperplane search.
 json.dump({'raw_dual':{k:str(v)for k,v in yd.items()},'saturated_prices':[str(vals.get(base+2*k,0)-vals.get(base+2*k+1,0))for k,g in enumerate(k for k in targets if k)]},open(path.replace('.json','.polar'),'w'))
if __name__=='__main__':
 for spec in sys.argv[1:]:
  n,b,s=spec.split(':');n,b=int(n),int(b)
  if Path(output(f'saturated_{n}_{b}_{s}.raw')).exists():continue
  if s=='opt' and not (HERE/'seeds'/f'D{n}_{b}.bin').exists():continue
  fullface(n,b,s)
