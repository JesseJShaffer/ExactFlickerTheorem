from post_budget import *
from fractions import Fraction as F
def solve(n,w):
 f=BASE/'post'/f'{n}_{w}_OMEGA3_0.json'
 if f.exists():return
 l=n*n;bl,bh=Bint(n,w)
 opts=[(1,96*n,3),(l-8*n,l+2*n,3)]
 a,b,rr,keys,base=matrix(n,w,'OMEGA3',0,opts[0])
 aa,_,_,kk,_=matrix(n,w,'OMEGA3',0,opts[1])
 a=sparse.hstack((a,aa[:,base:]),format='csc');keys=np.concatenate((keys,kk[base:]))
 # The incidence-only objective is fixed at zero, leaving slack in log charge.
 # Separately optimize for two feasible budgets with slack for reconstruction.
 off=a[:,1:];vv=np.array([logprice(n,int(k))[0]/SCALE for k in keys[1:]])
 mid=(bl+bh)/(2*SCALE)
 states=[]
 for delta in [-1,1]:
  eq=sparse.vstack((off,sparse.csr_matrix(vv[None,:])),format='csc')
  sol=linprog(np.zeros(eq.shape[1]),A_eq=eq,b_eq=np.append(b,mid+delta),bounds=(0,None),method='highs-ipm',options={'time_limit':120,'threads':1})
  print('omega wider',n,w,delta,sol.status,flush=True)
  if not sol.success:return
  law=exact_active(off,b,sol.x)
  if law is None or not incidence(off,b,law):print('recover failed',flush=True);return
  prices=[logprice(n,int(keys[j+1])) for j in law];z0=sum(v*pr[0] for v,pr in zip(law.values(),prices));z1=sum(v*pr[1] for v,pr in zip(law.values(),prices))
  if (delta<0 and z1>=bl) or (delta>0 and z0<=bh):return
  states.append({str(int(keys[j+1])):str(v) for j,v in law.items() if v})
 o=dict(N=n,W=w,universe='OMEGA3',parameter=0,union_generator=opts,evidence_class='RETROSPECTIVE_CONTROL',exact_B_interval=[str(F(bl,SCALE)),str(F(bh,SCALE))],lower='0',upper='0',down_tick66='0',up_tick66='0',x_lo=states[0],x_hi=states[1],y_ticks66={},charge_dual_ticks66='0')
 f.write_text(json.dumps(o,separators=(',',':'))+'\n')
if __name__=='__main__':
 for n,w in [(4096,6),(4096,30),(8192,6),(16384,6)]:solve(n,w)
