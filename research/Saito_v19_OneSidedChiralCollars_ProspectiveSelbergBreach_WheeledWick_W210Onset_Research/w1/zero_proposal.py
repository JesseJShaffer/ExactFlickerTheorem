"""Search a zero-target face with a seeded generic secondary cost; reprice against original min P1."""
import sys,time
from discover import *
from reduce import mobius
def run(case):
 if sealed_file(case).exists():return
 d=geom(case);A,b,c,keys,rails,rows,meta=d;T=mobius(rows,*case[:2]);eq=T@A;eq.eliminate_zeros();bh=T@b.astype('i8');js=np.flatnonzero(c==0)
 rand=np.random.default_rng(19).uniform(size=len(js));t=time.monotonic()
 r=linprog(rand,A_eq=eq[:,js],b_eq=bh,bounds=(0,None),method='highs-ipm',options={'threads':1,'time_limit':150})
 print('random-primal',case,r.status,round(time.monotonic()-t,1),flush=True)
 if r.success:
    x=np.zeros(len(c));x[js]=r.x;X,Y=reconstruct(case,d,x,np.zeros(len(b)));packcert(case,X,Y);print('zero certified',case,round(time.monotonic()-t,1),flush=True)
if __name__=='__main__':
    run(tuple(map(int,sys.argv[1:])))
