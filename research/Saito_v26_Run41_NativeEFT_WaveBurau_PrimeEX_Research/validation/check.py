from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parents[1];sys.path.insert(0,str(ROOT))
import lean_check
def bounds():
 counters=Counter()
 for q in range(1,38):
  for d in range(1,13):
   period=d*q
   for L in range(q):
    # One full joint period, together with two translated endpoints.
    for a in (*range(1,period+1),period+1,2*period+1):
     u=(a-1)//q+1
     assert q*u<a+L if q-L<=(a-1)%q else q*u>=a+L
     physical=(u%d==0 and q*u<a+L)
     assert physical==(period-L<=(a-1)%period)
     assert q*u>=a and q*(u-1)<a
     counters['joint_phase_cells']+=1
     if physical:counters['positive_lifted_hits']+=1
 for P in range(2,26):
  for X in range(1,32):
   a=lambda n: F(-1 if n%2 else 3,n+2) if n==1 or n>=P else F(0)
   w=lambda n:F(n*n+5,n+1)
   assert sum((a(n)*w(n) for n in range(1,X+1)),F(0))==a(1)*w(1)+sum((a(n)*w(n) for n in range(P,X+1)),F(0))
   counters['desert_sum_frames']+=1
 for n in range(0,8):
  for m in range(1,9):
   for t in (F(0),F(-3,7),F(41,10),F(6)):
    total=alt=upper=altupper=F(0)
    for i in range(n):
     for j in range(n):
      D=F(i+m*j+2,m);R=F(m-i-j,1+i+j);G=F(1 if i==j else -1,1+i+j)
      xx=F((i-m)*(j-m),m*m)
      total+=xx*(D+R);alt+=xx*((D+t*G)+(R-t*G))
      upper+=xx*(2*(D+t*G)-(D+R));altupper+=xx*(D-R+2*t*G)
    assert total==alt and upper==altupper
    counters['exact_matrix_receiver_frames']+=1
 return dict(static=lean_check.scan(),direct_controls=dict(counters),kernel_execution='Requires pinned Lean 4.36.0 project. See --lean-project.')
if __name__=='__main__':(ROOT/'validation/blueprints.json').write_text(json.dumps(bounds(),indent=2,sort_keys=True)+'\n')
