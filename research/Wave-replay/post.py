"""Independent phase-min for small rows, and post-run endpoint / witness checks."""
import csv,sys,math,json,runpy,re
from pathlib import Path
root=Path(sys.argv[1])
suite=root/'Python/prime_gaps_merit20/gap_evolution_00_to_11_suite'
sys.path.insert(0,str(root/'research/LegendreHardeningLab_v364'))
from eft_set_spec import recursive_prime_wave_bank
phase=runpy.run_path(str(suite/'13_wave_first_incidence.py'))['phase_min']
src=recursive_prime_wave_bank(300000)
def lp(x):
 for p in src:
  if p*p>x:return x
  if x%p==0:return p
 raise ValueError
def prime_neighbor(x,d):
 while lp(x)!=x:x+=d
 return x
def flog(x):
 k=b=1
 while (k+1)*b<=x:k+=1;b*=k
 return k
def square(s,e):return math.isqrt(s)**2<s and e<=(math.isqrt(s)+1)**2
out=csv.writer(open('events.csv','w'))
out.writerow('W h type index start exclusive_end prev_prime next_prime gap floor_root fW fStart shell_low shell_high'.split())
owner=csv.writer(open('charges.csv','w'));owner.writerow('W h type start offset q u'.split())
for line in open('result.txt'):
 W,T,size,cols,a,b,c,d=map(int,line.split())
 assert size==len(recursive_prime_wave_bank(math.isqrt((T+2)*W-1)))
 for h,j,k in [(1,a,c),(2,b,d)]:
  if W<=30:
   # Even and odd wave starts. Logical wave zero in second phase is positive t=1.
   if h==2: assert phase(W,0,1,1)[0] is None
   v=[phase(W*h,i*W,1,j//h)[0] for i in range(h)]
   assert min(t*h+i for i,t in enumerate(v) if t is not None)==j
  for label,t in [('aligned',j),('square',k)]:
   assert 0<t<=T
   s=W*t;e=s+W*h
   assert label!='square' or square(s,e)
   for x in range(s,e):
    q=lp(x);assert x>q
    owner.writerow([W,h,label,s,x-s,q,x//q])
   p=prime_neighbor(s-1,-1);r=prime_neighbor(e,1)
   out.writerow([W,h,label,t,s,e,p,r,r-p,math.isqrt(s),flog(W),flog(s),(h+1)*W//2,math.isqrt((k-1)*W-1)])
db=[]
for line in open(suite/'allgaps.sql'):
 m=re.search(r"VALUES\((\d+),([01]),'C','F','C'.*,'(\d+)'\);",line)
 if m:
  g,b,p=map(int,m.groups());db.append((p,g,b))
db.sort()
for W in [720,2310,5040]:
 for h in [1,2]:
  print(W,h,next(((p,g) for p,g,b in db if b and g>W*h),None),next(((p,g,(p//W+1)*W) for p,g,b in db if (p//W+1+h)*W<=p+g),None))
