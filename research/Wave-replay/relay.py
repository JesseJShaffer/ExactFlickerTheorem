"""Read the projection and verify the shell relay, bracket and stacking formulas."""
import sys,math,runpy,re,csv
from pathlib import Path
root=Path(sys.argv[1]); suite=root/'Python/prime_gaps_merit20/gap_evolution_00_to_11_suite'
phase=runpy.run_path(str(suite/'13_wave_first_incidence.py'))['phase_min']
for w in [120,210]:
 assert phase(w,0,1,396738//w)[0] is None
def credit(w,h,J,n):
 t=n*n//w+1; H=max(0,(n+1)**2//w-t)
 return min(H//h,max(0,(J-t+h-1)//h))
out=csv.writer(open('relay.csv','w'))
out.writerow('W h JhSq low high guaranteed_live_at_high'.split())
for line in open('result.txt'):
 w,T,ps,u,j,k,s,d=map(int,line.split())
 for h,J in [(1,s),(2,d)]:
  lo=(h+1)*w//2;hi=math.isqrt((J-1)*w-1)
  assert credit(w,h,J,hi)>=1
  out.writerow([w,h,J,lo,hi,credit(w,h,J,hi)])
events=[]
for line in open(suite/'allgaps.sql'):
 m=re.search(r"VALUES\((\d+),[01],'C','[^']*','C'.*,(\d+),'(\d+)'\);",line)
 if m:
  g,d,p=m.groups()
  if len(p)<=2000:events.append((int(p),int(g)))
events.sort()
out=csv.writer(open('database_witnesses.csv','w'))
out.writerow('W h p q s exclusive_end'.split())
for w in [720,2310,5040,30030]:
 for h in (1,2):
  for p,g in events:
   s=(p//w+1)*w
   if p+1<=s and s+h*w<=p+g:
    out.writerow([w,h,p,p+g,s,s+h*w]);break
# Fill the transition between the width-6 pair guarantee and width 24.
# For height 3, phase starts indexed by t=3k+i. Check the two omitted starts too.
assert phase(6,0,1,2)[0] is None
first=min(3*t+i for i in range(3) if (t:=phase(18,6*i,1,300)[0]) is not None)
assert first==148
bands=[(1,1),(2,3),(3,5),(6,9),(9,16),(12,math.isqrt(147*6-1)),(24,72),(45,366),(315,295367)]
end=0
for a,b in bands:
 assert a<=end+1
 end=max(b,end)
assert end==295367
print('height 3 width 6:',first,'relay:',end)
