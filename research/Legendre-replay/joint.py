from pathlib import Path
import sys
from math import isqrt
from bisect import bisect_left
from collections import defaultdict
sys.path.insert(0,str(Path(sys.argv[1])/'research'/'OuroborosYTrimAssemblyLab_v365'))
from ouroboros_assembly_core import recursive_prime_wave_bank
bank=recursive_prime_wave_bank(510600)
def forecast(n,s,w):
 c=n//6
 H=s+w-1
 assert c>=7 and H<(c+1)**3 and n*n<s and H<=(n*n+2*n)
 cells=defaultdict(int)
 for a in range(1,isqrt(H//2)+1):
  for d in range(max(a,isqrt(s-1-a*a))+1,isqrt(H-a*a)+1):
   x=a*a+d*d
   if x%12==1: cells[x]+=1
 # Exact address join with a^2 + 3d^2
 eis=set()
 for d in range(1,isqrt((H-1)//3)+1):
  for a in range(isqrt(max(0,s-1-3*d*d))+1,isqrt(H-3*d*d)+1):
   x=a*a+3*d*d
   if x in cells:eis.add(x)
 Q=defaultdict(list)
 for p in bank:
  if p>n:break
  if p<=c:
   if p>=5:
    for y in range(-(s//-p)*p,H+1,p): cells.pop(y,None)
  elif p%12 ==1:Q[p%12,p%35].append(p)
 F=len(eis.intersection(cells))
 def low(v,X):
  D=v*v-4*X
  return (v-isqrt(D)+1)//2 if D>=0 else (v+1)//2
 K={1:0}
 blocks=one=unit=0
 for r in K:
  v0=2*n+1
  for v in range(v0+(2*r-v0)%12,c+1+H//(c+1)+1,12):
   a=max(c+1,low(v,s))
   z=min(n+1,low(v,H+1))
   if z<=a:continue
   k=sum(bisect_left(Q[r,t],z)-bisect_left(Q[r,t],a) for t in range(1,35) if t%5 and t%7 and (v-t)%5 and (v-t)%7)
   blocks+=1
   one+=z-a==1
   unit+=k==1
   K[r]+=k
 D=sum(map(len,Q.values()))
 assert sum(K.values())<=D
 return [n,s,w,c,F,D,K[1],F-K[1],blocks,one,unit]
print('N,start,width,c,J,D,K1,margin,clips,width1,capacity1')
for n,A in [(10000,2310),(30030,30030),(100000,30030),(510510,510510)]:
 for i,w in [(0,2*n),(0,A),(A,A)]:
  print(*forecast(n,n*n+1+i,w),sep=',',flush=True)
