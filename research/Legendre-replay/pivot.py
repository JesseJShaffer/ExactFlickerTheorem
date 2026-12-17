from pathlib import Path
import sys
from math import isqrt
from bisect import bisect_left,bisect_right
from collections import defaultdict
sys.path.insert(0,str(Path(sys.argv[1])/'research'/'OuroborosYTrimAssemblyLab_v365'))
from ouroboros_assembly_core import recursive_prime_wave_bank
bank=recursive_prime_wave_bank(510600)
def forecast(n,s,w):
 c=n//2
 assert c>=7 and n*n+2*n<(c+1)**3 and n*n<s and s+w<=(n+1)**2
 H=s+w-1
 # primitive Gaussian cone cells at the starting screen 3, then remove early Pvens
 cells=defaultdict(int)
 for a in range(1,isqrt(H//2)+1):
  for d in range(max(a,isqrt(s-1-a*a))+1,isqrt(H-a*a)+1):
   x=a*a+d*d
   if x%2 and x%3: cells[x]+=1
 Q=defaultdict(list)
 for p in bank:
  if p>n:break
  if p<=c:
   if p>=5:
    for y in range(-(s//-p)*p,H+1,p): cells.pop(y,None)
  elif p%4==1:Q[p%3].append(p)
 # every remaining cell automatically primitive
 F=sum(cells.values())
 # key v=q+u, q<v/2. lower q solves product>=s, upper via >=H+1
 def low(v,X):
  D=v*v-4*X
  return (v-isqrt(D)+1)//2 if D>=0 else (v+1)//2
 K=blocks=one=unit=0
 for v in range(2*n+2, c+1+H//(c+1)+1,4) if n%2==0 else range(2*n+4,c+1+H//(c+1)+1,4):
  a=max(c+1,low(v,s))
  z=min(n+1,low(v,H+1))
  if z<=a:continue
  k=sum(bisect_left(Q[r],z)-bisect_left(Q[r],a) for r in [1,2] if (v-r)%3)
  blocks+=1
  one+=z-a==1
  unit+=k==1
  K+=k
 D=sum(map(len,Q.values()))
 assert K<=D
 return [n,s,w,c,F,D,F-2*D,K,F-2*K,blocks,one,unit]
print('N,start,width,c,F,D,raw,K,margin,clips,width1,capacity1')
for n in (23,29,10000,30030,100000,510510):
 for i,w in [(0,2*n)]+([(0,6),(6,6)] if n<30 else []):
  print(*forecast(n,n*n+1+i,w),sep=',',flush=True)
