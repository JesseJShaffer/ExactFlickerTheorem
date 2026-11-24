import csv,math,random,bisect,json
from pathlib import Path
SRC=Path('/mnt/data/5UP_Mod30_PA_PA_Fifths_10M.csv')
OUT=Path('/mnt/data/5UP_Mod30_PA_PA_Verification_v1.json')
MAX=10_000_000
flags=bytearray(b'\x01')*(MAX+1);flags[0:2]=b'\x00\x00'
for p in range(2,math.isqrt(MAX)+1):
 if flags[p]:flags[p*p:MAX+1:p]=b'\x00'*((MAX-p*p)//p+1)
primes=[i for i in range(3,MAX+1,2) if flags[i]]
inds=set([0,1,2,3,4,5,100,1000,10000,100000,500000,1000000,1666664]+[random.Random(97+j).randrange(1666665) for j in range(230)])
sample=[]
with SRC.open(newline='') as f:
 for i,row in enumerate(csv.DictReader(f)):
  if i in inds:sample.append(row)
assert len(sample)==len(inds)
checked=0
for a in sample:
 E=int(a['E']); M=int(a['M']); n=bisect.bisect_left(primes,M)
 assert 2*primes[0] < E or E==14
 for j in range(1,5):
  target=j*M
  pos=bisect.bisect_left(primes,target/5,hi=n)
  l=pos-1;r=pos
  k=0
  while l>=0 or r<n:
   if l>=0 and (r>=n or abs(5*primes[l]-target)<=abs(5*primes[r]-target)):
    p=primes[l];l-=1
   else:p=primes[r];r+=1
   k+=1
   if flags[E-p]:break
  assert p==int(a[f'f{j}_p']) and k==int(a[f'f{j}_rank']),(E,j,p,k,a[f'f{j}_p'],a[f'f{j}_rank'])
  assert p>=3 and p<M
  checked+=1
 for m in ('mid','ext'):
  p=int(a[f'{m}_p']);assert flags[p] and flags[E-p]
 # independent trial primality for all six pair witnesses
 for k in ('mid','f1','f2','f3','f4','ext'):
  p=int(a[f'{k}_p']);q=E-p
  for x in (p,q):
   assert x>=2 and all(x%d!=0 for d in range(2,math.isqrt(x)+1))
report={'sampled_targets':len(sample),'independently_recomputed_fraction_searches':checked,'full_independent_trial_division_checks':len(sample)*6*2,'max_E':MAX,'verified':'all checks passed'}
OUT.write_text(json.dumps(report,indent=2))
print(report)
