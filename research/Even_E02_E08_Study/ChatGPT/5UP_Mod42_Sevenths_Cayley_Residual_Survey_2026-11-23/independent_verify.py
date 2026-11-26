import csv,math,bisect,json
from pathlib import Path
p=Path('/mnt/data/5UP_Mod42_Residual_Survey_v1')
maxn=10000000
s=bytearray(b'\x01')*(maxn+1);s[0]=s[1]=0
for k in range(2,math.isqrt(maxn)+1):
 if s[k]:s[k*k:maxn+1:k]=b'\x00'*(((maxn-k*k)//k)+1)
ps=[n for n in range(3,maxn+1,2) if s[n]]
checked=0
with (p/'independent_sample_rows.csv').open() as f:
 for row in csv.DictReader(f):
  E=int(row['E']); M=E//2;n=bisect.bisect_left(ps,M)
  def valid(pp):return bool(s[pp]) and bool(s[E-pp])
  for j in range(1,7):
   target=j*M
   a=bisect.bisect_left(ps,target/7,hi=n);L=a-1;R=a;rank=0
   while L>=0 or R<n:
    left=L>=0 and (R>=n or abs(7*ps[L]-target)<=abs(7*ps[R]-target))
    pp=ps[L] if left else ps[R]
    if left:L-=1
    else:R+=1
    rank+=1
    if valid(pp):break
   assert (pp,rank)==(int(row[f's{j}_p']),int(row[f's{j}_rank'])),(E,j,pp,rank)
  ext=next((pp,i+1) for i,pp in enumerate(ps[:n]) if valid(pp))
  mid=next((pp,i+1) for i,pp in enumerate(ps[:n][::-1]) if valid(pp))
  assert ext==(int(row['ext_p']),int(row['ext_rank']))
  assert mid==(int(row['mid_p']),int(row['mid_rank']))
  checked+=1
(p/'independent_check.json').write_text(json.dumps({'sampled_targets':checked,'fractional_checks':checked*6,'endpoint_checks':checked*2,'universe_max_E':maxn,'result':'PASS','method':'independent Python exact sieve plus bisect-based nearest-prime ordering'},indent=2))
print('INDEPENDENT PASS',checked,'targets',checked*8,'mode comparisons')
