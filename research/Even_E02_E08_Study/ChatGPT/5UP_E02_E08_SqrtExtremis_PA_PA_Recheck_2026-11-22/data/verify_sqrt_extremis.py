import csv,random,math,collections
from pathlib import Path
P=Path(__file__).resolve().parent
old={int(r['E']):r for r in csv.DictReader(open(P/'per_target_fullfamilies.csv',newline=''))}
new={int(r['E']):r for r in csv.DictReader(open(P/'sqrt_extremis_all.csv',newline=''))}
equal={int(r['E']):r for r in csv.DictReader(open(P/'sqrt_extremis_equal_candidates.csv',newline=''))}
assert len(old)==len(new)==len(equal)==166651
for E,r in new.items():
 oldrow=old[E]
 assert int(r['ext_first_p_high'])==int(r['M'])-int(oldrow['max_r_high']),(E,'extHigh')
 assert int(r['ext_first_p_all'])==int(r['M'])-int(oldrow['rmax_all_strict']),(E,'extAll')
 assert int(r['ext_hit_boundary3'])==int(oldrow['boundary3']),(E,'b3')
 assert r['family']==oldrow['family']

limit=max(new)
sv=bytearray(b'\x01')*(limit+1)
sv[:2]=b'\x00\x00'
for p in range(2,math.isqrt(limit)+1):
 if sv[p]: sv[p*p:limit+1:p]=b'\x00'*((limit-p*p)//p+1)
def is_p(x):return bool(sv[x])
# Third, separate trial-division checks of sieve facts (uniform random integer addresses).
for x in random.Random(917).sample(range(2,limit+1),1000):
 trial=all(x%j for j in range(2,math.isqrt(x)+1))
 assert trial==is_p(x),(x,'trial')
rng=random.Random(20261122)
smpl=rng.sample(sorted(new),200)+[98,104,100010,100004,999998,999992]
for E in smpl:
 r=new[E];M=E//2;root=math.sqrt(E);S=math.isqrt(E)
 can=[p for p in range(7,M) if p%6==1 and is_p(p)]
 hits=[p for p in can if is_p(E-p)]
 assert hits
 closest=min(hits,key=lambda p:(abs(p-root),p))
 assert closest==int(r['near_sqrt_p']),(E,'nearSqrt',closest,r['near_sqrt_p'])
 assert hits[0]==int(r['ext_first_p_high']),(E,'ext')
 assert (3 if is_p(E-3) else hits[0])==int(r['ext_first_p_all']),(E,'extAll')
 W=S//4
 ew=[p for p in can if p<7+W]
 sw=[p for p in can if S-W//2<=p<S-W//2+W]
 assert (len(ew),sum(is_p(E-p) for p in ew),len(sw),sum(is_p(E-p) for p in sw)) == (int(r['n_candidates_extW']),int(r['n_hits_extW']),int(r['n_candidates_sqrtW']),int(r['n_hits_sqrtW'])),(E,'window')
 nr=sorted(can,key=lambda p:(abs(p-root),p))[:20]
 ec=can[:20]
 t=equal[E]
 for k in (3,5,10,20):
  assert int(t[f'extK{k}_hits'])==sum(is_p(E-p) for p in ec[:k]),(E,'extK',k)
  assert int(t[f'sqrtK{k}_hits'])==sum(is_p(E-p) for p in nr[:k]),(E,'sqrtK',k)
print('OK: all 166651 rows crosschecked first/last radius against original census; 206 targets independently checked with trial-division primality and near-sqrt, windows, rank-K counts')
