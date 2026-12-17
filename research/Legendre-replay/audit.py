from pathlib import Path
import sys
from collections import defaultdict
root=Path(sys.argv[1])/'research'
sys.path.insert(0,str(root/'OuroborosYTrimAssemblyLab_v365'))
from ouroboros_assembly_core import (recursive_prime_wave_bank, scan_shell_factor_towers,icbrt_nat,chart_accept_fn,chart_spacing_period,exact_distinct_primes)
bank=recursive_prime_wave_bank(510600)
print('N,chart,b,step,M,pivot,Mpivot,D,excess,primes,diag_micro,near_micro,open_micro,full_micro,rho_micro')
for n in [10000,30030,100000,510510]:
 b=icbrt_nat(n*n+2*n)
 rows=scan_shell_factor_towers(n,b,bank)
 for chart in ['C5','C3']:
  h=chart_spacing_period(chart)
  c=2*n//h
  f=defaultdict(list)
  for x,(tw,u) in rows.items():
   if all(chart_accept_fn(chart,q) for q in exact_distinct_primes(tw,u)):
    f[tw[0] if tw else 0].append(x)
  M=sum(map(len,f.values()))
  r=M
  E=[0]*4
  scale=10**24
  D=rho=0
  for p in bank:
   if not b<p<=n or not chart_accept_fn(chart,p):continue
   rho+=scale//p
   a=f.get(p,[])
   k=len(a)
   if p>c:
    assert k<=1
    D+=1
   near=2*sum(y-x<=4*h*p for i,x in enumerate(a) for y in a[i+1:])
   for j,z in enumerate([k,near,k*k-k-near,k*k]):
    E[j]+=scale*p*z*16384**2//((M+16384*r)*(M+16384*(r-k)))
   r-=k
  assert r==len(f[0])
  m=r+sum(len(v) for q,v in f.items() if q>c)
  print(n,chart,b,h,M,c,m,D,m-D,r,*[z//10**18 for z in E+[rho]],sep=',',flush=True)
