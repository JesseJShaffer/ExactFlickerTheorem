from math import gcd,isqrt
import json
import numpy as np
from functools import lru_cache
from seal import ROOT,check
seal=check()
f=json.loads((ROOT/'forecasts/F1.json').read_bytes())
max_n=max(v['L_min_det']+r['g'] for r in f['rows'] for v in r['wheels'])+1
lpf=np.arange(max_n+1)
for d in range(2,isqrt(max_n)+1):
 if lpf[d]==d:
  u=lpf[d*d::d]; np.minimum(u,d,out=u)
pbank=[i for i in range(2,isqrt(max_n)+4) if lpf[i]==i]
# Collect actual physical first-owner addresses; no cofactor-enumeration code from the forecast.
by_owner={p:np.where(lpf==p)[0][1:] for p in pbank}
W=(6,30,210,2310,30030); unit={w:np.array([gcd(i,w)==1 for i in range(w)]) for w in W};pref={w:np.r_[0,np.cumsum(np.resize(un,2*w+600))] for w,un in unit.items()}
@lru_cache(None)
def cap(w,k):
 t=pref[w]; return int(max(t[k:k+w]-t[:w]))
count=0;guards=0
for row in f['rows']:
 g=row['g']
 for rec in row['wheels']:
  w=rec['W']; head=max(p for p in pbank if w%p==0); top=rec['L_min_det'];t=pref[w];v=unit[w]
  rs=np.flatnonzero(v); u=t[rs+g]-t[rs+1];valid=rs[v[(rs+g)%w]]
  assert min(u)==rec['U'] and min(t[valid+g]-t[valid+1])==rec['min_endpoint_admissible']
  p=np.arange(3,top+1,2); r=p%w
  bag=np.sort(np.concatenate([by_owner[q][:cap(w,max(0,(g-4)//q+1))] for q in pbank if q>head]))
  small=np.array([x<=head and lpf[x]==x and not any(lpf[k]==k for k in range(x+1,x+g)) for x in p])
  capacity=np.searchsorted(bag,p+g-2,side='right')
  large=(p>head)&v[r]&v[(r+g)%w]&((t[r+g]-t[r+1])<=capacity)
  aa=p[small|large]
  assert len(aa)==1 and aa[0]==top,(g,w,aa,top)
  guards+=len(p);count+=1
assert count==1350
data=dict(evidence_class='POST_OPENING_INDEPENDENT',seal=seal,matching_wheel_width_rows=count,
          candidate_odd_starts_checked=guards,physical_source_limit=max_n,
          construction='Reconstruct each owner capacity using independent physical LPF addresses, then enumerate each odd start through the sealed floor.')
(ROOT/'receipts/w1_floor_independent.json').write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
