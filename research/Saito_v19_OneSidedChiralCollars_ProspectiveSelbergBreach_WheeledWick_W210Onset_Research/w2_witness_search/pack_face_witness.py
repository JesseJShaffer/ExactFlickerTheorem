"""Package a saturated-face upper certificate with a better nonzero-residual population."""
from search_context import output
from mixed import *
import json,gzip,sys
from pathlib import Path
def compress(n,b):
 j=Mixed(n,b);p=json.load(open(output(f'saturated_{n}_{b}_std.polar')));den=1<<200
 lin=[]
 for i,wt in p['raw_dual'].items():
  i=int(i);wt=max(F(0),F(wt));u=int(wt*den*j.raw[i][0])
  if u:lin.append([i,u])
 keys={};seen=set();moms=[];z=iter(map(F,p['saturated_prices']))
 for m,r,sub in j.blocklist:
  es,gr=j.matrices[m,r]
  for s,h in enumerate(sub):
   for t in sub[:s+1]:
    k=lcm(es[h],es[t]);key=m,r,k
    if key in keys:continue
    idx=j.by if m==1 else j.modby[m]
    g=tuple(a for d in range(k,n+1,k)for a in idx.get(d if m==1 else (d,r),()))
    keys[key]=1
    if not g or g in seen:continue
    seen.add(g);weight=int(next(z)*den)
    if weight:moms.append([m,r,k,weight])
 assert next(z,None)is None
 src={'N':n,'b':b,'bits':200,'scalar_prices':lin,'equality_prices':moms,
 'saturated_law':json.load(open(output(f'saturated_{n}_{b}_std.raw'))),
 'nonzero_law':json.load(open(output(f'signed_residual_{n}_{b}_std_2.raw')))}
 out=Path(output(f'barrier_{n}_{b}.json.gz'))
 payload=(json.dumps(src,sort_keys=True,separators=(',',':'))+'\n').encode()
 out.write_bytes(gzip.compress(payload,compresslevel=9,mtime=0))
if __name__=='__main__':compress(int(sys.argv[1]),int(sys.argv[2]))
