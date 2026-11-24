#!/usr/bin/env python3
"""Full-range exact P-A/P-A first-witness audit (all even E>=96).

Scans prime sources in both orders using independently generated exact
prime flags. Does not enumerate all Goldbach pairs or output P-2s.
"""
import argparse,bisect,csv,gzip,hashlib,json,math
from pathlib import Path
from collections import defaultdict,Counter

def sieve(n):
 b=bytearray(b'\x01')*(n+1);b[0:2]=b'\x00\x00'
 for p in range(2,math.isqrt(n)+1):
  if b[p]:
   b[p*p::p]=b'\x00'*(((n-p*p)//p)+1)
 return b

def anchor(E):
 t=math.isqrt(E);n=4;A=24
 while A<=t:n+=1;A*=n
 return n,A

def main():
 a=argparse.ArgumentParser();a.add_argument('--max-even',type=int,default=1000000);a.add_argument('--out-dir',default='pa_pa_survey_v1')
 args=a.parse_args();assert args.max_even>=96 and args.max_even%2==0
 out=Path(args.out_dir);out.mkdir(exist_ok=True,parents=True)
 b=sieve(args.max_even)
 primes=[p for p in range(3,args.max_even//2+1,2) if b[p]]
 family={0:'E12',2:'E02',4:'E04',6:'E06',8:'E08',10:'E10'}
 group={'E02':'Midpoint','E10':'Midpoint','E06':'Extremis','E12':'Extremis','E04':'Interior','E08':'Interior'}
 summary={}; misses2=[]; misses3=[];tot=0; ndata=0
 path=out/'PA_PA_fullrange_firsthit.csv.gz'
 with gzip.open(path,'wt',newline='',encoding='utf8',compresslevel=6) as f:
  w=csv.DictWriter(f,fieldnames=['E','family','group','anchor','r_min','p_ext_min','rank_mid','rank_ext','faster','miss_mid_2A','miss_mid_3A'])
  w.writeheader()
  for E in range(96,args.max_even+1,2):
   M=E//2;i=bisect.bisect_right(primes,M)-1
   best_mid=None;rank_mid=0
   for j in range(i,-1,-1):
    rank_mid+=1
    if b[E-primes[j]]:
     best_mid=primes[j];break
   if best_mid is None:raise AssertionError(f'No P-A/P-A for E={E}')
   best_ext=None;rank_ext=0
   for j,p in enumerate(primes):
    if p>M:break
    rank_ext+=1
    if b[E-p]:
     best_ext=p;break
   if best_ext is None:raise AssertionError(f'No extremis P-A/P-A for E={E}')
   r_min=M-best_mid
   n,A=anchor(E)
   m2=r_min>2*A;m3=r_min>3*A
   fml=family[E%12];grp=group[fml]
   faster='Midpoint' if rank_mid<rank_ext else 'Extremis' if rank_ext<rank_mid else 'Tie'
   key=(fml,n)
   if key not in summary:summary[key]={'family':fml,'anchor':f'{n}!','n':0,'mid_faster':0,'ext_faster':0,'ties':0,'miss_mid_2A':0,'miss_mid_3A':0,'sum_mid_rank':0,'sum_ext_rank':0,'min_pa_r':None,'max_pa_r':None}
   row=summary[key];row['n']+=1;row['sum_mid_rank']+=rank_mid;row['sum_ext_rank']+=rank_ext
   row['mid_faster' if faster=='Midpoint' else 'ext_faster' if faster=='Extremis' else 'ties']+=1
   row['miss_mid_2A']+=m2;row['miss_mid_3A']+=m3
   row['min_pa_r']=r_min if row['min_pa_r'] is None else min(r_min,row['min_pa_r'])
   row['max_pa_r']=r_min if row['max_pa_r'] is None else max(r_min,row['max_pa_r'])
   if m2:misses2.append({'E':E,'family':fml,'r_min':r_min,'A':A,'rank_mid':rank_mid,'rank_ext':rank_ext})
   if m3:misses3.append({'E':E,'family':fml,'r_min':r_min,'A':A})
   w.writerow({'E':E,'family':fml,'group':grp,'anchor':f'{n}!','r_min':r_min,'p_ext_min':best_ext,'rank_mid':rank_mid,'rank_ext':rank_ext,'faster':faster,'miss_mid_2A':int(m2),'miss_mid_3A':int(m3)})
   tot+=1
 combined={}
 for (fm,n),x in summary.items():
  if fm not in combined:combined[fm]={'family':fm,'n':0,'mid_faster':0,'ext_faster':0,'ties':0,'sum_mid_rank':0,'sum_ext_rank':0,'miss_mid_2A':0,'miss_mid_3A':0}
  for k in ('n','mid_faster','ext_faster','ties','sum_mid_rank','sum_ext_rank','miss_mid_2A','miss_mid_3A'):combined[fm][k]+=x[k]
 def tidy(x):
  x=dict(x);n=x['n'];x['mid_faster_pct']=round(100*x['mid_faster']/n,3);x['ext_faster_pct']=round(100*x['ext_faster']/n,3);x['ties_pct']=round(100*x['ties']/n,3);x['mean_mid_rank']=round(x['sum_mid_rank']/n,5);x['mean_ext_rank']=round(x['sum_ext_rank']/n,5)
  x.pop('sum_mid_rank');x.pop('sum_ext_rank');return x
 family_results=[tidy(v) for k,v in sorted(combined.items())]
 band_results=[tidy(v) for k,v in sorted(summary.items())]
 for filename,rows in [('PA_PA_fullrange_family_summary.csv',family_results),('PA_PA_fullrange_anchor_summary.csv',band_results)]:
  with (out/filename).open('w',newline='',encoding='utf8') as f:
   w=csv.DictWriter(f,fieldnames=list(rows[0].keys()));w.writeheader();w.writerows(rows)
 manifest={'domain':f'even E in [96,{args.max_even}]','n_targets':tot,'method':'exact P-A/P-A first-hit scan from both ends of prime source list; every target tested',
   'miss_mid_2A_count':len(misses2),'miss_mid_2A':misses2,'miss_mid_3A_count':len(misses3),'miss_mid_3A':misses3,'family_summaries':family_results,'anchor_summaries':band_results,'limitations':['Does not enumerate total prime-pair count or all radii; complementary detailed sample does.','Rank counts lower-prime source tests, not FTDM construction cost.','No universal Lean theorem derived from finite computation.']}
 (out/'PA_PA_fullrange_firsthit_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf8')
 print('N',tot,'4A misses',len(misses2),misses2,'6A misses',len(misses3))
 print(json.dumps(family_results,indent=2));print('gzip bytes',path.stat().st_size)
if __name__=='__main__':main()
