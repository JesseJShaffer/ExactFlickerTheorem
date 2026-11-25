"""Arithmetic robust-triple bounds, plus a lossless join to v21 offset metadata."""
import csv,math,json,argparse
from pathlib import Path
from collections import defaultdict
HERE=Path(__file__).parent

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--v21-enriched',type=Path,default=HERE.parent/'5UP_Ternary_Ancestry_v21/events_enriched.csv');args=ap.parse_args()
 cells={(int(r['N']),int(r['E0']),int(r['depth'])):r for r in csv.DictReader((HERE/'cells.csv').open())}
 ev=list(csv.DictReader((HERE/'events.csv').open()));agg=defaultdict(lambda:[0]*7);catalog={}
 for r in ev:
  N,E,d,p,q,X,L,U,B,R=[int(r[k]) for k in ('N','E0','depth','p','q','X','L','U','candidates','triples')];J=int(cells[N,E,d]['J']);raw=set()
  for t in range(J):
   for s in (p,q):
    a=(E+420*t)%s;a+=s if a%2==0 else 0
    f=L+(a-L)%(2*s)
    if f<=U:raw.add(f)
  s=min(B,len(raw));assert len(raw)<=2*J
  good=max(0,R-s*(s-1)//6);inc=max(good,3*R-s*max(0,(B-1)//2));actualg=int(r['uniform_clear_triples']);actuali=int(r['uniform_clear_inc']);assert good<=actualg and inc<=actuali
  k=(N,E,d);a=agg[k];a[0]+=1;a[1]+=R;a[2]+=good;a[3]+=actualg;a[4]+=inc;a[5]+=actuali;a[6]+=int(good>0)
  catalog[N,X]=(p,q,int(r['Y']))
 rows=[dict(N=N,E0=E,depth=d,events=a[0],triples=a[1],robust_triple_lower=a[2],robust_triples_exact=a[3],robust_incidence_lower=a[4],robust_incidence_exact=a[5],events_positive_robust_lower=a[6]) for (N,E,d),a in agg.items()]
 with (HERE/'robust_floor.csv').open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
 out={}
 keys=['p','q','X','Y','Yprime','R','S','C_RSC','D_abs','T_abs','pseudo','rankA','rankB','quotient','residual','graded_offset','full_squareorial_offset','cubeorial_offset','p_e1_period','p_e2_period','q_e1_period','q_e2_period','Y_support','Y_R','Y_S','Y_C','Y_D','Y_T','Y_pseudo','Y_rankA','Y_rankB','Y_lpf','Y_gpf','Y_quotient','Y_residual','Y_graded_offset','Y_full_squareorial_offset','Y_cubeorial_offset','witnessed_even_rail']
 for r in csv.DictReader(args.v21_enriched.open()):
  k=(int(r['N']),int(r['X']))
  if k in catalog:
   assert catalog[k]==(int(r['p']),int(r['q']),int(r['Y']))
   out[k]={'N':k[0],**{v:r[v] for v in keys}}
 assert set(out)==set(catalog)
 rr=list(out.values())
 with (HERE/'clock_catalog.csv').open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(rr[0]));w.writeheader();w.writerows(rr)
 print('robust', {k:sum(x[k] for x in rows) for k in ('events','triples','robust_triple_lower','robust_triples_exact','robust_incidence_lower','robust_incidence_exact','events_positive_robust_lower')},'clock catalog',len(rr))
if __name__=='__main__':main()
