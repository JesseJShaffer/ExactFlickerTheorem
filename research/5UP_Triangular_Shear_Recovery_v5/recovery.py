#!/usr/bin/env python3
"""Exact v4 half-credit audit and prospective conditional grouped union envelopes.
Native donor source; stored v4 exact trace only used for independent comparison.
No upper prime bitmap is used to select the bound. NumPy required.
"""
import csv, math, argparse, sys
from pathlib import Path
import numpy as np
from collections import defaultdict
HERE=Path(__file__).parent
sys.path.insert(0,str(HERE))
from native_v07_reference import wave_horizon_primes

def write(path,rows):
 with path.open('w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def load(p):return np.genfromtxt(p,delimiter=',',names=True,dtype=np.int64)

def audit_half(traces):
 rows=[];badrows=[]
 for fn in sorted(traces.glob('trace_*.csv')):
  d=load(fn); mode,N=fn.stem.split('_')[1:]; out=dict(mode=mode,N=int(N),targets=len(d),raw_positive=0,positive_loss_and_raw=0,half_failures=0,binding_rows=0,binding_failures=0,maximum_half_defect=0,maximum_binding_defect=0)
  for ph in sorted(set(d['E']%420)):
   t=d[d['E']%420==ph];assert np.all(t['F']==t['F'][0]);du=t['U']-t['U'][0];dc=t['C']-t['C'][0];loss=du-dc;defect=du-2*dc
   assert np.array_equal(loss,t['W'][0]-t['W']);crit=(du>0)&(loss>0);bad=crit&(defect>0);bind=crit&(loss==loss.max());bb=bind&(defect>0)
   out['raw_positive']+=int((du>0).sum());out['positive_loss_and_raw']+=int(crit.sum());out['half_failures']+=int(bad.sum());out['binding_rows']+=int(bind.sum());out['binding_failures']+=int(bb.sum());out['maximum_half_defect']=max(out['maximum_half_defect'],int(defect[crit].max()) if crit.any() else 0);out['maximum_binding_defect']=max(out['maximum_binding_defect'],int(defect[bind].max()) if bind.any() else 0)
   if bad.any():
    i=int(np.argmax(np.where(bad,defect,-1)));badrows.append(dict(mode=mode,N=int(N),phase=int(ph),E0=int(t['E'][0]),E=int(t['E'][i]),F=int(t['F'][0]),W0=int(t['W'][0]),W=int(t['W'][i]),delta_U=int(du[i]),delta_C=int(dc[i]),loss=int(loss[i]),half_defect=int(defect[i]),binding=bool(bind[i])))
  rows.append(out)
 write(HERE/'half_credit_audit.csv',rows);write(HERE/'half_credit_counterexamples.csv',badrows);print('half audit',rows,flush=True)

def hcount(F,m,phases):
 # Sparse product-modulus histogram, same physical carrier and guard.
 a,c=np.unique(F%m,return_counts=True);j=np.searchsorted(a,phases);v=np.zeros(len(phases),dtype=np.int64);ok=j<len(a);ok[ok]&=a[j[ok]]==phases[ok];v[ok]=c[j[ok]];return v

def orbit(E,h,L,m):return (E+h*np.arange(min(L,m//math.gcd(h,m)),dtype=np.int64))%m

def group_caps(F,E,h,L,ps):
 # Inflate square-onset clips to branch end BEFORE taking group unions.
 # Thus pair-intersection subtraction is on the SAME inflated sets.
 end=E+h*(L-1);bins=[F[F<=end-p*p] for p in ps];u=[]
 for p,x in zip(ps,bins):u.append(int(hcount(x,p,orbit(E,h,L,p)).max()))
 pair=[]
 for j in range(0,len(ps)-1,2):
  p,q=ps[j:j+2];z=orbit(E,h,L,p*q)
  v=hcount(bins[j],p,z%p)+hcount(bins[j+1],q,z%q)-hcount(bins[j+1],p*q,z)
  pair.append(int(v.max()));assert pair[-1]<=u[j]+u[j+1]
 return sum(u),sum(pair)+(u[-1] if len(ps)%2 else 0)

def envelope(F,E,h,L,ps,depth,stats):
 # Exact removal of anchor only if its entire proper-square guard active.
 # Partition by its phase. No full combined shadow is evaluated.
 stats['nodes']+=1;stats['maxdepth']=max(stats['maxdepth'],depth)
 u,g=group_caps(F,E,h,L,ps);lb=len(F)-g
 if depth==0:stats['root_single']=len(F)-u;stats['root_group']=lb
 if lb>0 or depth>=2 or L<=1 or not ps:return lb
 p=ps[0];assert E-int(F.max())>=p*p
 n=p//math.gcd(h,p); vals=[]
 for j in range(min(n,L)):
  e=E+j*h; length=(L-1-j)//n+1;f=F[(e-F)%p!=0]
  if len(f)==0:vals.append(0);continue
  vals.append(envelope(f,e,h*n,length,ps[1:],depth+1,stats))
 return max(lb,min(vals))

def run(traces,N,mode,phases,exact_phases=None):
 H=math.factorial(N);delta=H//N if mode=='legacy' else H//2;lo,hi=(delta+1,(H+2)//2) if mode=='legacy' else (H//2+1,3*H//4)
 pp=np.array(wave_horizon_primes(hi),dtype=np.int64);B=pp[pp>=lo];ps=[int(p) for p in pp if 7<p<=math.isqrt(H+delta-int(B.min()))]; assert int(B.min())>max(ps)
 data=load(traces/f'trace_{mode}_{N}.csv');rows=[]
 for E in range(H+2,H+422,2):
  if E%210 not in phases or (exact_phases is not None and E%420 not in exact_phases):continue
  L=(H+delta-E)//420+1
  if L<=0:continue
  F=B.copy()
  for p in (3,5,7):assert E-int(F.max())>=p*p;F=F[(E-F)%p!=0]
  stats={'nodes':0,'maxdepth':0};lb=envelope(F,E,420,L,ps,0,stats)
  t=data[data['E']%420==E%420];assert len(t)==L and int(t['E'][0])==E and np.all(t['F']==len(F));actual=int(t['W'].min());assert lb<=actual
  rows.append(dict(N=N,mode=mode,phase=E%420,family=E%12,lags=L,F=len(F),W0=int(t['W'][0]),actual_min=actual,actual_loss=int(t['W'][0])-actual,**stats,group_refined_margin=lb,certified_excursion_upper=int(t['W'][0])-lb));print(rows[-1],flush=True)
 return rows
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--traces',type=Path,default=HERE.parent/'5UP_Net_Shadow_Excursion_v4');p.add_argument('--phases',nargs='+',type=int,default=[2,4,10,32,54,92,146,206]);p.add_argument('--skip-envelope',action='store_true');args=p.parse_args();audit_half(args.traces)
 if not args.skip_envelope:
  rows=[]
  for N in (8,9):
   for mode in ('legacy','full'):
    rows+=run(args.traces,N,mode,args.phases);write(HERE/'grouped_envelope.csv',rows)
