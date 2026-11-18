#!/usr/bin/env python3
"""Optional extra sharp bound: per-site pivot choice minimises *only* the harmful boundary sign.
Choice uses active divisibility of one endpoint and no Goldbach pair oracle.
"""
from pathlib import Path
import json,sys,csv,time
sys.path[:0]=['/mnt/data/r026_work','/mnt/data/r025_work']
from r026_boundary_tail import candidate_populations,band_site
from r025_conductor_ledger import populations,sieve
O=Path('/mnt/data/r026_work')
def choose(n,active,D,side):
    hits=[p for p in active if n%p==0]
    if not hits:return (0,0,0)
    allDivs=[(1,1)]
    for p in hits:
        allDivs += [(v*p,-mu) for v,mu in allDivs[:]]
    score=[]
    for r in hits:
        vals=[mu for v,mu in allDivs if v%r==0 and D//r<v//r<=D]
        bad=sum(x<0 for x in vals) if side=='A' else sum(x>0 for x in vals)
        score.append((bad,r,len(vals)))
    return min(score)

def one(E,D,flags,ps):
 d=populations(E,flags,ps);A,B=candidate_populations(E,flags,ps)
 baseA=sum(band_site(E-a,d['act'],D)['negative'] for a in A)
 baseB=sum(band_site(E-b,d['act'],D)['positive'] for b in B)
 advA=sum(choose(E-a,d['act'],D,'A')[0] for a in A)
 advB=sum(choose(E-b,d['act'],D,'B')[0] for b in B)
 V=sum(mu*(d['A'][k]-d['B'][k]) for k,mu in d['mu'].items() if k<=D)
 base=V-baseA-baseB+d['s']-d['u'];adaptive=V-advA-advB+d['s']-d['u']
 assert base<=adaptive<=d['margin']
 return dict(E=E,D=D,z=d['z'],basic_bound=base,adaptive_bound=adaptive,gain=adaptive-base,
             negA_basic=baseA,negA_adapt=advA,posB_basic=baseB,posB_adapt=advB,exact=d['margin'])

if __name__=='__main__':
 es=[500,10000,100000,1000000,1200000,1500002,2000002,6006002,10000002]
 f,p=sieve(max(es));r=[];t=time.monotonic()
 for E in es:
  z=int(E**(1/3))
  while (z+1)**3<=E:z+=1
  while z**3>E:z-=1
  for D in [z*z,max(1,(E//2)//16)]:
   v=one(E,D,f,p);r.append(v);print({k:v[k] for k in ['E','D','basic_bound','adaptive_bound','gain']},flush=True)
 report=dict(status='PASS',configurations=len(r),improved=sum(x['gain']>0 for x in r),maxgain=max(x['gain'] for x in r),
            time_seconds=round(time.monotonic()-t,3),examples=r)
 (O/'R026_Adaptive_Pivot_Audit.json').write_text(json.dumps(report,indent=2)+'\n')
