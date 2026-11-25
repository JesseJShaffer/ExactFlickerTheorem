#!/usr/bin/env python3
"""Replay native +6 arrivals, +12 children, and Burau splits, without upper PA input."""
from v39 import *
import bisect
def load(n):return list(csv.DictReader((R/n).open()))
def excess(mask):
 p=np.r_[-1,np.flatnonzero(mask),len(mask)];d=np.diff(p);return int((d*(d-1)).sum())
def schedule(Es,D,S,c):
 out=np.zeros(len(Es),np.int64);births=ends=0
 for r in (0,2,4):
  idx=np.flatnonzero(Es%6==r);E=Es[idx];delta=np.zeros(len(E)+1,np.int64)
  for b in S:
   hit=np.isin(E-b,D);mark=np.diff(np.r_[False,hit,False].astype(np.int8));delta+=mark;births+=int((mark==1).sum());ends+=int((mark==-1).sum())
  n=np.cumsum(delta)[:-1];assert np.all(n>=0) and delta.sum()==0;out[idx]=np.maximum(0,n-c);assert np.array_equal(out[idx],vec(E,D,S,c))
 assert births==ends;return out,births,ends

def main():
 _,bits,_=alphabet(10000);base=np.flatnonzero(independent(math.isqrt(math.factorial(13)+10000)+1)).tolist();rr=defaultdict(list);tt=defaultdict(list);ff=defaultdict(list)
 for r in load('receipts.csv'):rr[r['region']].append((int(r['H']),np.array([int(x) for x in r['addresses'].split(';') if x],np.int64),int(r['late'])))
 for r in load('targets.csv'):tt[r['region'],int(r['H'])].append(r)
 for r in load('frames.csv'):ff[r['region']].append(r)
 out=[];details=[];checks=Counter();narrow=[];binding=[]
 for name,frames in ff.items():
  prior=set()
  for f in frames:
   H,g,W,G=map(int,(f['H'],f['gap'],f['W'],f['G']));rows=tt[name,H];Es=np.array([int(r['E']) for r in rows]);a=np.arange(max(3,g+1),W-g,2);a=a[a<=Es[0]//2];D=a[bits[a]];old=np.zeros(len(Es),np.int64);strict=old.copy();allf=old.copy();new=[];nb=ne=0
   for h,S,c in rr[name]:
    if h>H:continue
    v,b,e=schedule(Es,D,S,c);nb+=b;ne+=e;checks['cell_frame']+=1;allf+=v
    if h<H:
     old+=v;v0,_,_=schedule(Es,D,np.array([x for x in S if int(x) in prior],np.int64),c);strict+=v0
    else:new.append(v)
   assert np.array_equal(old,[int(r['old_floor']) for r in rows]);assert np.array_equal(strict,[int(r['strict_prior_floor']) for r in rows]);assert np.array_equal(allf,[int(r['final_floor']) for r in rows]);checks['targets']+=len(Es);checks['births']+=nb;checks['expiries']+=ne
   mask=old>0;start=excess(mask);gain=0;pts=[-1]+list(map(int,np.flatnonzero(mask)))+[len(mask)]
   for v in new:
    for i in np.flatnonzero((v>0)&~mask):
     i=int(i);j=bisect.bisect_left(pts,i);gain+=2*(i-pts[j-1])*(pts[j]-i);pts.insert(j,i);checks['Burau_splits']+=1
    mask|=v>0
   assert np.array_equal(mask,allf>0) and excess(mask)==start-gain
   out.append(dict(region=name,H=H,gap=g,targets=len(Es),births=nb,expiries=ne,old_excess=start,split_credit=gain,final_excess=excess(mask)))
   for e in range(0,12,2):
    idx=np.flatnonzero(Es%12==e);o=old[idx];v=allf[idx];d=lambda x:next((i for i,n in enumerate(x) if n==0),len(x));details.append(dict(region=name,H=H,family=f'E{e:02}',lags=len(idx),old_deadline=d(o),final_deadline=d(v),old_excess=excess(o>0),final_excess=excess(v>0)))
   prior=set(map(int,(Es[:,None]-D[None,:]).ravel()))
   if 120>3*G:
    a0=np.arange(max(3,g+1),120-g,2);lo=int(Es[0]-a0[-1]);hi=int(Es[-1]-a0[0])+1;truth=independent_segment(lo,hi,base);V=[]
    for e in Es:
     lp=bits[a0];up=truth[e-a0-lo];v=int((lp&up).sum());V.append(v);narrow.append(dict(region=name,H=H,E=int(e),G=G,gap=g,slots=len(a0),PA=v,upper_cap=H-1))
    for i in range(1,len(Es)):
     if V[i-1]>0 and V[i]==0:binding.append(dict(region=name,H=H,gap=g,E_prev=int(Es[i-1]),E=int(Es[i]),prev_PA=V[i-1],PA=V[i],upper_cap=H-1,new_source_activation=0))
 save('calendar_frames.csv',out);save('calendar_species.csv',details);save('narrow_control.csv',narrow);save('onset_free_exhaustions.csv',binding)
 (R/'calendar_audit.json').write_text(json.dumps(dict(calendar=checks,narrow_targets=len(narrow),narrow_holes=sum(x['PA']==0 for x in narrow),onset_free_exhaustions=len(binding)),indent=2));print(checks,'narrow',len(narrow),'holes',sum(x['PA']==0 for x in narrow),'onset_free',len(binding))
if __name__=='__main__':main()
