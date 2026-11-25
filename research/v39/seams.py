#!/usr/bin/env python3
"""Compare chronological monotone aperture and strictly old-upper-sliver policies.
No use of saved actual W or target labels in decisions. Fixed sample header inputs.
All fresh receipts acquired before first lag, counts by reciprocal prefix.
"""
from v39 import *

def load(n):return list(csv.DictReader((R/n).open()))
def main():
 start=time.monotonic();B=math.factorial(13)+10000;Q=math.isqrt(B);U=B//(root(B,3)+1)+10000;P,bits,_=alphabet(U);P=[p for p in P if p<=Q];base=np.flatnonzero(independent(Q+1)).tolist();qr={r:np.flatnonzero(bits[r::12])*12+r for r in RAILS}
 by=defaultdict(list)
 for f in load('frames.csv'):by[f['region']].append(f)
 rows=[];out=[];stats=Counter();newrec=[]
 for name,ff in by.items():
  G=Grid(max(int(f['Q']) for f in ff)+3000,P,qr);w=240
  for policy in ('monotone','strict720','strict5040'):
   owned={};prevH=None;prevW=None;prior=set();pending=[]
   for f in ff:
    H,g,gc=map(int,(f['H'],f['gap'],f['G']));Es=np.arange(H+2,H+g+1,2);W0=int(f['W0']);W=max(W0,prevW or 0) if policy=='monotone' else int(policy[6:]);assert W>3*gc
    new_count=0;initialW=W
    while True:
     L=max(3,g);U=min(W-g-1,int(Es[0])//2)
     if policy.startswith('strict') and prevH is not None:
      assert H>prevH and prevW is not None
      L=max(L,int(Es[-1])-prevH+1);U=min(U,int(Es[0])-(prevH-prevW+3))
     a=np.arange(L+(1-L)%2,U+1,2,dtype=np.int64);D=a[bits[a]];assert len(a)>0
     assert np.all(a>=g) and np.all(a+g<W) and np.all(a<=Es[0]//2) and int(Es[-1]-a[0])<=H-1
     if policy.startswith('strict') and prevH is not None:assert int(Es[0]-a[-1])>=prevH-prevW+3 and int(Es[-1]-a[0])<=prevH-1
     poss=set((int(b)//w,int(b)%12,w) for b in (Es[:,None]-D[None,:]).ravel() if b%12 in RAILS)
     old=np.zeros(len(Es),np.int64);strict=old.copy();floor=old.copy();final_eligible=old.copy()
     for key in poss&owned.keys():
      S,c,first=owned[key];v=vec(Es,D,S,c);floor+=v;sv=vec(Es,D,np.array([b for b in S if int(b) in prior],np.int64),c);final_eligible+=sv
      if first<H:old+=v;strict+=sv
     ranked=[]
     if np.any(floor==0):
      for key in sorted(poss-owned.keys()):
       S=G.head(key);n=np.isin(Es[:,None]-S[None,:],D).sum(axis=1);ranked.append((key,n))
     while np.any(floor==0) and ranked:
      i=max(range(len(ranked)),key=lambda i:(int(ranked[i][1][floor==0].sum()),int(ranked[i][1].sum()),-ranked[i][0][0],-ranked[i][0][1]));key,n=ranked.pop(i)
      if not n[floor==0].any():break
      S,c=G.cell(key);owned[key]=(S,c,H);v=np.maximum(0,n-c);floor+=v;final_eligible+=vec(Es,D,np.array([b for b in S if int(b) in prior],np.int64),c);new_count+=1
      newrec.append(dict(region=name,policy=policy,H=H,first_E=int(Es[0]),block=key[0],rail=key[1],width=w,clear=len(S),late=c,PA=len(S)-c))
     if np.all(floor>0) or policy!='monotone' or W>=5040:break
     W=next(v for v in (120,720,5040) if v>W)
    pending.append((H,g,gc,W,Es,a,D,old,strict,floor,final_eligible,new_count,prevH,L,U,initialW));prevH=H;prevW=W;prior=set(map(int,(Es[:,None]-D[None,:]).ravel()))
   # independent exact endpoint audit once policy's decisions frozen.
   lo=min(int(v[4][0]-v[5][-1]) for v in pending);hi=max(int(v[4][-1]) for v in pending)+1;truth=independent_segment(lo,hi,base)
   for H,g,gc,W,Es,a,D,old,strict,floor,final_eligible,new_count,prevH,L,U,initialW in pending:
    actual=[]
    for i,e in enumerate(Es):
     lp=bits[a];up=truth[e-a-lo];win=lp&up;v=int(win.sum());cc=int((~lp&~up).sum());assert v==int(lp.sum()+up.sum())-len(a)+cc and 0<=strict[i]<=old[i]<=floor[i]<=v and final_eligible[i]<=floor[i];actual.append(v)
     rows.append(dict(region=name,policy=policy,H=H,E=int(e),family=f'E{e%12:02}',W=W,gap=g,G=gc,L=L,U=U,has_prior=int(prevH is not None),old_floor=int(old[i]),prior_eligible_floor=int(strict[i]),final_prior_eligible_floor=int(final_eligible[i]),floor=int(floor[i]),slots=len(a),P_low=int(lp.sum()),P_up=int(up.sum()),miss=int(lp.sum())-v,CC=cc,PA=v))
    deadline=lambda a:next((i for i,n in enumerate(a) if not n),len(a))
    out.append(dict(region=name,policy=policy,H=H,W=W,initialW=initialW,gap=g,G=gc,L=L,U=U,has_prior=int(prevH is not None),lags=len(Es),prior_deadline=deadline(old),final_deadline=deadline(floor),actual_deadline=deadline(actual),new_receipts=new_count,min_floor=int(floor.min()),min_actual=min(actual),old_covered=int((old>0).sum()),strict_old=int((strict>0).sum()),strict_final=int((final_eligible>0).sum()),certified=int((floor>0).sum()),actual_positive=sum(x>0 for x in actual)))
 save('seam_policies.csv',out);save('seam_targets.csv',rows);save('seam_receipts.csv',newrec)
 summary=[]
 for policy in ('monotone','strict720','strict5040'):
  a=[r for r in out if r['policy']==policy];b=[r for r in a if r['has_prior']];c=[r for r in rows if r['policy']==policy and r['has_prior']];summary.append(dict(policy=policy,frames=len(a),targets=sum(r['lags'] for r in a),certified=sum(r['certified'] for r in a),actual_positive=sum(r['actual_positive'] for r in a),receipts=sum(r['new_receipts'] for r in a),later_targets=sum(r['lags'] for r in b),later_certified=sum(r['certified'] for r in b),later_actual=sum(r['actual_positive'] for r in b),old_covered=sum(r['old_covered'] for r in b),prior_eligible_old=sum(r['strict_old'] for r in b),prior_eligible_final=sum(r['strict_final'] for r in b),complete_later_frames=sum(r['certified']==r['lags'] for r in b),min_floor=min(r['min_floor'] for r in a),min_actual=min(r['min_actual'] for r in a)))
 save('seam_summary.csv',summary);print(summary,time.monotonic()-start)
if __name__=='__main__':main()
