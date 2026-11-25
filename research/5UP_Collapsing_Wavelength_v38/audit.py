import numpy as np, math, csv, json
from pathlib import Path
from collections import defaultdict
R=Path(__file__).parent

def sieve(U):
 b=np.ones(U+1,bool);b[:2]=0
 for p in range(2,math.isqrt(U)+1):
  if b[p]:b[p*p::p]=0
 return b

def segment(L,U,P,cut=None):
 b=np.ones(U-L,bool)
 for p in P:
  if p*p>=U or (cut is not None and p>cut):break
  f=max(p*p,((L+p-1)//p)*p)
  if f<U:b[f-L::p]=0
 b[:max(0,2-L)]=0
 return b

def save(n,rows):
 with open(R/n,'w',newline='') as f:
  w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def root(n,k):
 l,h=0,1<<((n.bit_length()+k-1)//k)
 while l<h:
  m=(l+h+1)//2
  if m**k<=n:l=m
  else:h=m-1
 return l

def score_stats(score,fail,fam,train,test):
 # low score = higher risk. Include all ties at cutoff selected on first half.
 out=[]
 for pct in (1,5,10,20):
  flags=np.zeros(len(score),bool)
  for e in range(0,12,2):
   x=np.sort(score[train&(fam==e)]);cut=x[max(0,math.ceil(len(x)*pct/100)-1)];flags|=(fam==e)&(score<=cut)
  out.append(dict(percentile=pct,heldout_targets=int(test.sum()),heldout_failures=int((test&fail).sum()),flagged=int((test&flags).sum()),caught=int((test&flags&fail).sum()),train_flagged=int((train&flags).sum()),train_caught=int((train&flags&fail).sum())))
 return out

def mur(P):
 E=np.arange(25281602,25401602,2,dtype=np.int64);L=int(E[0])-4920;U=int(E[-1])+1
 truth=segment(L,U,P);z=root(U-1,3);head={c:segment(L,U,P,c) for c in (19,59,z)}
 # Exact late composite ambient counts on full rail hull; producer builds via
 # ordered native p,q products, not from final truth. Only counts within hull
 # are used, never exact late donor membership.
 late=np.zeros(U-L,bool);qbits=sieve((U-1)//(z+1));qs=np.flatnonzero(qbits)
 for p in P:
  if p<=z:continue
  if p*p>=U:break
  l=max(p,(L+p-1)//p);h=(U-1)//p
  q=qs[np.searchsorted(qs,l):np.searchsorted(qs,h,side='right')];idx=p*q-L
  assert not late[idx].any();late[idx]=1
 assert np.array_equal(late,head[z]&~truth)
 # residue prefix of actual ambient late capacity
 pre={}
 for r in (1,5,7,11):
  a=L+(r-L)%12;pre[r]=(a,np.r_[0,np.cumsum(late[a-L::12],dtype=np.int64)])
 low=sieve(4920);fam=E%12;train=np.arange(len(E))<30000;test=~train;results=[];summ=[];rank=[]
 for label,a0,a1 in [('parent',120,600),('child',60,660),('promoted',120,4920)]:
  D=np.flatnonzero(low[a0:a1])+a0;D=D[np.isin(D%12,[1,5,7,11])];actual=np.zeros(len(E),int);n={c:actual.copy() for c in head};N=actual.copy();cap=actual.copy();floor=actual.copy();per={}
  for u in (1,5,7,11):
   a=D[D%12==u];use=np.isin((E-u)%12,[1,5,7,11]);ix=np.flatnonzero(use);e=E[ix];ct=np.zeros(len(e),int);v={c:ct.copy() for c in head}
   for d in a:
    k=e-d-L;ct+=truth[k]
    for c in head:v[c]+=head[c][k]
   actual[ix]+=ct
   for c in head:n[c][ix]+=v[c]
   # Hull cap, one whole rail (no donor identities used for late stage).
   cc=np.zeros(len(e),int)
   for r,(start,pf) in pre.items():
    j=np.flatnonzero((e-u)%12==r);lo=(e[j]-a[-1]-start)//12;hi=(e[j]-a[0]-start)//12;cc[j]=pf[hi+1]-pf[lo]
   assert np.all(v[z]-cc<=ct);cap[ix]+=cc;floor[ix]+=np.maximum(0,v[z]-cc)
  fail=actual==0;assert np.all(floor<=actual);assert np.all(n[z]>=actual)
  summ.append(dict(carrier=label,targets=len(E),actual_holes=int(fail.sum()),head19_proven_holes=int((n[19]==0).sum()),head59_proven_holes=int((n[59]==0).sum()),cubic_proven_holes=int((n[z]==0).sum()),coarse_safe=int((floor>0).sum()),unresolved=int((floor==0).sum()),unresolved_positive=int(((floor==0)&~fail).sum()),z=z))
  for nm,sc in [('head19',n[19]),('head59',n[59]),('cubic_head',n[z]),('cubic_minus_ambient',n[z]-cap)]:
   for x in score_stats(sc,fail,fam,train,test):rank.append(dict(carrier=label,score=nm,**x))
  for i,e in enumerate(E):
   if label=='parent' or fail[i]:results.append(dict(carrier=label,E=int(e),family=f'E{fam[i]:02}',head19=int(n[19][i]),head59=int(n[59][i]),cubic=int(n[z][i]),ambient_cap=int(cap[i]),floor=int(floor[i]),actual=int(actual[i])))
  print(summ[-1],flush=True)
 save('mur_summary.csv',summ);save('mur_ranking.csv',rank);save('mur_targets.csv',results)

def gaps(P):
 rows=[];detail=[]
 # physical factorial bands, fixed offsets chosen before readout
 for N in range(7,13):
  A=math.factorial(N);L=A-1200;U=A+14400;truth=segment(L,U,P);z=root(U-1,3);heads={c:segment(L,U,P,c) for c in (19,59,z)};pr=np.flatnonzero(truth)+L
  for a,b in zip(pr,pr[1:]):
   if not A<=a<A+12000:continue
   g=int(b-a)
   for d in (24,48,72):
    # threshold g>=d: interior (a,a+d) must be composite; odd candidates only
    x=np.arange(a+2,a+d,2)-L;v=[int(heads[c][x].sum()) for c in heads];detail.append(dict(N=N,anchor=int(a),wave=int(a//A),r=int(a%A),gap=g,threshold=d,head19=v[0],head59=v[1],cubic=v[2],reaches=int(g>=d)))
  for d in (24,48,72):
   rr=[r for r in detail if r['N']==N and r['threshold']==d];row=dict(N=N,threshold=d,anchors=len(rr),events=sum(r['reaches'] for r in rr),first_local=min((r['anchor']-A for r in rr if r['reaches']),default=-1),max_gap=max(r['gap'] for r in rr))
   for c in ('head19','head59','cubic'):
    # fixed quantile with ties, prospective score; local rank only (not global first incidence).
    s=sorted(r[c] for r in rr);cut=s[max(0,math.ceil(len(s)*0.1)-1)];flags=[r for r in rr if r[c]<=cut];row[c+'_flagged']=len(flags);row[c+'_caught']=sum(r['reaches'] for r in flags)
   rows.append(row)
 save('gap_phase_summary.csv',rows);save('gap_phase_targets.csv',detail)
 print('gaps',len(detail),flush=True)

def main():
 P=list(map(int,np.flatnonzero(sieve(math.isqrt(math.factorial(12)+15000)+1))))
 mur(P);gaps(P)
if __name__=='__main__':main()
