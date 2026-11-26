from audit import *

def main():
 E=np.arange(25281602,25401602,2,dtype=np.int64);L=int(E[0])-4920;U=int(E[-1])+1;z=root(U-1,3);P=np.flatnonzero(sieve(math.isqrt(U)+1)).tolist();head=segment(L,U,P,z)
 # Canonical ordered semiprime product envelope (squares counted once).
 # Each cell uses only the cardinalities, not the membership of late products.
 late=np.zeros(U-L,bool);qs=np.flatnonzero(sieve((U-1)//(z+1)))
 for p in P:
  if p<=z:continue
  if p*p>=U:break
  q=qs[np.searchsorted(qs,max(p,(L+p-1)//p)):np.searchsorted(qs,(U-1)//p,side='right')];i=p*q-L;assert not late[i].any();late[i]=1
 assert not (late&~head).any()
 pre={}
 for r in (1,5,7,11):
  start=L+(r-L)%12;pre[r]=(start,np.r_[0,np.cumsum(head[start-L::12],dtype=np.int64)],np.r_[0,np.cumsum(late[start-L::12],dtype=np.int64)])
 low=sieve(4920);rows=[];bindings=[];out=[];frames=[];fam=E%12
 for label,l,h in [('parent',120,600),('child',60,660),('promoted',120,4920)]:
  D=np.flatnonzero(low[l:h])+l;D=D[np.isin(D%12,[1,5,7,11])]
  # Seal all bounds before constructing independent exact endpoint word.
  bounds={}
  for w in (0,240,120,60,12):
   groups=defaultdict(list)
   for a in D:groups[int(a%12),int(a//w) if w else 0].append(int(a))
   LB=np.zeros(len(E),int);UB=LB.copy();n_single=0;score=LB.copy()
   for (u,k),aa in groups.items():
    n_single+=len(aa)==1;ix=np.flatnonzero(np.isin((E-u)%12,[1,5,7,11]));e=E[ix];n=np.zeros(len(ix),int);c=n.copy();q=n.copy()
    for a in aa:n+=head[e-a-L]
    for r,(start,hp,cp) in pre.items():
     j=np.flatnonzero((e-u)%12==r);lo=(e[j]-aa[-1]-start)//12;hi=(e[j]-aa[0]-start)//12;c[j]=cp[hi+1]-cp[lo];q[j]=hp[hi+1]-hp[lo]-c[j]
    assert np.all(q>=0);LB[ix]+=np.maximum(0,n-c);UB[ix]+=np.minimum(n,q);score[ix]+=n-c
   bounds[w]=(LB,UB,len(groups),n_single,score)
  truth=segment(L,U,P);assert np.array_equal(late,head&~truth);W=np.zeros(len(E),int)
  for a in D:
   ok=np.isin((E-a)%12,[1,5,7,11]);W+=ok&truth[E-a-L]
  for w,(LB,UB,ng,ns,score) in bounds.items():
   assert np.all(LB<=W)&np.all(W<=UB)
   if w==12:assert np.array_equal(LB,W)&np.array_equal(UB,W)
   uncertain=(LB==0)&(UB>0);rows.append(dict(carrier=label,width=w,groups=ng,singleton_donor_groups=ns,success=int((LB>0).sum()),failure=int((UB==0).sum()),unresolved=int(uncertain.sum()),actual_holes=int((W==0).sum()),unresolved_holes=int((uncertain&(W==0)).sum())))
   for e in range(0,12,2):
    k=fam==e;out.append(dict(carrier=label,width=w,family=f'E{e:02}',targets=int(k.sum()),success=int((k&(LB>0)).sum()),failure=int((k&(UB==0)).sum()),unresolved=int((k&uncertain).sum()),actual_holes=int((k&(W==0)).sum())))
   if label=='parent':
    for k in range(0,len(E),60):
     sl=slice(k,k+60);frames.append(dict(H=int(E[k])-2,width=w,actual_failure=int(np.any(W[sl]==0)),certified_failure=int(np.any(UB[sl]==0)),flagged=int(np.any(LB[sl]==0)),unresolved=int(np.any(uncertain[sl])),unresolved_targets=int(uncertain[sl].sum())))
    for i in np.flatnonzero(W==0):bindings.append(dict(E=int(E[i]),family=f'E{fam[i]:02}',width=w,lower=int(LB[i]),upper=int(UB[i]),actual=0))
 save('cell_bounds.csv',rows);save('cell_species.csv',out);save('binding_predictions.csv',bindings);save('frame_predictions.csv',frames);print(*rows,sep='\n')
if __name__=='__main__':main()
