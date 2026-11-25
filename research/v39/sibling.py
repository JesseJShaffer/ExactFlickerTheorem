#!/usr/bin/env python3
"""Fixed-residual sibling-wave interference; exact canonical receipt audit.
Each external source has at most one hit across N sibling waves per fixed donor.
No inference of prime survival from distinct-owner turnover.
"""
from v39 import *

def main():
 B=math.factorial(13)+10000;Q=math.isqrt(B);P,bits,_=alphabet(Q+10000);base=np.flatnonzero(independent(Q+1)).tolist();P=[p for p in P if p<=Q];siblings=[];sc=Counter();fail=[]
 for N in range(7,13):
  A=math.factorial(N);B0=(N+1)*A-1;z=root(B0,3);D=np.flatnonzero(bits[120:600])+120;D=D[np.isin(D%12,RAILS)];res=np.arange(2,242,2,dtype=np.int64);E=A*np.arange(1,N+1,dtype=np.int64)[:,None]+res[None,:];X=E[:,:,None]-D[None,None,:];legal=np.isin(X%12,RAILS);assert np.all(X>=3) and np.all(D[None,None,:]<=E[:,:,None]//2)
  lock=legal.copy()
  for p in P:
   if p>N:break
   lock&=~((X%p==0)&(X>=p*p))
  assert np.all(lock==lock[0:1]);alive=lock.copy();raw=np.zeros(X.shape,np.int16)
  for p in P:
   if p<=N:continue
   if p>z:break
   hit=(X%p==0)&(X>=p*p)&lock;assert np.all(hit.sum(axis=0)<=1);raw+=hit;alive&=~hit;sc['external_head_columns']+=hit.shape[1]*hit.shape[2]
   d=p*p
   while d<=B0:
    dh=hit&(X%d==0);assert np.all(dh.sum(axis=0)<=1);sc['powered_columns']+=dh.shape[1]*dh.shape[2];d*=p
  # Frozen early phase data; independent exact endpoint and first owner audit.
  actual=np.zeros(X.shape,bool);owner=np.zeros(X.shape,np.int64)
  for i in range(N):
   L=int(X[i].min());U=int(X[i].max())+1;pa=independent_segment(L,U,base);actual[i]=pa[X[i]-L]&legal[i];o=np.zeros(U-L,np.int64)
   for p in base:
    if p*p>=U:break
    f=max(p*p,L+(-L)%p);v=o[f-L::p];v[v==0]=p
   owner[i]=o[X[i]-L]
  assert np.all(actual<=alive)
  for j in range(len(res)):
   for k in range(len(D)):
    a=owner[:,j,k][lock[:,j,k]&~actual[:,j,k]];assert len(a)==len(set(map(int,a))) and np.all(a>N);sc['owner_columns']+=1
  for i in range(N):
   for j,r in enumerate(res):
    n=int(lock[i,j].sum());h=int(alive[i,j].sum());v=int(actual[i,j].sum());assert 0<=v<=h<=n
    row=dict(N=N,A=A,wave=i+1,r=int(r),E=int(E[i,j]),family=f'E{E[i,j]%12:02}',head=z,locked=n,head_clear=h,PA=v,raw=int(raw[i,j].sum()),crossing_excess=int(np.maximum(raw[i,j]-1,0).sum()));siblings.append(row)
    if not v:fail.append(row)
 save('sibling_targets.csv',siblings);save('sibling_failures.csv',fail)
 # Reconstruct all full acquired physical unit-rail cells (post-decision).
 rows=[];counts=Counter()
 for r in csv.DictReader((R/'receipts.csv').open()):
  k,w,u,z=map(int,(r['block'],r['width'],r['rail'],r['head']));L=k*w;U=(k+1)*w;x=np.arange(L,U,dtype=np.int64);rem=x.copy();fs=[[] for _ in x]
  for p in P:
   if p*p>=U:break
   first=(-L)%p;d=p;depth=np.zeros(w,np.int8)
   while d<U:
    off=(-L)%d;depth[off::d]+=1;rem[off::d]//=p;d*=p
   for j in np.flatnonzero(depth):fs[int(j)].append((p,int(depth[j])))
  for j in range((u-L)%12,w,12):
   v=int(x[j]);a=fs[j];q=int(rem[j]);
   if q>1:a.append((q,1))
   assert a==factor(v,base);R0,S,C,D,T,k0,j0,ell,sh,B0=regs(a);assert v==R0*S*S*C**3==D*T*T and C==math.gcd(D,T)
   exps=sorted((e for p,e in a),reverse=True);assert math.prod(base[i]**e for i,e in enumerate(exps))<=v
   for p,e in a:assert pulse(v,p**e)==1 and pulse(v,p**(e+1))==0
   kind='PA' if len(a)==1 and a[0][1]==1 else 'N' if T>1 else 'K';counts[kind]+=1;counts['rows']+=1
   if kind!='PA' and a[0][0]>z:assert sum(e for p,e in a)==2
   rows.append(dict(region=r['region'],H=r['H'],x=v,rail=u,kind=kind,support=';'.join(f'{p}^{e}' for p,e in a),LPF=a[0][0],GPF=a[-1][0],R=R0,S=S,C=C,D=D,T=T,k=k0,j0=j0,ell=ell,shared=sh,B=B0,rho_A=k0+B0+2*ell,rho_B=k0+ell+int(B0+ell>0),chi4=1 if v%4==1 else -1))
 save('receipt_RSC.csv',rows)
 (R/'sibling_audit.json').write_text(json.dumps(dict(siblings=sc,targets=len(siblings),holes=len(fail),RSC=counts),indent=2));print('siblings',sc,len(siblings),'holes',len(fail),'RSC',counts)
if __name__=='__main__':main()
