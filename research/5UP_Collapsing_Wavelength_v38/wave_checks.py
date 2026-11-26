from audit import *

def val(n,p):
 e=0
 while n%p==0:n//=p;e+=1
 return e

def main():
 # Exact source-period shrinkage; direct waveform equality on compatible
 # fixed residuals; onset separate. All calculations Python integer.
 rows=[];checks=0
 for N in range(4,21):
  A=math.factorial(N)
  for p in (5,7,11,13,17,19,23,29,31):
   for e in range(1,7):
    m=p**e;d=math.gcd(A,m);lam=m//d;new=m//math.gcd(A*(N+1),m);assert new==lam//math.gcd(lam,N+1)==p**max(0,e-val(A*(N+1),p))
    for j in (1,2,17):
     for r in ((-j*A)%m,((-j*A)%m)+1,0):
      if not 0<=r<A:continue
      assert ((j*A+r)%m==0)==(((j+lam)*A+r)%m==0);checks+=1
      if lam>1 and (j*A+r)%m==0:assert ((j+lam//p)*A+r)%m!=0
    rows.append(dict(N=N,p=p,e=e,vp=val(A,p),period=lam,next_period=new,physical_period=A*lam))
 # native factorial shadow lock at r>=2 and r<=N; r^2 divides A for r<=N/2
 for N in range(5,21):
  A=math.factorial(N)
  for r in range(2,N+1):
   for j in (1,2,5):
    assert (j*A+r)%r==0 and (j*A-r)%r==0 and j*A-r>r
    if r<=N//2:assert A%(r*r)==0 and math.gcd(j*A//r+1,r)==1 and math.gcd(j*A//r-1,r)==1
    checks+=1
 save('wavelengths.csv',rows)
 # Canonical source RSC on the 15 true failures; post-decision audit only.
 B=25401600;P=np.flatnonzero(sieve(math.isqrt(B)+1)).tolist();low=sieve(600);out=[]
 def fac(x):
  v=[]
  for p in P:
   if p*p>x:break
   e=0
   while x%p==0:x//=p;e+=1
   if e:v.append((p,e))
  if x>1:v.append((x,1))
  return v
 for r in csv.DictReader(open(R/'mur_targets.csv')):
  if int(r['actual']):continue
  E=int(r['E'])
  for a in range(120,600):
   if not low[a] or math.gcd((E-a)*a,12)!=1:continue
   b=E-a;fs=fac(b);assert sum(e for p,e in fs)>1
   D=math.prod(p**(e%2) for p,e in fs);T=math.prod(p**(e//2) for p,e in fs);C=math.gcd(D,T);R0=D//C;S=T//C;assert b==D*T*T==R0*S*S*C**3
   j,u=divmod(b,5040);p=fs[0][0];assert j>=((p//5040)**2)*5040 if p>=5040 else True
   for p,e in fs:assert u%p**e==(-j*5040)%p**e and u%(p**(e+1))!=(-j*5040)%(p**(e+1))
   out.append(dict(E=E,family=r['family'],a=a,b=b,wave=j,residual=u,kind='N' if T>1 else 'K',LPF=fs[0][0],GPF=fs[-1][0],support=';'.join(f'{p}^{e}' for p,e in fs),R=R0,S=S,C=C,D=D,T=T,rankA=sum((e+1)//2 for p,e in fs),rankB=sum(e%2 for p,e in fs)+int(T>1)))
 save('failure_RSC.csv',out);print('wave checks',checks,'RSC',len(out))
 # First-incidence local gap ceiling on entire stress interval. Cubic
 # head and exact count of canonical late semiprimes on full odd window.
 L=25281000;U=25403000;z=root(U-1,3);P=np.flatnonzero(sieve(math.isqrt(U)+1)).tolist();h=segment(L,U,P,z);late=np.zeros(U-L,bool);qs=np.flatnonzero(sieve((U-1)//(z+1)))
 for p in P:
  if p<=z:continue
  if p*p>=U:break
  q=qs[np.searchsorted(qs,max(p,(L+p-1)//p)):np.searchsorted(qs,(U-1)//p,side='right')];idx=p*q-L;assert not late[idx].any();late[idx]=1
 assert not (late&~h).any();hp=np.r_[0,np.cumsum(h)];cp=np.r_[0,np.cumsum(late)];truth=segment(L,U,P);assert np.array_equal(h&~late,truth)
 primes=np.flatnonzero(truth)+L;gaps=[]
 for p,q in zip(primes,primes[1:]):
  if p+3>25401600 or q+1<25281602:continue
  for G in (120,240,360):
   a=p+1-L;b=p+G+1-L;n=hp[b]-hp[a];c=cp[b]-cp[a]
   if n>c:break
  assert n>c and q-p<=G
  gaps.append(dict(P=int(p),Q=int(q),gap=int(q-p),cert_ceiling=G,RQ=int(n),TQ=int(c),floor=int(n-c),head=z))
 save('stress_gap_certificates.csv',gaps);print('stress anchors',len(gaps),'max gap',max(r['gap'] for r in gaps),'max ceiling',max(r['cert_ceiling'] for r in gaps))
if __name__=='__main__':main()
