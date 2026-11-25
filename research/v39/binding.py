#!/usr/bin/env python3
"""Resolve the new sibling-wave binding case on the same target with wider carriers.
Two-sided reciprocal capacities evaluated before independent upper PA audit."""
from v39 import *
def main():
 E=5748019406;N=12;A=math.factorial(N);B=E;z=root(B,3);P,bits,_=alphabet(B//(z+1)+100);P=P[:np.searchsorted(P,math.isqrt(B),side='right')];qr={r:np.flatnonzero(bits[r::12])*12+r for r in RAILS};G=Grid(B,P,qr);base=np.flatnonzero(independent(math.isqrt(B)+1)).tolist();rows=[];led=[]
 for lo,hi in ((120,600),(60,660),(120,4920)):
  D=np.flatnonzero(bits[lo:hi])+lo;D=D[np.isin(D%12,RAILS)&np.isin((E-D)%12,RAILS)];b=E-D
  for w in (240,120,60,12):
   groups=defaultdict(list)
   for x in b:groups[int(x)//w,int(x)%12].append(int(x))
   LB=UB=0
   for (k,r),xs in groups.items():
    l,h=min(xs),max(xs)+1;S=segment(l,h,P,z);xx=np.arange(l,h,12);n=int(S[np.array(xs)-l].sum());R0=int(S[xx-l].sum());c=G.count(l,h,r);assert c<=R0;LB+=max(0,n-c);UB+=min(n,R0-c)
   rows.append(dict(E=E,lo=lo,hi=hi,width=w,donors=len(D),lower=LB,upper=UB,groups=len(groups)))
  # Audit after all candidate bounds.
  L=int(b.min());U=int(b.max())+1;truth=independent_segment(L,U,base);V=int(truth[b-L].sum())
  for row in rows[-4:]:assert row['lower']<=V<=row['upper'];row['actual']=V
  if lo==120 and hi==600:
   for a,x in zip(D,b):
    x=int(x);fs=G.row(x);assert fs==factor(x,base);R0,S,C,D0,T,k,j0,ell,s,B0=regs(fs);assert x==R0*S*S*C**3==D0*T*T
    led.append(dict(E=E,a=int(a),b=x,kind='N' if T>1 else 'K',support=';'.join(f'{p}^{e}' for p,e in fs),LPF=fs[0][0],GPF=fs[-1][0],R=R0,S=S,C=C,D=D0,T=T,locked=int(fs[0][0]>N),head_clear=int(fs[0][0]>z)))
 save('sibling_binding_bounds.csv',rows);save('sibling_binding_RSC.csv',led);print(rows)
if __name__=='__main__':main()
