#!/usr/bin/env python3
"""Newton-root Ray capacity: canonical T is a disjoint owner coordinate.
No individual upper q/D prime classification in bound. Full six-card ledger
on strict low controls, actual upper factorization reserved for audit."""
from hull_newton import *

def root_receipt(N,l,h,r,k):
    out=[]
    for T in map(int,N.T):
        t=int(N.O[T]);lim=k-1-2*t
        if lim<0:continue
        lo=(l+T*T-1)//(T*T);hi=h//(T*T)
        if lo>hi:continue
        for d in range(lim+1):
            arr=N.D.get((d,r),[]);c=bisect.bisect_right(arr,hi)-bisect.bisect_left(arr,lo)
            if c:out.append((T,d,c,lo,hi,int(N.l[T]),int(N.g[T]),d+t,d+1))
    return out

def two_caps(rec,bs):
    S,counts,hulls,_=rec;T=bs&S;K=N=0
    for kind in (0,1):
        cc=[(v,hulls[key]) for key,v in counts.items() if int(key[7]>=0)==kind]
        if not cc:continue
        cap=sum(min(v,sum(l<=b<=h for b in T)) for v,(l,h) in cc)
        # full-count and merged-family hull cap are independent valid bounds
        low=min(l for _,(l,h) in cc);high=max(h for _,(l,h) in cc);c=sum(v for v,_ in cc)
        cap=min(c,cap,sum(low<=b<=high for b in T))
        if kind: N=cap
        else: K=cap
    return len(T),K,N

def root_cap(rows,bs):
    # Canonical roots and d are disjoint actual labels, potential supports may overlap.
    return sum(min(c,sum(b%(T*T)==0 and lo<=b//(T*T)<=hi for b in bs)) for T,d,c,lo,hi,p,g,ra,rb in rows)

def main():
    start=time.monotonic();stats=Counter();out=[];roots=[]
    # Reconstruct high receipt state (k5); compare exactly the same acquisition times.
    H=math.factorial(12);B=H+5760;G=Grid(B,5);N=Newton(B,root(B,5));R={}
    for x in load('receipts.csv'):
        if int(x['k'])!=5:continue
        key=int(x['block']),int(x['rail']);l=key[0]*1440;h=min((key[0]+1)*1440-1,B);hr=hull_receipt(G,l,h,key[1],5);rr=root_receipt(N,l,h,key[1],5);assert sum(a[2] for a in rr)==int(x['N']);R[key]=(int(x['first_E']),hr,rr)
        for T,d,c,lo,hi,p,g,ra,rb in rr:roots.append(dict(domain='12fact',block=key[0],rail=key[1],k=5,T=T,d=d,count=c,D_lo=lo,D_hi=hi,LPF_T=p,GPF_T=g,rho_A=ra,rho_B=rb))
    for x in load('targets.csv'):
        E=int(x['E']);A=np.flatnonzero(G.bits[720:int(x['U'])])+720;A=A[np.isin(A%12,RAILS)&np.isin((E-A)%12,RAILS)];T=groups(E,A,1440);f=f0=0;NC=N0=0
        for key,bs in T.items():
            if key not in R or R[key][0]>E:continue
            _,hr,rr=R[key];n,kc,nc=two_caps(hr,bs);nr=min(nc,root_cap(rr,bs&hr[0]));NC+=nr;N0+=nc;f0+=max(0,n-kc-nc);f+=max(0,n-kc-nr)
        assert f0<=f<=int(x['W']);out.append(dict(domain='12fact',E=E,family=x['family'],k=5,coarse=f0,root_floor=f,N_cap_before=N0,N_cap_after=NC,actual=int(x['W'])))
    # Low controls chosen BEFORE any upper classifications; strict A.7 frame.
    B=50000;G=Grid(B,7);N=Newton(B,root(B,7))
    for l in (720,5040,14400,24480,48960):
        H=l+720;A=np.arange(121,600,2);D=A[G.bits[A]];R={}
        for r in RAILS:
            hr=hull_receipt(G,l,H-1,r,7);rr=root_receipt(N,l,H-1,r,7);R[r]=(hr,rr)
            assert sum(a[2] for a in rr)==sum(v for key,v in hr[1].items() if key[7]>=0)
            for T,d,c,lo,hi,p,g,ra,rb in rr:roots.append(dict(domain='Newton_control',block=l//720,rail=r,k=7,T=T,d=d,count=c,D_lo=lo,D_hi=hi,LPF_T=p,GPF_T=g,rho_A=ra,rho_B=rb))
        for E in range(H+2,H+121,2):
            D0=D[np.isin(D%12,RAILS)&np.isin((E-D)%12,RAILS)];assert np.all((D0>=120)&(D0+120<720)&(E-D0<=H)&(D0<=E//2));f=f0=N0=NC=0;actualN=0
            for r,(hr,rr) in R.items():
                bs=set(map(int,(E-D0)[(E-D0)%12==r]));n,kc,nc=two_caps(hr,bs);nr=min(nc,root_cap(rr,bs&hr[0]));N0+=nc;NC+=nr;f0+=max(0,n-kc-nc);f+=max(0,n-kc-nr)
                # Audit only, after the prospective cell caps.
                trueN=sum(any(e>=2 for p,e in factor(b,G.P)) for b in bs&hr[0]);assert trueN<=nr;actualN+=trueN
            lo=G.bits[A];up=G.bits[E-A] if E-A.min()<len(G.bits) else np.array([len(fs)==1 and fs[0][1]==1 for fs in [factor(int(b),G.P) for b in E-A]])
            W=int((lo&up).sum());CC=int((~lo&~up).sum());assert W==int(lo.sum()+up.sum())-len(A)+CC;assert f0<=f<=W
            out.append(dict(domain='Newton_control',E=E,family=f'E{E%12:02}',k=7,coarse=f0,root_floor=f,N_cap_before=N0,N_cap_after=NC,actual=W));stats['low_six_tuple']+=1
    write('root_capacity_targets.csv',out);write('root_owner_receipts.csv',roots)
    summary=[]
    for domain in ('12fact','Newton_control'):
        rr=[x for x in out if x['domain']==domain];summary.append(dict(domain=domain,targets=len(rr),coarse_positive=sum(x['coarse']>0 for x in rr),root_positive=sum(x['root_floor']>0 for x in rr),floor_improved=sum(x['root_floor']>x['coarse'] for x in rr),Ncap_reduced=sum(x['N_cap_before']>x['N_cap_after'] for x in rr),N_cap_before=sum(x['N_cap_before'] for x in rr),N_cap_after=sum(x['N_cap_after'] for x in rr),floor_before=sum(x['coarse'] for x in rr),floor_after=sum(x['root_floor'] for x in rr)))
    write('root_capacity_summary.csv',summary);print(summary,stats,time.monotonic()-start)
if __name__=='__main__':main()
