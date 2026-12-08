"""Advance quotient-envelope caps, not physical tail hits."""
from collections import Counter
from bisect import bisect_left,bisect_right
import fg_engine as g
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def floor_sum(n,m,a,b):
    assert n>=0 and m>0
    qa,a=divmod(a,m);qb,b=divmod(b,m)
    ans=qa*n*(n-1)//2+qb*n
    y=a*n+b
    if y<m:return ans
    return ans+floor_sum(y//m,a,m,y%m)

def strip_count(a,U,s,t,m,W,r,c):
    # q=r+W*i, u=c+W*j; tangent a(2m-q)/m^2 <= a/q,
    # secant U(s+t-q)/(st) >= U/q on [s,t].
    i0=g.ceil_div(s-r,W);i1=(t-r)//W;n=i1-i0+1
    if n<=0:return 0
    q=r+W*i0;den=s*t;den2=m*m
    z=floor_sum(n,W*den,-U*W,U*(s+t-q)-c*den)
    z+=floor_sum(n,W*den2,a*W,c*den2-a*(2*m-q))+n
    assert z>=0
    return z

def units(W):
    pf=[p for p in g.prime_bank(W) if W%p==0]
    return [r for r in range(W) if all(r%p for p in pf)]

def head(a,U,h,bank):
    R=set(range(max(2,a),U+1))
    for p in bank:
        if p>h:break
        R.difference_update(range(p*max(p,g.ceil_div(a,p)),U+1,p))
    return R

def advance(a,U,qlo,qhi,R,bank,W=30,group_budget=16000):
    ur=units(W);idx={r:i for i,r in enumerate(ur)};counts=[0]*len(ur)
    for x in R:
        assert x%W in idx
        counts[idx[x%W]]+=1
    groups=Counter();raw=0;unmarked=0;ng=0;total_sources=0
    coarse=max(4,g.ceil_div(qhi-qlo+1,group_budget));root=g.iroot(U-a+1,2)
    s=qlo
    while s<=qhi:
        width=max(coarse,root*s//max(1,qhi)//2)
        t=min(qhi,s+width-1);m=(s+t)//2
        k=bisect_right(bank,t)-bisect_left(bank,s);total_sources+=k
        if k:
            ng+=1
            bare=strip_count(a,U,s,t,m,1,0,0);unmarked+=min(k,bare)
            caps=[0]*len(ur)
            for r in ur:
                for c in ur:
                    v=strip_count(a,U,s,t,m,W,r,c)
                    if v:caps[idx[(r*c)%W]]+=v
            kk=min(k,sum(caps));raw+=kk
            mask=sum(1<<i for i,v in enumerate(caps) if v and counts[i])
            if mask and kk:groups[mask]+=min(kk,sum(counts[i] for i in range(len(ur)) if mask&(1<<i)))
        s=t+1
    assert total_sources==bisect_right(bank,qhi)-bisect_left(bank,qlo)
    group_total=sum(groups.values());best=group_total;bestmask=0
    for V in range(1<<len(ur)):
        cost=sum(counts[i] for i in range(len(ur)) if V&(1<<i))+sum(k for m,k in groups.items() if m&V!=m)
        if cost<best:best,bestmask=cost,V
    return {'W':W,'groups':ng,'source_card':total_sources,'coarseness_min_width':coarse,'unmarked_affine_cap':unmarked,'wheel_affine_cap':raw,'masked_group_sum':group_total,'coupled_cap':best,'witness_residues':[r for i,r in enumerate(ur) if bestmask&(1<<i)],'mask_cap_histogram':dict(sorted(groups.items())),'live_residues':counts,'live':len(R),'floor':max(0,len(R)-best)}

def marks_advance(a,U,z,bank):
    u=bank[bisect_right(bank,z)];assert g.ipow(u,4)>U
    qmark=0;pcount=0
    for p in bank:
        if p<u:continue
        if p*p*u>U:break
        lo=max(u,g.ceil_div(a,p*p));hi=U//(p*p)
        if lo<=hi:qmark+=bisect_right(bank,hi)-bisect_left(bank,lo)-int(lo<=p<=hi)
        pcount+=1
    return qmark,pcount

def exact_compare(a,U,N,L,R,bank):
    r=Counter();offers=[];h=min(L,g.iroot(N*N*N,8));small=bank[:bisect_right(bank,h)]
    for q in bank:
        if q<=L:continue
        if q>N:break
        u=g.ceil_div(a,q);x=q*u
        if u>=q and x<=U:
            if all(u%p for p in small):offers.append(x)
            if x in R:r[x]+=1
    P=len(R)-len(r);hist=Counter(r.values());M1=sum(r.values());M2=sum(g.choose(k,2)*v for k,v in hist.items());M3=hist[3]
    assert max(hist,default=0)<=3 and P==len(R)-M1+M2-M3
    return {'R':len(R),'raw_h38':len(offers),'distinct_h38':len(set(offers)),'masked':len(r),'raw_margin':len(R)-len(offers),'union_margin':len(R)-len(set(offers)),'P':P,'M1':M1,'M2':M2,'M3':M3,'rank_hist':dict(hist),'Q_rank2':hist[2],'off_carrier':len(set(offers)-R)}

def geom(N):
    M=N*(N+1);w=2*g.iroot(N,2);a=max(N*N+1,M-w);U=min((N+1)*(N+1)-1,M+w);return a,U,U-a+1

def main():
    import argparse
    p=argparse.ArgumentParser();p.add_argument('--max-N',type=int,default=100000000);args=p.parse_args();rows=[]
    k=0
    for a in range(2,51):
      for s in range(2,15):
        for t in range(s,s+5):
          U=a+11;m=(s+t)//2
          for W in (1,3,6):
            for r in range(W):
              for c in range(W):
                v=strip_count(a,U,s,t,m,W,r,c)
                actual=sum(1 for q in range(s,t+1) if q%W==r for u in range(g.ceil_div(a,q),U//q+1) if u%W==c)
                assert actual<=v;k+=1
    ROOT.joinpath('results','advance_controls.json').write_text(json.dumps({'envelope_checks':k},sort_keys=True)+'\n')
    for N in (10000,100000,1000000,100000000):
        if N>args.max_N:continue
        a,U,L=geom(N);bank=g.prime_bank(N);R=head(a,U,min(L,N),bank)
        A=advance(a,U,L+1,N,R,bank,30 if N<=1000000 else 6)
        Q,pcount=marks_advance(a,U,L,bank)
        A['Q_by_prime_interval_counts']=Q;A['Q_source_intervals']=pcount
        A['marked_first_moment_cap']=max(0,A['wheel_affine_cap']-Q)
        A['combined_coupled_marked_cap']=min(A['coupled_cap'],A['marked_first_moment_cap'])
        A['combined_floor']=max(0,len(R)-A['combined_coupled_marked_cap'])
        print('advance',N,{k:v for k,v in A.items() if k not in ('mask_cap_histogram','live_residues')},flush=True)
        V=exact_compare(a,U,N,L,R,bank);assert Q==V['Q_rank2'];assert A['combined_coupled_marked_cap']>=V['masked'];assert A['wheel_affine_cap']>=V['M1'];assert A['unmarked_affine_cap']>=V['M1']
        rows.append({'N':N,'a':a,'L':L,'advance':A,'post':V});print('post',N,V,flush=True)
        ROOT.joinpath('results','advance.json').write_text(json.dumps(rows,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
