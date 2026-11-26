#!/usr/bin/env python3
"""v33: full Flicker Wave coordinate projections + cofactor pincer certificates.
Producer: native finite prime alphabet, exact lower PA and smaller cofactor PA
prefix grid, early proper rays and Newton square rays. No current upper PA
labels or arbitrary congruence construction. Independent upper grid audit only.
"""
from native_ray import native,independent,regs,textfs,write
from fractional import seed,promote,cbrt,lanes
from pathlib import Path
from collections import Counter,defaultdict
import numpy as np
import csv,json,math,time
ROOT=Path(__file__).parent
POLICIES=[('parent',120,600),('child',60,660),('promoted',120,4920)]
# Nested residue hierarchy. 12|60|420|5040; physical intervals remain half-open.
MODS=(12,60,420,5040)
# Full physical wave intervals; 720,120,12 aligned subdivision; whole = 0.
WIDTHS=(0,720,120,12)

def qr(x,d):
    assert x>=0 and d>0
    return divmod(x,d)

def reflect(E,a,d):
    Q,R=qr(E,d);i,u=qr(a,d);c=int(u>R)
    return Q-i-c,R-u+d*c

def shear(x,d,h):
    t,r=qr(x,d);c,v=divmod(r+h,d)
    return t+c,v

class CofactorPrefix:
    """Exact PA prefix on the *smaller* physical cofactor grid, indexed by
    residue and quotient. A projection of full QR, not a new sieve."""
    def __init__(self,primebits,m):
        self.m=m;self.U=len(primebits)-1;J=self.U//m+2
        z=np.zeros((m,J),np.int64)
        xs=np.flatnonzero(primebits);z[xs%m,xs//m+1]=1
        self.prefix=np.cumsum(z,axis=1)
    def count(self,l,h,r):
        m=self.m;l=np.maximum(l,2);h=np.minimum(h,self.U)
        lo=np.maximum(0,(l-r+m-1)//m);hi=np.maximum(0,(h-r)//m+1)
        lo=np.minimum(lo,self.prefix.shape[1]-1);hi=np.minimum(hi,self.prefix.shape[1]-1)
        return np.where(h>=l,np.maximum(0,self.prefix[r,hi]-self.prefix[r,lo]),0)

def early_newton(E,D,P,z):
    """Keep all PA witnesses. First project all powered zeros, then early
    squarefree misses. No upper prime evaluation. Distinct late K remains."""
    b=E-D;N=np.zeros(len(D),bool);K=N.copy()
    for p in P:
        if p*p>int(b.max()):break
        N|=b%(p*p)==0
        if p<=z:K|=(b%p==0)&(b>=p*p)
    K&=~N
    return D[~(N|K)],K,N

def groups(D,E,m,width):
    # Disjoint lower-PA groups by original physical window and rail refinement.
    # Use occupied hull (not a hypothetical populated interval). For the six
    # proportional lower windows k=(12a-1)//E; no dropped residual cap.
    g=defaultdict(list)
    for a in map(int,D):
        g[((12*a-1)//E,a//width if width else 0,a%m)].append(a)
    return g

def capacity(E,D,z,P,tab,m,width):
    """For group G and LPF p>z, exact cofactor interval from min/max occupied
    donor. q>p and q residue given by multiplication on same QR cell.
    The counted q's are a superset of actual obstructions, even though q PA
    is exact. No products p*q or upper PA labels enumerated by this method."""
    if not len(D):return dict(floor=0,raw_floor=0,cap=0,raw_cap=0,groups=0,rows=0,nonempty_rows=0,singletons=0)
    ps=np.array([p for p in P if z<p<=math.isqrt(E-int(D.min()))],np.int64)
    assert all(math.gcd(int(p),m)==1 for p in ps)
    inv=np.array([pow(int(p),-1,m) for p in ps],np.int64)
    G=groups(D,E,m,width);rawcap=cap=nonempty=0;singles=0
    for (_,_,u),aa in G.items():
        n=len(aa);singles+=n==1
        l,h=aa[0],aa[-1]
        low=np.maximum(ps+1,(E-h+ps-1)//ps);high=(E-l)//ps
        r=((E-u)*inv)%m
        raw=np.maximum(0,(high-r)//m-((low-1-r)//m));raw=np.where(high>=low,raw,0)
        q=tab.count(low,high,r)
        assert np.all(q<=raw)
        nonempty+=int(np.count_nonzero(q))
        rawcap+=min(n,int(raw.sum()));cap+=min(n,int(q.sum()))
    assert cap<=rawcap<=len(D)
    return dict(floor=len(D)-cap,raw_floor=len(D)-rawcap,cap=cap,raw_cap=rawcap,groups=len(G),rows=len(G)*len(ps),nonempty_rows=nonempty,singletons=singles)

def audit_upper(E,D,P):
    # Independent trial division: only used AFTER certificates; reconstruct
    # all support and separate K,N. (No call from the certificate.)
    return [independent(E-int(a)) for a in D]

def main():
    start=time.monotonic();P=seed(5039);P8=promote(7,P)
    # v32b domain and additional controls for all six species, including
    # both square-frontier sides; no larger benchmark sweep.
    cases=[]
    for row in csv.DictReader((ROOT/'input_binding.csv').open()):
        E=int(row['E'])
        for t in range(E-12,E+13,6):
            for pol,l,h in POLICIES:cases.append((f'binding_{E}',t,pol,l,h))
    for E in list(range(25281600,25281612,2))+list(range(25401594,25401608,2)):
        for pol,l,h in POLICIES:cases.append(('six_species_control',E,pol,l,h))
    # Local low-scale windows, with 3 header handled separately. Lower
    # physical range [3,M+1) for small E; midpoint included exactly once.
    for E in range(1008,1020,2):cases.append(('small_full',E,'full',3,E//2+1))
    maxq=max((E-l)//(cbrt(E-l)+1) for _,E,_,l,h in cases)+1
    # q<= (E-l)/(z+1), always smaller than actual reflected address.
    # Use A=5040 for all q here; no current upper PA precomputed.
    g=native(2,maxq+1,5040,P);primebits=np.zeros(maxq+1,bool);primebits[2:]=g['kind']==0
    for x in range(2,maxq+1):assert g['support'][x-2]==independent(x)
    tabs={m:CofactorPrefix(primebits,m) for m in MODS}
    # Audit of complete coordinate grid, including zero and unit (sentinels).
    coords=[];checks=Counter();records=[];exact=[];steps=[];sample=[]
    for x in [0,1,2,3,5,7,25,75,125,175,5040,5041,25315903,25316042]:
        fs=[] if x<2 else independent(x)
        mods=sorted(set([1,2,3,6,12,24,120,720,5040,40320,x+1]+([x] if x else [])+[p**e for p,v in fs for e in range(1,v+2)]))
        for d in mods:
            Q,r=qr(x,d);assert Q*d+r==x and 0<=r<d
            for h in [0,6,12,5040,-min(x,12)]:assert shear(x,d,h)==qr(x+h,d);checks['shear']+=1
            if x>=2 and d in [p**e for p,v in fs for e in range(1,v+1)]:assert r==0
            coords.append(dict(x=x,d=d,Q=Q,r=r,kind='zero' if x==0 else 'unit' if x==1 else 'PA' if len(fs)==1 and fs[0][1]==1 else 'N' if any(e>=2 for p,e in fs) else 'K',support=textfs(fs)))
    # Reuse exact existing input records for regression, not generation.
    prev={(int(r['E']),int(r['target']),r['policy']):r for r in csv.DictReader((ROOT/'v32b_ledger.csv').open())}
    for case,E,pol,L,U in cases:
        # exact lower PA and legal rails; 3 retained separately for small.
        allodd=np.arange(L|1,min(U,E//2+1),2,dtype=np.int64)
        pa=allodd[primebits[allodd]];D=pa[(pa>=5)&(pa%3!=0)&((E-pa)%3!=0)]
        # z selected from physical upper maximum (not from factorial index).
        z=cbrt(E-int(D.min())) if len(D) else cbrt(E-L)
        assert (z+1)**3>E-int(D.min()) and z>=7
        Pcur=P if E-3<5040**2 else P8
        remaining,K,N=early_newton(E,D,Pcur,z)
        # Six candidate partitions, from coarse to exact at residue-leaves;
        # include both physical and residue refinement and no hidden PA input.
        configs=[(12,0),(60,0),(420,0),(12,720),(12,120),(12,12),(5040,0)]
        res={}
        for m,width in configs:
            if m==5040 and z<7:continue
            r=capacity(E,remaining,z,Pcur,tabs[m],m,width);res[(m,width)]=r
        # AFTER producer, independent actual upper factorization and ledger.
        fs=audit_upper(E,allodd,Pcur);up=np.array([len(f)==1 and f[0][1]==1 for f in fs]);dn=np.array([any(e>=2 for p,e in f) for f in fs]);lp=primebits[allodd]
        kind={int(a):('P' if u else 'N' if n else 'K') for a,u,n in zip(allodd,up,dn)}
        counts=Counter(kind[int(a)] for a in D)
        assert int(N.sum())==counts['N'];assert int(K.sum())+sum(kind[int(a)]=='K' for a in remaining)==counts['K']
        by_a={int(a):f for a,f in zip(allodd,fs)}
        for a in remaining:
            f=by_a[int(a)]
            assert len(f)==1 and f[0][1]==1 or (len(f)==2 and all(p>z and e==1 for p,e in f))
            checks['late_factor_audit']+=1
        W=int((lp&up).sum());CC=int((~lp&~up).sum());Plo=int(lp.sum());Pup=int(up.sum());slots=len(allodd)
        assert W==Plo+Pup-slots+CC
        hdr=W-counts['P'];assert hdr in (0,1)
        if case.startswith('binding_'):
            old=prev[(int(case.split('_')[1]),E,pol)];assert W==int(old['PA']) and all(counts[c]==int(old['unit_'+('PA' if c=='P' else c)]) for c in 'PKN');checks['v32b_replay']+=1
        for (m,width),r in res.items():
            assert r['raw_floor']<=r['floor']<=counts['P']
            if width==12 or m==5040:assert r['floor']==counts['P']
            records.append(dict(case=case,E=E,family=f'E{E%12:02}',carrier=pol,modulus=m,width=width,donors=len(D),z=z,early_K=int(K.sum()),Newton=int(N.sum()),remaining=len(remaining),actual_unit_PA=counts['P'],header=hdr,**r))
            checks['capacity']+=1
        assert res[(12,0)]['floor']<=res[(60,0)]['floor']<=res[(420,0)]['floor']<=res[(5040,0)]['floor']
        assert res[(12,0)]['floor']<=res[(12,720)]['floor']<=res[(12,120)]['floor']<=res[(12,12)]['floor']
        exact.append(dict(case=case,E=E,family=f'E{E%12:02}',carrier=pol,L=L,U=U,slots=slots,P_low=Plo,P_up=Pup,miss=Plo-W,CC=CC,W=W,unit_PA=counts['P'],unit_K=counts['K'],unit_N=counts['N'],header=hdr,z=z,remaining=len(remaining)))
        # Full-grid reflection checks: all actual donor source-depth moduli
        # and fixed projections. Source self pulse retained in the grid.
        for a,f in zip(allodd,fs):
            a=int(a);b=E-a
            ds=[1,12,120,5040,40320]+[p**e for p,v in f for e in range(1,v+2)]
            for d in ds:
                assert reflect(E,a,d)==qr(b,d);checks['reflected_QR']+=1
            checks['factor_rows']+=1
        # Fixed physical clip and same-species +12 cofactor clock recurrence.
        # Keep p>12 and common source horizon. This tests exact floor and
        # residue prefix update, not claiming that early-filtered groups stay fixed.
        if E>=1000:
            ps=np.array([p for p in Pcur if max(z,12)<p<=math.isqrt(E-L)],np.int64)
            for u,v in lanes(E%12):
                aa=D[D%12==u]
                if not len(aa):continue
                l,h=int(aa.min()),int(aa.max());q0=np.maximum(ps+1,(E-h+ps-1)//ps);q1=(E-l)//ps
                q0n=np.maximum(ps+1,(E+12-h+ps-1)//ps);q1n=(E+12-l)//ps
                assert np.all((q0n-q0>=0)&(q0n-q0<=1)&(q1n-q1>=0)&(q1n-q1<=1))
                r=np.array([((E-u)*pow(int(p),-1,12))%12 for p in ps],np.int64)
                tab=tabs[12];old=tab.count(q0,q1,r);new=tab.count(q0n,q1n,r)
                # Prefix endpoint update; clamp empty windows via max of signed difference.
                J=tab.prefix.shape[1]-1
                F=lambda q:tab.prefix[r,np.minimum(J,np.maximum(0,(q-r)//12+1))]
                signed=F(q1)-F(q0-1);delta=(F(q1n)-F(q1))-(F(q0n-1)-F(q0-1))
                assert np.array_equal(new,np.maximum(0,signed+delta))
                assert np.array_equal(old,np.maximum(0,signed));checks['cofactor_clock']+=len(ps)
                steps.append(dict(case=case,E=E,carrier=pol,rail=u,p_rows=len(ps),old_cap=int(old.sum()),new_cap=int(new.sum()),changed=int(np.count_nonzero(new-old))))
        if E==25316042 and case=='binding_25316042':
            for a in remaining:
                f=by_a[int(a)];sample.append(dict(E=E,carrier=pol,a=int(a),b=E-int(a),kind=kind[int(a)],support=textfs(f),lower_cell=int(a)//12,rail=int(a)%12,upper_wave=(E-int(a))//5040,upper_residual=(E-int(a))%5040))
    write('grid_projection.csv',coords);write('pincer_capacity.csv',records);write('omc_ledger.csv',exact);write('cofactor_clock.csv',steps);write('binding_remaining.csv',sample)
    summ=[]
    for pol in sorted(set(r['carrier'] for r in records)):
        for m,width in configs:
            rr=[r for r in records if r['carrier']==pol and r['modulus']==m and r['width']==width]
            summ.append(dict(carrier=pol,modulus=m,width=width,targets=len(rr),actual_positive=sum(r['actual_unit_PA']>0 for r in rr),raw_positive=sum(r['raw_floor']>0 for r in rr),cofactor_positive=sum(r['floor']>0 for r in rr),raw_floor_sum=sum(r['raw_floor'] for r in rr),cofactor_floor_sum=sum(r['floor'] for r in rr),actual_sum=sum(r['actual_unit_PA'] for r in rr),singleton_groups=sum(r['singletons'] for r in rr),groups=sum(r['groups'] for r in rr),source_rows=sum(r['rows'] for r in rr)))
    write('summary.csv',summ)
    checks.update(cofactor_grid_addresses=maxq-1,targets=len(cases),elapsed_seconds=round(time.monotonic()-start,3));(ROOT/'audit.json').write_text(json.dumps(checks,indent=2)+'\n');print(json.dumps(checks),flush=True)
if __name__=='__main__':main()
