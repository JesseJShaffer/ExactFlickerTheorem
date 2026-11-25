#!/usr/bin/env python3
"""5UP v27: 12-cell + fractional window exact FTDM. Finite research audit.
NumPy; native floor-pulse alphabet generation, power-ray RSC, PA-only OMC.
No external prime oracle in the producer. Independent SPF audit after construction.
"""
import argparse, math, csv, json, gzip, time
from pathlib import Path
from collections import Counter, defaultdict
import numpy as np
RAILS=(1,5,7,11)
PREF={0:(5,7),2:(7,7),4:(5,11),6:(7,11),8:(1,7),10:(5,5)}
ROOT=Path(__file__).parent

def ceildiv(a,b):return -((-a)//b)
def lanes(e):return [(u,(e-u)%12) for u in RAILS if (e-u)%12 in RAILS]
def pulse(x,m):return x//m-(x-1)//m

def seed(limit):
    P=[2];h=2
    while h<limit:
        U=min(limit,P[-1]**2)
        assert U>h
        x=np.arange(h+1,U+1,dtype=np.int64);live=np.ones(len(x),bool)
        for p in P:
            if p*p>U:break
            live &= ~((x>=p*p)&((x//p-(x-1)//p)==1))
        P.extend(map(int,x[live]));h=U
    return P

def promote(N,P):
    A=math.factorial(N);B=(N+1)*A;assert math.isqrt(B-1)<A
    out=list(P)
    for t in range(1,N+1):
        x=t*A+np.arange(A,dtype=np.int64);live=np.ones(A,bool)
        for p in P:
            if p*p>int(x[-1]):break
            live &= ~((x//p-(x-1)//p)==1)
        out.extend(map(int,x[live]))
    return out

def grid(A,P,U):
    assert U<A*A
    # Pulse placement on [2,U]. Exact valuations by nested threshold rays.
    x=np.arange(U+1,dtype=np.int64);rem=x.copy();R=np.ones(U+1,np.int64);S=R.copy();C=R.copy();D=R.copy();T=R.copy()
    k=np.zeros(U+1,np.int16);j0=k.copy();ell=k.copy();shared=k.copy();B=k.copy();omega=k.copy();Omega=k.copy();lpf=np.zeros(U+1,np.int64);gpf=lpf.copy();m=k.copy();support=[[] for _ in range(U+1)];depths=0
    for p in P:
        if p*p>U:break
        pe=p;d=1
        while pe<=U:
            # exact-depth selector = depth pulse minus next depth pulse
            idx=np.arange(pe,U+1,pe,dtype=np.int64);idx=idx[(idx//(pe*p)-(idx-1)//(pe*p))==0]
            if len(idx):
                rho=int(d==1);cb=int(d>=3 and d%2==1);sq=d//2-cb;ji=int(sq>0);sh=ji*cb
                rem[idx]//=pe;R[idx]*=p**rho;S[idx]*=p**sq;C[idx]*=p**cb;D[idx]*=p**(d%2);T[idx]*=p**(d//2)
                k[idx]+=rho;j0[idx]+=ji-sh;ell[idx]+=cb;shared[idx]+=sh;B[idx]+=sq;omega[idx]+=1;Omega[idx]+=d
                z=idx[lpf[idx]==0];lpf[z]=p;gpf[idx]=p;m[idx]+=(idx>=p*p)
                for n in idx:support[int(n)].append((p,d))
                depths+=len(idx)
            pe*=p;d+=1
    # Quotient-shear: complete square horizon => at most one remaining prime factor.
    idx=np.flatnonzero(rem>1);r=rem[idx];R[idx]*=r;D[idx]*=r;k[idx]+=1;omega[idx]+=1;Omega[idx]+=1;gpf[idx]=r
    z=idx[lpf[idx]==0];lpf[z]=rem[z]
    for n in idx:support[int(n)].append((int(rem[n]),1))
    assert np.array_equal((R*S*S*C**3)[1:],x[1:]);assert np.array_equal((D*T*T)[1:],x[1:]);assert np.array_equal(D,R*C);assert np.array_equal(T,S*C)
    pa=(Omega==1);assert np.array_equal(pa[2:],m[2:]==0)
    rankA=k+B+2*ell;rankB=k+ell+(B+ell>0)
    # Canonical indexed tuple; no invention of an uninspected enum classifier.
    return dict(x=x,R=R,S=S,C=C,D=D,T=T,k=k,j0=j0,ell=ell,shared=shared,B=B,omega=omega,Omega=Omega,lpf=lpf,gpf=gpf,m=m,PA=pa,rankA=rankA,rankB=rankB,support=support,depth_records=depths)

def audit_grid(g):
    U=len(g['x'])-1;spf=list(range(U+1))
    for p in range(2,math.isqrt(U)+1):
        if spf[p]==p:
            for n in range(p*p,U+1,p):
                if spf[n]==n:spf[n]=p
    for n in range(2,U+1):
        x=n;fs=[]
        while x>1:
            p=spf[x];e=0
            while x%p==0:x//=p;e+=1
            fs.append((p,e))
        assert fs==g['support'][n]
        assert bool(g['PA'][n])==(spf[n]==n)
        assert g['m'][n]==sum(p*p<=n for p,e in fs)
        assert g['rankA'][n]==sum((e+1)//2 for p,e in fs)
        assert g['rankB'][n]==sum(e%2 for p,e in fs)+int(any(e>=2 for p,e in fs))
    return spf

def ledger(a,b,g):
    L=g['PA'][a];U=g['PA'][b];w=L&U;cc=~L&~U
    n=len(a);p=int(L.sum());q=int(U.sum());v=int(w.sum());c=int(cc.sum());miss=p-v
    assert v==p+q-n+c
    return (n,p,q,miss,c,v)

def rows(E,H=None):
    lo=3 if H is None else max(3,E-H+1)
    return np.arange(lo+(lo%2==0),E//2+1,2,dtype=np.int64)

def compare(E,g,H=None,details=False):
    a=rows(E,H);b=E-a;X,R=divmod(E,12);assert X>0
    i,u=np.divmod(a,12);j,v=np.divmod(b,12)
    assert np.array_equal(j,X-i-(u>R));assert np.array_equal(v,(R-u)%12)
    assert np.array_equal(b,R+1+12*(X-1-i)+11-u)
    # W1..W6 of length X, right-closed lower windows; residual midpoint cap W7.
    k=np.minimum(6,(a-1)//X);t=a-k*X;assert np.all((k==6)|( (1<=t)&(t<=X)))
    assert np.all((k!=6)|(a<=6*X+R//2))
    assert np.array_equal(b,R+(11-k)*X+X-t)
    f=(12*a-1)//E;assert np.all((f>=0)&(f<6))
    # Distinguish complete odd carrier from unit rails and prime-3 header.
    legal=np.isin(u,RAILS)&np.isin(v,RAILS);header=a==3;dead=~legal&~header
    L=g['PA'][a];U=g['PA'][b];w=L&U;assert not np.any(w&dead)
    assert not np.any(legal&header)
    N=ledger(a,b,g);win=np.bincount(k[w],minlength=7);frac=np.bincount(f[w],minlength=6)
    assert int(win.sum())==int(frac.sum())==N[-1]
    railcounts={f'{ra}->{rb}':int((w&(u==ra)&(v==rb)).sum()) for ra,rb in lanes(R)}
    assert sum(railcounts.values())+int((w&header).sum())==N[-1]
    safe=int((w&legal&(v!=1)).sum());pref=railcounts[f'{PREF[R][0]}->{PREF[R][1]}']
    # All-strike ledger, with resonant duplicates merged; compute via support and square guards.
    # Only full profile samples invoke the per-row decode; PA remains pure on all rows.
    out=dict(E=E,family=f'E{R:02}',X=X,residual=R,H=H if H else 0,slots=N[0],P_low=N[1],P_up=N[2],miss=N[3],CC=N[4],W=N[5],W_plus=int((w&(a%4==1)).sum()),W_minus=int((w&(a%4==3)).sum()),unit_W=sum(railcounts.values()),header_W=int((w&header).sum()),safe_W=safe,pref_W=pref,occupied_macros=int((win>0).sum()),occupied_fractional=int((frac>0).sum()),occupied_cells=len(set(map(int,i[w]))),macro=';'.join(map(str,win)),proportional=';'.join(map(str,frac)),rails=';'.join(f'{key}:{val}' for key,val in railcounts.items()))
    parts=[];profiles=[]
    if details:
        for z in range(7):
            for ra,rb in lanes(R)+[(-1,-1),(-2,-2)]:
                mask=(k==z)&((u==ra)&(v==rb) if ra>=0 else header if ra==-1 else dead)
                aa,bb=a[mask],b[mask];v0=ledger(aa,bb,g);rawL=rawU=res=0;ownerL=Counter();ownerU=Counter();excess=0
                for x,y in zip(aa,bb):
                    x=int(x);y=int(y);sl={p for p,e in g['support'][x] if p*p<=x};su={p for p,e in g['support'][y] if p*p<=y};rawL+=len(sl);rawU+=len(su);res+=len(sl&su);excess+=max(0,len(sl|su)-1)
                    if sl:ownerL[min(sl)]+=1
                    if su:ownerU[min(su)]+=1
                    assert (not sl and not su)==bool(g['PA'][x] and g['PA'][y])
                    assert all(E%p==0 for p in sl&su)
                assert v0[-1]==v0[0]-rawL-rawU+res+excess
                assert excess==rawL-(v0[0]-v0[1])+rawU-(v0[0]-v0[2])+v0[4]-res
                parts.append(dict(E=E,H=H or 0,macro=z+1,lower_rail=ra,upper_rail=rb,slots=v0[0],P_low=v0[1],P_up=v0[2],miss=v0[3],CC=v0[4],W=v0[5],W_plus=int((g['PA'][aa]&g['PA'][bb]&(aa%4==1)).sum()),W_minus=int((g['PA'][aa]&g['PA'][bb]&(aa%4==3)).sum()),raw_lower=rawL,raw_upper=rawU,resonant=res,merged_excess=excess,lower_owners=';'.join(f'{p}:{c}' for p,c in sorted(ownerL.items())),upper_owners=';'.join(f'{p}:{c}' for p,c in sorted(ownerU.items()))))
        assert tuple(sum(p[key] for p in parts) for key in ('slots','P_low','P_up','miss','CC','W'))==N
        for x,y,z,ff in zip(a,b,k,f):
            x=int(x);y=int(y);profiles.append(dict(E=E,H=H or 0,a=x,b=y,chi4_lower=1 if x%4==1 else -1,chi4_upper=1 if y%4==1 else -1,macro=int(z)+1,fractional=int(ff)+1,cell=x//12,rail=x%12,upper_cell=(y-R-1)//12,upper_local=(y-R-1)%12,lower_support=';'.join(f'{p}^{d}' for p,d in g['support'][x]),upper_support=';'.join(f'{p}^{d}' for p,d in g['support'][y]),lower_RSC=f"{g['R'][x]};{g['S'][x]};{g['C'][x]}",upper_RSC=f"{g['R'][y]};{g['S'][y]};{g['C'][y]}",lower_PA=int(g['PA'][x]),upper_PA=int(g['PA'][y])))
    assert out['W_plus']+out['W_minus']==out['W']
    if details:assert sum(p['W_plus'] for p in parts)==out['W_plus'] and sum(p['W_minus'] for p in parts)==out['W_minus']
    return out,parts,profiles

def cbrt(n):
    lo,hi=0,1
    while hi**3<=n:hi*=2
    while hi-lo>1:
        m=(hi+lo)//2
        if m**3<=n:lo=m
        else:hi=m
    return lo

def crossing(E,g,P,H=None):
    # Same prime hitting LOWER position u and reflected UPPER position v
    # in the same 12-cell. p | E+u-v. Count exact clipped AP, guard both arms.
    R=E%12;rs=[u for u,v in lanes(R)];z=cbrt(E+10);Q=math.isqrt(E-3);lo=3 if H is None else max(3,E-H+1);M=E//2
    ds=sorted({u-v for u in rs for v in rs if u!=v});possible={p for p in P if z<p<=Q and any((E+d)%p==0 for d in ds)}
    assert len(possible)<=2*len(ds)
    counts=Counter();actual=Counter()
    for p in possible:
        modes={d for d in ds+[0] if (E+d)%p==0}
        if len(rs)==2 or p>=11:assert len(modes)<=1
        for u in rs:
            for v in rs:
                if u==v or (E+u-v)%p:continue
                L=max(0,ceildiv(lo-u,12),ceildiv(lo-v,12),ceildiv(p*p-u,12));U=min((M-u)//12,(M-v)//12,(E-p*p-v)//12)
                if L>U:continue
                r=(-u*pow(12,-1,p))%p
                n=(U-r)//p-(L-1-r)//p;counts[p]+=n
    # Independent check via actual physical support, rather than residue tests.
    a=rows(E,H);b=E-a;by=defaultdict(dict)
    for x,y in zip(a,b):
        x=int(x);y=int(y)
        if x%12 in rs:by[x//12][x%12]=(x,y)
    for cell,entries in by.items():
        for u,(x,y) in entries.items():
            for v,(xx,yy) in entries.items():
                if u==v:continue
                sl={p for p,d in g['support'][x] if p>z and p*p<=x};su={p for p,d in g['support'][yy] if p>z and p*p<=yy}
                for p in sl&su:actual[p]+=1
    assert +counts==actual
    return dict(E=E,family=f'E{R:02}',H=H or 0,cubic_cut=z,nonzero_displacements=';'.join(map(str,ds)),source_ceiling=2*len(ds),compatible_sources=len(possible),active_sources=len(actual),cross_lane_incidences=sum(actual.values()),sources=';'.join(map(str,sorted(actual))))

def step(E,g):
    # Same-family +12 step. For X>=6, each old macro seam moves by k.
    a=rows(E);b=E-a;X,R=divmod(E,12);old=np.minimum(6,(a-1)//X);new=np.minimum(6,(a-1)//(X+1));assert np.all((old-new>=0)&(old-new<=1))
    for k in range(1,7):
        observed=a[(old==k)&(new==k-1)];expected=a[(a>k*X)&(a<=k*(X+1))];assert np.array_equal(observed,expected)
    changed=int((old!=new).sum());assert changed<=21
    L=g['PA'][a];u0=g['PA'][b];u1=g['PA'][b+12];rel=L&~u0&u1;blk=L&u0&~u1
    oldW=np.bincount(old[L&u0],minlength=7)
    carry=np.bincount(new[L&u0],minlength=7)
    nW=np.bincount(new[L&u1],minlength=7)
    delta=np.bincount(new[rel],minlength=7)-np.bincount(new[blk],minlength=7)
    assert np.array_equal(nW,carry+delta)
    aa=rows(E+12);added=aa[aa>E//2];kk=np.minimum(6,(added-1)//(X+1));ent=np.bincount(kk[g['PA'][added]&g['PA'][E+12-added]],minlength=7)
    final=nW+ent;assert int(final.sum())==ledger(aa,E+12-aa,g)[-1]
    assert np.all((g['lpf'][b]!=g['lpf'][b+12])|(g['lpf'][b]<=3))
    return dict(E=E,family=f'E{R:02}',migrating_odd_slots=changed,old_W=int(oldW.sum()),released=int(rel.sum()),blocked=int(blk.sum()),entered=int(ent.sum()),new_W=int(final.sum()),migration=';'.join(map(str,carry-oldW)),signed_delta=';'.join(map(str,delta+ent)))

def pseudo(k,j,ell):
    if k==j==ell==0:return "PS_UNIT"
    if j==ell==0:return "PS_PA" if k==1 else "PS_PB"
    if k==ell==0:return "PS_SQ"
    if k==j==0:return "PS_C"
    if ell==0:return "PS_P_SQ"
    if j==0:return "PS_P_C"
    if k==0:return "PS_SQ_C"
    return "PS_P_SQ_C"

def write(path,rs):
    op=gzip.open if str(path).endswith('.gz') else open
    with op(path,'wt',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rs[0]));w.writeheader();w.writerows(rs)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--limit',type=int,default=10080);ap.add_argument('--out',type=Path,default=ROOT);args=ap.parse_args();out=args.out;out.mkdir(exist_ok=True,parents=True);start=time.monotonic()
    assert 120<=args.limit<=200000
    P=seed(5040-1);P8=promote(7,P);U=max(args.limit+12,40344);g=grid(40320,P8,U);spf=audit_grid(g);assert P==[x for x in range(2,5040) if spf[x]==x];assert P8==[x for x in range(2,40320) if spf[x]==x]
    # Compare complete physical sample under both anchors and promotion of every coordinate.
    g7=grid(5040,P,min(U,5040*5040-1));assert all(g[k]==g7[k] if k=='support' else np.array_equal(g[k],g7[k]) for k in ('support','R','S','C','k','j0','ell','shared','B','rankA','rankB','PA'))
    for x in range(U+1):
        t,r=divmod(x,5040);i,u=divmod(r,12);T,k=divmod(t,8);assert x==12*(3360*T+420*k+i)+u
    # Powered rail bomb: p² x stays on same physical rail; rank A grows one, B iff old square part=1.
    bombs=0
    for p in P8:
        if p<5:continue
        if p*p>U:break
        a=np.arange(1,U//(p*p)+1,dtype=np.int64);b=a*p*p
        assert np.array_equal(a%12,b%12);assert np.array_equal(b//12,p*p*(a//12)+(p*p-1)*(a%12)//12)
        assert np.array_equal(g['rankA'][b],g['rankA'][a]+1);assert np.array_equal(g['rankB'][b],g['rankB'][a]+(g['T'][a]==1));bombs+=len(a)
    targets=sorted(set(range(12,args.limit+1,2))|set(range(40308,40344,2)))
    detail={1008,1010,1012,1014,1016,1018,5038,5040,5042,5044,5046,5048,7550,7552,7554,7556,7558,7560,40320,40322,40324,40326,40328,40330}
    allrows=[];parts=[];profiles=[];cr=[];steps=[];rung=[]
    for E in targets:
        a,b,c=compare(E,g,details=E in detail);allrows.append(a);parts+=b;profiles+=c
        # Full-window PA count compared to independent SPF values.
        aa=rows(E);assert a['W']==sum(spf[int(x)]==x and spf[E-int(x)]==E-int(x) for x in aa)
        if E in detail:cr.append(crossing(E,g,P8))
        if E>=72 and E+12<=U and E<=args.limit:steps.append(step(E,g))
    for H in (120,720,5040):
        for E in range(H,H*3//2+1,2):
            a,b,c=compare(E,g,H,details=E in detail);rung.append(a);parts+=b;profiles+=c
            if E in detail:cr.append(crossing(E,g,P8,H))
    # Actual complete metadata, including factorial and rail coordinates and signed offset of each source.
    metadata=[]
    for x in range(1,U+1):
        t,r=divmod(x,5040);T,v=divmod(x,40320);i,u=divmod(x,12)
        fs=g['support'][x];metadata.append(dict(x=x,cell=i,rail=u,chi4=(0 if x%2==0 else 1 if x%4==1 else -1),pseudo=pseudo(int(g['k'][x]),int(g['j0'][x]+g['shared'][x]),int(g['ell'][x])),wave7=t,residual7=r,wave8=T,residual8=v,support=';'.join(f'{p}^{e}' for p,e in fs),offset_phase7=';'.join(f'{p}^{e}:{(-t*5040)%(p**e)}' for p,e in fs),offset_phase8=';'.join(f'{p}^{e}:{(-T*40320)%(p**e)}' for p,e in fs),**{key:int(g[key][x]) for key in ('R','S','C','D','T','k','j0','ell','shared','B','omega','Omega','lpf','gpf','rankA','rankB','m','PA')}))
    for name,rs in [('targets.csv',allrows),('rung.csv',rung),('window_ledger.csv',parts),('paired_profiles.csv.gz',profiles),('cross_lane_sources.csv',cr),('renewal.csv',steps),('rsc_grid.csv.gz',metadata)]:write(out/name,rs)
    summaries=[]
    for name,rs in [('full',allrows),('rung',rung)]:
        for e in range(0,12,2):
            a=[r for r in rs if r['family']==f'E{e:02}'];summaries.append(dict(scope=name,family=f'E{e:02}',targets=len(a),min_W=min(r['W'] for r in a),zero_W=sum(r['W']==0 for r in a),min_unit=min(r['unit_W'] for r in a),zero_unit=sum(r['unit_W']==0 for r in a),zero_preferred=sum(r['pref_W']==0 for r in a),min_occupied_macros=min(r['occupied_macros'] for r in a),max_occupied_macros=max(r['occupied_macros'] for r in a)))
    write(out/'summary.csv',summaries)
    receipt=dict(alphabet7=len(P),alphabet8=len(P8),full_metadata_addresses=U,independent_factor_checks=U-1,promoted_coordinate_checks=U+1,powered_bomb_checks=bombs,full_targets=len(allrows),rung_targets=len(rung),paired_profile_records=len(profiles),window_ledgers=len(parts),cross_lane_checks=len(cr),same_family_steps=len(steps),max_migrating_odd_slots=max(r['migrating_odd_slots'] for r in steps),full_zero=sum(r['W']==0 for r in allrows),rung_zero=sum(r['W']==0 for r in rung),seconds=round(time.monotonic()-start,3))
    (out/'audit.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
if __name__=='__main__':main()
