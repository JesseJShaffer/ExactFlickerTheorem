#!/usr/bin/env python3
"""Exact rail convolution and signed renewal on unchanged v24 clips."""
from compile_flicker import *
import numpy as np
RAILS=(1,5,7,11)
SELECT={0:(5,7),2:(7,7),4:(5,11),6:(7,11),8:(1,7),10:(5,5)}
def lanes(e):return [(a,(e-a)%12) for a in RAILS if (e-a)%12 in RAILS]
def qclip(c,d,l,h,r):
    x,y=sorted((c+d*l,c+d*(h-1)));return ceildiv(x-r,12),(y-r)//12+1

def lane_array(A,r):
    l,h=qclip(A.c,A.d,A.lo,A.hi,r)
    ix=[(12*q+r-A.c)//A.d for q in range(l,h)]
    B=np.array([i%M in A.rs for i in ix],dtype=np.int64)
    D=np.array([i in A.defects for i in ix],dtype=np.int64)
    O=np.array([A.dense[i%M] or A.defects.get(i,0) for i in ix],dtype=np.int64)
    assert np.all(B>=D) and np.all((O==0)==(B-D==1))
    return l,h,B,D,O

def coefs(a,b,qs):
    if not len(a) or not len(b):return [0]*len(qs)
    width=2 if min(len(a),len(b))<65536 else 4
    bits=width*8;mask=(1<<bits)-1
    v=int.from_bytes(a.astype(f'<u{width}').tobytes(),'little')*int.from_bytes(b.astype(f'<u{width}').tobytes(),'little')
    return [(v>>(bits*q))&mask if 0<=q<len(a)+len(b)-1 else 0 for q in qs]
def four(F,R,l,h,targets,c):
    fl,fh,B,D,_=F;rl,rh,C,T,_=R
    B=B[l-fl:h-fl];D=D[l-fl:h-fl];qs=[q-c-l-rl for q in targets]
    return np.array(list(zip(coefs(B,C,qs),coefs(D,C,qs),coefs(B,T,qs),coefs(D,T,qs))),dtype=np.int64)
def compile_rect(F,R,rows,ra,c):
    clips=[qclip(3,2,l,h,ra) for s,l,h,E in rows];targets=[E//12 for s,l,h,E in rows]
    out=np.zeros((len(rows),4),np.int64);stats=Counter()
    def visit(idx,cs):
        if not idx or all(l>=h for l,h in cs):return
        l=max(a for a,b in cs);h=min(b for a,b in cs)
        if l<h:
            out[idx]+=four(F,R,l,h,[targets[i] for i in idx],c)
            stats['rectangles']+=1;stats['coefficients']+=len(idx);stats['slot_lag_pairs']+=(h-l)*len(idx)
            for side in ([(a,min(b,l)) for a,b in cs],[(max(a,h),b) for a,b in cs]):
                if any(a<b for a,b in side):visit(idx,side)
        elif len(idx)>1:
            k=len(idx)//2;visit(idx[:k],cs[:k]);visit(idx[k:],cs[k:])
    visit(list(range(len(rows))),clips)
    assert stats['slot_lag_pairs']==sum(h-l for l,h in clips)
    return out,clips,stats

def point(F,R,cl,Q):
    fl,fh,B,D,O=F;rl,rh,C,T,P=R;l,h=cl;ii=np.arange(l,h);jj=Q-ii
    assert np.all((rl<=jj)&(jj<rh))
    bi,di=B[ii-fl],D[ii-fl];br,dr=C[jj-rl],T[jj-rl]
    return np.array([sum(bi*br),sum(di*br),sum(bi*dr),sum(di*dr)]),(bi-di).astype(bool),P[jj-rl]
def w(v):return int(v[0]-v[1]-v[2]+v[3])
def prefix(ds):
    t=m=0
    for d in ds:t+=int(d);m=min(m,t)
    return t,m
def compose(a,b):return a[0]+b[0],min(a[1],a[0]+b[1])
def write(root,name,rows):
    with (root/name).open('w',newline='') as f:
        z=csv.DictWriter(f,fieldnames=list(rows[0]));z.writeheader();z.writerows(rows)
def main():
    root=Path(__file__).parent;cells=list(csv.DictReader((root/'cells.csv').open()));P=wave_horizon_primes(math.factorial(7)-1);ps={7:P}
    for N in (7,8):P=promotion(N,P);ps[N+1]=P
    rr=[];summary=[];trans=[];stages=[];phase=[];reset=[];previous={};checks=Counter()
    for c in cells:
        N,H,delta,case=map(int,[c['N'],c['H'],c['delta'],c['case']]);mode=c['mode'];k=delta//2;W=math.factorial(N-1)
        rows=[(s,*interval(H,W,delta,s,mode),H+2+2*s) for s in range(k)]
        fl=min(l for s,l,h,E in rows);fh=max(h for s,l,h,E in rows);rl=min(l-s for s,l,h,E in rows);rh=max(h-s for s,l,h,E in rows)
        F=Arm(3,2,fl,fh,ps[N]);prior=previous.get(case);R=Arm(H-1,-2,rl,rh,ps[N],prior,k) if prior else Arm(H-1,-2,rl,rh,ps[N]);previous[case]=R
        if prior:
            fresh=Arm(H-1,-2,rl,rh,ps[N]);assert R.defects==fresh.defects
            for j in range(max(rl,prior.lo+k),min(rh,prior.hi+k)):
                assert R.c+R.d*j==prior.c+prior.d*(j-k) and R.value(j)==prior.value(j-k);checks['replayed_slots']+=1
            reset.append(dict(case=case,N=N,H=H,shift=k,replayed=R.reused,fresh=R.fresh_slots))
        fa={r:lane_array(F,r) for r in RAILS};ra={r:lane_array(R,r) for r in RAILS}
        AF=independent_prime_map(3,2,fl,fh,ps[N]);AR=independent_prime_map(H-1,-2,rl,rh,ps[N]);assert all(F.value(i)==bool(AF[i-fl]) for i in range(fl,fh));assert all(R.value(j)==bool(AR[j-rl]) for j in range(rl,rh))
        per=defaultdict(dict)
        for e in range(0,12,2):
            er=[r for r in rows if r[3]%12==e]
            for a,b in lanes(e):
                carry=(a+b-e)//12;v,clips,stats=compile_rect(fa[a],ra[b],er,a,carry);ws=[];last=None
                for (s,l,h,E),cl,x in zip(er,clips,v):
                    Q=E//12-carry;exact,low,owner=point(fa[a],ra[b],cl,Q);assert np.array_equal(x,exact);checks['four_term_lane']+=1
                    n=w(x);ws.append(n);per[s][(a,b)]=n;assert n==int(np.sum(low&(owner==0)))
                    if b!=1:checks['square_immune_upper_slots']+=cl[1]-cl[0]
                    rr.append(dict(case=case,N=N,H=H,mode=mode,s=s,E=E,family=f'E{e:02}',lower=a,upper=b,carry=carry,qlo=cl[0],qhi=cl[1],C=x[0],LF=x[1],LR=x[2],X=x[3],W=n,selected=(a,b)==SELECT[e],upper_no_square=b!=1))
                    if last:
                        ps0,pc,pQ,pn=last;L=max(cl[0],pc[0]);U=min(cl[1],pc[1]);rel=blk=turn=persist=exit=enter=0
                        if L<U:
                            _,m0,o0=point(fa[a],ra[b],(L,U),pQ);_,m1,o1=point(fa[a],ra[b],(L,U),Q);assert np.array_equal(m0,m1)
                            rel=int(np.sum(m0&(o0!=0)&(o1==0)));blk=int(np.sum(m0&(o0==0)&(o1!=0)));turn=int(np.sum(m0&(o0!=0)&(o1!=0)))
                            persist=int(np.sum(m0&(o0!=0)&(o0==o1)));assert persist==0
                        for xl,xh in ((pc[0],min(pc[1],cl[0])),(max(pc[0],cl[1]),pc[1])):
                            if xl<xh:exit+=w(point(fa[a],ra[b],(xl,xh),pQ)[0])
                        for xl,xh in ((cl[0],min(cl[1],pc[0])),(max(cl[0],pc[1]),cl[1])):
                            if xl<xh:enter+=w(point(fa[a],ra[b],(xl,xh),Q)[0])
                        assert n-pn==rel-blk+enter-exit
                        trans.append(dict(case=case,N=N,H=H,family=f'E{e:02}',lower=a,upper=b,s0=ps0,s1=s,released=rel,blocked=blk,owner_turnover=turn,persist=persist,entered=enter,exited=exit,net=n-pn));checks['lane_step']+=1
                    last=(s,cl,Q,n)
                ds=np.diff(ws);m=prefix(ds);mid=len(ds)//2;assert compose(prefix(ds[:mid]),prefix(ds[mid:]))==m and ws[0]+m[1]==min(ws)
                for t in range(len(er)-35):
                    if clips[t]!=clips[t+35]:continue
                    x,y=v[t],v[t+35];assert x[0]==y[0] and x[1]==y[1];assert ws[t+35]-ws[t]==int(x[2]-y[2]+y[3]-x[3]);checks['dense_phase_step']+=1
                phase.append(dict(case=case,N=N,H=H,family=f'E{e:02}',lower=a,upper=b,lags=len(ws),initial=ws[0],terminal=ws[-1],prefix_net=m[0],prefix_min=m[1],min_W=min(ws),zero_lags=ws.count(0),rectangles=stats['rectangles'],coefficients=stats['coefficients']))
            full=[];safe=[];chosen=[]
            for s,l,h,E in er:
                d=per[s];Wfull=sum(d.values());Wsafe=sum(v for (a,b),v in d.items() if b!=1);Wsel=d[SELECT[e]]
                assert Wfull==sum(AF[i-fl] and AR[i-s-rl] for i in range(l,h));checks['full_reconstruction']+=1
                full.append(Wfull);safe.append(Wsafe);chosen.append(Wsel)
            summary.append(dict(case=case,N=N,H=H,mode=mode,family=f'E{e:02}',lags=len(er),full_min=min(full),safe_min=min(safe),selected_min=min(chosen),full_zero=full.count(0),safe_zero=safe.count(0),selected_zero=chosen.count(0)))
        print(case,N,H,mode,'min',min(sum(d.values()) for d in per.values()),flush=True)
        if case==1:
            s,l,h,E=next(x for x in rows if x[3]%12==2);cl=qclip(3,2,l,h,7);ids=np.arange(*cl);x=12*ids+7;y=E-x;alive=np.ones(len(ids),bool)
            for p in ps[N]:
                if p*p>max(x.max(),y.max()):break
                lo=(x%p==0)&(x>=p*p);up=(y%p==0)&(y>=p*p);hit=lo|up
                if not hit.any():continue
                fresh=alive&hit;alive &= ~hit
                stages.append(dict(N=N,H=H,E=E,family='E02',lower=7,upper=7,p=p,lower_raw=int(lo.sum()),upper_raw=int(up.sum()),overlap=int((lo&up).sum()),new_loss=int(fresh.sum()),surviving=int(alive.sum()),new_positions=';'.join(map(str,ids[fresh])),surviving_positions=';'.join(map(str,ids[alive]))))
            assert int(alive.sum())==per[s][(7,7)]
    for name,data in [('lane_ledger.csv',rr),('species_summary.csv',summary),('renewal.csv',trans),('phase_prefix.csv',phase),('E02_overlay.csv',stages),('reset.csv',reset)]:write(root,name,data)
    (root/'audit.json').write_text(json.dumps(dict(checks,rows=len(rr),species_cells=len(summary),phase_records=len(phase),rectangles=sum(x['rectangles'] for x in phase)),indent=2)+'\n');print(checks)
if __name__=='__main__':main()
