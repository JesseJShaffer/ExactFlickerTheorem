#!/usr/bin/env python3
"""v34: frozen hull packet certificates, native square and early rays, exact
smaller cofactor prefix. Selection never reads final upper PA or late per-donor
owner labels. Independent segmented sieve + complete late ray audit afterwards.
"""
from fractional import seed,cbrt,lanes
from pincer import CofactorPrefix
from pathlib import Path
import numpy as np, math, csv, json, time
from collections import defaultdict, Counter
ROOT=Path(__file__).parent

def write(name,rows):
    if not rows:return
    with (ROOT/name).open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
def native_bits(U,P):
    # Native floor-pulse/first incidence raster: full known alphabet, onset p².
    assert P[-1]>=math.isqrt(U) or all(p in P for p in seed(math.isqrt(U)))
    b=np.ones(U+1,bool);b[:2]=False
    for p in P:
        if p*p>U:break
        b[p*p::p]=False
    return b

def independent_sieve(U):
    b=np.ones(U+1,bool);b[:2]=False
    for k in range(2,math.isqrt(U)+1):
        if b[k]:b[k*k::k]=False
    return b

def upper_audit(L,U):
    P=np.flatnonzero(independent_sieve(math.isqrt(U-1)))
    live=np.ones(U-L,bool);owner=np.zeros(U-L,np.int64);power=np.zeros(U-L,bool)
    for p in map(int,P):
        k=max(p*p,((L+p-1)//p)*p)-L
        if k<U-L:
            live[k::p]=False;v=owner[k::p];v[v==0]=p
        m=p*p;k=(-L)%m
        power[k::m]=True
    return live,owner,power

def clear_matrix(E0,J,D,P,z):
    b=E0-D[:,None]+12*np.arange(J,dtype=np.int64);N=np.zeros(b.shape,bool);K=N.copy()
    for p in P:
        if p<5:continue
        if p*p>int(b.max()):break
        N|=(b%(p*p)==0)
        if p<=z:K|=(b%p==0)&(b>=p*p)
    K&=~N
    return ~(N|K),K,N,b

def hull_groups(E0,J,D,P,z,tab,width,L,U):
    # Aligned fixed physical hull; not the hull of selected donors. This
    # deliberately overcounts empty donor positions and forbids leaf lookup.
    assert width>=60 and width%12==0
    g=defaultdict(list)
    for i,a in enumerate(D):g[(int(a)//width,int(a)%12)].append(i)
    E=E0+12*np.arange(J,dtype=np.int64)
    ps=np.array([p for p in P if z<p<=math.isqrt(int(E[-1])-L)],np.int64)
    inv=np.array([pow(int(p),-1,12) for p in ps],np.int64)
    nodes=[]
    for (k,u),idx in sorted(g.items()):
        l=max(L,k*width);h=min(U-1,(k+1)*width-1);l+= (u-l)%12;h-= (h-u)%12
        assert l<=D[idx[0]]<=D[idx[-1]]<=h
        r=((E0-u)*inv)%12;lo=np.maximum(ps[:,None]+1,(E[None,:]-h+ps[:,None]-1)//ps[:,None]);hi=(E[None,:]-l)//ps[:,None]
        cap=tab.count(lo,hi,r[:,None]).sum(axis=0)
        nodes.append((np.array(idx,np.int64),cap, (k,u,l,h)))
    return nodes,len(ps)

def packet_floor(sel,clear,nodes):
    J=clear.shape[1];out=np.zeros(J,np.int64)
    for idx,cap,_ in nodes:
        out+=np.maximum(0,clear[idx[sel[idx]]].sum(axis=0)-cap)
    return out

def select(D,clear,nodes,retain=()):
    """Greedy GROUP cover; then prune individual donors with the same frozen
    hull cap. No oracle of exact upper prime labels. Retained physical packet
    may be kept locked (promotion / reset replay)."""
    locked=np.isin(D,np.array(retain,np.int64));sel=locked.copy();floor=packet_floor(sel,clear,nodes)
    while np.any(floor==0):
        best=None
        for g,(idx,cap,_) in enumerate(nodes):
            fresh=idx[~sel[idx]]
            if not len(fresh):continue
            old=np.maximum(0,clear[idx[sel[idx]]].sum(axis=0)-cap)
            new=np.maximum(0,clear[idx].sum(axis=0)-cap);gain=new-old
            hits=int(np.count_nonzero((floor==0)&(gain>0)))
            if not hits:continue
            # deterministic cost-efficiency ratio (integer cross product),
            # then larger coverage, fewer donors, earlier physical group.
            key=(hits,len(fresh),g)
            if best is None or hits*best[0][1]>best[0][0]*len(fresh) or (hits*best[0][1]==best[0][0]*len(fresh) and (hits,-len(fresh),-g)>(best[0][0],-best[0][1],-best[0][2])):best=(key,idx,gain)
        if best is None:break
        _,idx,gain=best;sel[idx]=True;floor+=gain
    # Preserve every already certified target, including partial failed frames.
    keep=floor>0
    for idx,cap,_ in reversed(nodes):
        n=clear[idx[sel[idx]]].sum(axis=0);old=np.maximum(0,n-cap)
        for i in reversed(idx):
            if not sel[i] or locked[i]:continue
            new=np.maximum(0,n-clear[i].astype(np.int64)-cap)
            f=floor-old+new
            if np.all(f[keep]>0):sel[i]=False;n-=clear[i];floor=f;old=new
    assert np.array_equal(floor,packet_floor(sel,clear,nodes))
    return sel,floor

def excess(mask):
    pos=np.r_[-1,np.flatnonzero(mask),len(mask)];d=np.diff(pos);return int((d*(d-1)).sum())

def deletion_gain(before,after):
    assert np.all(~after|before)
    pts=[-1]+list(map(int,np.flatnonzero(before)))+[len(before)];gain=0
    for s in np.flatnonzero(before&~after):
        i=pts.index(int(s));gain+=2*(pts[i]-pts[i-1])*(pts[i+1]-pts[i]);pts.pop(i)
    assert gain==excess(after)-excess(before)
    return gain

def exact_greedy(actual):
    uncovered=np.ones(actual.shape[1],bool);sel=[]
    while np.any(uncovered):
        score=actual[:,uncovered].sum(axis=1);i=int(np.argmax(score))
        if not score[i]:break
        sel.append(i);uncovered&=~actual[i]
    return len(sel),int(uncovered.sum())

def main():
    start=time.monotonic();P=seed(40319);cases=[]
    # Exact other-model reset; restrict lower domain (not full 11!/4).
    H=math.factorial(12);cases.append(('fact12','base',H,720,math.factorial(11)//4,10000,None))
    cases.append(('fact12_next','replay',H+720,720,math.factorial(11)//4,10000,'fact12'))
    cases.append(('fact12_next_expanded','replay_expand',H+720,720,math.factorial(11)//4,20000,'fact12'))
    # Prior 17 binding targets + 1 control, unchanged J1 physical widths.
    base=[int(r['E']) for r in csv.DictReader((ROOT/'input_binding.csv').open())]+[25281600]
    for E in base:
        H=E-60;key=f'binding_{E}'
        cases.append((key,'parent',H,120,720,600,None))
        cases.append((key+'_left','bisect_left',H,60,720,660,key))
        cases.append((key+'_right','bisect_right',H+60,60,720,660,key))
        cases.append((key+'_promote','promote',H,120,5040,4920,key))
    maxq=max((H+d-d)//(cbrt(H+d-d)+1)+1 for _,_,H,d,W,U,_ in cases)
    bits=native_bits(max(maxq,20000),P);assert np.array_equal(bits,independent_sieve(len(bits)-1));tab=CofactorPrefix(bits,12)
    rows=[];targets=[];stages=[];packets=[];checks=Counter();saved={}
    for name,policy,H,delta,W,upper,prior in cases:
        L=delta;U=min(W-delta,upper);J=delta//12;assert H%2==0 and delta%12==0 and W<=H and L<U
        A=np.arange(L|1,U,2,dtype=np.int64);assert np.all(A+delta<W)
        # Separate independent source audit, never passed to selector.
        # Only used after packet selection for each stream.
        for h0 in range(6):
            E0=H+2+2*h0;e=E0%12;E1=E0+12*(J-1);assert E1<=H+delta
            D=A[bits[A]&np.isin(A%12,[u for u,v in lanes(e)])];assert len(D)
            z=cbrt(E1-int(D.min()));clear,K,N,b=clear_matrix(E0,J,D,P,z)
            assert np.all(clear.astype(int)+K.astype(int)+N.astype(int)==1)
            nodes,nps=hull_groups(E0,J,D,P,z,tab,120,L,U)
            priorpkt=saved.get((prior,e),());sel,floor=select(D,clear,nodes,priorpkt)
            fullfloor=packet_floor(np.ones(len(D),bool),clear,nodes)
            assert np.array_equal(floor>0,fullfloor>0)
            saved[name,e]=list(map(int,D[sel]));checks['capacity_group_source_rows']+=len(nodes)*nps
            checks['selected_donor_incidences']+=int(sel.sum())*J
            # Producer sealed here. Compute truth independently and replay the
            # complete native late ray union, no further packet selection.
            lo=int(b.min());hi=int(b.max())+1;live,owner,power=upper_audit(lo,hi);ix=b-lo;truth=live[ix];own=owner[ix];powr=power[ix]
            assert np.array_equal(N,powr);assert np.array_equal(K,(own>0)&(own<=z)&~powr)
            assert np.all(floor<=truth[sel].sum(axis=0)) and np.all(fullfloor<=truth.sum(axis=0))
            assert np.all(truth<=clear)
            seltruth=truth[sel].sum(axis=0);ftruth=truth.sum(axis=0);eg,egmiss=exact_greedy(truth)
            # Burau energy after frozen packet selection: upper bound from
            # uncertain targets, exact coalescence gain under full native rays.
            c=clear[sel].copy();pcount=c.sum(axis=0);before=pcount>0;energy0=excess(before);gain=0;late_rows=0
            for p in P:
                if p<=z:continue
                if p*p>=hi:break
                strike=c&(b[sel]%p==0)&(b[sel]>=p*p)
                if not np.any(strike):continue
                c&=~strike;after=c.any(axis=0);g=deletion_gain(before,after);gain+=g;late_rows+=1
                stages.append(dict(case=name,policy=policy,family=f'E{e:02}',p=p,removed=int(strike.sum()),last_witness_removals=int((before&~after).sum()),coalescence_gain=g,excess_after=excess(after)))
                before=after
            assert np.array_equal(c,truth[sel]);actenergy=excess(seltruth>0);capenergy=excess(floor>0)
            assert actenergy==energy0+gain and actenergy<=capenergy
            # Each selected physical witness fits original A.7 coordinates.
            for t in range(J):
                E=E0+12*t;s=(E-H-2)//2;assert 0<=s<delta//2
                a=D[sel];jj=(a-3)//2-s
                assert np.all(jj>=0) and np.all(2*jj+1<=H) and np.all(a==3+2*(s+jj)) and np.all(b[sel,t]==H-1-2*jj) and np.all(a<=E//2)
                # A.5 six cardinalities on exact PA donor packet (no CC by definition).
                n=int(sel.sum());w=int(seltruth[t]);assert w==n+w-n+0
                targets.append(dict(case=name,policy=policy,H=H,Delta=delta,W=W,E=E,family=f'E{e:02}',slots=n,P_low=n,P_up=w,A=n-w,CC=0,PA=w,floor=int(floor[t]),full_floor=int(fullfloor[t]),full_PA=int(ftruth[t]),K=int((~truth[sel,t]&~N[sel,t]).sum()),N=int(N[sel,t].sum())))
            checks['full_bank_truth_incidences']+=truth.size;checks['guarded_coordinates']+=int(sel.sum())*J
            for a in D[sel]:packets.append(dict(case=name,policy=policy,family=f'E{e:02}',a=int(a),retained=int(a in priorpkt)))
            rows.append(dict(case=name,policy=policy,H=H,Delta=delta,W=W,L=L,U=U,family=f'E{e:02}',J=J,bank=len(D),packet=int(sel.sum()),retained=int(np.isin(D[sel],priorpkt).sum()),selected_certified=int((floor>0).sum()),selected_actual=int((seltruth>0).sum()),full_certified=int((fullfloor>0).sum()),full_actual=int((ftruth>0).sum()),min_floor=int(floor.min()),min_actual=int(seltruth.min()),min_full_actual=int(ftruth.min()),exact_greedy=eg,exact_greedy_misses=egmiss,initial_excess=energy0,late_gain=gain,actual_excess=actenergy,excess_bound=capenergy,late_stages=late_rows))
        if name.startswith('fact12') or name.endswith('_promote'):print(name,'done',flush=True)
    write('packet_streams.csv',rows);write('packet_targets.csv',targets);write('packet_donors.csv',packets);write('burau_stage_ledger.csv',stages)
    summary=[]
    for pol in sorted({r['policy'] for r in rows}):
        rr=[r for r in rows if r['policy']==pol];summary.append(dict(policy=pol,streams=len(rr),frames=len(rr)//6,targets=sum(r['J'] for r in rr),packet_donors=sum(r['packet'] for r in rr),retained=sum(r['retained'] for r in rr),full_actual=sum(r['full_actual'] for r in rr),full_certified=sum(r['full_certified'] for r in rr),packet_certified=sum(r['selected_certified'] for r in rr),packet_actual=sum(r['selected_actual'] for r in rr),energy_bound=sum(r['excess_bound'] for r in rr),energy_actual=sum(r['actual_excess'] for r in rr),safe_streams=sum(r['selected_certified']==r['J'] for r in rr),max_packet=max(r['packet'] for r in rr),min_packet=min(r['packet'] for r in rr)))
    write('summary.csv',summary);checks.update(streams=len(rows),targets=len(targets),cofactor_grid_max=len(bits)-1,elapsed=round(time.monotonic()-start,3));(ROOT/'audit.json').write_text(json.dumps(checks,indent=2)+'\n');print(checks)
if __name__=='__main__':main()
