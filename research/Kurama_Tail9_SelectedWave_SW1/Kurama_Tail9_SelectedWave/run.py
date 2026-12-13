#!/usr/bin/env python3
"""EFT v3.28 selected-frame experiment. Finite certificate, not uniform proof.
No target prime labels consulted in forecast. Head and C3 are prefilters; final
proper-source horizon is N. Source-bank generation uses square-safe set extension.
"""
from bisect import bisect_right, bisect_left
from collections import Counter, defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path
import argparse, json, hashlib


def root3(x):
    a,b=0,1
    while b**3<=x:b*=2
    while b-a>1:
        m=(a+b)//2
        if m**3<=x:a=m
        else:b=m
    return a

class Bank:
    def __init__(self): self.M=2; self.ps=[2]; self.extensions=[]
    def extend(self,T):
        while self.M<T:
            M=self.M; U=min(T,(M+1)**2-1)
            survivors=set(range(M+1,U+1))
            for p in self.ps:
                if p*p>U:break
                survivors.difference_update(range(max(p*p,((M+p)//p)*p),U+1,p))
            new=sorted(survivors); self.ps.extend(new); self.M=U
            self.extensions.append((M,U,len(new)))
        return self.ps[:bisect_right(self.ps,T)]

# Full #019 raw coset replication-minus-strike, with bank-sourced head.
def anchor(ps,N):
    W=1; R=[0]; H=[]
    for q in ps:
        if W*q>N:break
        R=sorted(a+j*W for a in R for j in range(q) if (a+j*W)%q)
        W*=q; H.append(q)
    return W,R,H

def interval_count(R,W,l,u):
    def pref(x):
        if x<0:return 0
        t,r=divmod(x,W);return t*len(R)+bisect_right(R,r)
    return pref(u)-pref(l-1) if l<=u else 0

def qcells(R,W,l,u):
    if l>u:return
    t0,r0=divmod(l,W);t1,r1=divmod(u,W)
    for t in range(t0,t1+1):
        a=bisect_left(R,r0) if t==t0 else 0
        b=bisect_right(R,r1) if t==t1 else len(R)
        for r in R[a:b]:yield t*W+r

def gaps_energy(v):
    return sum((b-a)**2 for a,b in zip(v,v[1:]))

def blocks_for(l,u,head):
    # predetermined 8 dyadic physical blocks, merge until >=2 head slots.
    A=u-l+1; starts=[l+(A*i)//8 for i in range(9)]
    out=[]; a=l
    for b in starts[1:]:
        if b>a and bisect_left(head,b)-bisect_left(head,a)>=2:
            out.append((a,b-1));a=b
    if a<=u:
        if out:out[-1]=(out[-1][0],u)
        else:out=[(l,u)]
    assert out[0][0]==l and out[-1][1]==u
    return out

def gap_envelope(l,u,base,blocks,caps):
    """Rank-local admissible run bound. No final labels needed.
    A final gap cannot skip > cap_i base slots of any block i.
    """
    v=[l-1]+base+[u+1]; n=len(base)
    ranges=[(1+bisect_left(base,a),bisect_right(base,b),k) for (a,b),k in zip(blocks,caps)]
    G=0; cert=[]
    for i,(a,b,k) in enumerate(ranges):
        size=max(0,b-a+1)
        cert.append(max(0,size-k))
    # Iterate each possible left endpoint; no final survivor oracle.
    # Ranges are few; compare exact skip constraints.
    for i in range(n+1):
        j=n+1
        for a,b,k in ranges:
            r=max(i+1,a)
            if b-r+1>k:j=min(j,r+k)
        assert j>i
        G=max(G,v[j]-v[i])
    D=u-l+2
    assert G<=D
    return G,D*G,cert

def cofactor_mask_count(lo,hi,sources):
    """Short quotient interval mask, never a target-position bitmap."""
    if hi<lo:return 0,0,0
    w=hi-lo+1; live=(1<<w)-1; tests=0;hits=0
    for p in sources:
        tests+=1
        a=(-lo)%p
        if a<w:
            k=(w-1-a)//p+1
            ray=(1 if k==1 else ((1<<(p*k))-1)//((1<<p)-1))<<a
            live &= ~ray;hits+=k
        if not live:break
    return live.bit_count(),tests,hits

def compressed_caps(N,blocks,c3,ps,R,A,H,extra):
    """Primary high-band producer: quotient boxes, no q*c expansion."""
    raw=[0]*len(blocks);cap=raw.copy();stats=Counter(dict(row_block_visits=0,nonempty_quotient_boxes=0,cofactor_box_slots=0,small_source_tests=0,cofactor_ray_incidences=0));digest=hashlib.sha256()
    sources=sorted(set(H)|set(extra))
    for q in ps[bisect_right(ps,c3):]:
        if q>N:break
        for i,(l,u) in enumerate(blocks):
            stats['row_block_visits']+=1
            lo=max(q+1,(l+q-1)//q);hi=u//q
            if lo>hi:continue
            stats['nonempty_quotient_boxes']+=1
            rc=interval_count(R,A,lo,hi);raw[i]+=rc
            stats['cofactor_box_slots']+=hi-lo+1
            if rc:
                gc,tests,hits=cofactor_mask_count(lo,hi,sources)
                stats['small_source_tests']+=tests;stats['cofactor_ray_incidences']+=hits
            else:gc=0
            assert 0<=gc<=rc;cap[i]+=gc
            # Store the exact endpoint carries in the reproducible trace.
            digest.update(f'{q},{i},{l//q},{l%q},{u//q},{u%q},{lo},{hi},{rc},{gc}\n'.encode())
    stats['trace_sha256']=digest.hexdigest()
    return raw,cap,dict(stats)

def staged_burau(l,u,A,head,low):
    """#049 coalesceAt in owner order, with exact timing carry.
    Already-erased addresses retain every mark; only first ownership pays.
    """
    v=[l-1]+head+[u+1];m=len(v);index={x:i for i,x in enumerate(v)}
    left=list(range(-1,m-1));right=list(range(1,m+1))
    stages=defaultdict(lambda:[0,0]);trace=hashlib.sha256()
    for x in sorted(low,key=lambda x:(low[x][0][0],x)):
        i=index[x];a,b=left[i],right[i];d1,d2=x-v[a],v[b]-x
        q=low[x][0][0];assert q==min(p for p,_,_ in low[x]);gain=2*d1*d2
        right[a]=b;left[b]=a;stages[q][0]+=1;stages[q][1]+=gain
        # Physical q,u, exponent and destination carry stay in the trace.
        trace.update(repr((q,divmod(x,A),tuple(low[x]),d1,d2,gain)).encode()+b'\n')
    out=[];i=right[0];st=divmod(l-1,A);prior=l-1;carry=0
    while i<m:
        x=v[i];d=x-prior;t,r=st
        Q,R=divmod(r+d,A);st=(t+Q,R)
        assert st==divmod(x,A) and A*st[0]+st[1]==x
        carry+=1;prior=x
        if i<m-1:out.append(x)
        i=right[i]
    E0=gaps_energy(v);E1=gaps_energy([l-1]+out+[u+1]);gain=sum(g for _,g in stages.values())
    assert E0+gain==E1 and sum(c for c,_ in stages.values())==len(low)
    return out,gain,carry,trace.hexdigest(),dict(stages)


def phase_table(W,R):
    # Exact allowed half-difference residues for a fixed midpoint.
    # W=30 derived from generated head, not a parity population.
    rr=set(R);out=[]
    for m in range(W):
        hs=[h for h in range(W) if (m-h)%W in rr and (m+h)%W in rr]
        if not hs:out.append((hs,0));continue
        g=min(b-a for a,b in zip(hs,hs[1:]+[hs[0]+W]))
        out.append((hs,g))
    return out

def ceilroot(x):
    r=isqrt(max(0,x));return r+(r*r<max(0,x))

def midpoint_band(m,l,u):
    if m*m<l:return 1,0
    return ceilroot(m*m-u),isqrt(m*m-l)


def forecast(N,l,A,R,H,ps,phase):
    u=l+A-1;L=N*N+1;U=N*N+2*N;c3=root3(U)
    assert L<=l<=u<=U and A<=N and c3**3<=U<(c3+1)**3 and N*N<=U<(N+1)**2
    assert max(H)<=c3 and ps[-1]<=N
    head=list(qcells(R,A,l,u));hs=set(head)
    assert len(head)==len(R)
    blocks=blocks_for(l,u,head); edges=[b for a,b in blocks]
    # Retain proper source incidences and depth marks. Head is a prefilter;
    # proper-source marks remain distinct even when the same address is hit.
    low=defaultdict(list); low_depth=0; medium_visits=0; lift_checks=0
    for p in ps:
        if p>c3:break
        if p in H:continue
        lo=max(p,(l+p-1)//p);hi=u//p
        # p is an external source: q*u survives head iff u survives head.
        for c in qcells(R,A,lo,hi):
            x=p*c;medium_visits+=1
            assert x in hs and x//p==c and x%p==0
            e=1;z=c
            while z%p==0:e+=1;z//=p
            low[x].append((p,c,e));low_depth+=e
    base,staged_gain,carry_steps,burau_trace,stages=staged_burau(l,u,A,head,low)
    assert base==[x for x in head if x not in low]
    raw=sum(map(len,low.values())); overlap=raw-len(low)
    # #163 lifted quotient carry and signed exact source-union correction.
    pair_credits=0;higher_credits=0;medium_overlap=0
    medium_root=isqrt(A)
    for x,marks in low.items():
        k=len(marks)
        for (p,_,_),(q,_,_) in combinations(marks,2):
            d=p*q; Q,r=divmod(x,p); Q2,r2=divmod(Q,q)
            assert (Q2,r+p*r2)==divmod(x,d)
            lift_checks+=1
        pair_credits+=k*(k-1)//2
        # exact high-order union credit (alternating sum beyond pairs)
        higher_credits+=len(marks)-1-k*(k-1)//2
        med=sum(medium_root<p<A//2 for p,_,_ in marks)
        medium_overlap+=max(0,med-1)
    assert raw-pair_credits-higher_credits==len(low)
    headv=[l-1]+head+[u+1];basev=[l-1]+base+[u+1]
    E0=gaps_energy(headv);E1=gaps_energy(basev)
    # Exact simultaneous run-merge energy identity, #165/#049.
    gain=0;last=0;old=0
    for i,x in enumerate(headv[1:],1):
        old+=(x-headv[i-1])**2
        if x==u+1 or x not in low:
            gain+=(x-headv[last])**2-old;old=0;last=i
    assert E0+gain==E1 and gain==staged_gain
    # High-band conservative cofactor support. No target membership queries.
    # q is a generated prime; c is only a possible cofactor. The true
    # post-C3 pair has both factors >C3. Every q<=N must be included.
    # Strengthened gate b grows; no fixed prime table.
    b=min(c3,isqrt(N)); extra=[p for p in ps if p<=b and p not in H]
    cr,cg,cstats=compressed_caps(N,blocks,c3,ps,R,A,H,extra)
    # Independent geometric row expansion audit of the compressed caps.
    rawcaps=[0]*len(blocks);gated=[0]*len(blocks);keys=[set() for _ in blocks]
    raw_rows=0;cof_visits=0;gate_tests=0;mid_total=0;mid_old=0;mid_new=0;mid_all=0;near=0;mod6_extra=0
    phase_single=0;phase_counts=0;cofactor_checks=0;clip1=0;clip2=0
    # Each forecast key is a marked possible P2, not a certified prime label.
    for q in ps[bisect_right(ps,c3):]:
        if q>N:break
        lo=max(q+1,(l+q-1)//q);hi=u//q # strict q<c: no squares in open shell
        if lo>hi:continue
        raw_rows+=1
        for c in qcells(R,A,lo,hi):
            cof_visits+=1;x=q*c;i=bisect_left(edges,x);rawcaps[i]+=1
            # q/c carry stays live even if cofactor is later removed.
            Q,rem=divmod(x,q);assert (Q,rem)==(c,0)
            t,r=divmod(x,A);assert A*t+r==x
            fail=False
            for p in extra:
                gate_tests+=1
                if c%p==0:fail=True;break
            if fail:continue
            gated[i]+=1
            # Both q and c exclude source 2 by the head prefilter, not parity selection.
            assert (q+c)%2==0
            m=(q+c)//2;h=(c-q)//2
            assert m*m-h*h==x and h>0
            if 2*q<=N:
                key=(0,m);mid_all+=1
                assert 4*h>3*N # strict from q<=N/2 and product>N^2
            else:
                key=(1,q);near+=1
                assert u-l<2*q # selected A<=N
            # A valid midpoint/near-owner key is globally injective within this frame.
            assert key not in keys[i]; keys[i].add(key)
            mid_total+=1
            if m*m>=2*N*N+2*N+1:mid_old+=1
            hlo,hhi=midpoint_band(m,l,u)
            assert hlo<=h<=hhi
            residues,g=phase[m%len(phase)]
            # For small A not containing all 2,3,5, phase table uses actual head.
            assert h%len(phase) in residues
            if 2*hlo+1>u-l:clip1+=1
            if 4*hlo+4>u-l:clip2+=1
            if 2*g*hlo+g*g>u-l:mid_new+=1
            if m%3 and g>=6 and 4*hlo+4<=u-l<2*g*hlo+g*g:mod6_extra+=1
            k=interval_count(residues,len(phase),hlo,hhi)
            assert k>=1;phase_counts+=k
            if k==1:phase_single+=1
            cofactor_checks+=1
    assert all(len(k)==c for k,c in zip(keys,gated))
    assert cr==rawcaps and cg==gated
    rawcaps,gated=cr,cg # primary compressed producer is the margin input
    # Global key disjointness is a separate audit (not an assumed match).
    assert sum(map(len,keys))==len(set().union(*keys))
    # Convert local capacity into a physically carried gap envelope before #172.
    G0,Ecap0,d0=gap_envelope(l,u,base,blocks,rawcaps)
    G,Ecap,deficits=gap_envelope(l,u,base,blocks,gated)
    D=A+1
    assert Ecap0>=Ecap and E1<=Ecap<=D*D
    live=Ecap<D*D and any(d>0 and bisect_right(head,b1)-bisect_left(head,a1)>=2 for d,(a1,b1) in zip(deficits,blocks))
    report=dict(N=N,A=A,l=l,u=u,j=l//A,delta=l%A,c3=c3,cofactor_gate=b,head_slots=len(head),low_survivors=len(base),low_raw=raw,low_union=len(low),low_overlap=overlap,medium_overlap=medium_overlap,low_depth_pulses=low_depth,source_lift_checks=lift_checks,low_pair_credits=pair_credits,low_higher_signed_adjustment=higher_credits,high_raw=sum(rawcaps),high_gated=sum(gated),high_rows=raw_rows,cofactor_visits=cof_visits,gate_tests=gate_tests,midpoint_candidates=mid_total,midpoint_old_unique=mid_old,midpoint_new_unique=mid_new,midpoint_seam2b_keys=mid_all,near_owner_keys=near,mod6_additional_unique=mod6_extra,exact_phase_singleton=phase_single,head_energy=E0,low_energy=E1,low_coalescence_gain=gain,raw_gap_cap=G0,gap_cap=G,energy_cap=Ecap,packed_energy_cap=(D//G)*G*G+(D%G)**2,cofactor_compressed_stats=cstats,clip_step1_unique=clip1,clip_step2_unique=clip2,tdm_carry_steps=carry_steps,burau_trace_sha256=burau_trace,burau_owner_stages=len(stages),dead_energy=D*D,live=live,raw_live=Ecap0<D*D and any(d>0 and bisect_right(head,b1)-bisect_left(head,a1)>=2 for d,(a1,b1) in zip(d0,blocks)),global_raw_deficit=max(0,len(base)-sum(rawcaps)),global_gated_deficit=max(0,len(base)-sum(gated)),block_rows=[dict(l=a,u=b1,prestrip=bisect_right(head,b1)-bisect_left(head,a),base=bisect_right(base,b1)-bisect_left(base,a),raw=rc,gated=gc,deficit=df) for (a,b1),rc,gc,df in zip(blocks,rawcaps,gated,deficits)])
    return report,base,low


def species(f):
    # Indexed RSC from exact source-depth marks; primary and both pseudo ranks.
    k=j0=ell=sh=B=0;R=S=C=1
    for p,e in f:
        if e==1:k+=1;R*=p
        elif e%2==0:j0+=1;B+=e//2;S*=p**(e//2)
        else:
            ell+=1;C*=p;b=(e-3)//2;B+=b;S*=p**b;sh+=int(b>0)
    if not f:sp='UNIT'
    elif not j0 and not ell:sp='P-A' if k==1 else 'P-B'
    elif not k and not ell:sp=('SQ-A' if B==1 else 'SQ-B') if j0==1 else 'SQ/SQ'
    elif not k and not j0:sp=('C-A' if sh==0 else ('SQ-A/C-A' if B==1 else 'SQ-B/C-A')) if ell==1 else 'C/C'
    elif k and j0 and not ell:sp='P/SQ'
    elif k and ell and not j0:sp='P/C'
    elif j0 and ell and not k:sp='SQ/C'
    else:sp='P/SQ/C'
    return sp,R,S,C,(k,j0,ell,sh,B),k+B+2*ell,k+ell+int(B+ell>0)


def verify(N,rec,ps,base,low):
    """After forecast frozen: independent all-position pulse/dehydration replay.
    No labels from this lane feed selection or capacities.
    """
    l,u,A=rec['l'],rec['u'],rec['A']; n=u-l+1
    rem=list(range(l,u+1));fs=defaultdict(list);depth=0
    for p in ps:
        if p>N:break
        pe=p;e=1
        # source valuation rays, including p-self (all x>p here).
        while pe<=u:
            first=((l+pe-1)//pe)*pe
            for x in range(first,u+1,pe):
                idx=x-l;assert rem[idx]%p==0;rem[idx]//=p;depth+=1
                if e==1:fs[idx].append([p,1])
                else:
                    assert fs[idx][-1][0]==p
                    fs[idx][-1][1]+=1
            pe*=p;e+=1
    hist=Counter();pseudoA=Counter();pseudoB=Counter();owner=Counter();index=Counter();pr=[];gpf=Counter();low_high=0;actual_mid=0;actual_near=0; keys=set();digest=hashlib.sha256();base_set=set(base);block_actual=[0]*len(rec['block_rows']);block_ends=[r['u'] for r in rec['block_rows']];
    for i,z in enumerate(rem):
        x=l+i;f=fs.get(i,[])
        if z>1:
            assert z>N # complete root bank exhausted; residual prime
            f.append([z,1])
        sp,R,S,C,mark,ra,rb=species(f)
        assert R*S*S*C*C*C==x and sum(e for _,e in f)==mark[0]+2*mark[4]+3*mark[2]
        hist[sp]+=1;pseudoA[ra]+=1;pseudoB[rb]+=1;index[str(mark)]+=1
        if sp=='P-A':pr.append(x)
        else:owner[f[0][0]]+=1;gpf[f[-1][0]]+=1
        if x in low:
            assert all([p,e] in f and x==p*c for p,c,e in low[x])
        t,r=divmod(x,A);p_last=f[-1][0];e_last=f[-1][1]
        assert A*t+r==x
        digest.update(repr((x,t,r,tuple(tuple(y) for y in f),sp,R,S,C,mark,ra,rb,f[0][0],p_last,x//p_last**e_last)).encode()+b'\n')
        if x in base_set and sp!='P-A':
            assert sp=='P-B' and len(f)==2 and all(e==1 for _,e in f)
            q=f[0][0];c=f[1][0];assert rec['c3']<q<=N<c or rec['c3']<q<c<=N
            # Because square shell excludes q,c<=N, c>N in fact.
            assert c>N
            m=(q+c)//2;key=(0,m) if 2*q<=N else (1,q)
            assert key not in keys;keys.add(key)
            actual_mid+=int(key[0]==0);actual_near+=int(key[0]==1);low_high+=1
            block_actual[bisect_left(block_ends,x)]+=1
    assert len(pr)+sum(owner.values())==n
    assert all(x in base for x in pr)
    assert len(base)==len(pr)+low_high
    assert low_high<=rec['high_gated']<=rec['high_raw']
    E=gaps_energy([l-1]+pr+[u+1]);G=max(b-a for a,b in zip([l-1]+pr,pr+[u+1]))
    assert E<=rec['packed_energy_cap']<=rec['energy_cap'] and G<=rec['gap_cap']
    if rec['live']:assert pr
    for i,row in enumerate(rec['block_rows']):
        assert block_actual[i]<=row['gated']
        row['post_audit_actual_high']=block_actual[i]
        pcount=bisect_right(pr,row['u'])-bisect_left(pr,row['l'])
        assert pcount>=row['deficit']
        row['post_audit_prime_count']=pcount
    rec['post_audit']=dict(primes=len(pr),first_prime=pr[0] if pr else None,energy=E,max_gap=G,actual_post_c3=low_high,actual_mid_keys=actual_mid,actual_near_keys=actual_near,exact_species=dict(sorted(hist.items())),pseudo_rank_A=dict(sorted(pseudoA.items())),pseudo_rank_B=dict(sorted(pseudoB.items())),indexed_signature_count=len(index),owner_count=len(owner),gpf_count=len(gpf),depth_pulse_visits=depth,physical_positions=n,marked_carrier_sha256=digest.hexdigest())


def main():
    p=argparse.ArgumentParser();p.add_argument('--out',default='RECEIPT.json');p.add_argument('--dense-max',type=int,default=512);p.add_argument('--max-scale',type=int,default=1000000);a=p.parse_args()
    ns=sorted(set(range(15,a.dense_max+1))|{x for x in (1000,10000,100000,500000,1000000) if x<=a.max_scale})
    bank=Bank();rows=[];attempts=[];phasecache={}
    for N in ns:
        ps=bank.extend(N);A,R,H=anchor(ps,N);L=N*N+1;U=N*N+2*N
        # use actual first up-to-3 generated head primes for phase table (<=30)
        P=1;PR=[0]
        for q in H[:3]:
            PR=sorted(x+j*P for x in PR for j in range(q) if (x+j*P)%q);P*=q
        if P not in phasecache:phasecache[P]=phase_table(P,PR)
        phase=phasecache[P]
        # Geometry-only candidate sequence covering shell. Left and right first.
        starts=list(dict.fromkeys([L,U-A+1]+list(range(L,U-A+2,A))))
        chosen=None;chosen_aux=None
        for l in starts:
            rec,base,low=forecast(N,l,A,R,H,ps,phase)
            attempts.append(dict(N=N,A=A,l=l,live=rec['live'],raw_live=rec['raw_live'],gap_cap=rec['gap_cap'],dead_energy=rec['dead_energy'],cofactor_visits=rec['cofactor_visits'],high_rows=rec['high_rows'],global_raw_deficit=rec['global_raw_deficit'],global_gated_deficit=rec['global_gated_deficit']))
            if chosen is None:chosen=rec;chosen_aux=(base,low)
            if rec['live']:chosen=rec;chosen_aux=(base,low);break
        # Freeze the chosen forecast before independent target reconstruction.
        verify(N,chosen,ps,*chosen_aux);rows.append(chosen)
        if N in (15,30,100,512,1000,10000,100000,500000,1000000):
            print(N,A,chosen['live'],chosen['head_slots'],chosen['low_survivors'],chosen['high_raw'],chosen['high_gated'],chosen['gap_cap'],chosen['post_audit']['primes'],flush=True)
    summary=dict(shells=len(rows),certified=sum(r['live'] for r in rows),raw_certified_selected=sum(r['raw_live'] for r in rows),attempts=len(attempts),target_label_queries_forecast=0,bank_max=bank.M,bank_count=len(bank.ps),max_source=N,forecast_physical_head_slots=sum(r['head_slots'] for r in rows),forecast_cofactor_visits_all_attempts=sum(r['cofactor_visits'] for r in attempts),audit_physical_positions=sum(r['post_audit']['physical_positions'] for r in rows),midpoint_old_unique=sum(r['midpoint_old_unique'] for r in rows),midpoint_new_unique=sum(r['midpoint_new_unique'] for r in rows),midpoint_total=sum(r['midpoint_candidates'] for r in rows),midpoint_seam2b=sum(r['midpoint_seam2b_keys'] for r in rows),near_owner_keys=sum(r['near_owner_keys'] for r in rows),mod6_additional_unique=sum(r['mod6_additional_unique'] for r in rows),low_overlap=sum(r['low_overlap'] for r in rows),medium_overlap=sum(r['medium_overlap'] for r in rows),lift_checks=sum(r['source_lift_checks'] for r in rows),local_rescue_over_global=sum(r['live'] and not r['global_gated_deficit'] for r in rows),actual_high=sum(r['post_audit']['actual_post_c3'] for r in rows),compressed_row_block_visits=sum(r['cofactor_compressed_stats']['row_block_visits'] for r in rows),compressed_nonempty_boxes=sum(r['cofactor_compressed_stats']['nonempty_quotient_boxes'] for r in rows),compressed_small_source_tests=sum(r['cofactor_compressed_stats'].get('small_source_tests',0) for r in rows),tdm_carry_steps=sum(r['tdm_carry_steps'] for r in rows),clip_step1_unique=sum(r['clip_step1_unique'] for r in rows),clip_step2_unique=sum(r['clip_step2_unique'] for r in rows))
    result=dict(schema='KURAMA_T9_SELECTED_WAVE_V1',summary=summary,bank_extensions=bank.extensions,rows=rows,attempts=attempts)
    Path(a.out).write_text(json.dumps(result,indent=2,sort_keys=True)+'\n');print(json.dumps(summary,sort_keys=True),flush=True)
if __name__=='__main__':main()
