#!/usr/bin/env python3
"""Round 3: clipped CRT source rows + Hall subset / Pven rank certificates.
No target-label lookup, frame-index bitmap, physical frame enumeration, or
cofactor enumeration in the producer. Singleton-support rows are kept as
relaxations; they are not refined by cofactor roughness. Whole macro cells
have >=4 indices. Finite symbolic work, not a uniform complexity theorem.
"""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from math import isqrt
from pathlib import Path
import argparse, hashlib, json

def ceildiv(a,b): return -((-a)//b)
@lru_cache(None)
def primes(B):
    P=[]
    for n in range(2,B+1):
        if all(n%q for q in P if q*q<=n): P.append(n)
    return tuple(P)

def count(l,u,m,r): return max(0,(u-r)//m-(l-1-r)//m) if l<=u else 0

def join(m,r,q,b):
    if m%q==0: return (m,r) if r%q==b else None
    return m*q,r+m*((b-r)*pow(m%q,q-2,q)%q)

def phase(A,h,q): return (-h*pow(A%q,q-2,q))%q

def rough_upper(A,h,q,cell,l,u,B,bank,stats):
    """Upper bound on q-owned row, using #169 earlier-cofactor horizon.
    Input cell already imposes q|Aj+h, q^2<=Aj+h. Each earlier p divides
    the cofactor iff p divides Aj+h. Count clipped congruence intersections.
    A pairwise Bonferroni floor and disjoint-star floor debit distinct hits.
    For <4 support, do not condition roughness at all.
    """
    m,r=cell;n=count(l,u,m,r)
    stats['row_support_counts']+=1
    if n<4:
        if n:stats['small_support_rows_retained_raw']+=1
        if n==1:stats['singleton_rows_retained_raw']+=1
        return n
    active=[]
    lim=min(q-1,isqrt(B//q))
    for p in bank:
        if p>lim:break
        if A%p==0:continue # head offsets already avoid every divisor of A
        stats['earlier_crt_tests']+=1
        z=join(m,r,p,phase(A,h,p))
        if z is None:continue
        k=count(l,u,*z)
        if k==n:return 0
        if k:active.append((p,phase(A,h,p),z,k))
    if not active:return n
    pairs=0;overlap=set()
    for i,(p,b,z,k) in enumerate(active):
        for v,c,zz,k2 in active[i+1:]:
            stats['overlap_crt_tests']+=1
            both=join(*z,v,c)
            if both is not None:
                n2=count(l,u,*both);pairs+=n2
                if n2:overlap.add((p,v))
    # First two inclusion-exclusion terms: safe distinct covered floor.
    floor=max(0,sum(x[3] for x in active)-pairs)
    # Pairwise disjoint earlier-source classes give another safe floor.
    selected=[];disjoint=0
    for p,b,z,k in sorted(active,key=lambda x:(-x[3],x[0])):
        if all((min(p,v),max(p,v)) not in overlap for v in selected):
            selected.append(p);disjoint+=k
    return n-max(floor,disjoint)

def projected(A,d,l,u,m,r,H,bank,rough,stats):
    B=(u+1)*A+d-1;groups={};ranges={}
    for q in bank:
        if A%q==0:continue
        g=defaultdict(set);zr=[]
        for a in H:
            h=d+a;b=phase(A,h,q);lo=max(l,ceildiv(q*q-h,A))
            stats['source_offset_rows']+=1
            z=join(m,r,q,b)
            if z is None:continue
            n=count(lo,u,*z)
            if not n:continue
            if rough and rough_upper(A,h,q,z,lo,u,B,bank,stats)==0:
                stats['cofactor_projection_rows_removed']+=1;continue
            g[b].add(a)
            # The cofactor progression over this CRT intersection, inclusive.
            jj=lo+(z[1]-lo)%z[0];kk=u-(u-z[1])%z[0]
            zr.append((a,(A*jj+h)//q,(A*kk+h)//q,A*z[0]//q))
        if g:groups[q]=dict(g);ranges[q]=zr
    return groups,ranges

def flow_hall(S,groups,stats):
    """Bipartite capacitated flow. Source -> offsets -> prime owners -> sink.
    Owner capacity is the max one-phase hit count on S. A min cut returns
    an explicit subset of slots with fewer possible owners than slots.
    """
    S=set(S); qs=sorted(groups);cap={q:max((len(v&S) for v in groups[q].values()),default=0) for q in qs}
    edges={q:set().union(*groups[q].values())&S for q in qs}
    # Unit augmentations; no actual j examined.
    own={};assigned={q:set() for q in qs};adj={a:[q for q in qs if a in edges[q]] for a in sorted(S)}
    def aug(a,seenq):
        for q in adj[a]:
            stats['matching_edge_visits']+=1
            if q in seenq:continue
            seenq.add(q)
            if len(assigned[q])<cap[q]:
                assigned[q].add(a);own[a]=q;return True
            for b in sorted(assigned[q]):
                if aug(b,seenq):
                    assigned[q].remove(b);assigned[q].add(a);own[a]=q;return True
        return False
    for a in sorted(S):aug(a,set())
    f=len(own)
    if f==len(S):return f,[]
    # Residual reachability for Hall witness; every reachable owner saturated.
    rs=set(S)-set(own);rq=set();todo=deque(sorted(rs))
    while todo:
        a=todo.popleft()
        for q in adj[a]:
            if q in rq:continue
            rq.add(q)
            for b in sorted(assigned[q]-rs):rs.add(b);todo.append(b)
    assert sum(cap[q] for q in rq)<len(rs)
    return f,sorted(rs)

def antitone_cap(A,B,ranges,S,stats):
    """Exact decreasing-chain DP on projected cofactor progressions (relaxed
    roughness and common frame). At most one selected cofactor per owner;
    for each chain length retain the largest feasible last cofactor.
    No cofactor progression is materialized.
    """
    small={q:rows for q,rows in ranges.items() if 2*q<A}
    tail={q:rows for q,rows in ranges.items() if 2*q>=A}
    # small source capacity supplied separately by caller
    dp=[B+1]
    for q,rows in sorted(tail.items()):
        nxt=dp+[0]
        for k,last in enumerate(dp):
            if not last:continue
            for a,lo,hi,step in rows:
                if a not in S:continue
                stats['chain_progression_queries']+=1
                top=min(hi,last-1);z=top-(top-lo)%step
                if z>=lo:nxt[k+1]=max(nxt[k+1],z)
        if nxt[-1]==0:nxt.pop()
        dp=nxt
    return len(dp)-1

def bound(A,B,H,groups,ranges,stats):
    S=set(H);flow,witness=flow_hall(S,groups,stats)
    small=sum(max(map(len,g.values()),default=0) for q,g in groups.items() if 2*q<A)
    chain=antitone_cap(A,B,ranges,S,stats)
    cap=min(len(H),flow,small+chain)
    # Hall witness is independent of chain bound; if chain is strict entire H suffices.
    if cap<len(H) and not witness:witness=list(H)
    # Greedily shrink the actual subset using independent per-owner capacities.
    # For a large witness the full carrier remains the proof, no forced shrink.
    if witness:
        s=set(witness)
        def upper(t):
            return sum(max((len(v&t) for v in g.values()),default=0) for g in groups.values())
        # On the Hall subset, capacities recomputed on S cannot increase.
        if upper(s)<len(s):
            for a in sorted(s):
                if len(s)>1 and upper(s-{a})<len(s)-1:s.remove(a)
            witness=sorted(s)
        # Record an independent subset obstruction bound (chain fallback uses H).
    return cap,witness,flow,chain

def phase_union_bound(A,B,H,groups,ranges,stats,budget=4096,depth=4):
    """Enumerate owner-phase TYPES, not frame indices. All states are upper
    masks. No conditioning on a physical point or narrow CRT cell.
    Unselected owners keep their complete conservative projections.
    """
    full=set(H); chosen=[]; states={frozenset()}
    order=sorted((q for q in groups if 2*q<A and max(map(len,groups[q].values()))>1),
                 key=lambda q:(-max(map(len,groups[q].values())),q))
    for q in order[:depth]:
        opts={frozenset(v) for v in groups[q].values()}|{frozenset()}
        if len(states)*len(opts)>budget:break
        stats['phase_mask_union_attempts']+=len(states)*len(opts)
        states={s|v for s in states for v in opts};chosen.append(q)
    if not chosen:return len(H),[],len(states)
    rest={q:g for q,g in groups.items() if q not in chosen};rr={q:z for q,z in ranges.items() if q not in chosen}
    worst=0
    for st in sorted(states,key=lambda s:(-len(s),tuple(sorted(s)))):
        stats['phase_masks_examined']+=1
        S=full-st
        small=sum(max((len(v&S) for v in g.values()),default=0) for q,g in rest.items() if 2*q<A)
        # Fast pre-cap using number of eligible tail owners; then exact
        # antitone interval DP and capacitated Hall only if necessary.
        tail=sum(any(a in S for a,lo,hi,step in rr[q]) for q in rr if 2*q>=A)
        b=min(len(H),len(st)+small+tail)
        if b>worst and b>=len(H):
            b=min(b,len(st)+small+antitone_cap(A,B,rr,S,stats))
        if b>worst and b>=len(H):
            b=min(b,len(st)+flow_hall(S,rest,stats)[0])
        worst=max(worst,b)
        if worst==len(H):break
    return worst,chosen,len(states)

def certificate(A,d,l,u,stats,phase_budget=97):
    assert A%2==0 and 0<=d<A and l>=1 and u-l+1>=4
    B=(u+1)*A+d-1; bank=primes(isqrt(B));head=[p for p in primes(A) if A%p==0]
    H=[a for a in range(A) if all((d+a)%p for p in head)]
    full=len(H);stats['macro_band_tests']+=1
    g,z=projected(A,d,l,u,1,0,H,bank,True,stats)
    c,S,f,ch=bound(A,B,H,g,z,stats)
    rec={'l':l,'u':u,'head_slots':full,'initial_cap':c,'hall_cap':f,'antitone_tail_cap':ch,'cells':[]}
    if c<full:
        rec.update(cap=c,subset_size=len(S),subset_offsets=S,method='unpartitioned');return rec
    pcap,chosen,state_count=phase_union_bound(A,B,H,g,z,stats)
    rec.update(phase_union_cap=pcap,selected_phase_sources=chosen,phase_state_count=state_count)
    if pcap<full:
        rec.update(cap=pcap,subset_size=len(H),subset_offsets=H,method='phase_union_types');return rec
    # Optional complete phase partition of a SINGLE owner clock. Every nonempty
    # class must have >=4 physical frame indices; no singleton-conditioned cells.
    valid=[q for q in g if q<=phase_budget and u-l+1>=4*q and A%q]
    if not valid:rec.update(cap=c,method='unresolved');return rec
    q=max(valid,key=lambda p:(max(map(len,g[p].values()),default=0),-p))
    worst=0;ss=[]
    for b in range(q):
        n=count(l,u,q,b);assert n>=4
        stats['conditioned_macro_cells']+=1
        gg,zz=projected(A,d,l,u,q,b,H,bank,True,stats)
        cc,sub,ff,chain=bound(A,B,H,gg,zz,stats);worst=max(worst,cc);ss.append(len(sub))
        rec['cells'].append({'m':q,'r':b,'support':n,'cap':cc,'subset_size':len(sub),'subset_offsets':sub,'hall_cap':ff,'antitone_tail_cap':chain})
        if worst==full:break
    rec.update(cap=min(c,worst),method='macro_partition' if worst<full else 'unresolved',subset_size=max(ss,default=0))
    return rec

def run_case(A,d,target,phase_budget):
    stats=Counter();accepted=[];failed=[];good=0
    def cover(l,u):
        nonlocal good
        if u-l+1<4:return False
        rec=certificate(A,d,l,u,stats,phase_budget)
        if rec['cap']<rec['head_slots']:
            assert l==good+1;good=u;accepted.append(rec);return True
        if u-l+1<8:failed.append(rec);return False
        m=(l+u)//2
        return cover(l,m) and cover(m+1,u)
    l=1;u=7
    while l<=target:
        u=min(u,target)
        if u-l+1<4:break
        if not cover(l,u):break
        l=u+1;u=2*l-1
    K=good
    return {'A':A,'delta':d,'target_last_index':target,'K':K,'lower_J':K+1,'Nmax':isqrt(max(0,A*K+d-1)),'min_survivors':min((x['head_slots']-x['cap'] for x in accepted),default=0),'accepted':accepted,'first_failed':failed,'ops':dict(stats)}

def make_cases(max_index):
    # Predetermined ladder, independent of previous gap/prime labels. Added
    # intermediate widths are explicitly auxiliary composite clocks.
    Avals=[6,12,24,30,60,120,210,420,720,2310,5040]
    out=[]
    for i,A in enumerate(Avals):
        B=Avals[i+1] if i+1<len(Avals) else 2*A
        for d in sorted({0,2,(A//4)*2}):
            target=max(4,ceildiv((B-1)**2+1-d,A))
            out.append((A,d,min(max_index,target)))
    return out

def audit(rows):
    # Independent post-open reference. No use in producer. Prime mask by ALL
    # integer divisor marking, not the source bank. Audit each certificate's
    # per-frame minimum rank, not just live/dead.
    B=max(((x['K']+1)*x['A']+x['delta'] for x in rows),default=4)
    C=bytearray(B);C[:2]=b'\1\1'
    for d in range(2,isqrt(B-1)+1):C[d*d:B:d]=b'\1'*((B-1-d*d)//d+1)
    checks=0
    for x in rows:
        A,d=x['A'],x['delta'];obs=None
        for b in x['accepted']:
            k=b['head_slots']-b['cap']
            for j in range(b['l'],b['u']+1):
                n=A-sum(C[j*A+d:(j+1)*A+d]);assert n>=k,(A,d,j,n,k);checks+=1;obs=n if obs is None else min(obs,n)
        x['post_open_min_survivors']=obs
    return {'frame_rank_comparisons':checks,'reference_limit_exclusive':B,'all_pass':True}

def write(path,x):path.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--max-index',type=int,default=512);p.add_argument('--max-width',type=int,default=720);p.add_argument('--phase-budget',type=int,default=31);p.add_argument('--out',type=Path,default=Path(__file__).with_name('MACRO_WAVE_ROUND3_RECEIPT.json'));p.add_argument('--cases',nargs='*');a=p.parse_args()
    cases=[tuple(map(int,t.split(':'))) for t in a.cases] if a.cases else [x for x in make_cases(a.max_index) if x[0]<=a.max_width]
    rows=[]
    for A,d,t in cases:
        r=run_case(A,d,t,a.phase_budget);rows.append(r);print(A,d,'K',r['K'],'Nmax',r['Nmax'],'rank',r['min_survivors'],'bands',len(r['accepted']),flush=True)
    f={'schema':'MACRO_WAVE_ROUND3_V1','evidence_class':'FINITE_SYMBOLIC_CRT_CAPACITY','destination_label_queries_in_producer':0,'frame_index_enumeration_in_producer':0,'cofactor_enumeration_in_producer':0,'singleton_conditioned_macro_cells':0,'minimum_macro_cell_support':4,'singleton_source_rows_retained_without_roughness':True,'cases':rows,'settings':{'max_index':a.max_index,'max_width':a.max_width,'phase_budget':a.phase_budget}}
    forecast=a.out.with_name(a.out.stem+'_FORECAST.json');write(forecast,f);f['forecast_sha256']=hashlib.sha256(forecast.read_bytes()).hexdigest();f['post_open']=audit(rows);write(a.out,f);print(f['post_open'],flush=True)
if __name__=='__main__':main()
