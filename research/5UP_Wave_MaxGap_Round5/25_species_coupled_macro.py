#!/usr/bin/env python3
"""Clipped LPF valuation branches, GPF power-root restrictions and symbolic phase incompatibility.
No destination label queries or loops over frame indices or cofactor values in producer.
Strict screens retain raw small-support rows; signed screens count them arithmetically.
All actual source work is recorded; this is not a complexity theorem.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt
from pathlib import Path
import argparse, json, hashlib
import round3_capacity as old
ceildiv=old.ceildiv
count=old.count
primes=old.primes

def root(n,e):
    if n<=1 or e==1:return n
    if e==2:return isqrt(n)
    lo,hi=0,1<<ceildiv(n.bit_length(),e)
    while hi-lo>1:
        m=(hi+lo)//2
        if m**e<=n:lo=m
        else:hi=m
    return lo

def ceilroot(n,e):
    z=root(n,e);return z+int(z**e<n)

def join(m,r,q,b):
    # Callers use pairwise coprime clocks or nested powers. For the latter,
    # m|q or q|m. Valuation extension precedes other prime exclusions.
    if m%q==0:return (m,r) if r%q==b else None
    if q%m==0:return (q,b) if b%m==r else None
    return m*q,r+m*((b-r)*pow(m,-1,q)%q)

def intersect(cell,ev):
    l,u,m,r=cell;lo,hi,q,b=ev;z=join(m,r,q,b)
    return None if z is None else (max(l,lo),min(u,hi),*z)

def mass(cell,stats,tag='floor'):
    stats[tag+'_counts']+=1
    if cell is None:return 0
    n=count(*cell)
    if n==1:stats[tag+'_singleton_counts']+=1
    return n

def unstruck(cell,events,stats,mode):
    """Safe cardinal upper. Strict: Bonferroni debit, no small-input screen.
    Signed: exact finite inclusion-exclusion via last-hit decomposition, or raw fallback.
    Every intersection uses clipped Euclidean counts, never expands its members.
    """
    n=mass(cell,stats,'screen')
    if not n:return 0
    if mode=='strict' and n<4:
        stats['small_screen_retained_raw']+=1;return n
    active=[]
    for ev in events:
        z=intersect(cell,ev);k=mass(z,stats,'screen_intersection')
        if k==n:return 0
        if k:active.append((ev,z,k))
    if not active:return n
    if mode=='strict':
        pair=0
        for i,(_,z,k) in enumerate(active):
            for ev,_,_ in active[i+1:]:pair+=mass(intersect(z,ev),stats,'bonferroni_pair')
        return n-max(0,sum(k for _,_,k in active)-pair)
    budget=[20000]
    def rec(c,evs):
        budget[0]-=1
        if budget[0]<0:raise RuntimeError('count budget')
        z=mass(c,stats,'signed_node');out=z
        if not z:return 0
        for i,ev in enumerate(evs):
            cc=intersect(c,ev);k=mass(cc,stats,'signed_intersection')
            if k==z:return 0
            if k:out-=rec(cc,evs[i+1:])
        assert 0<=out<=z
        return out
    try:return rec(cell,[ev for ev,_,_ in active])
    except RuntimeError:
        stats['signed_budget_fallbacks']+=1;return n

@lru_cache(None)
def head_primes(A):return tuple(p for p in primes(A) if A%p==0)
@lru_cache(None)
def units(A):return tuple(r for r in range(A) if all(r%p for p in head_primes(A)))
@lru_cache(None)
def powers(A,e):
    out=defaultdict(list)
    for r in units(A):out[pow(r,e,A)].append(r)
    return dict(out)

def next_eligible_floor(p,bank,A,k=1):
    a=[q for q in bank if q>p and A%q]
    if len(a)>=k:return a[k-1]
    last=max(p,bank[-1] if bank else p)
    return last+2*(k-len(a))-int(last%2==0)

def root_possible(A,h,p,e,f,L,B,s,bank,stats,mode):
    """n=p^e*g^f, prime g>p. Arithmetic upper on root support in residue types."""
    pe=p**e;lo=max(s,ceilroot(ceildiv(L,pe),f));hi=root(B//pe,f)
    if lo>hi:stats['root_height_empty']+=1;return False
    residue=h*pow(pe,-1,A)%A
    rs=[residue] if f==1 else powers(A,f).get(residue,())
    if not rs:stats['power_residue_empty']+=1;return False
    for r in rs:
        stats['root_residue_types']+=1
        cell=(lo,hi,A,r)
        n=mass(cell,stats,'root')
        if not n:continue
        # Prime-self remains: only proper square-onset strikes can remove a root.
        ev=[(q*q,hi,q,0) for q in bank if q*q<=hi and A%q]
        if unstruck(cell,ev,stats,mode)>0:return True
    stats['root_support_empty']+=1;return False

def make_rows(A,d,l,u,stats,mode,offsets=None):
    B=(u+1)*A+d-1;bank=primes(isqrt(B));H=[a for a in range(A) if all((d+a)%p for p in head_primes(A))]
    if offsets is not None:
        H=sorted(set(offsets)&set(H))
    rows={a:[] for a in H};groups={};ranges={};profiles=Counter()
    stats['source_bank_labels_in_band']+=len(bank)
    for p in bank:
        if A%p==0:continue
        s=next_eligible_floor(p,bank,A);t=next_eligible_floor(p,bank,A,2)
        g=defaultdict(set);zr=[]
        for a in H:
            h=d+a;L=A*l+h;U=A*u+h
            rawlo=max(l,ceildiv(p*p-h,A));b=(-h*pow(A,-1,p))%p
            raw=(rawlo,u,p,b)
            if not mass(raw,stats,'raw_row'):continue
            stats['raw_nonempty_rows']+=1
            first_kept=False;pe=p;e=1
            while pe<=U:
                beta=(-h*pow(A,-1,pe))%pe
                if e>=2 and L<=pe<=U and (pe-h)%A==0:
                    # Exact source birth, not a destination classification. Clip is a singleton.
                    j=(pe-h)//A
                    rows[a].append((p,e,j,j,pe,beta,'pure'));profiles['pure_e'+str(e)]+=1
                    stats['pure_power_source_births']+=1;first_kept=True
                lower=max(L,pe*s);ml=max(l,ceildiv(lower-h,A))
                if lower<=U:
                    cell=(ml,u,pe,beta);n=mass(cell,stats,'mixed_depth')
                    if n:
                        # Exact valuation exclusion and #169 contracted earlier-owner horizon.
                        lim=min(p-1,isqrt(U//pe));ev=[(ml,u,pe*p,(-h*pow(A,-1,pe*p))%(pe*p))]
                        ev.extend((ml,u,q,(-h*pow(A,-1,q))%q) for q in bank if q<=lim and A%q)
                        if unstruck(cell,ev,stats,mode)>0:
                            many=pe*s*t<=U
                            if not many:stats['korial_two_residual_extinctions']+=1
                            roles=[];f=1
                            while pe*s**f<=U:
                                if root_possible(A,h,p,e,f,L,U,s,bank,stats,mode):roles.append(f)
                                else:stats['gpf_role_extinctions']+=1
                                f+=1
                            if many or roles:
                                first_kept=True;rows[a].append((p,e,ml,u,pe,beta,'mixed'))
                                if many:profiles['mixed_three_or_more_distinct_support']+=1
                                for f in roles:profiles[f'ordered_exponents_{e}_{f}']+=1
                            else:stats['all_gpf_roles_empty']+=1
                        else:stats['valuation_owner_screen_empty']+=1
                else:stats['mixed_depth_birth_empty']+=1
                pe*=p;e+=1
            if first_kept:
                g[b].add(a)
                # Full raw n/p progression is a conservative decreasing-chain input.
                jj=rawlo+(b-rawlo)%p;kk=u-(u-b)%p
                zr.append((a,(A*jj+h)//p,(A*kk+h)//p,A))
            else:stats['owner_offset_rows_removed']+=1
        if g:groups[p]=dict(g);ranges[p]=zr
    return H,rows,groups,ranges,profiles

def compat(a,x,b,y,stats):
    p,e,l,u,m,r,_=x;q,f,ll,uu,mm,rr,_=y
    stats['pair_type_tests']+=1
    # Smaller owner dividing both slots steals the larger owner, independently of j.
    if (p<q and (a-b)%p==0) or (q<p and (a-b)%q==0):
        stats['cross_owner_steal_rejections']+=1;return False
    z=join(m,r,mm,rr)
    if z is None:return False
    n=mass((max(l,ll),min(u,uu),*z),stats,'pair_compatibility')
    if n==0:stats['pair_empty_rejections']+=1
    # Positive singleton count is only compatibility, not a new conditioned macro-cell.
    return n>0

def subset_deficiency(H,rows,stats,limit=2500,max_slots=16,max_witnesses=2):
    """No transversal clique => empty obstruction intersection. Search source types.
    Exhaustion leaves a possible clique unresolved. Positive pair supports never expanded.
    """
    cache={};budget=[limit];remaining=set(H);witnesses=[]
    def possible(a,i,b,j):
        key=(a,i,b,j) if a<b else (b,j,a,i)
        if key not in cache:cache[key]=compat(key[0],rows[key[0]][key[1]],key[2],rows[key[2]][key[3]],stats)
        return cache[key]
    def satisfiable(dom):
        budget[0]-=1;stats['graph_nodes']+=1
        if budget[0]<0:return None
        if not dom:return True
        a=min(dom,key=lambda a:(len(dom[a]),a));vals=dom[a]
        if not vals:return False
        for i in vals:
            nd={b:[j for j in js if possible(a,i,b,j)] for b,js in dom.items() if b!=a}
            if any(not v for v in nd.values()):continue
            ans=satisfiable(nd)
            if ans is not False:return ans
        return False
    while remaining and budget[0]>0 and len(witnesses)<max_witnesses:
        ordered=sorted(remaining,key=lambda a:(len(rows[a]),a));found=None
        if not rows[ordered[0]]:found=[ordered[0]]
        else:
            for k in sorted(set(min(len(ordered),x) for x in (2,3,4,6,8,12,max_slots))):
                S=ordered[:k];v=satisfiable({a:list(range(len(rows[a]))) for a in S})
                if v is None:break
                if v is False:found=S;break
            if found is None and budget[0]>0:
                S=ordered[:max_slots]
                for i,a in enumerate(S):
                    for b in S[i+1:]:
                        budget[0]-=1
                        if budget[0]<0:break
                        if not any(possible(a,x,b,y) for x in range(len(rows[a])) for y in range(len(rows[b]))):found=[a,b];break
                    if found or budget[0]<0:break
        if found is None:break
        witnesses.append(found);remaining.difference_update(found)
    if budget[0]<0:stats['graph_budget_exhausted']+=1
    return len(witnesses),witnesses

def certificate(A,d,l,u,stats,mode,graph_budget):
    assert A%2==0 and l>=1 and u-l+1>=4 and 0<=d<A
    H,rows,g,z,prof=make_rows(A,d,l,u,stats,mode)
    B=(u+1)*A+d-1;c,S,f,ch=old.bound(A,B,H,g,z,stats);pc=len(H)
    if c==len(H):pc,_,_=old.phase_union_bound(A,B,H,g,z,stats,budget=4096,depth=4)
    cap=min(c,pc)
    rank,witnesses=subset_deficiency(H,rows,stats,graph_budget) if graph_budget and cap==len(H) else (0,[])
    final=max(len(H)-cap,rank)
    return dict(l=l,u=u,head_slots=len(H),initial_cap=c,phase_union_cap=pc,hall_cap=f,antitone_tail_cap=ch,graph_rank=rank,rank_floor=final,witness_subsets=witnesses,profile_support_types=dict(prof),retained_row_types=sum(map(len,rows.values())))

def run_case(A,d,target,mode,graph_budget):
    stats=Counter();accepted=[];failed=[];K=0
    def cover(l,u):
        nonlocal K
        if u-l+1<4:return False
        stats['macro_band_tests']+=1;c=certificate(A,d,l,u,stats,mode,graph_budget)
        if c['rank_floor']>0:
            assert l==K+1;accepted.append(c);K=u;return True
        if u-l+1<8:failed.append(c);return False
        mid=(l+u)//2
        return cover(l,mid) and cover(mid+1,u)
    l,u=1,7
    while l<=target:
        u=min(u,target)
        if not cover(l,u):break
        l,u=u+1,2*(u+1)-1
    return dict(A=A,delta=d,mode=mode,target_last_index=target,K=K,lower_J=K+1,L_gt_A=K>=A,Nmax=isqrt(max(0,A*K+d-1)),min_survivors=min((x['rank_floor'] for x in accepted),default=0),accepted=accepted,first_failed=failed,ops=dict(stats))

def dump(path,o):path.write_text(json.dumps(o,indent=2,sort_keys=True)+'\n')

def audit(rows):
    # Independent post-open audit only: all-integer divisor cover, after forecast hash.
    B=max(((x['K']+1)*x['A']+x['delta'] for x in rows),default=4)
    C=bytearray(B);C[:2]=b'\1\1'
    for t in range(2,isqrt(B-1)+1):C[t*t:B:t]=b'\1'*((B-1-t*t)//t+1)
    checks=subchecks=0
    for x in rows:
        A,d=x['A'],x['delta'];observed=None
        for r in x['accepted']:
            for j in range(r['l'],r['u']+1):
                n=A-sum(C[j*A+d:(j+1)*A+d]);assert n>=r['rank_floor'],(A,d,j,n,r)
                observed=n if observed is None else min(observed,n);checks+=1
                for S in r['witness_subsets']:
                    assert any(not C[j*A+d+a] for a in S);subchecks+=1
        x['post_open_min_survivors']=observed
    return dict(frame_rank_checks=checks,subset_witness_checks=subchecks,reference_limit_exclusive=B,all_pass=True)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--cases',nargs='+',required=True);p.add_argument('--mode',choices=['strict','signed'],default='strict');p.add_argument('--graph-budget',type=int,default=2500);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    R=[]
    for v in a.cases:
        A,d,t=map(int,v.split(':'));r=run_case(A,d,t,a.mode,a.graph_budget);R.append(r)
        print(a.mode,A,d,'K',r['K'],'Nmax',r['Nmax'],'rank',r['min_survivors'],'bands',len(r['accepted']),flush=True)
    f=dict(schema='WAVE_ROUND4_SPECIES_COUPLED_V1',mode=a.mode,settings=dict(cases=a.cases,graph_budget=a.graph_budget),destination_label_queries_in_producer=0,frame_index_enumeration_in_producer=0,cofactor_value_enumeration_in_producer=0,singleton_conditioned_macro_cells=0,minimum_macro_band_width=4,source_power_births_and_singleton_counts_tracked=True,cases=R)
    fc=a.out.with_name(a.out.stem+'_FORECAST.json');dump(fc,f);f['forecast_sha256']=hashlib.sha256(fc.read_bytes()).hexdigest();f['post_open']=audit(R);dump(a.out,f);print(f['post_open'],flush=True)
if __name__=='__main__':main()
