#!/usr/bin/env python3
"""PG5 structural source-ray clock/hull certificates. No per-frame expansion.
All clock cells have at least four indices. Singleton source hulls and
singleton interval intersections are explicitly charged, never used as new
conditioned macro populations. All bounds are upper covers, not exact census.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from math import isqrt,comb
from bisect import bisect_left,bisect_right
import argparse,json,hashlib
D=Path(__file__).resolve().parent
sp=spec_from_file_location('r4',D/'25_species_coupled_macro.py');R=module_from_spec(sp);sp.loader.exec_module(R)
old=R.old
WORK=Counter()
BANK=[2];BANK_HORIZON=2
@lru_cache(None)
def bank(B):
    # Recursive square-frontier bank extension, from certified prime-2 seed.
    # Extends source labels only, never physical destination frame indices.
    global BANK_HORIZON
    while BANK_HORIZON<B:
        M=BANK_HORIZON;T=min(B,(M+1)**2-1);P=tuple(BANK);new=[]
        WORK['bank_square_extensions']+=1
        for n in range(M+1,T+1):
            WORK['bank_integer_candidates']+=1;prime=True
            for q in P:
                if q*q>n:break
                WORK['bank_divisibility_tests']+=1
                if n%q==0:prime=False;break
            if prime:new.append(n)
        BANK.extend(new);BANK_HORIZON=T
    return tuple(BANK[:bisect_right(BANK,B)])
R.primes=old.primes=bank
@lru_cache(None)
def head(A):
    n=A;H=[]
    for p in bank(isqrt(A)):
        if p*p>n:break
        WORK['anchor_factor_tests']+=1
        if n%p==0:
            H.append(p)
            while n%p==0:n//=p;WORK['anchor_factor_peels']+=1
    if n>1:H.append(n)
    return tuple(H)
R.head_primes=head
@lru_cache(None)
def units(A):
    H=head(A);U=[]
    for r in range(A):
        WORK['anchor_residue_types']+=1
        if all(r%p for p in H):U.append(r)
    return tuple(U)
R.units=units
@lru_cache(None)
def powers(A,e):
    out=defaultdict(list)
    for r in units(A):WORK['power_residue_builds']+=1;out[pow(r,e,A)].append(r)
    return dict(out)
R.powers=powers

def crt(m,r,q,b,stats):
    # The source modulus m is a prime power. The small clock q is 1,
    # a prime, or product of distinct primes. Euclidean reduced join.
    x,y=m,q
    while y:x,y=y,x%y;stats['euclidean_reductions']+=1
    g=x
    if (b-r)%g:return None
    t=q//g
    if t==1:return m,r
    stats['modular_inversions']+=1
    return m*t,(r+m*((b-r)//g*pow(m//g,-1,t)%t))%(m*t)

def hull(A,d,a,row,l,u,m,r,stats,exactdepth=True):
    p,e,L,U,q,b,tag=row;stats['ray_projection_calls']+=1
    l=max(l,L);u=min(u,U)
    if l>u:return None
    z=crt(q,b,m,r,stats)
    if z is None:return None
    v,s=z;f=l+(s-l)%v;t=u-(u-s)%v
    if f>t:return None
    if exactdepth:
        pe=p**(e+1);h=d+a;stats['valuation_endpoint_checks']+=1
        if (A*f+h)%pe==0:
            stats['valuation_endpoint_rejections']+=1
            if A*v%pe==0:return None
            f+=v
        if f>t:return None
        stats['valuation_endpoint_checks']+=1
        if (A*t+h)%pe==0:
            stats['valuation_endpoint_rejections']+=1
            if A*v%pe==0:return None
            t-=v
        if f>t:return None
    n=(t-f)//v+1;stats['positive_ray_projections']+=1
    stats['singleton_ray_projections']+=int(n==1)
    return ((f-r)//m,(t-r)//m)

def union_intervals(I,stats):
    out=[]
    stats['interval_sort_items']+=len(I)
    for l,u in sorted(I):
        stats['interval_union_visits']+=1
        if out and l<=out[-1][1]+1:out[-1]=(out[-1][0],max(u,out[-1][1]))
        else:out.append((l,u))
    return out

def meet(I,J,stats):
    i=j=0;out=[]
    while i<len(I) and j<len(J):
        stats['interval_meet_visits']+=1
        l=max(I[i][0],J[j][0]);u=min(I[i][1],J[j][1])
        if l<=u:out.append((l,u));stats['singleton_meet_intervals']+=int(l==u)
        if I[i][1]<J[j][1]:i+=1
        else:j+=1
    return out

def clock_proof(A,d,l,u,S,rows,stats,clocks=None):
    w=u-l+1;ext=[p for p in bank(min(61,w//4)) if A%p]
    clocks=clocks or (ext[:1]+[1]+ext[1:]+sorted(set(p*q for i,p in enumerate(ext) for q in ext[i+1:] if p*q<=w//4)))
    order=sorted(S,key=lambda a:(len(rows[a]),a))
    for m in clocks:
        if m>w//4:continue
        stats['clock_attempts']+=1;details=[];good=True
        for r in range(m):
            n=old.count(l,u,m,r);assert n>=4
            stats['non_singleton_clock_cells']+=1
            I=[(old.ceildiv(l-r,m),(u-r)//m)];used=[]
            for a in order:
                J=union_intervals([h for row in rows[a] if (h:=hull(A,d,a,row,l,u,m,r,stats)) is not None],stats)
                I=meet(I,J,stats);used.append(a)
                if not I:break
            if I:good=False;break
            details.append(dict(residue=r,offsets_used=used))
        if good:
            W=sorted({a for t in details for a in t['offsets_used']});return dict(clock=m,witness=W,clock_cells=details)
    return None

@lru_cache(None)
def local_units(m):
    return tuple(r for r in range(m) if all(r%p for p in head(m)))

def profile_possible(A,h,z,lo,hi,es,floors,gmin,gmax,eligible,stats):
    # Fixed LPF, GPF and ordered internal exponent profile. All non-GPF
    # prime labels <= sqrt(hi); exact support-choice bound on that bank.
    k=len(es)-1
    mid=bisect_left(eligible,gmax)
    if mid<k:stats['profile_support_choice_empty']+=1;return False
    stats['profile_support_choice_cap_sum']+=comb(mid,k)
    low=list(floors);low[-1]=gmin
    high=[]
    for i,e in enumerate(es):
        prod=z
        for j,f in enumerate(es):
            if j!=i:prod*=low[j]**f
        high.append(R.root(hi//prod,e))
    high[-1]=min(high[-1],gmax)
    if any(a>b for a,b in zip(low,high)):
        stats['profile_role_interval_empty']+=1;return False
    # Local residue product on actual anchor prime powers, independent across
    # factors and prime powers: safe upper support, not a reconstructed product.
    for p in head(A):
        m=p
        while A%(m*p)==0:m*=p
        # Small modulus guard is a conservative omission, not row exclusion.
        if m>128:stats['profile_large_modulus_retained']+=1;continue
        target=h*pow(z,-1,m)%m;allowed={1}
        for a,b,e in zip(low,high,es):
            V=set()
            for r in local_units(m):
                stats['profile_local_residue_tests']+=1
                if old.count(a,b,m,r):V.add(pow(r,e,m))
            nxt=set()
            for x in allowed:
                for y in V:stats['profile_local_products']+=1;nxt.add(x*y%m)
            allowed=nxt
            if not allowed:break
        if target not in allowed:
            stats['profile_joint_local_product_empty']+=1;return False
    return True

def profile_tighten(A,d,l,u,H,rows,stats):
    """Ordered exponent profile floors, GPF-role height intervals and common
    power congruence. No ordered prime-tuple or cofactor-value enumeration."""
    B=(u+1)*A+d-1;P=bank(isqrt(B));out={a:[] for a in H}
    for a in H:
        h=d+a
        for row in rows[a]:
            p,e,L,U,z,b,tag=row
            if tag=='pure':out[a].append(row);continue
            lo=A*L+h;hi=A*U+h;s=R.next_eligible_floor(p,P,A);t=R.next_eligible_floor(p,P,A,2)
            roles=[];f=1
            while z*s**f<=hi:
                if R.root_possible(A,h,p,e,f,lo,hi,s,P,stats,'strict'):roles.append((f,))
                f+=1
            eligible=[v for v in P if v>p and A%v]
            # All distinct support except the largest is <= sqrt(hi). A final
            # unknown largest prime has lower bound beyond the complete bank.
            last=max(p,P[-1] if P else p)
            eligible.append(last+2 if last%2 else last+1)
            def rec(i,prod,es):
                if i>=len(eligible):return
                a0=eligible[i];f=1
                while prod*a0**f<=hi:
                    pp=prod*a0**f;ee=es+(f,)
                    if len(ee)>=2:
                        stats['ordered_profile_tests']+=1
                        gmin=max(a0,R.ceilroot(old.ceildiv(lo,z),sum(ee)))
                        gmax=R.root(hi//prod,f)
                        if gmin<=gmax:
                            k=max(v for v in range(1,min(ee)+1) if all(x%v==0 for x in ee))
                            if k!=1 and (h*pow(z,-1,A)%A) not in powers(A,k):stats['profile_power_residue_rejects']+=1
                            elif profile_possible(A,h,z,lo,hi,ee,eligible[:len(ee)],gmin,gmax,eligible[:-1],stats):roles.append(ee)
                        else:stats['profile_gpf_root_rejects']+=1
                    rec(i+1,pp,ee);f+=1
            if z*s*t<=hi:rec(0,z,())
            if roles:out[a].append(row);stats['profile_roles_retained']+=len(roles)
            else:stats['profile_rows_removed']+=1
    return out

def select(H,n,kind):
    n=min(n,len(H))
    if kind==0:return H[:n]
    if kind==1:return [H[i*len(H)//n] for i in range(n)]
    if kind==2:return H[(len(H)-n)//2:(len(H)-n)//2+n]
    return H[-n:]

def run_case(A,d,start,target,diam,max_band,profiles=False,fallback=False):
    stats=Counter();accepted=[];failed=[];K=start-1
    H=[a for a in range(A) if all((d+a)%p for p in head(A))];stats['head_offset_types']+=A
    if diam is not None:H=[a for a in H if a<=H[0]+diam]
    def cert(l,u):
        stats['macro_tests']+=1
        for n in sorted(set(min(len(H),v) for v in (12,24,48,96))):
            for kind in (0,1):
                S=select(H,n,kind);stats['subset_attempts']+=1;stats['selected_offset_types']+=len(S)
                HH,rows,_,_,_=R.make_rows(A,d,l,u,stats,'strict',offsets=S)
                if profiles:rows=profile_tighten(A,d,l,u,HH,rows,stats)
                proof=clock_proof(A,d,l,u,HH,rows,stats)
                if proof:
                    W=proof['witness'];return dict(l=l,u=u,rank_floor=1,witness_subsets=[W],diameter=max(W)-min(W),structural=proof,method='CLOCK_INTERVAL_HULL')
                if fallback:
                    k,ws=R.subset_deficiency(HH,rows,stats,limit=2500,max_slots=min(16,len(S)))
                    if k:return dict(l=l,u=u,rank_floor=k,witness_subsets=ws,diameter=min(max(W)-min(W) for W in ws),method='R4_PAIR_GRAPH_FALLBACK')
        return None
    def cover(l,u):
        nonlocal K
        if u-l+1<4:return False
        c=cert(l,u)
        if c:assert l==K+1;K=u;accepted.append(c);return True
        if u-l+1<8:failed.append([l,u]);return False
        m=(l+u)//2;return cover(l,m) and cover(m+1,u)
    l=start;u=min(target,l+min(max_band,7)-1)
    while l<=target:
        if not cover(l,u):break
        l=u+1;u=min(target,l+max_band-1)
    return dict(A=A,delta=d,start=start,K=K,lower_J=K+1 if start==1 else None,target=target,diameter_cap=diam,accepted=accepted,failed=failed,ops=dict(stats),profiles=profiles,fallback=fallback)

def main():
    p=argparse.ArgumentParser();p.add_argument('--cases',nargs='+',required=True);p.add_argument('--max-band',type=int,default=128);p.add_argument('--profiles',action='store_true');p.add_argument('--fallback',action='store_true');p.add_argument('--out',type=Path,required=True);a=p.parse_args();C=[]
    for s in a.cases:
        A,d,l,u,h=map(int,s.split(':'));r=run_case(A,d,l,u,h if h>=0 else None,a.max_band,a.profiles,a.fallback);C.append(r);print(A,d,l,r['K'],len(r['accepted']),max((x['diameter'] for x in r['accepted']),default=0),r['ops'].get('ray_projection_calls',0),flush=True)
    f=dict(schema='PG5_STRUCTURAL_SUBWAVE',cases=C,bank_and_cache_work=dict(WORK),destination_label_queries=0,frame_index_enumeration=0,cofactor_value_enumeration=0,settings=vars(a)|{'out':a.out.name});R.dump(a.out,f)
if __name__=='__main__':main()
