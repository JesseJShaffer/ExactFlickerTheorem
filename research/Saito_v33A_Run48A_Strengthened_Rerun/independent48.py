"""Standalone independent set reconstruction. No imports of native48 or meter48.
Only the serialized prospective receipt is consumed.
"""
import json
from pathlib import Path
from collections import defaultdict,Counter
from bisect import bisect_left,bisect_right
from math import isqrt

def independent_bank(limit):
    top=isqrt(limit);base=[]
    for n in range(2,top+1):
        if all(n%p for p in base if p*p<=n):base.append(n)
    P=[2] if limit>=2 else []
    # Segment set differences from dynamically born square-onset sources.
    for l in range(3,limit+1,100000):
        h=min(limit,l+99999); S=set(range(l|1,h+1,2))
        for p in base:
            if p==2:continue
            if p*p>h:break
            m=max(p,(l+p-1)//p);m+=1-m%2
            S.difference_update(range(p*m,h+1,2*p))
        P.extend(sorted(S))
    return P

def graph_reference(S,p,q):
    # Iterated simultaneous edge deletion; independent of producer queue.
    edges={x:((0,x%p),(1,x%q)) for x in S};allv=set(v for pair in edges.values() for v in pair)
    unseen=set(allv);k=0;adj=defaultdict(set)
    for a,b in edges.values():adj[a].add(b);adj[b].add(a)
    while unseen:
        k+=1;front={next(iter(unseen))}
        while front:
            unseen.difference_update(front);front=set().union(*(adj[a] for a in front))&unseen
    core=set(S)
    while core:
        deg=Counter(v for x in core for v in edges[x]);remove={x for x in core if any(deg[v]==1 for v in edges[x])}
        if not remove:break
        core.difference_update(remove)
    return (len(S),len(allv),k,len(S)+k-len(allv),len(S)-len(core),len(core),len({v for x in core for v in edges[x]}),len(S)-len(set(edges.values())))

def ref_factor(n,P):
    result=[];r=n
    for p in P:
        if p*p>r:break
        e=0
        while r%p==0:r//=p;e+=1
        if e:result.append((p,e))
    if r>1:result.append((r,1))
    return result

def ref_shell(row,P):
    L,U=row['window'];q0=row['head_q0'];R=set(range(L|1,U+1,2));pairs=set();errors=[]
    for p in P:
        if p>=q0:break
        if p==2:continue
        m=max(p,(L+p-1)//p);m+=1-m%2
        R.difference_update(range(p*m,U+1,2*p))
    # Independently reconstruct proper source strikes, not factor-strip arcs.
    for q in P[bisect_left(P,q0):bisect_right(P,isqrt(U))]:
        m=max(q,(L+q-1)//q);m+=1-m%2
        for x in range(q*m,U+1,2*q):
            if x in R:pairs.add((q,x//q))
    physical={q*u for q,u in pairs};sub={q*u for q,u in pairs if q<row['q_curv']};counts=Counter()
    factors=defaultdict(set)
    for q,u in pairs:factors[q*u].add(q)
    for x in physical:
        # Every small prime factor is present in the independent proper source
        # union, hence the remaining quotient is prime or one.
        residual=x;f=[]
        for q in sorted(factors[x]):
            e=0
            while residual%q==0:residual//=q;e+=1
            if e:f.append((q,e))
        if residual>1:f.append((residual,1))
        k=sum(e for p,e in f)
        tag='SQ-A' if k==2 and len(f)==1 else 'P2' if k==2 else 'C-A' if len(f)==1 else 'P-SQ' if len(f)==2 else 'P3'
        counts[tag]+=1
    for name,ok in {'head_support':R==set(row['head_support']),'pairs':pairs==set(tuple(x) for x in row['source_pairs']),'species':dict(counts)==row['species'],'floor':len(R)-len(physical)==row['floor'],'sub_curvature':len(sub)==row['sub_curv_mass'],'carrier_count':len(R)==row['R']}.items():
        if not ok:errors.append(name)
    for k,S in [('graph_full',R),('graph_subcurv',sub)]:
        g=row[k];expected=graph_reference(S,g['p'],g['q']);got=tuple(g[t] for t in ('edges','vertices','components','beta1','peeled_edges','core_edges','core_vertices','parallel_edge_excess'))
        if got!=expected:errors.append(k)
    return {'N':row['N'],'window':row['window'],'R':len(R),'PA':len(R)-len(physical),'pairs':len(pairs),'errors':errors}

def phase_reference(A,d,U,q):
    # Additive maximum over address residues (phase permutation is bijective).
    return max(Counter((d+a)%q for a in U).values(),default=0)

def ref_incidence(row,P,limit):
    A=row['A'];d=row['delta'];head=[p for p in P if p<=A and A%p==0];U={a for a in range(A) if all((d+a)%p for p in head)};H=len(U);errors=[]
    s=0;Qstar=0
    for q in P:
        if A%q==0:continue
        s+=phase_reference(A,d,U,q)
        if s>=H:Qstar=q;break
    if Qstar!=row['Qstar'] or max(1,(Qstar*Qstar+1-d+A-1)//A-1)!=row['L_add']:errors.append('additive')
    jmax=(limit+1-d)//A-1;last=row['L_coupled']-1
    # Primes on the independent complete prefix bank, grouped by actual wave.
    occupied=Counter((p-d)//A for p in P if p>=A+d and p< (jmax+1)*A+d)
    first=next((j for j in range(1,jmax+1) if occupied[j]==0),None)
    if any(occupied[j]==0 for j in range(1,last+1)):errors.append('coupled_lower')
    # Audit each accepted band against true owner occupancy.  This checks
    # soundness, not equality of the deliberately relaxed pair+Hall optimum.
    band_checks=0
    for b in row['bands']:
        mx=max(H-occupied[j] for j in range(b['j0'],b['j1']+1));band_checks+=1
        if mx>b['coupled_cap']:errors.append('band_underbound')
    upper=row['constructive_upper'];base=1
    for a,q in row['base_source_rows']:
        x=base*A+d+a;f=ref_factor(x,P)
        if not f or f[0][0]!=q or (upper*A+d+a)%q or upper*A+d+a<q*q:errors.append('replay_witness')
    if set(a for a,q in row['base_source_rows'])!=U:errors.append('replay_coverage')
    if first is not None and not row['L_coupled']<=first<=upper:errors.append('bracket')
    return {'A':A,'delta':d,'first_dead_within_bank':first,'complete_through_index':jmax,'prefix_live_checked':last,'band_checks':band_checks,'errors':errors}

def controls(P):
    # Independent exact finite controls, retaining source labels.
    ch=3889*2797273;trip=2297*2311*2393;N=112707
    pair=lambda x:{(d,x//d) for d in range(2,isqrt(x)+1) if x%d==0}
    U0={a for a in range(30) if all(a%p for p in (2,3,5))};U8={a for a in range(30) if all((8+a)%p for p in (2,3,5))}
    c0=phase_reference(30,0,U0,13);c8=phase_reference(30,8,U8,13)
    checks={'challenger':ch==10878594697 and divmod(ch,840)==(12950707,817) and ref_factor(ch,P)==[(3889,1),(2797273,1)],'triprime':N*N<trip<=N*N+2*N and ref_factor(trip,P)==[(2297,1),(2311,1),(2393,1)],'385':19*19<385<=19*19+38 and ref_factor(385,P)==[(5,1),(7,1),(11,1)],'PF02':60%3==0 and 29%3 and 31%3,'phase':c0==1 and c8==2 and ref_factor(221,P)[0][0]==13 and ref_factor(247,P)[0][0]==13,'mean_guard':53 in P and 59 in P and all(p not in P for p in (55,57)) and 53//4+1==59//4,'parallel_1_22':graph_reference({1,22},3,7)[3]==1,'parallel_5_47':graph_reference({5,47},3,7)[3]==1,'g8_cancel':len(pair(175))==len(pair(245))==2 and 175%4==3 and 245%4==1,'g8_equal_grade':len(pair(245))==len(pair(325))==2 and 245%4==325%4==1,'g8_pole':len(pair(385))-len(pair(475))==1 and 385%4==1 and 475%4==3}
    return {k:bool(v) for k,v in checks.items()}

def run(data):
    limit=data['source_bank']['limit'];P=independent_bank(limit)
    sh=[ref_shell(r,P) for r in data['shell_rows']]+[ref_shell(data['zone3'],P)]
    fi=[ref_incidence(r,P,limit) for r in data['firstwave_rows']]
    cs=controls(P);cosmic=[]
    for row in data['cosmic_rows']:
        N=row['N'];B=isqrt(N);q=isqrt(isqrt(N*N*N))//2
        fail=B!=row['B'] or q!=row['q_curv'] or N<2*B
        for p in P[:bisect_right(P,97)]:
            e=0;v=p
            while v<=B:e+=1;v*=p
            f=0;k=N
            while k:k//=p;f+=k
            if f<e+1 or (p==2 and e<2):fail=True
        cosmic.append({'N':N,'passed':not fail})
    discrepancies=sum(len(r['errors']) for r in sh+fi)+sum(not x for x in cs.values())+sum(not x['passed'] for x in cosmic)+int(len(P)!=data['source_bank']['prime_count'])
    return {'independent_source_count':len(P),'shells':sh,'firstwave':fi,'controls':cs,'cosmic':cosmic,'discrepancies':discrepancies,'scope':'Independent physical source-set reconstruction, exact graph peeling and first-wave prefix verification. Relaxed pair/Hall caps checked for soundness, not claimed equal to the true optimum.'}

if __name__=='__main__':
    p=Path(__file__).with_name('TRACK1_PROSPECTIVE.json');data=json.loads(p.read_text());out=run(data)
    Path(__file__).with_name('INDEPENDENT_SET_RECONSTRUCTION.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
