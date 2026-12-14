"""Phase-conserved rerun. The strict arc gate and full-head finite source sweep
are different tasks. No destination primality queries in the producers.
"""
from collections import Counter, defaultdict, deque
from native48 import root, ceildiv, bisect_left, bisect_right, inverse_prime, windows, head_slots, graph_peel, factor_from_pairs, ipow


def clipped_source_pairs(L,U,R,P,lo,hi):
    # In the short-cell regime 2*q > U-L, the largest odd cofactor is the
    # only possible odd cofactor. Outside that guard retain the complete clip.
    pairs=set(); span=U-L
    i0=bisect_left(P,lo);i1=bisect_right(P,hi)
    # The entire source domain is short: no per-source guard or second division.
    if 2*lo>span:
        for k in range(i0,i1):
            q=P[k]
            u=(U//q-1)|1
            x=q*u
            if x>=L and x in R:pairs.add((q,u))
        n=i1-i0
        return pairs,{'source_visits':n,'unique_odd_clip_sources':n,'cofactor_visits':n}
    stats=Counter()
    for k in range(i0,i1):
        q=P[k];stats['source_visits']+=1
        u=(U//q-1)|1
        if u<q:continue
        if 2*q>span:
            stats['unique_odd_clip_sources']+=1
            x=q*u;stats['cofactor_visits']+=1
            if x>=L and x in R:pairs.add((q,u))
        else:
            stats['general_clip_sources']+=1
            for v in range(u,max(q,ceildiv(L,q))-1,-2):
                stats['cofactor_visits']+=1
                if q*v in R:pairs.add((q,v))
    return pairs,dict(stats)


def phase_margins(pairs,mods):
    # Raw factor-source incidences; NEVER call these exact owner populations.
    # Aggregate only residue counters; no physical composite union used here.
    margins={m:Counter() for m in mods}
    for q,u in sorted(pairs):
        for m in mods:
            margins[m][((q%m)*(u%m))%m]+=1
    return margins


def possible_support(R,margins):
    return {x for x in R if all(c[x%m]>0 for m,c in margins.items())}


def edge_cap_flow(S,p,q,cp,cq):
    # Integral capacitated bipartite matching. One unit-capacity edge per
    # physical address, including parallel residue pairs. No collapsed edges.
    # Dinic implementation; flow is an upper bound only once all source
    # incidence margins are known to dominate true marked first-owner counts.
    adj=defaultdict(list); E=[]; s=(-1,0);t=(2,0);ops=Counter()
    def edge(a,b,k):
        i=len(E);E.append([b,k]);E.append([a,0]);adj[a].append(i);adj[b].append(i+1);return i
    l=Counter(x%p for x in S);r=Counter(x%q for x in S)
    for a in sorted(l):edge(s,(0,a),min(l[a],cp[a]))
    for b in sorted(r):edge((1,b),t,min(r[b],cq[b]))
    physical={x:edge((0,x%p),(1,x%q),1) for x in sorted(S)}
    total=0
    while True:
        depth={s:0};queue=deque([s])
        while queue:
            a=queue.popleft()
            for i in adj[a]:
                ops['bfs_edge_visits']+=1
                b,c=E[i]
                if c and b not in depth:depth[b]=depth[a]+1;queue.append(b)
        if t not in depth:break
        cursor=defaultdict(int)
        def dfs(a,f):
            if a==t:return f
            while cursor[a]<len(adj[a]):
                i=adj[a][cursor[a]];b,c=E[i];ops['dfs_edge_visits']+=1
                if c and depth.get(b,-1)==depth[a]+1:
                    v=dfs(b,min(f,c))
                    if v:E[i][1]-=v;E[i^1][1]+=v;return v
                cursor[a]+=1
            return 0
        while True:
            v=dfs(s,len(S))
            if not v:break
            total+=v
    # Reachable min-cut: certificate of the UPPER bound, not just a feasible flow.
    reach=set(depth)
    cut=sum(min(l[a],cp[a]) for a in l if (0,a) not in reach)
    cut+=sum(1 for x in S if (0,x%p) in reach and (1,x%q) not in reach)
    cut+=sum(min(r[b],cq[b]) for b in r if (1,b) in reach)
    if cut!=total:raise ArithmeticError('flow/cut mismatch')
    return {'p':p,'q':q,'cap':cut,'flow':total,'cut_L':sorted(a for a in l if (0,a) in reach),'cut_R':sorted(b for b in r if (1,b) in reach),'edge_count':len(physical),'parallel_excess':len(physical)-len({(x%p,x%q) for x in S}),'work_events':dict(ops)}


def graph_bound(R,pairs,P,width):
    # Adaptive moduli depend ONLY on head support size and window width.
    # All selected moduli are strictly smaller than the physical width.
    mods=[23,29]
    for start in (max(31,len(R)//4),max(37,len(R)//2),max(31,len(R)),max(37,2*len(R))):
        i=bisect_left(P,start)
        while P[i] in mods:i+=1
        if P[i]<width:mods.append(P[i])
    margins=phase_margins(pairs,mods)
    S=possible_support(R,margins)
    # Fixed projection remains a separately measured control. Additional
    # pairs depend only on head-support geometry, never the destination labels.
    fixedS=possible_support(R,{m:margins[m] for m in mods[:2]})
    fixed=edge_cap_flow(fixedS,23,29,margins[23],margins[29])
    cuts=[]
    for i in range(2,len(mods)-1,2):
        p,q=mods[i:i+2];cuts.append(edge_cap_flow(S,p,q,margins[p],margins[q]))
    if not cuts:cuts.append(edge_cap_flow(S,23,29,margins[23],margins[29]))
    adaptive=min(cuts,key=lambda c:c['cap'])
    raw=len(pairs);cap=min(len(R),raw,len(S),fixed['cap'],adaptive['cap'])
    return {'mods':mods,'raw_pair_cap':raw,'zero_fiber_support':len(S),'fixed_cut':fixed,'adaptive_cut':adaptive,'all_adaptive_cuts':cuts,'cap':cap,'floor':len(R)-cap,'live_cap_producer':True,'margins':{str(m):sorted(c.items()) for m,c in margins.items()},'head_addresses':sorted(R),'admissible_addresses':sorted(S),'scope':'raw source margins are upper bounds; positive credit from clipped physical-edge min-cut, not LPF exact labels'}


def shell_rerun(N,P,override=None):
    L,U,q0=override if override else windows(N)
    odd,R,writes=head_slots(L,U,q0,P);hi=root(U)
    if q0*q0<=hi:raise ValueError('head-rough q not certified prime')
    pairs,stats=clipped_source_pairs(L,U,R,P,q0,hi)
    # Use the graph bound as the actual prospective floor. Do not form the
    # physical composite union to get this floor.
    cut=graph_bound(R,pairs,P,U-L+1)
    return {'N':N,'window':[L,U],'head_q0':q0,'q_curv':root(root(N*N*N))//2,'R':len(R),'head_pulse_visits':writes,'head_support':sorted(R),'source_pairs':sorted(pairs),'pair_count':len(pairs),'transport':stats,'graph_bound':cut,'floor':cut['floor'],'cap':cut['cap'],'strict_nonsingleton_floor':0,'strict_nonsingleton_scope':'complete source traversal, no claim of genuine non-singleton-only compression','zero_singleton_disguises':True}


def translated_slots(A,d,P):
    head=[p for p in P[:bisect_right(P,A)] if A%p==0]
    return [a for a in range(A) if all((a+d)%p for p in head)],head


def phase_band(A,d,U,P,j0,j1):
    """Exact time-axis Pven support. One bit = one frame index, never a
    destination primality label. The intersection is live on the final cap.
    Early stop means a SUBSET of slots suffices to exclude the entire band.
    """
    B=(j1+1)*A+d-1; n=j1-j0+1;full=(1<<n)-1
    if j0*A+d<2:raise ValueError('unit/birth guard')
    Q=[q for q in P[:bisect_right(P,root(B))] if A%q!=0]
    if P[-1]<root(B):raise ValueError('incomplete bank')
    pre=[]; ops=Counter()
    for q in Q:
        inv=inverse_prime(A,q)
        # A geometric progression of bits; generate once per source and band.
        count=(n-1)//q+1
        pattern=((1<<(q*count))-1)//((1<<q)-1)
        pre.append((q,inv,pattern,q*q));ops['source_phase_patterns']+=1
    candidate=full; trace=[]
    # Deterministic geometry-only slot ordering: alternate the ends.
    ordered=[];l=0;r=len(U)-1
    while l<=r:
        ordered.append(U[l]);l+=1
        if l<=r:ordered.append(U[r]);r-=1
    for a in ordered:
        covered=0;owner_count=0;total_inc=0;nonempty=0
        for q,inv,pattern,sq in pre:
            phase=(-(d+a)*inv-j0)%q
            onset=max(0,ceildiv(sq-d-a,A)-j0)
            if phase>=n or onset>=n:continue
            strike=(pattern<<phase)&full
            if onset:strike &= full ^ ((1<<onset)-1)
            # Ordered Pven difference, exact on the complete source bank.
            owned=strike & (full ^ covered)
            if owned:
                owner_count+=owned.bit_count();nonempty+=1;covered|=owned
            total_inc+=strike.bit_count();ops['owner_phase_events']+=1
            if covered==full:break
        if owner_count!=covered.bit_count():raise ArithmeticError('Pven partition')
        candidate &= covered
        trace.append({'slot':a,'owned_frame_count':owner_count,'processed_raw_frame_incidence':total_inc,'nonempty_owners':nonempty,'joint_remaining_frames':candidate.bit_count()})
        if not candidate:break
    if candidate and len(trace)!=len(U):raise ArithmeticError('incomplete joint carrier')
    first=j0+((candidate&-candidate).bit_length()-1) if candidate else None
    return {'j0':j0,'j1':j1,'B':B,'complete_source_horizon':root(B),'source_count':len(Q),'tested_slots':len(trace),'total_slots':len(U),'joint_candidate_count':candidate.bit_count(),'first_dead':first,'excluded':candidate==0,'trace':trace,'work_events':dict(ops)}


def constructive_cover(A,d,U,P):
    # Choose a source phase by maximum number of still-uncovered physical
    # offsets; one phase per prime. No target labels used. CRT gives a full
    # dead wave after square onsets. Upper is constructive, not optimal.
    left=set(U);r=0;m=1;onset=1;marks=[]
    for q in P:
        if A%q==0:continue
        rows=defaultdict(list);inv=inverse_prime(A,q)
        for a in sorted(left):rows[(-(d+a)*inv)%q].append(a)
        if not rows:break
        ph,slots=min(rows.items(),key=lambda kv:(-len(kv[1]),kv[0]))
        # coprime moduli by distinct prime sources, Fermat inverse valid.
        r+=m*((ph-r)*inverse_prime(m,q)%q);m*=q
        for a in slots:
            onset=max(onset,ceildiv(q*q-d-a,A));left.remove(a)
        marks.append({'q':q,'phase':ph,'slots':slots})
        if not left:break
    if left:raise ValueError('cover source horizon too short')
    j=r+m*max(0,ceildiv(onset-r,m))
    if j<1:j+=m
    if any((j*A+d+a)%row['q'] or j*A+d+a<row['q']*row['q'] for row in marks for a in row['slots']):raise ArithmeticError('CRT cover')
    return {'index':j,'modulus':m,'onset':onset,'source_count':len(marks),'marks':marks,'no_target_labels':True}


def firstwave_rerun(A,d,P,physical_limit):
    U,head=translated_slots(A,d,P);H=len(U);s=0;Qstar=0
    for q in P:
        if A%q==0:continue
        s+=max(Counter((d+a)%q for a in U).values());
        if s>=H:Qstar=q;break
    if not Qstar:raise ValueError('missing additive horizon')
    La=max(1,ceildiv(Qstar*Qstar+1-d,A)-1)
    # Certify entire prefix from additive horizon; no artificial cap on q.
    # The finite physical cutoff is explicit and is NOT a uniform bound.
    jmax=(physical_limit+1-d)//A-1
    if jmax<La:raise ValueError('no testable band')
    j=La;bands=[];first=None
    while j<=jmax:
        end=min(j+4095,jmax)
        b=phase_band(A,d,U,P,j,end);bands.append(b)
        if b['first_dead'] is not None:
            first=b['first_dead'];break
        j=end+1
    lower=first if first is not None else jmax+1
    cover=constructive_cover(A,d,U,P)
    upper=first if first is not None else cover['index']
    if not La<=lower<=upper:raise ArithmeticError('bracket')
    return {'A':A,'delta':d,'head_sources':head,'head_slots':H,'Qstar':Qstar,'L_add':La,'L_coupled':lower,'first_dead_in_horizon':first,'U_constructive':cover['index'],'U_numeric':upper,'upper_cover':cover,'prefix_horizon':jmax,'complete_through_physical':(jmax+1)*A+d-1,'bands':bands,'finite_frame_bitsets':True,'target_label_queries':0,'bracket_ordered':True}
