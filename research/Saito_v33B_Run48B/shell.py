"""Wide-shell block cofactor projection and centered physical-edge residual cut.
The macro branch uses range counts of prime residue classes, not widened one-pair cells.
The direct branch is separately charged; no strict sub-naive claim.
"""
from collections import Counter,defaultdict,deque
from bisect import bisect_left,bisect_right
from common import root,ceildiv,prod
from goldbach import head_residues
from flow import edge_cap_flow

def least(n,P):
    for p in P:
        if p*p>n:return n
        if n%p==0:return p
    return n # bank constructed through sqrt of every queried cofactor

def rough_support(L,U,head):
    S=set(range(L+(1-L%2),U+1,2));writes=0
    for p in head:
        if p==2:continue
        j=ceildiv(L,p);j+=1-j%2
        for u in range(j,U//p+1,2):S.discard(p*u);writes+=1
    return S,writes

def ranges(a,b,W,R):
    if a>b:return
    i,r0=divmod(a,W);j,r1=divmod(b,W)
    for k in range(i,j+1):
        lo=bisect_left(R,r0) if k==i else 0
        hi=bisect_right(R,r1) if k==j else len(R)
        for r in R[lo:hi]:yield k*W+r

def verify_macro_cap(declared,observed):
    # Zero is a cap, never a reason to skip the evaluator result.
    if observed>declared:raise ArithmeticError('macro cap violated')
    return observed

def project(N,P,wide):
    if wide:
        hm={100:5,1000:7,10000:11,100000:13}[N];L=N*N+1;U=N*N+2*N;head=P[:bisect_right(P,hm)]
    else:
        h=2*root(N);L=N*(N+1)-h;U=N*(N+1)+h;head=P[:bisect_left(P,2*h+2)]
    S,headwork=rough_support(L,U,head);q0=head[-1]+1
    if wide:mods=(17,19)
    else:
        p=P[bisect_left(P,max(3,len(S)//2))];q=P[bisect_left(P,max(p+1,len(S)))];mods=(p,q)
    raw={m:Counter() for m in mods};own={m:Counter() for m in mods};work=Counter();work['head_writes']=headwork
    qs=P[bisect_left(P,q0):bisect_right(P,root(U))]
    # Raw and disjoint owner source margins, no materialized destination union.
    # For wide: wheel carrier of cofactors; for centered: head clearance of x=q*u.
    W=prod(head) if wide else 0
    unitR=[r for r in range(W) if all(r%p for p in head)] if wide else []
    if wide:work['wheel_residue_tests']=W*len(head)
    def debit(q,u):
        n=q*u;work['fallback_product_tests']+=1
        if n not in S:return
        h=least(u,P);work['cofactor_lpf_queries']+=1
        for m in mods:
            raw[m][n%m]+=1
            if h>=q:own[m][n%m]+=1
        work['raw_incidences']+=1;work['owner_incidences']+=int(h>=q)
    # Genuine q blocks only in the high range. In centered shells head roughness
    # of a cofactor below q0^2 implies prime; use complete source prime ranges.
    high=N//2 if wide else 9*N//10
    i=bisect_left(qs,high)
    for q in qs[:i]:
        work['fallback_sources']+=1
        l=max(q,ceildiv(L,q));h=U//q
        if l%2==0:l+=1
        for u in range(l,h+1,2):debit(q,u)
    macro=[];step=16
    for start in range(i,len(qs),step):
        B=qs[start:start+step]
        if len(B)<2:
            for q in B:
                work['fallback_sources']+=1
                l=max(q,ceildiv(L,q));l+=1-l%2
                for u in range(l,U//q+1,2):debit(q,u)
            continue
        lo,hi=B[0],B[-1];ul=max(lo,ceildiv(L,hi));uh=U//lo
        # The hyperbola strip q*u in [L,U] is the quadratic strip
        # (q+u)^2-4U <= (q-u)^2 <= (q+u)^2-4L.
        by={m:defaultdict(list) for m in mods}
        for q in B:
            for m in mods:by[m][q%m].append(q)
        work['block_residue_index_inserts']+=len(B)*len(mods)
        if wide:us=ranges(ul,uh,W,unitR)
        elif uh<q0*q0:us=P[bisect_left(P,ul):bisect_right(P,uh)]
        else:
            # Explicit fallback, no mislabeled macro block.
            for q in B:
                work['fallback_sources']+=1
                l=max(q,ceildiv(L,q));l+=1-l%2
                for u in range(l,U//q+1,2):debit(q,u)
            continue
        nr=no=0
        for u in us:
            work['block_cofactor_slices']+=1
            ql=max(lo,ceildiv(L,u));qh=min(hi,U//u,u)
            if ql>qh:continue
            owner_hi=min(qh,least(u,P)) if wide else qh
            if wide:work['cofactor_lpf_queries']+=1
            n=bisect_right(B,qh)-bisect_left(B,ql);o=max(0,bisect_right(B,owner_hi)-bisect_left(B,ql))
            nr+=n;no+=o
            for m in mods:
                for r,rail in by[m].items():
                    lidx=bisect_left(rail,ql);n0=bisect_right(rail,qh)-lidx
                    o0=max(0,bisect_right(rail,owner_hi)-lidx)
                    raw[m][r*(u%m)%m]+=n0;own[m][r*(u%m)%m]+=o0
                    work['residue_interval_queries']+=3
        nr=verify_macro_cap(len(B)*(uh-ul+1),nr)
        work['raw_incidences']+=nr;work['owner_incidences']+=no
        macro.append({'q_min':lo,'q_max':hi,'prime_count':len(B),'cofactor_clip':[ul,uh],'raw':nr,'owner':no})
    p,q=mods;assert sum(raw[p].values())==sum(raw[q].values())==work['raw_incidences'];assert sum(own[p].values())==sum(own[q].values())==work['owner_incidences']
    # Exact source-owner margins drive leaf elimination. No label opening.
    graph={};edges={};adj=defaultdict(set)
    for x in S:
        a=(0,x%p);b=(1,x%q);edges[x]=(a,b);adj[a].add(x);adj[b].add(x)
    exact={v:own[mods[v[0]]][v[1]] for v in adj};upper={v:raw[mods[v[0]]][v[1]] for v in adj}
    queue=deque(sorted(v for v in adj if len(adj[v])<=1));remaining=set(S);resolved=0;removed=0;leaf_cert=[]
    while queue:
        v=queue.popleft();work['peel_queue_visits']+=1
        if len(adj[v])!=1:continue
        x=next(iter(adj[v]));a,b=edges[x];w=b if a==v else a;z=exact[v]
        assert z in (0,1);resolved+=z;removed+=1;leaf_cert.append((x,z));remaining.remove(x)
        for t in (v,w):
            adj[t].remove(x);exact[t]-=z;upper[t]-=z;assert 0<=exact[t]<=upper[t]
            if len(adj[t])==1:queue.append(t)
    # For wide shells, retain raw-only bound as a separate capacity control.
    # Owner projection gives exact first-owner upper margins (not destination labels).
    # Use exact owner cap on the left, raw on right; this is a degenerate valid cut,
    # not an additional nontrivial overlap credit beyond the owner partition.
    cp=Counter({v[1]:(exact[v] if wide else upper[v]) for v in adj if v[0]==0});cq=Counter({v[1]:upper[v] for v in adj if v[0]==1})
    # Cut solely on residual; actual marginal equality may strengthen, but do not need it for upper bound.
    cut=edge_cap_flow(remaining,p,q,cp,cq) if remaining else {'cap':0,'edge_count':0,'work_events':{},'cut_L':[],'cut_R':[]}
    work.update(cut['work_events']);cap=resolved+cut['cap'];assert work['owner_incidences']<=cap
    # components and cycle rank on address-labelled residual (parallel edges retained).
    vertices={v for x in remaining for v in edges[x]};seen=set();components=0
    for v in sorted(vertices):
        if v in seen:continue
        components+=1;stack=[v];seen.add(v)
        while stack:
            w=stack.pop()
            for x in adj[w]:
                for t in edges[x]:
                    if t not in seen:seen.add(t);stack.append(t)
    beta=len(remaining)+components-len(vertices);assert beta>=0
    return {'N':N,'kind':'wide' if wide else 'centered','window':[L,U],'head_max':head[-1],'R':len(S),'head_support':sorted(S),'mods':mods,'raw':work['raw_incidences'],'owned':work['owner_incidences'],'multiplicity':work['raw_incidences']-work['owner_incidences'],'resolved_composites':resolved,'peeled_edges':removed,'residual_edges':len(remaining),'residual_cycle_rank':beta,'residual_components':components,'residual_cut':cut,'leaf_certificate':leaf_cert,'cap':min(cap,work['raw_incidences'],len(S)),'floor':len(S)-min(cap,work['raw_incidences'],len(S)),'exact_owner_floor':len(S)-work['owner_incidences'],'macro_blocks':macro,'singleton_macro_populations':0,'work_events':dict(work),'active_primes':len(qs),'work_event_total':sum(work.values()),'target_label_queries':0,'strict_primitive_ops_certified':False,'cap_scope':'owner-pruned left margin, raw right margin' if wide else 'exact leaf statuses then raw residual margins'}

def audit(r,P):
    # Separate square-onset set reference, executed only after prospective receipt.
    S=set(r['head_support']);L,U=r['window'];own={};M=0
    for q in P:
        if q*q>U:break
        if q<=r['head_max']:continue
        first=max(q*q,ceildiv(L,q)*q)
        if first%2==0:first+=q
        for x in range(first,U+1,2*q):
            if x in S:own.setdefault(x,q);M+=1
    assert len(own)==r['owned'] and M==r['raw'] and r['floor']<=len(S)-len(own)
    for x,z in r['leaf_certificate']:assert z==int(x in own)
    return {'N':r['N'],'kind':r['kind'],'actual_primes':len(S)-len(own),'raw_incidences':M,'owners':len(own),'all_checks':True}
