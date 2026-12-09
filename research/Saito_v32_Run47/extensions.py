"""Additional source-local credits, historical post-open graph reconstruction.
No destination labels used in the forecast credit or symbolic core graph.
"""
import collections, itertools
from replay import power,root,prod,bank,fact,mask,ceildiv,crt,count_ap,invtable,invmod,head_count

def build_lower_rows(E,a,b,head,ps,cuts,lower_min=0):
    """Exact first-owner cofactor supports, not destination-indexed.
    Counts at each opposite cutoff; report attempted source masks, not energy.
    """
    tables={p:invtable(p) for p in ps if p<=max(cuts) and p<2000}
    rows=[];ops=collections.Counter()
    for q in ps:
        if q<=head[-1] or q<=lower_min:continue
        if q*q>b:break
        l=max(q,ceildiv(a,q));h=b//q
        if l>h:continue
        base=(1<<(h-l+1))-1
        for p in head:
            i=tables[p][q%p]
            base &= ~mask(l,h,p,0);base &= ~mask(l,h,p,E*i%p);ops['head']+=2
            if not base:break
        if not base:continue
        lim=min(q-1,root(b//q))
        for p in ps:
            if p<=head[-1]:continue
            if p>lim:break
            base &= ~mask(l,h,p,0);ops['earlier']+=1
            if not base:break
        if not base:continue
        n=base.bit_count();cur=base;counts=[];checks=[];idx=0;attempts=0;proxy=0;proxies=[];hits=[]
        for p in ps:
            if p<=head[-1]:continue
            while idx<len(cuts) and p>cuts[idx]:
                counts.append(cur.bit_count());checks.append(attempts);proxies.append(proxy);idx+=1
            if idx==len(cuts):break
            if cur:
                top=min(h,(E-p*p)//q)
                if top>=l:
                    before=cur.bit_count()
                    if p==q:
                        if E%p==0:cur &= ~((1<<(top-l+1))-1)
                    else:
                        i=tables[p][q%p] if p in tables else invmod(q,p)
                        cur &= ~mask(l,h,p,E*i%p,clip_b=top)
                    attempts+=1;proxy+=h-l+1;ops['opposite']+=1
                    diff=before-cur.bit_count()
                    if diff:hits.append((p,diff))
        while len(counts)<len(cuts):counts.append(cur.bit_count());checks.append(attempts);proxies.append(proxy)
        rows.append({'q':q,'count':n,'width':h-l+1,'counts':counts,'checks':checks,'width_weighted_proxy':proxies,'opposite_first_owner_credit':hits})
    return rows,dict(ops)

def greedy(rows,base_index,goal,metric='checks'):
    """Greedy disjoint row cap reductions; search work is charged separately."""
    ix=[base_index]*len(rows);gain=0;cost=0;rounds=0
    while gain<goal:
        best=None
        for i,row in enumerate(rows):
            old=ix[i]
            for j in range(old+1,len(row['counts'])):
                d=row['counts'][old]-row['counts'][j];w=row[metric][j]-row[metric][old]
                if not d:continue
                if best is None or d*max(best[0],1)>best[1]*max(w,1):best=(w,d,i,j)
        if best is None:break
        w,d,i,j=best;ix[i]=j;gain+=d;cost+=w;rounds+=1
    return {'gain':gain,'incremental_cost':cost,'rounds':rounds,'selected_indices':ix,'goal':goal,'reached':gain>=goal}

def live_credit(data,head,ps):
    E=data['E'];a,b=data['clip'];base=max(data['cuts']);cL=cU=base
    cuts=sorted(set([cU,137,173,251,499,769,997,1999,4999,root(E-a)])); cuts=[c for c in cuts if c>=cU]
    rows,ops=build_lower_rows(E,a,b,head,ps,cuts,lower_min=cL)
    g=next(g for g in data['grid'] if g['cL']==cL and g['cU']==cU)
    assert sum(r['counts'][0] for r in rows)==g['L_tail']
    credit=[sum(r['counts'][0]-r['counts'][j] for r in rows) for j in range(len(cuts))]
    result=[]
    for j,d in enumerate(cuts):
        result.append({'d':d,'credit':credit[j],'floor':g['floor']+credit[j],'additional_source_checks':sum(r['checks'][j]-r['checks'][0] for r in rows),'width_weighted_proxy':sum(r['width_weighted_proxy'][j]-r['width_weighted_proxy'][0] for r in rows)})
    # Structural graph: unique first owner per side. At most two vertices per physical address.
    # Select only finite d <= horizon. Full d is exact but enumerates source horizon, not asymptotic.
    goal=max(0,credit[-1]//2)
    sel=greedy(rows,0,goal)
    selected=sum(r['checks'][j]-r['checks'][0] for r,j in zip(rows,sel['selected_indices']))
    assert selected==sel['incremental_cost']
    return {'E':E,'base':g,'extensions':result,'row_local':sel,'discovery_source_checks':sum(r['checks'][-1]-r['checks'][0] for r in rows),'ops':ops,'rows':rows,'graph':'marked first-owner bipartite; local support <=2, not merged raw-prime cycle test','target_label_queries':0}

def historical_anchor(ps):
    E=4194306;M=E//2;head=[2];cuts=[2,59,97,137,173,251,499,661,997]
    rows,ops=build_lower_rows(E,3,M-1,head,ps,cuts)
    caps=[sum(r['counts'][j] for r in rows) for j in range(len(cuts))]
    # Archive supply is a known input, not a newly produced prime lower bound.
    supply=140336; idx=cuts.index(661)
    assert caps[idx]==140269,(caps,len(rows))
    base=sum(r['counts'][0] for r in rows)
    target=base-supply+49
    alloc=greedy(rows,0,target)
    return {'E':E,'M':M,'archive_supply':supply,'caps':list(zip(cuts,caps)),'rows':len(rows),'uniform_661_floor':supply-caps[idx],'uniform_661_checks':sum(r['checks'][idx] for r in rows),'greedy':alloc,'greedy_floor':supply-base+alloc['gain'],'discovery_checks':sum(r['checks'][-1] for r in rows),'ops':ops,'scope':'historical known supply, not independent prime supply proof'}

def face_count(face,E,a,b,head,tables):
    """Exact marked source intersection from clipped CRT, head clearance on quotient coordinate."""
    r,d=0,1; req={}
    for arm,p in face:
        if arm==0:a=max(a,p*p);v=0
        else:b=min(b,E-p*p);v=E%p
        if p in req and req[p]!=v:return 0
        req[p]=v
    if a>b:return 0
    for p,v in sorted(req.items()):r,d=crt(r,d,v,p)
    l=ceildiv(a-r,d);h=(b-r)//d
    if l>h:return 0
    z=(1<<(h-l+1))-1
    for p in head:
        di=tables[p][d%p]
        z &= ~mask(l,h,p,-r*di%p);z &= ~mask(l,h,p,(E-r)*di%p)
        if not z:return 0
    return z.bit_count()

def marked_birth(marked,E,a,b,q0):
    """Necessary per-arm birth and mod24 rail condition. No mask opening."""
    by=[sorted({p for arm,p in marked if arm==s}) for s in [0,1]]
    for rail in [1,5,7,11,13,17,19,23]:
        other=(E-rail)%24
        if other not in [1,5,7,11,13,17,19,23]:continue
        births=[]
        for qs,z in zip(by,[rail,other]):
            if not qs:births.append(2);continue
            d=prod(qs);hh=max(p*p for p in qs);mrail=z*d%24
            if d>=hh and mrail==1:births.append(d);continue
            m=max(q0,ceildiv(hh,d));m+= (mrail-m)%24;births.append(d*m)
        lo=max(a,births[0]);hi=min(b,E-births[1]);
        if count_ap(lo,hi,24,rail):return True
    return False

def merged_feasible(path,E,a,b,q0):
    # At most 2^len(path) assignments, prune as soon as a marked prefix is impossible.
    def go(i,marks):
        if not marked_birth(marks,E,a,b,q0):return False
        if i==len(path):return True
        return go(i+1,marks+[(0,path[i])]) or go(i+1,marks+[(1,path[i])])
    return go(0,[])

def find(parent,a):
    while parent[a]!=a:
        parent[a]=parent[parent[a]];a=parent[a]
    return a

def forest(nodes,edges):
    parent={p:p for p in nodes};adj={p:[] for p in nodes};chosen=[];rest=[]
    for w,p,q in sorted(edges,key=lambda e:(-e[0],e[1],e[2])):
        x,y=find(parent,p),find(parent,q)
        if x!=y:parent[x]=y;chosen.append((w,p,q));adj[p].append(q);adj[q].append(p)
        else:rest.append((w,p,q))
    return chosen,rest,adj

def path_tree(adj,p,q):
    stack=[(p,0,[p])]
    while stack:
        u,prev,path=stack.pop()
        if u==q:return path
        for v in adj[u]:
            if v!=prev:stack.append((v,u,path+[v]))
    return []

def raw_graph_symbolic(data,head,ps):
    E=data['E'];a,b=data['clip'];q0=next(p for p in ps if p>head[-1]);cut=max(data['cuts']);tables={p:invtable(p) for p in head}
    # Core edges are restricted to the requested cutoff. All raw singles up to complete horizon are debited.
    nodes=[];full_singles=0;core_singles=0;single_ct=0
    for p in ps:
        if p<q0:continue
        if p*p>E-a:break
        assert E%p!=0 # true in these two targets; generic merged overlap requires correction.
        w=sum(face_count([(s,p)],E,a,b,head,tables) for s in (0,1));full_singles+=w;single_ct+=1
        if w and p<=cut:nodes.append(p);core_singles+=w
    edges=[];pair_ct=0
    for p,q in itertools.combinations(nodes,2):
        w=sum(face_count([(i,p),(j,q)],E,a,b,head,tables) for i,j in itertools.product((0,1),repeat=2));pair_ct+=1
        if w:edges.append((w,p,q))
    chosen,rest,adj=forest(nodes,edges);fc=sum(w for w,_,_ in chosen);used=set();accepted=[];tested=0
    # Cactus restriction: chord admitted only if its unique tree path contains no earlier cycle edge.
    # Hence every existing simple path is that tree path; no unverified longer cycles.
    for w,p,q in rest:
        path=path_tree(adj,p,q);pe={tuple(sorted((x,y))) for x,y in zip(path,path[1:])}
        if pe&used:continue
        tested+=1
        if not merged_feasible(path,E,a,b,q0):accepted.append((w,p,q,path));used|=pe
    credit=sum(w for w,_,_,_ in accepted)
    return {'E':E,'core_cut':cut,'nodes':len(nodes),'full_source_singles':full_singles,'core_singles':core_singles,'single_source_count':single_ct,'pair_counts':pair_ct,'forest_credit':fc,'forest_floor':data['R']-full_singles+fc,'symbolic_extra_edges':len(accepted),'symbolic_credit':credit,'symbolic_floor':data['R']-full_singles+fc+credit,'tested_unique_paths':tested,'accepted':accepted,'forest':chosen,'rest':rest,'scope':'core-edge cactus; debit all raw source singles. No full raw graph claim. Symbolic birth/rail only, source-local CRT counts; no global mask.'}

def post_faces(E,a,b,headmax,ps,core=None):
    head=[p for p in ps if p<=headmax];q0=next(p for p in ps if p>headmax)
    marks={};merged={};supports=[];mom=collections.Counter();faces=collections.Counter();ref=0
    for x in range(a,b+1):
        if any(x%p==0 or (E-x)%p==0 for p in head):continue
        i=len(supports);marked=[]
        for arm,n in [(0,x),(1,E-x)]:
            f=fact(n,ps)
            for p in f:
                if p*p<=n:marked.append((arm,p));marks.setdefault((arm,p),set()).add(i)
        H=sorted({p for _,p in marked});supports.append(H)
        if not H:ref+=1
        for p in H:merged.setdefault(p,set()).add(i)
        for k in range(1,len(marked)+1):
            for face in itertools.combinations(sorted(marked),k):
                faces[face]+=1;mom[k]+=1
                assert marked_birth(face,E,a,b,q0)
    R=len(supports);fcounts=collections.Counter(map(len,faces));assert R+sum((-1 if k%2 else 1)*v for k,v in mom.items())==ref
    if core is not None:
        # Same core candidate edges as symbolic forecast. Compare graph credits, not floor over a reduced universe.
        chosen=core['forest'];rest=core['rest'];sum_single=core['full_source_singles'];assert sum_single==sum(map(len,merged.values()))
    else:
        ed=collections.Counter()
        for H in supports:
            for p,q in itertools.combinations(H,2):ed[p,q]+=1
        chosen,rest,_=forest(sorted(merged),[(w,p,q) for (p,q),w in ed.items()]);sum_single=sum(map(len,merged.values()))
    parents=[{p:p for p in H} for H in supports]
    def admit(p,q):
        common=merged[p]&merged[q]
        if any(find(parents[i],p)==find(parents[i],q) for i in common):return False
        for i in common:parents[i][find(parents[i],p)]=find(parents[i],q)
        return True
    for w,p,q in chosen:
        assert w==len(merged[p]&merged[q]) and admit(p,q)
    fc=sum(w for w,_,_ in chosen);ec=0;en=0
    for w,p,q in rest:
        assert w==len(merged[p]&merged[q])
        if admit(p,q):ec+=w;en+=1
    ff=R-sum_single+fc;lf=ff+ec;assert lf<=ref
    if core is not None:assert core['symbolic_floor']<=lf
    return {'E':E,'clip':[a,b],'head':headmax,'R':R,'PA_PA':ref,'marked_labels':len(marks),'faces':dict(fcounts),'moments':dict(mom),'forest_floor':ff,'local_floor':lf,'extra_edges':en,'extra_credit':ec,'addresswise_union_find_verified':True,'raw_merged_distinct_from_marked':True}
