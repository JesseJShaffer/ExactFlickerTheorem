"""Physical-edge min-cut receiver adapted from sealed Phase A rerun."""
from collections import Counter,defaultdict,deque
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


