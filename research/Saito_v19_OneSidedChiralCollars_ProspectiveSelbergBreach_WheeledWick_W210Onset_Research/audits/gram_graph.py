"""Geometry-only horizon audit. Enumerating support never queries its missing entries."""
from collections import deque
from itertools import combinations
from math import gcd,isqrt,lcm
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[1]
def chordal(nbr):
    earlier=set();rank={};ordering=[]
    for i in range(len(nbr)):
        u=max(set(nbr)-earlier,key=lambda v:(len(nbr[v]&earlier),v))
        adj=nbr[u]&earlier
        if adj:
            last=max(adj,key=rank.get)
            if not adj-{last}<=nbr[last]:return False,ordering
        earlier.add(u);rank[u]=i;ordering.append(u)
    return True,list(reversed(ordering))
def chordless(nbr):
    for u in nbr:
        for a,b in combinations(sorted(nbr[u]),2):
            if b in nbr[a]:continue
            allowed=set(nbr)-nbr[u]-{u}|{a,b};queue=deque([a]);parents={a:None}
            while queue:
                v=queue.popleft()
                if v==b:
                    path=[]
                    while v is not None:path.append(v);v=parents[v]
                    cycle=[u]+list(reversed(path));k=len(cycle)
                    assert k>=4 and all((cycle[j]in nbr[cycle[i]])==(j-i in (1,k-1)) for i in range(k) for j in range(i+1,k))
                    return cycle
                for t in sorted(nbr[v]&allowed):
                    if t not in parents:parents[t]=v;queue.append(t)
    raise AssertionError('no induced cycle')
def run():
    rows=[];example=None
    for n in (128,256,512,1024,2048,4096,8192,16384,32768):
        for b in (1,2,6,30):
            basis=[x for x in range(1,isqrt(2*n//b)+1) if gcd(x,b)==1 and all(x%(p*p) for p in range(2,isqrt(x)+1))]
            for m in sorted({4}|({8} if n>=256 else set())|({12} if b%6==0 else set())):
                for r in range(m):
                    if gcd(r,gcd(b,m))>1:continue
                    es=sorted({x//gcd(x,m) for x in basis if r%gcd(x,m)==0})
                    nbr={x:{y for y in es if x!=y and lcm(b*lcm(x,y),m)<=2*n} for x in es}
                    good,order=chordal(nbr);count=sum(map(len,nbr.values()))//2
                    if good:
                        # Test the perfect elimination ordering directly.
                        later=set(nbr)
                        for x in order:
                            later.remove(x);assert all(v in nbr[u] for u,v in combinations(nbr[x]&later,2))
                    elif example is None:example=dict(N=n,b=b,M=m,r=r,induced_cycle=chordless(nbr))
                    rows.append([n,b,m,r,len(es),count,len(es)*(len(es)-1)//2-count,good])
    assert example and example['N']==2048
    # Unit Gram vectors with three inner products +1 would all coincide.
    # A fourth inner product -1 contradicts that equality. Every proper
    # supported subclique of this induced four-cycle contains at most one edge.
    assert len(example['induced_cycle'])==4
    example['synthetic_edge_inner_products']=[1,1,1,-1]
    example['diagonal']=1
    example['other_specified_off_diagonals']=0
    example['scope']='Generic partial-matrix counterexample on the actual support graph. It is not a claim about the signs of the physical covariance.'
    return dict(evidence_class='CERTIFIED_FINITE',columns=['N','b','M','r','distinct_features','supported_pairs','omitted_pairs','chordal'],rows=rows,
        first_induced_cycle=example,meaning='All supported rank-one tests enforce PSD on fully observable principal blocks. In a nonchordal graph those local tests alone are insufficient in general to guarantee a simultaneous PSD completion.')
if __name__=='__main__':print(json.dumps(run(),sort_keys=True,separators=(',',':')))
