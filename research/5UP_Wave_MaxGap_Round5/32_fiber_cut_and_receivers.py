#!/usr/bin/env python3
"""PG5 frame-invariant physical cuts and exact live-subwave receiver."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
from collections import Counter,defaultdict,deque
from math import isqrt
import json,hashlib,argparse
D=Path(__file__).resolve().parent
sp=spec_from_file_location('pg5',D/'31_structural_subwave.py');P=module_from_spec(sp);sp.loader.exec_module(P)
R=P.R

def cut(A,d,l,u,m,n):
    assert A%m==A%n==0 and m>1 and n>1
    stats=Counter();H=[a for a in range(A) if all((d+a)%q for q in P.head(A))]
    L=defaultdict(list);V=defaultdict(list)
    for a in H:L[(d+a)%m].append(a);V[(d+a)%n].append(a)
    def caps(F):
        out={};proofs={}
        for r,S in sorted(F.items()):
            remaining=list(S);W=[]
            # Predetermined group sizes/offset ordering; no destination labels.
            for _ in range(2):
                if not remaining:break
                ok=None
                for k in sorted(set(min(len(remaining),t) for t in [12,24,48])):
                    h=remaining[:k];HH,rows,_,_,_=R.make_rows(A,d,l,u,stats,'strict',offsets=h)
                    ok=P.clock_proof(A,d,l,u,HH,rows,stats)
                    if ok:break
                if not ok:break
                W.append(ok);remaining=[a for a in remaining if a not in set(ok['witness'])]
            out[r]=len(S)-len(W);proofs[r]=W
        return out,proofs
    cL,wL=caps(L);cR,wR=caps(V)
    # Unit capacity of each physical offset, retaining parallel edge multiplicities.
    e=Counter(((d+a)%m,(d+a)%n) for a in H)
    src=('source',0);sink=('sink',0);G=defaultdict(dict)
    def edge(a,b,c):G[a][b]=c;G[b].setdefault(a,0)
    for r,c in cL.items():edge(src,('L',r),c)
    for s,c in cR.items():edge(('R',s),sink,c)
    for (r,s),c in e.items():edge(('L',r),('R',s),c)
    flow=0
    while True:
        prev={src:None};Q=deque([src])
        while Q and sink not in prev:
            x=Q.popleft()
            for y,c in G[x].items():
                stats['cut_residual_edge_visits']+=1
                if c>0 and y not in prev:prev[y]=x;Q.append(y)
        if sink not in prev:break
        b=sink;path=[]
        while b!=src:a=prev[b];path.append((a,b));b=a
        k=min(G[a][b] for a,b in path);flow+=k;stats['cut_augmentations']+=1
        for a,b in path:G[a][b]-=k;G[b][a]+=k
    LL={r for r in L if ('L',r) in prev};RR={s for s in V if ('R',s) in prev}
    ca=sum(cL[r] for r in L if r not in LL);cb=sum(cR[s] for s in RR);cross=sum(1 for a in H if (d+a)%m in LL and (d+a)%n not in RR)
    bound=ca+cb+cross;assert bound==flow
    return dict(A=A,delta=d,l=l,u=u,left_mod=m,right_mod=n,head_slots=len(H),left_caps=cL,right_caps=cR,left_witnesses=wL,right_witnesses=wR,left_total_cap=sum(cL.values()),right_total_cap=sum(cR.values()),cut_L=sorted(LL),cut_R=sorted(RR),cut_terms=[ca,cb,cross],cut_cap=bound,rank_floor=len(H)-bound,ops=dict(stats))

def ceil_sqrt(n):
    t=isqrt(max(0,n));return t+int(t*t<n)
def shell_intervals(paths):
    all_rows=[];Q={};certs=[]
    for p in paths:
        f=json.loads(p.read_text())
        for c in f['cases']:
            A,d=c['A'],c['delta']
            # Square residues are modular types, not physical shell traversal.
            if A not in Q:Q[A]=sorted({a*a%A for a in range(A)})
            for b in c['accepted']:
                for W in b['witness_subsets']:
                    a,z=min(W),max(W);Ds=max(1+(d+a-r-1)%A for r in Q[A]);span=z-a
                    low=max(2,(Ds+span+1)//2,ceil_sqrt(A*(b['l']-1)+d+a));hi=isqrt(max(0,A*b['u']+d+a-1))
                    x=dict(A=A,delta=d,l=b['l'],u=b['u'],W=W,a=a,z=z,diameter=span,D_square=Ds,N_min=low,N_max=hi,source=p.name)
                    certs.append(x)
                    if low<=hi:all_rows.append(x)
    return all_rows,Q,certs

def merge(I):
    out=[]
    for a,b in sorted(I):
        if out and a<=out[-1][1]+1:out[-1][1]=max(out[-1][1],b)
        else:out.append([a,b])
    return out

def placement(N,c):
    A,d,a,z=c['A'],c['delta'],c['a'],c['z'];j=max(c['l'],R.ceildiv(N*N+1-d-a,A))
    return j if j<=c['u'] and A*j+d+a>N*N and A*j+d+z<=N*N+2*N else None

def receiver(paths,prior):
    I,Q,certs=shell_intervals(paths);base=json.loads(prior.read_text())
    # The prior full-wave certified intervals are carried as a separate source.
    prev=[tuple(i) for i in base['merged_shell_intervals']];coarse=merge(prev+[(c['N_min'],c['N_max']) for c in I]);bridges=[];holes=[]
    # Only gaps between certified intervals are checked for exact arithmetic placement.
    # Never open primality data here. Each boundary test counted.
    for (_,hi),(lo,_) in zip(coarse,coarse[1:]):
        if lo-hi>64:holes.append([hi+1,lo-1]);continue
        for N in range(hi+1,lo):
            hit=next(((c,j) for c in certs if (j:=placement(N,c)) is not None),None)
            if hit:bridges.append(dict(N=N,j=hit[1],certificate=hit[0]))
            else:holes.append([N,N])
    result=merge([tuple(x) for x in coarse]+[(b['N'],b['N']) for b in bridges])
    return dict(schema='PG5_SUBWAVE_HANDOFF',prior_source=prior.name,prior_intervals=prev,source_hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in paths},intervals=I,square_residues={str(a):len(v) for a,v in Q.items()},coarse_coverage=coarse,boundary_placement_tests=len(bridges)+sum(b-a+1 for a,b in holes if b-a<64),boundary_bridges=bridges,unresolved_holes=holes,merged_coverage=result,destination_label_queries=0)

def main():
    p=argparse.ArgumentParser();p.add_argument('--cut',action='store_true');p.add_argument('--out',type=Path,required=True);p.add_argument('--forecasts',nargs='*',type=Path);a=p.parse_args()
    if a.cut:
        r=cut(1680,0,1024,1151,8,15);R.dump(a.out,dict(schema='PG5_FRAME_INVARIANT_CUT',cases=[r],source_bank_work=dict(P.WORK),destination_label_queries=0));print('cut',r['head_slots'],r['left_total_cap'],r['right_total_cap'],r['cut_cap'],r['rank_floor'])
    else:
        r=receiver(a.forecasts,D/'HANDOFF_RECEIPT_FORECAST.json');R.dump(a.out,r);print(r['coarse_coverage'],r['merged_coverage'],r['boundary_placement_tests'],r['unresolved_holes'])
if __name__=='__main__':main()
