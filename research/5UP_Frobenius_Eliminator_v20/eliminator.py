#!/usr/bin/env python3
"""v20: inherited-clock conflict graph; paired double-loss moment certificates.
Sparse internal source placements and clipped CRT, no upper prime labels before audit.
"""
import math,csv,argparse
from collections import Counter
from pathlib import Path
import numpy as np
from contraction import make,norm,intersection
from energy import ap,union_add,add,moments,discrete_cap,split
from native_v07_reference import wave_horizon_primes
HERE=Path(__file__).parent

def conflict(Q,e,h,J):
    A=set(Q);lo=min(Q);hi=max(Q);adj={p:set() for p in Q};own=set()
    for p in Q:
        for t in range(J):
            a=lo+(e+h*t-lo)%p
            if a<=hi and a in A:
                if a==p:own.add(p)
                else:adj[p].add(a);adj[a].add(p)
    assert max(map(len,adj.values()),default=0)<=3*J and len(own)<=J
    return adj,own

def matching(Q,adj):
    rem=list(Q);pairs=[];left=[]
    while rem:
        a=rem.pop(0);k=next((i for i,b in enumerate(rem) if b not in adj[a]),None)
        if k is None:left.append(a)
        else:pairs.append((a,rem.pop(k)))
    while len(left)>=2:
        a,b=left[:2];found=False
        if b not in adj[a]:pairs.append((a,b));left=left[2:];continue
        for i,(u,v) in enumerate(pairs):
            if u not in adj[a] and v not in adj[b]:pass
            elif v not in adj[a] and u not in adj[b]:u,v=v,u
            else:continue
            pairs[i]=(a,u);pairs.append((b,v));left=left[2:];found=True;break
        if not found:break
    assert len({a for pair in pairs for a in pair})==2*len(pairs)
    assert all(b not in adj[a] for a,b in pairs)
    return pairs,left

def pair_moment(pairs,covers,J):
    total=Counter()
    for a,b in pairs:
        C=intersection(covers[a],covers[b],J);d=Counter()
        for r,m in C:union_add(d,ap(r,m or 1,r,J-1 if m else r))
        add(total,d)
    S,T,V,cap=moments(total,J)
    return S,T,len(pairs)-min(len(pairs),discrete_cap(S,T,J,cap))

def calc(row,P,depth,condition):
    E=int(row['E0']);J=int(row['lags']);Q0,C,z,products,width=make(E,420,J,P)
    Q=list(map(int,Q0));assert max(Q)-min(Q)<z and E>2*max(Q) and E+420*(J-1)<2*min(Q)**2
    m=condition
    for r in range(min(m,J)):
        e=E+420*r;h=420*m;j=1+(J-1-r)//m
        keep=[i for i,a in enumerate(Q) if math.gcd(e-a,h)==1];F=[Q[i] for i in keep]
        initial=norm(r,m,J);covers={}
        for i in keep:
            out=[]
            for x,y in intersection(C[i],(initial,),J):
                assert (x-r)%m==0 and (y==0 or y%m==0)
                out.append(((x-r)//m,y//m if y else 0))
            covers[Q[i]]=tuple(out)
        adj,own=conflict(F,e,h,j);V=[a for a in F if a not in own];pairs,left=matching(V,adj)
        assert len(V)<6*j+2 or len(left)<=1
        adjacent=list(zip(V[::2],V[1::2]))
        def inherited(a,b):
            out=[]
            for p in (a,b):
                assert h%p
                v=norm(((a-e)*pow(h,-1,p))%p,p,j)
                if v is not None:out.append(v)
            return tuple(out)
        for a,b in adjacent:assert not intersection(inherited(a,b),inherited(b,a),j)
        for a,b in pairs:assert not inherited(a,b) and not inherited(b,a)
        S,T,floor=pair_moment(pairs,covers,j);S0,T0,base=pair_moment(adjacent,covers,j)
        # Direct divisibility audit after certificate construction.
        actual=10**9;pairactual=10**9
        vv=np.array(V,dtype=np.int64);ps=P[P<=math.isqrt(e+h*(j-1))]
        for t in range(j):
            x=e+h*t-vv;good=np.ones(len(vv),bool)
            for p in ps:good &= x%p!=0
            wins=set(vv[good].tolist());actual=min(actual,len(wins));pairactual=min(pairactual,sum(a in wins or b in wins for a,b in pairs))
            assert floor<=pairactual<=actual and base<=actual
        yield dict(N=row['N'],phase=row['phase'],subframe=row['subframe'],E0=E,lags=J,depth=depth,condition=m,residue=r,child_lags=j,z=z,bank=len(F),primitive_removed=len(own),eligible=len(V),conflict_edges=sum(map(len,adj.values()))//2,max_conflict_degree=max(map(len,adj.values())),matching_pairs=len(pairs),unmatched=len(left),degree_sufficient=int(len(V)>=6*j+2),paired_S=S,paired_T=T,isolated_pair_floor=floor,adjacent_pair_floor=base,actual_pair_floor=pairactual,actual_donor_floor=actual,catalog=len(products))

def terminal_test(E):
    z=math.isqrt(E//2)+1;b=(E-3)//z;P=wave_horizon_primes(E//2);A=set(P);B=[p for p in P if z<=p<=b and E%p];best={};edges=0
    for i,p in enumerate(B):
        for q in B[i:]:
            a=E-p*q
            if a<3:break
            if a in A and a<E//2 and E%a:
                edges+=1;best[p]=max(best.get(p,0),q);best[q]=max(best.get(q,0),p)
    hits=0
    for p,q in best.items():
        if (E-q)%p==0:
            hits+=1;g=(E-q)//p;assert g>q and g not in A
            assert any(g%s==0 for s in P if s<z and s*s<=g)
    return dict(E=E,z=z,original_edges=edges,terminal_sources=len(best),inherited_terminal_hits=hits,forced_early_cofactor_hits=hits)

def main():
    arg=argparse.ArgumentParser();arg.add_argument('--scales',type=int,nargs='+',default=[9,10,11,12,13]);arg.add_argument('--depth',type=int,default=1);args=arg.parse_args();rows=[];terms=[]
    data=list(csv.DictReader((HERE/'all_cells.csv').open()))
    for N in args.scales:
        row=min((x for x in data if int(x['N'])==N),key=lambda x:int(x['exact_mask_min']))
        P=np.array(wave_horizon_primes(2*math.isqrt(int(row['E0'])+420*int(row['lags']))+100),dtype=np.int64)
        for d in range(args.depth+1):
            for child in split(row,d):rows.extend(calc(child,P,d,11 if int(row["lags"])>=33 else 1))
        if N<=10:terms.append(terminal_test(int(row['E0'])))
        print(N,[(d,min(x['isolated_pair_floor'] for x in rows if int(x['N'])==N and x['depth']==d),min(x['adjacent_pair_floor'] for x in rows if int(x['N'])==N and x['depth']==d)) for d in range(args.depth+1)],flush=True)
        for name,rec in [('pairs.csv',rows),('terminal.csv',terms)]:
            if rec:
                with (HERE/name).open('w',newline='') as f:w=csv.DictWriter(f,fieldnames=list(rec[0]));w.writeheader();w.writerows(rec)
if __name__=='__main__':main()
