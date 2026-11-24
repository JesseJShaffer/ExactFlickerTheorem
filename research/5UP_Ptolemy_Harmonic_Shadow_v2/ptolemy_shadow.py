#!/usr/bin/env python3
"""Ptolemy chord-power refinement certificates; exact rational arithmetic.
Reuse v1's physical carrier; no upper-prime labels in certificate construction.
Only revisit cells where the full v1 portfolio is inconclusive, by default.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import argparse, csv, json, math, time
import harmonic_shadow as v1

ORDERS=(1,2,4,8,16,32)

def dotcross(M,a,b):
    # z_b * conjugate(z_a) = (u+iv)/D, z=(M+i*r)^2/(M^2+r^2).
    aa=M*M-a*a; ab=M*M-b*b; da=2*M*a; db=2*M*b
    D=(M*M+a*a)*(M*M+b*b)
    return aa*ab+da*db, aa*db-da*ab, D

def squares(u,v,D):
    return u*u-v*v,2*u*v,D*D

def admissible_orders(M,l,h):
    # On [0,M], the base angle span is in [0,pi/2].
    # Doubling is permitted only when current validated span <= pi/2.
    assert 0<=l<h<=M
    u,v,D=dotcross(M,l,h)
    k=1
    yield k
    while k<ORDERS[-1] and u>=0:
        u,v,D=squares(u,v,D);k*=2
        yield k

def chord_energies(M,xs,orders):
    # C_k=|z_b^k-z_a^k|^2. Exact Fraction, no floats.
    totals={k:F(0) for k in orders}
    for a,b in zip(xs,xs[1:]):
        u,v,D=dotcross(M,a,b)
        for k in orders:
            totals[k]+=F(2*(D-u),D)
            if k!=orders[-1]:u,v,D=squares(u,v,D)
    return totals

def algebra_checks():
    n=0
    for M in (5,9,20,37,100):
        xs=sorted(set([-M,-M//2,0,M//3,M]))
        for a,b,c,d in combinations(xs,4):
            # Ptolemy after common denominator clearing, exact chord-square version.
            L=lambda r,s:2*M*(s-r)
            assert L(a,c)*L(b,d)==L(a,b)*L(c,d)+L(a,d)*L(b,c)
            n+=1
        for a,b,c in combinations(xs,3):
            H=lambda r:M*M+r*r
            C=lambda r,s:F(4*M*M*(s-r)**2,H(r)*H(s))
            loss=C(a,c)-C(a,b)-C(b,c)
            assert loss==F(8*M*M*(b-a)*(c-b)*(M*M+a*c),H(a)*H(b)*H(c))>=0
            n+=1
        for l in range(M):
            h=min(M,l+3)
            orders=tuple(admissible_orders(M,l,h))
            for b in range(l+1,h):
                co=chord_energies(M,[l,h],orders);fi=chord_energies(M,[l,b,h],orders)
                assert all(co[k]>=fi[k] for k in orders)
                n+=len(orders)
    # Exact source-depth/pole transport under dyadic harmonics.
    for p in (5,7,11,13,17,19):
        for M in range(2,100):
            if M%p==0:continue
            for r in range(0,M):
                a,b=M-r,M+r
                if a%p and b%p:continue
                A=a*b;D=2*M*r;H=M*M+r*r
                assert H%p and D%p and (H-D)==a*a and (H+D)==b*b
                x,y=A,D
                assert v1.v(p,x)==v1.v(p,a*b)
                for k in (2,4,8,16,32):
                    x,y=x*x-y*y,2*x*y
                    assert x*x+y*y==H**(2*k)
                    assert v1.v(p,y)==v1.v(p,A) # p odd, p does not divide 2^j
                    n+=1
    return n

def run(args):
    t=time.monotonic();checks=algebra_checks()
    Ms=sorted({M for scale in args.scales for M in range(scale,scale+args.per_scale)})
    ps=v1.primes_to(max(Ms));cache=[]
    for M in Ms:cache.extend(v1.carrier(M,ps))
    records=[];audit_rows=[];total=0;zero=0
    for row,rr,ss in v1.local_rows(cache,args.tiles):
        total+=1
        if row['best_floor']!=0:continue
        zero+=1;M=row['M'];l=row['lo'];h=row['hi'];ks=tuple(admissible_orders(M,l,h))
        er=chord_energies(M,[l]+rr+[h],ks);es=chord_energies(M,[l]+ss+[h],ks)
        positive=[k for k in ks if es[k]>er[k]]
        result={k:row[k] for k in ('M','E','family','upper_rail','tiles','tile','lo','hi','R','S','best_floor')}
        result.update({'orders':','.join(map(str,ks)),'positive_orders':','.join(map(str,positive)),'first_positive_order':min(positive) if positive else 0,'circle_floor':int(bool(positive))})
        # Retain exact rational deficit for best first rescue, not giant all-cell fractions.
        if positive:
            d=es[positive[0]]-er[positive[0]]
            result.update({'deficit_num':str(d.numerator),'deficit_den':str(d.denominator)})
        else:result.update({'deficit_num':'','deficit_den':''})
        records.append(result)
        if args.audit:audit_rows.append((result,rr,ss))
    if args.audit:
        up=set(v1.primes_to(2*max(Ms)))
        for row,rr,ss in audit_rows:
            actual=sum(row['M']+r in up for r in rr)
            assert actual==len(set(rr)-set(ss)) and actual>=row['circle_floor']
            row['actual']=actual
    summary={'algebra_checks':checks,'targets':len(Ms),'total_cells':total,'v1_zero_cells':zero,'new_rescues':sum(r['circle_floor'] for r in records),'unique_rescued_targets':len({r['E'] for r in records if r['circle_floor']}),'by_partition':{str(n):sum(r['circle_floor'] for r in records if r['tiles']==n) for n in args.tiles},'by_first_order':{str(k):sum(r['first_positive_order']==k for r in records) for k in ORDERS},'admitted_orders':{str(k):sum(str(k) in r['orders'].split(',') for r in records) for k in ORDERS},'positive_orders':{str(k):sum(str(k) in r['positive_orders'].split(',') for r in records) for k in ORDERS},'audit':args.audit,'seconds':round(time.monotonic()-t,3)}
    args.out.mkdir(parents=True,exist_ok=True)
    with (args.out/'zero_cell_rescues.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(records[0]));w.writeheader();w.writerows(records)
    (args.out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2));print('examples', [r for r in records if r['circle_floor']][:5])

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',type=Path,default=Path('results'));ap.add_argument('--audit',action='store_true');ap.add_argument('--scales',nargs='+',type=int,default=[300,1000,3000,10000,30000,100000]);ap.add_argument('--per-scale',type=int,default=60);ap.add_argument('--tiles',nargs='+',type=int,default=[4,16,64]);run(ap.parse_args())
