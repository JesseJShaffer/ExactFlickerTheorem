"""Certify convex combinations of existing v16 post-opening witnesses across families."""
import argparse,csv,json
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
from pillar_gears_audit import T,S,groups,hvec,shell,logint,fmt
def pools(obj,kind):
    n,w=obj['N'],obj['W'];de=int(obj['den'],16);l0=logint(n*n)[0]
    c={d:int(x,16)*(l0-logint(d)[1]) for d,t,x in obj['atoms'] if t=='m'}
    return [F(sum(c.get(d,0)for d in g),de*S) for g in groups(n,w,kind)]
def search(H,bhi,P):
    from scipy.optimize import linprog
    import numpy as np
    c=len(P);k=len(H);b=float(bhi);h=np.array([float(x) for x in H])/b
    po=np.array([[float(v)/b for v in p]for p in P]).T
    basis=[np.eye(c)[j]for j in range(c)]
    # g_j are normalized charge pools. Their downward budgets are mixed linearly.
    A=np.zeros((2*k+1,c+k+1));A[:k,:c]=-po;A[:k,c:c+k]=np.eye(k)
    A[k:2*k,c:c+k]=np.eye(k);A[k:2*k,-1]=-h;A[-1,c:c+k]=-1
    opt=linprog([0]*(c+k)+[1],A_ub=A,b_ub=[0]*(2*k)+[-1],A_eq=[[1]*c+[0]*(k+1)],b_eq=[1],method='highs')
    if opt.success:basis.append(opt.x[:c])
    relax=linprog([0]*c+[-1],A_ub=np.column_stack([-po,h]),b_ub=[0]*k,A_eq=[[1]*c+[0]],b_eq=[1],method='highs')
    if relax.success:basis.append(relax.x[:c])
    # Convert an untrusted floating proposal to exact convex weights. The verifier
    # below establishes feasibility from these nonnegative integers alone.
    return [list(z)for z in sorted(set(tuple(max(0,int(round(v*(1<<38))))for v in x)for x in basis))]
def solve(root,props):
    maps={};fn={}
    for p in sorted([*root.glob('gearcert*.json'),*root.glob('refined*.dat'),*(root/'equality').glob('cert*.dat')]):
        obj=json.loads(p.read_bytes());maps.setdefault((obj['N'],obj['W']),[]).append((p.name,obj));fn[p.name]=obj
    rows=list(csv.DictReader((root/'comparison.csv').open()));new_props=[];checked=[]
    for row in rows:
        if row['resolution']=='exactly B/H':continue
        n,w,ki=int(row['N']),int(row['W']),row['family'];lo=int(row['Cstar_lower_ticks']);old=int(row['Cstar_upper_ticks'])
        files,docs=zip(*maps[n,w]);H=hvec(n,w,ki);Hsum=sum(H);_,blo,bhi=shell(n,w)
        assert lo==(blo*T/Hsum).__floor__()
        P=[pools(d,ki)for d in docs]
        if props is None:
            opts=search(H,bhi,P)
        else:
            z=next(r for r in props if (r['N'],r['W'],r['family'])==(n,w,ki))
            opts=[[z['numerators'].get(f,0) for f in files]]
        best=None
        for opts1 in opts:
            den=sum(opts1);assert den>0 and all(isinstance(x,int) and x>=0 for x in opts1)
            mix=[sum((v*P[i][j] for i,v in enumerate(opts1)if v),F())/den for j in range(len(H))]
            assert sum(mix)>bhi
            passing=lambda t:sum(min(a,F(t,T)*h)for a,h in zip(mix,H))>=bhi
            v0=lo-1;v1=4*T
            while not passing(v1):v1*=2
            while v1>v0+1:
                m=(v0+v1)//2
                if passing(m):v1=m
                else:v0=m
            gap=min(x/h for x,h in zip(mix,H))-bhi/Hsum
            cand=(v1,-gap,opts1)
            if best is None or cand<best:best=cand
        upper,gneg,op=best
        z=dict(N=n,W=w,family=ki,numerators={f:v for f,v in zip(files,op)if v})
        new_props.append(z)
        checked.append(dict(**z,previous_upper=old,independent_upper=upper,certified_upper=min(upper,old),lower=lo,
                    attained_B_over_H=gneg<0,old_display=fmt(F(old,T)),best_display=fmt(F(min(upper,old),T))))
    return new_props,checked
def main():
    ap=argparse.ArgumentParser();ap.add_argument('package',type=Path);ap.add_argument('proposals',type=Path)
    ap.add_argument('output',type=Path);ap.add_argument('--search',action='store_true');a=ap.parse_args()
    # Prerequisite: pillar_gears_audit.py validated all numerators, divisor incidences and zero rows.
    inp=None if a.search else json.loads(a.proposals.read_bytes())
    prop,checked=solve(a.package/'gearpost',inp)
    if a.search:a.proposals.write_text(json.dumps(prop,sort_keys=True,indent=2)+'\n')
    a.output.write_text(json.dumps(dict(evidence_class='CERTIFIED_FINITE',phase='post_open_audit',tick_denominator=T,rows=checked,
        strict_improvements=sum(z['certified_upper']<z['previous_upper']for z in checked)),sort_keys=True,indent=2)+'\n')
if __name__=='__main__':main()
