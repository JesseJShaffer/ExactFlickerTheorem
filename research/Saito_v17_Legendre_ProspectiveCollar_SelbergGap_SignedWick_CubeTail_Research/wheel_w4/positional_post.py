"""Actual divisibility-position LP and two rational certificates for each toggle."""
from collections import defaultdict
from math import gcd
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from packing import WHEELS,ROOT,primes,write
from pathlib import Path
import sys
sys.path.insert(0,str(ROOT))
from forecast_room import commitment

def cell(n,w):
    L=n*n;U=L+2*n
    rail={m for m in range(L+1,U+1) if m%2 and gcd(m,w)==1}
    owners=defaultdict(set)
    variables={};slotvars=defaultdict(list)
    for p in primes(n):
        if p==2 or w%p==0:continue
        for m in range((L//p+1)*p,U+1,p):
            if m in rail:
                i=len(variables);variables[p,m]=i
                slotvars[m].append(i);owners[m].add(p)
    paths=set()
    a=b=1
    while 2*(a+3*b)<2*n:
        assert gcd(a,b)==1
        end=2*(a+3*b)
        for m in rail:
            for mid in (2*b,4*b):
                path=(m,m+mid,m+end)
                if all(i in rail for i in path):paths.add(path)
        a,b=b,a+b
    added=[]
    for path in sorted(paths):
        m,t,e=path
        assert not (owners[m]&owners[t]&owners[e])
        pairs=(owners[m]&owners[t]) | (owners[t]&owners[e]) | (owners[m]&owners[e])
        for p in sorted(pairs):
            js=tuple(variables[p,x] for x in path if (p,x) in variables)
            assert len(js)==2;added.append(js)
    base=[v for k,v in sorted(slotvars.items())]
    all_vars=len(variables)
    assigned={v[0] for v in base}
    records=[]
    for toggle in (False,True):
        cons=base+added if toggle else base
        ii=[];jj=[];rhs=[]
        for i,ids in enumerate(cons):
            rhs.append(1 if i<len(base) else 2)
            ii.extend([i]*len(ids));jj.extend(ids)
            assert len(assigned.intersection(ids))<=rhs[-1]
        A=coo_matrix((np.ones(len(ii)),(ii,jj)),shape=(len(cons),all_vars)).tocsr()
        res=linprog(-np.ones(all_vars),A_ub=A,b_ub=rhs,bounds=(0,1),method='highs',options={'threads':1})
        assert res.success
        # The LP value is certified irrespective of the numerical solver's result:
        # integral assignment (primal), price 1 on each slot row (dual).
        assert len(assigned)==len(base) and all(len(v)>0 for v in base)
        assert round(-res.fun)==len(assigned)
        records.append(dict(toggle=toggle,installed_rows=len(cons),matrix_nonzeros=A.nnz,
                            exact_primal=len(assigned),exact_dual=len(base)))
    return dict(N=n,W=w,post_odd_positions=len(rail),eligible_triples=len(paths),
                two_active_position_rows=len(added),invalid_cross_owner_rows=0,runs=records)
def main():
    assert commitment(ROOT)==(ROOT/'FORECAST_COMMITMENTS.txt').read_text()
    out=[cell(n,w) for n in (128,256,512) for w in WHEELS]
    write(ROOT/'receipts'/'position_post.json',dict(evidence_class='RETROSPECTIVE_CONTROL',rows=out))
if __name__=='__main__':main()
