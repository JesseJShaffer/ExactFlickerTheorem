"""Reprice each compact high-scale primal for every Selberg base and containing collar."""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import zlib
from tight import HERE,ROOT,Support,assemble,coeff,inputs,ln,S,T,dump,json
from math import gcd

def at_scale(n):
    lo,hi,ids,logs,A=assemble(n,'buf1')
    lookup={h:j for j,h in enumerate(ids)}
    support=Support(n);q=2*n
    active={int(i)for i in A.indices}
    rhs=[support.row(j)for j in range(1,q+1)]
    laws=[]
    for b in (1,2,6,30):
        stem=f'{n}_{b}_buf1'
        vector=HERE/'verified_vectors'/(stem+'.dat')
        if not vector.exists():continue
        seed=json.loads((HERE/'basis_seeds'/(stem+'.dat')).read_bytes());parts=zlib.decompress(vector.read_bytes()).splitlines()
        den=int(parts[0],16);xi=[int(x,16)for x in parts[1].split()]
        assert den>0 and min(xi)>=0 and len(xi)==len(seed['h'])
        law=[(lookup[h],v)for h,v in zip(seed['h'],xi) if v]
        marks=[0]*q
        for j,v in law:
            for i in A.indices[A.indptr[j]:A.indptr[j+1]]:marks[int(i)]+=v
        assert all(marks[i]==den*rhs[i]for i in active)
        laws.append((b,den,law,sha256(vector.read_bytes()).hexdigest()))
    result=[]
    for base in (1,2,6,30):
        _,_,M,H,am,_=coeff(support,base,ids,logs,A,hi)
        candidates=[]
        for src,dx,law,proof in laws:
            assert sum(am[j]*v for j,v in law)==M*dx
            upper=F(sum(v*am[j]*(ln(support.l)[1]-logs[j][0])for j,v in law),dx*S)/H
            tick=-(-(upper*T)//1)
            for collar in ('buf1','buf4','buf16','sym2','sym4','sym8','sym16'):
                low,high=inputs(n,collar)
                if all(ids[j]<=n or low<ids[j]<=high for j,_ in law):
                    candidates.append((collar,tick,src,proof))
        for collar in sorted({c[0]for c in candidates}):
            _,tick,src,proof=min(c for c in candidates if c[0]==collar)
            result.append(dict(N=n,base=base,collar=collar,upper_tick66=str(tick),source_base=src,
                source_collar='buf1',compact_proof_sha256=proof))
    return result
if __name__=='__main__':
    rows=at_scale(8192)+at_scale(16384)
    assert len(rows)==56
    dump(ROOT/'receipts/selberg_cross_weight.json',dict(evidence_class='CERTIFIED_FINITE',rows=rows,
        method='Rechecked original nonnegative primal and raw incidence equations; repriced each full Selberg square at opposite directed log endpoints in each containing collar.'))
