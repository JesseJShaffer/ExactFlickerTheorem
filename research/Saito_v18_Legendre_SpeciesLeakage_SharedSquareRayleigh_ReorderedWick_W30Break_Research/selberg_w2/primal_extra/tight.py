"""Select a floating basis once, solve and reprice all binding equations over Q."""
import sys,subprocess,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from majorant import *
from scipy.optimize._highspy._core import _Highs,HighsBasisStatus as BS,HighsModelStatus as MS
from hashlib import sha256
from fractions import Fraction as F
from functools import cache

@cache
def exe():
    source=HERE/'exact_solve.cpp'
    path=Path(tempfile.gettempdir())/('v17_gmp_basis_'+sha256(source.read_bytes()).hexdigest()[:16])
    if not path.exists():
        with tempfile.TemporaryDirectory() as td:
            z=Path(td)/'basis'
            subprocess.run(['g++','-O3','-std=c++17',str(source),'-lgmpxx','-lgmp','-o',str(z)],check=True)
            z.replace(path)
    return str(path)

def linear(A,b):
    a=A.tocsr();m,n=a.shape;lines=[f'{m} {n}']
    for i,y in enumerate(b):
        row=a.indices[a.indptr[i]:a.indptr[i+1]]
        lines.append(f'{len(row)} {y} '+' '.join(map(str,row)))
    lines.append('0 '*n)
    out=subprocess.run([exe()],input='\n'.join(lines),text=True,stdout=subprocess.PIPE,check=True)
    return list(map(F,out.stdout.splitlines()))

def proposal(A,rhs,price,slots,cap=180):
    h=_Highs()
    h.setOptionValue('output_flag',False);h.setOptionValue('threads',1)
    h.setOptionValue('time_limit',float(cap));h.setOptionValue('solver','ipm')
    h.setOptionValue('primal_feasibility_tolerance',1e-9);h.setOptionValue('dual_feasibility_tolerance',1e-9)
    AA=A[slots,:].tocsc();m,n=AA.shape
    h.addRows(m,rhs[slots],rhs[slots],0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0))
    h.addCols(n,price,np.zeros(n),np.full(n,np.inf),AA.nnz,AA.indptr,AA.indices,AA.data)
    h.run()
    if h.getModelStatus()!=MS.kOptimal:raise RuntimeError(str(h.getModelStatus()))
    bs=h.getBasis()
    rows=[int(i) for i,s in zip(slots,bs.row_status) if s!=BS.kBasic]
    cols=[i for i,s in enumerate(bs.col_status) if s==BS.kBasic]
    assert len(rows)==len(cols)
    return rows,cols

def process(n,b,payload,kind='buf1',propose=False):
    low,high,ids,logs,a=payload;s=Support(n);q=s.Q
    den,law,M,H,am,cost=coeff(s,b,ids,logs,a,high)
    unit=S*den*den;grid=1<<136
    lo=[x*grid//unit for x,_ in cost];hi=[ceildiv(y*grid,unit) for _,y in cost]
    rhs=np.array([(0 if d in s.forbidden else s.row(d)) for d in range(1,q+1)],dtype=int)
    slots=np.flatnonzero(np.diff(a.tocsr().indptr)>0)
    file=HERE/'basis_seeds'/f'{n}_{b}_{kind}.dat'
    if propose:
        rows,cols=proposal(a,rhs,np.array([v/grid for v in lo]),slots)
        dump(file,dict(d=[r+1 for r in rows],h=[ids[c]for c in cols]))
    if not file.exists():return
    seed=json.loads(file.read_bytes());idmap={h:j for j,h in enumerate(ids)}
    rows=[r-1 for r in seed['d']];cols=[idmap[h] for h in seed['h']]
    basis=a[rows,:][:,cols].tocsc()
    import zlib
    proof=HERE/'verified_vectors'/f'{n}_{b}_{kind}.dat'
    if proof.exists():
        payload=zlib.decompress(proof.read_bytes()).decode('ascii').splitlines()
        xd=int(payload[0],16)
        xi=[int(z,16)for z in payload[1].split()]
        yy0=[int(z,16)for z in payload[2].split()]
        if len(xi)!=len(cols) or len(yy0)!=len(rows) or xd<=0:raise ValueError('proof dimension')
        x=[F(v,xd)for v in xi]
    else:
        if os.getenv('SAITO17_MOBIUS_RECONSTRUCT')=='1' and len(rows)==len(slots):
            from triangular_basis import reconstruct
            x,y=reconstruct(a,rows,cols,ids,rhs,lo,n)
        else:
            x=linear(basis,rhs[rows]);y=linear(basis.T,[lo[c] for c in cols])
        xd=1
        for v in x:xd=lcm(xd,v.denominator)
        yy0=[v.numerator//v.denominator for v in y]
        if os.getenv('SAITO17_SAVE_RATIONAL_VECTORS')=='1':
            proof.parent.mkdir(exist_ok=True)
            raw=f'{xd:x}\n'+' '.join(format(int(v*xd),'x')for v in x)+'\n'+' '.join(format(y,'x')for y in yy0)+'\n'
            proof.write_bytes(zlib.compress(raw.encode('ascii'),6))
    assert min(x)>=0, ('negative primal',float(min(x)))
    # Zero or redundant divisor rows remain enforced by the full-law check.
    marks=[0]*q
    for c,v in zip(cols,x):
        if not v:continue
        z=int(v*xd)
        for d in a.indices[a.indptr[c]:a.indptr[c+1]]:marks[int(d)]+=z
    assert all(marks[i]==int(rhs[i])*xd for i in slots)
    # Reprice every candidate, including every nonbasic collection of factors.
    # Round the dual DOWN componentwise on a 2^-136 grid, then debit a
    # nonnegative normalization correction for the worst residual, if any.
    yy=[0]*q
    for r,v in zip(rows,yy0):yy[r]=v
    repair=max(0,max(sum(yy[int(d)]for d in a.indices[a.indptr[j]:a.indptr[j+1]])-lo[j] for j in range(len(ids))))
    yy[0]-=repair
    lower=F(sum(int(z)*v for z,v in zip(rhs,yy)),grid)
    upper=sum((v*hi[c] for c,v in zip(cols,x)),F())/grid
    lowB=(F(M*(ln(s.l)[0]-ln(high)[1]),S*den**2)+lower)*den**2/H
    upB=(F(M*(ln(s.l)[1]-ln(high)[0]),S*den**2)+upper)*den**2/H
    assert lowB<=upB
    tl=ticks(lowB);th=-ticks(-upB)
    record=dict(evidence_class='CERTIFIED_FINITE',N=n,base=b,collar=kind,total_profiles=len(ids),independent_rows=len(rows),
          positive_primal_masses=sum(v>0 for v in x),repaired_units_2_136=str(repair),lower_tick66=str(tl),
          upper_tick66=str(th),interval_width_ticks=str(th-tl),seed=str(file.relative_to(ROOT)),
          full_required_primal_equalities=len(slots),all_dual_columns=len(ids))
    dump(HERE/'bounds'/f'{n}_{b}_{kind}.json',record)
    print(n,b,kind,'ticks width',th-tl,'active',len(rows),flush=True)
    return record

def main(ns,bases,prop=False):
    for n in ns:
        p=assemble(n,'buf1')
        for b in bases:process(n,b,p,propose=prop)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--N',nargs='+',type=int,required=True);ap.add_argument('--base',nargs='+',type=int,default=(1,2,6,30));ap.add_argument('--propose',action='store_true')
    ar=ap.parse_args();main(ar.N,ar.base,ar.propose)
