import sys,os
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from tight import *
from scipy.optimize._highspy._core import _Highs
from scipy.sparse import csr_matrix
n,b=map(int,sys.argv[1:]);low,high,ids,logs,a=assemble(n,'buf1');s=Support(n);q=s.Q;den,law,M,H,am,cost=coeff(s,b,ids,logs,a,high);unit=S*den*den
# Invert truncated divisor zeta on all admissible raw rows, preserving every equation.
from triangular_basis import triangular
slots=np.flatnonzero(np.diff(a.tocsr().indptr)>0)
zz=triangular(q)[slots,:][:,slots];A=(zz@a[slots,:].astype('int32')).tocsc();A.eliminate_zeros()
rhs=np.array([s.row(int(d)+1)for d in slots]);rhs=zz@rhs
# Unit columns for every small head, and many similarly sparse large columns.
from scipy.optimize._highspy._core import _Highs,HighsModelStatus,HighsBasisStatus,HighsLp,MatrixFormat
h=_Highs();h.setOptionValue('threads',1);h.setOptionValue('solver','ipm');h.setOptionValue('time_limit',650.);h.setOptionValue('output_flag',True)
m,nn=A.shape
obj=np.array([c/unit for c,_ in cost]);h.addRows(m,rhs,rhs,0,np.zeros(m+1,'i'),np.zeros(0,'i'),np.zeros(0));h.addCols(nn,obj,np.zeros(nn),np.full(nn,np.inf),A.nnz,A.indptr,A.indices,A.data.astype(float));h.run()
bs=h.getBasis();sol=h.getSolution()
yv=zz.T@np.array(sol.row_dual);rowprice=np.zeros(q);rowprice[slots]=yv

print('final',h.getModelStatus(),bs.valid,flush=True)
if bs.valid:
 rows=[int(r)+1 for r,v in zip(slots,bs.row_status) if v!=BS.kBasic];cols=[ids[j] for j,v in enumerate(bs.col_status) if v==BS.kBasic]
 if len(rows)==len(slots)==len(cols):
  dump(HERE/'basis_seeds'/f'{n}_{b}_buf1.dat',dict(d=rows,h=cols))
  from lift_vectors import run
  print(run(n,b,'buf1'),flush=True)
