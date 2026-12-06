"""Post-opening residual atom LP targeting the measured logarithmic charge in each pattern."""
from run import *
from residual_atoms import atom_proposal,rounded
def discover(n,b):
    verify_seal();j=Mixed(n,b);hit,_=inventory(n);heads=list(hit);proof=1,[(i,hit[h])for i,h in enumerate(heads)],[]
    info=atom_proposal(j,j.stdv,HERE/'seeds'/f'KC{n}_{b}.bin',exact=False,common_head=((None,None,None,heads,None),proof))
    file=HERE/'seeds'/f'NC{n}_{b}.bin';_,xx,count=rounded(j,j.stdv,file)
    u=generalized_upper(matrix(n,b,j.es)[1],mixed_matrix(j,xx));print(n,b,info,str(u),float(u)if u else None,flush=True)
if __name__=='__main__':
    for arg in sys.argv[1:]:
        n,b=map(int,arg.split('/'));discover(n,b)
