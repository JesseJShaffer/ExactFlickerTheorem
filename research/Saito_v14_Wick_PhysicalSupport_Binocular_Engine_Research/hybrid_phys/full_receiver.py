"""Target-admitting T2b feasibility from head-smooth profiles and visible moments."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
from algebra import TICK,combine,evaluate,grid,factors
from model import Model,powers

HERE=Path(__file__).resolve().parent

def farkas(m,cols):
    # Columns with the same physical incidence in two rows must have equal marginals.
    seen={}
    for d,b in zip(m.D,m.b):
        support=tuple(i for i,(_,a) in enumerate(cols) if a%d==0)
        if support in seen:
            e,rhs=seen[support]
            assert b<rhs and d>e
            residuals=[int(a%d==0)-int(a%e==0) for _,a in cols]
            assert all(x==0 for x in residuals)
            return {'row_minus':e,'row_plus':d,'rhs_dot_product':str(b-rhs),
                    'nonzero_common_columns':[list(cols[i]) for i in support],
                    'column_residual_count':sum(x!=0 for x in residuals),'charged_or_uncharged_infeasible':True}
        seen[support]=(d,b)
    raise AssertionError('Missing a two-row relation')

def verify_law(m,data,columns):
    law={(tag,d):F(v) for tag,d,v in data}
    assert len(law)==len(data) and set(law)<=set(columns)
    assert all(x.denominator==1 and x>=0 for x in law.values()) and law['p',1]>0
    assert all(sum((x for (_,a),x in law.items() if a%d==0),F())==b for d,b in zip(m.D,m.b))
    # Express charged total minus the physical B directly as a form in true prime logs.
    n=m.n;L=n*n;U=L+2*n;K=2*(n.bit_length()-1)
    form={2:-2*n*K}
    for p in m.ps:combine(form,{p:1},sum(U//t-L//t for t in powers(p,U)))
    for (tag,d),x in law.items():
        if tag=='s':continue
        combine(form,{2:K},x)
        if tag=='x':combine(form,factors(d,m.ps),-x)
    lo,hi=evaluate(form)
    return {'target_count':int(law['p',1]),'nonzero_atoms':len(law),'surplus_dyadic66':grid((lo,hi))}

def build():
    source=HERE/'full_witnesses.json';proposals=json.loads(source.read_bytes())
    rows=[]
    for n in (64,128,256,512):
        m=Model(n,'physical','T2b','Theta');can=Model(n,'canonical','T2b','Theta')
        cols=[('p',1)]+[('x',d) for d in range(2,n+1)]+[('s',p) for p in m.prof]
        assert len(set(cols))==len(cols) and m.prof==can.prof
        fail=farkas(can,cols);laws={key:verify_law(m,data,cols) for key,data in proposals[str(n)].items()}
        a=laws['low']['surplus_dyadic66'];b=laws['high']['surplus_dyadic66']
        residual_upper=2+F(1,n)
        assert a[1]<0 and b[0]>TICK*residual_upper
        rows.append({'evidence_class':'CERTIFIED_FINITE','N':n,'visible_moment_rows':m.nb,'columns':len(cols),
                     'smooth_profiles':len(m.prof),'canonical':fail,'physical_integer_laws':laws,
                     'physical_feasible_for_every_R_in':[0,str(residual_upper)]})
    return {'evidence_class':'CERTIFIED_FINITE','stage':'source_only','target_label_queries':0,
            'witnesses_sha256':sha256(source.read_bytes()).hexdigest(),'dyadic_denominator':TICK,'rows':rows}

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args();out=HERE/'full_receipt.json'
    s=(json.dumps(build(),sort_keys=True,separators=(',',':'))+'\n').encode()
    if args.write:out.write_bytes(s)
    else:assert out.read_bytes()==s
if __name__=='__main__':main()
