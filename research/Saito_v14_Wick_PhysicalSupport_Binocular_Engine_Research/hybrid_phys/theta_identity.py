"""Source-only attainment of the aggregated true-log theta threshold."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path
from algebra import combine,evaluate,factors,grid,scale,plus,divide
from logs import log_interval,SCALE
from model import Model,powers
from verify_case import witness

HERE=Path(__file__).resolve().parent
FINE=1<<160

def lowtick(x):return x.numerator*FINE//x.denominator
def hitick(x):return -lowtick(-x)

def one(n,mode,track):
    m=Model(n,mode,track,'Theta')
    p=HERE/'witnesses'/f'{n}_{mode}_{track}_Theta.json'
    given=json.loads(p.read_bytes());assert given['status']!='Infeasible'
    xx,_,_=witness(m,given);H=sum(m.h);nn=2*n;L=n*n;U=L+nn
    bform={2:nn*2*(n.bit_length()-1)}
    for p0 in m.ps:
        val=F(nn,p0-1) if mode=='canonical' else sum(U//h-L//h for h in powers(p0,U))
        combine(bform,{p0:1},-val)
    B=evaluate(bform)
    assert B[0]>0 and m.B-m.true_error<=B[0]<=B[1]<=m.B+m.true_error
    assert H==sum(F(nn,d) for d in range(2,n+1))
    bands=[(F(),F()) for _ in m.h];counts=[0]*len(m.h)
    prof=set(m.prof)
    for (tag,d),mass in xx.items():
        if tag!='x':continue
        match=d if track=='T2' else prod(factors(d,m.ps))
        assert track=='T0' or match in prof
        assert all((d%t==0)==(match%t==0) for t in m.D)
        lo,hi=log_interval(L,d)
        assert lo>0
        b=m.band[d];counts[b]+=1
        bands[b]=plus(bands[b],scale((F(lo,SCALE),F(hi,SCALE)),mass))
    details=[]
    for j,((gl,gh),hj,q) in enumerate(zip(bands,m.h,counts)):
        gap=gl-(m.B+m.true_error)*hj/H
        assert gap>0,(n,mode,track,j,'band headroom is not positive',lowtick(gap))
        r=divide(scale(B,hj/H),(gl,gh))
        assert 0<r[0]<=r[1]<1
        details.append({'band':j+1,'active_mixed_columns':q,'capacity_weight':str(hj),
                        'surplus_above_budget_proxy_plus_error_lower_ticks160':lowtick(gap),
                        'true_banded_charge_ticks160':[lowtick(gl),hitick(gh)],
                        'one_minus_mixed_retention_ticks160':[lowtick(1-r[1]),hitick(1-r[0])]})
    return {'N':n,'mode':mode,'track':track,'evidence_class':'CERTIFIED_FINITE',
            'exact_equality_to_true_B_over_H':True,'H':str(H),'B_log_form':{str(p):str(v) for p,v in bform.items()},
            'Cstar_dyadic66':grid(scale(B,1/H)),'bands':details,'source_witness_sha256':sha256(p.read_bytes()).hexdigest()}

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    rows=[one(n,mode,track) for n,mode,track in product((128,256,512),('canonical','physical'),('T0','T1','T2'))]
    data={'evidence_class':'CERTIFIED_FINITE','target_label_queries':0,'surplus_denominator':FINE,'rows':rows}
    out=HERE/'theta_identity.json';blob=(json.dumps(data,separators=(',',':'),sort_keys=True)+'\n').encode()
    if args.write:out.write_bytes(blob)
    else:assert out.read_bytes()==blob
if __name__=='__main__':main()
