"""Rebuild exact finite-ray two-dimensional regions and quartic pair boundaries."""
import argparse,csv,io,json,sys
from pathlib import Path
from fractions import Fraction as F
from math import gcd
from mpmath import iv
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'pole_engine'))
sys.path.insert(0,str(ROOT/'prefix_horizon'))
from arch import number,box,arch_poles
from geometry import QSCALE,TGRID,section,bands,union,beta_frontier,cost,sign_at
Q=F
DGRID=(163,427,643,1007,1451,1723,10007)
PAIRS=((163,427),(163,1451),(427,643),(1007,1451),(1307,1723),(1451,1723))
BETAS=tuple(map(F,['1/2','11/20','13/20','3/4','17/20','19/20']))
BETA_PAIR=tuple(map(F,['51/100','11/20','13/20','3/4','17/20','19/20','99/100']))
FAMS=('K1','K2','K3')
# Rational node grid. No numerical proposal search is needed for these certificates.
SMALL=list(map(F,('51/100','103/200','13/25','53/100','27/50','11/20','14/25','29/50','3/5','31/50','16/25','33/50','17/25','7/10','707/1000')))
MID=list(map(F,('7073/10000','71/100','18/25','37/50','19/25','39/50','4/5','33/40','17/20','7/8','9/10','37/40','19/20','39/40','1','21/20','11/10','23/20','6/5','5/4','13/10','27/20','7/5','29/20','3/2','8/5','17/10','9/5','19/10','2','11/5','12/5','13/5','14/5','3','7/2','4','5')))
def ray_bank(D,th):
    from bank import load
    from hybrid import cap
    prefix=load(D,th)
    quartic=isinstance(D,tuple)
    max_d=max(D) if quartic else D
    logd=iv.log(max_d)
    rows=[]
    def append(fam,a,lam,rhs):
        rhs_ticks=box(rhs,QSCALE)[1]
        assert rhs_ticks>0
        rows.append([fam,str(a),None if lam is None else str(lam),rhs_ticks])
    for a in SMALL+MID:
        s=a+Q(1,2)
        eta=number(a-Q(1,2))*logd
        k1=quartic or bool(eta.a>=number(F(1,10)).b and eta.b<=3)
        hybrid=(not quartic) and a*a<Q(1,2)
        k2=a*a>Q(1,2) and s>Q(12072,10000)
        if not(k1 or hybrid or k2):
            continue
        p1,p2=prefix.sums(number(s))
        a1,a2=arch_poles(D,s)
        r1=a1-p1;r2=a2-p1-number(a)*p2
        if k1:
            append('K1',a,0,r1)
        if k2:
            append('K2',a,None,r2)
        if hybrid:
            lam,_=cap(a,bits=42)
            assert lam>0
            append('hybrid',a,lam,r1+number(lam)*r2)
    return rows

def ray_arrays(row):
    return [ (F(a),None if l is None else F(l),F(r,QSCALE)) for fam,a,l,r in row ]

def named_subset(rays,group):
    return [i for i,r in enumerate(rays) if r[0]==group or group=='K3']

def two_dim(rays):
    rr=ray_arrays(rays);rows=[]
    for beta in BETAS:
        x=beta-Q(1,2)
        m=2 if x==0 else 4
        by_ray=[]
        for a,lam,r in rr:
            p=section(a,lam,r,x,m)
            # Independent direct rational evaluation at three locations.
            for t in (F(0),F(1,5),F(9,7)):
                g=m*cost(a,lam,x,t)-r
                assert sign_at(p,t.numerator**2,t.denominator**2)==((g>0)-(g<0))
            by_ray.append(bands(p))
        summaries={}
        for fam in FAMS:
            ids=named_subset(rays,fam)
            ins=union(v for i in ids for v in by_ray[i][0])
            outs=union(v for i in ids for v in by_ray[i][1])
            near=ins[0][1] if ins and ins[0][0]==0 else 0
            far=outs[0][1] if outs and outs[0][0]==0 else 0
            assert far-near<=2
            summaries[fam]={'from_axis_ticks':[near,far],
                            'all_components_inner_ticks':ins,
                            'all_components_outer_ticks':outs}
        rows.append({'beta':str(beta),'positive_height_multiplicity':m,'regions':summaries})
    return rows

def quartic(rays):
    rr=ray_arrays(rays);rows=[]
    for b in (None,)+BETA_PAIR:
        row={'beta1':str(b) if b is not None else 'diagonal'}
        for fam in ('K1','K2'):
            ids=named_subset(rays,fam)
            v=beta_frontier([rr[i] for i in ids],b)
            row[fam]=None if v is None else {'beta2_upper_ticks':v[0],'ray_id':ids[v[1]]}
        rows.append(row)
    return rows

def run(write):
    # A strictly strip-positive K2 ray can have two positive height segments
    # after subtracting a positive RHS. This tests the root isolation path.
    probe=section(F(7073,10000),None,F(1,5),F(49,100),4)
    inner,outer=bands(probe)
    assert len(inner)==len(outer)==2 and inner[0][0]==0
    assert outer[0][1]<inner[1][0]
    # A repeated root removes a single ordinate from a positive component.
    # (y-1)^2(4-y) is positive on [0,1) and (1,4).
    inside,outside=bands([4,-9,6,-1])
    assert len(inside)==len(outside)==2 and inside[0][1]<TGRID<inside[1][0]
    def put(name,b):
        fn=HERE/name
        if write:fn.write_bytes(b)
        else:assert fn.read_bytes()==b,name
    def j(data):return (json.dumps(data,separators=(',',':'),sort_keys=True)+'\n').encode()
    allrays={};z=[];quad=[];csvrows=[];pairrows=[]
    for d in DGRID:
        for th in ((4,) if d==10007 else (4,6)):
            key=f'{d}_{th}';rays=ray_bank(d,th);allrays[key]=rays
            rows=two_dim(rays)
            z.append(dict(D=d,X=d**(th//2),theta2=th,ray_key=key,sections=rows))
            for v in rows:
                for fam,sm in v['regions'].items():
                    lo,hi=sm['from_axis_ticks']
                    csvrows.append([d,th,v['beta'],v['positive_height_multiplicity'],fam,lo,hi,TGRID])
    for d in PAIRS:
        assert gcd(*d)==1 and all(n%4==3 for n in d)
        key=f'{d[0]}_{d[1]}_4';rays=ray_bank(d,4);allrays[key]=rays
        rows=quartic(rays)
        quad.append(dict(D=list(d),field_abs_discriminant=(d[0]*d[1])**2,
                         X=max(d)**2,ray_key=key,sections=rows))
        for v in rows:
            for fam in ('K1','K2'):
                value=v[fam]
                pairrows.append([*d,v['beta1'],fam,value['beta2_upper_ticks'] if value else '',TGRID,
                                 value['ray_id'] if value else ''])
    def write_csv(name,header,rows):
        out=io.StringIO(newline='');w=csv.writer(out,lineterminator='\n')
        w.writerow(header);w.writerows(rows);put(name,out.getvalue().encode())
    from quartic_audit import audit
    put('quartic_audit.json',j(audit(PAIRS)))
    put('rays.json',j({'evidence_class':'CERTIFIED_FINITE','columns':['family','a','K2_coefficient_or_null_for_pure_K2','rhs_upper_ticks'],
                       'rhs_scale':QSCALE,'sets':allrays}))
    put('regions.json',j({'evidence_class':'CERTIFIED_FINITE','ordinate_scale':TGRID,'quadratic':z,'biquadratic':quad}))
    write_csv('height_sections.csv',['D','theta_times_2','beta','multiplicity_at_t_positive','family','height_lower_ticks','height_upper_ticks','scale'],csvrows)
    write_csv('repulsion.csv',['D1','D2','beta1','family','beta2_upper_ticks','scale','ray_index'],pairrows)
    return z,quad

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    run(args.write)
