"""Generate exact labels-free W1 forecasts from sealed prospective collar geometries."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import gzip,json,sys,itertools
from math import isqrt
import numpy as np
from w1.model import matrix,objectives,validate,tomography,checked
from w1.lift import exe
from w1.carriers import check as carrier_checks
from w1.registers import register_basis
from w1.ablations import onface,cap

sys.set_int_max_str_digits(0)
HERE=Path(__file__).resolve().parent
def read(p):
    return json.loads(gzip.decompress(p.read_bytes()))
@lru_cache(maxsize=None)
def sliding_heads(n):
    return {h for h in range(n//2+1,n+1) if all(h%d for d in range(2,isqrt(h)+1))}


def slide(data,n,x):
    A,b,rows,keys,rails,meta=data
    target=[F(),F()];supply=[F(),F()]
    heads=sliding_heads(n)
    for j,a,b in x:
        h=-int(keys[j]);lane=int(rails[j]%4==3)
        if h==1:target[lane]+=F(a,b)
        if h in heads:supply[lane]+=F(a,b)
    return [str(max(F(),target[i]-supply[1-i])) for i in (0,1)]


def parentlaw(p):
    converted=[]
    for arr in read(p):
        vs=[]
        for j,q in arr:
            t=F(q)
            vs.append([j,t.numerator,t.denominator])
        converted.append(vs)
    return converted
def pair(q):return [q.numerator,q.denominator]
def key(xs): return '_'.join(map(str,xs))
def saveto(dest,num,data):
    doc=dict(evidence_class='PROSPECTIVE_SEALED',target_label_queries=0,**data)
    (dest/f'F{num}.json').write_text(json.dumps(doc,separators=(',',':'),sort_keys=True)+'\n')
def main(dest):
    dest.mkdir(exist_ok=True,parents=True)
    geometry=exe('geometry')
    parent=HERE/'parent';seeds=HERE/'proposals'
    fst={tuple(map(int,p.stem.split('_')[:-1])):p for p in parent.glob('*.gz')}
    new={tuple(map(int,p.stem.split('_'))):p for p in seeds.glob('[0-9]*.gz')}
    table=[]; breakdown=[];registers={};carrier={};widths={};aggregate=Counter()
    ns=(128,256,512,1024,2048,4096,8192)
    mandatory={(n,w,0,l,o,k) for n,w,l,o in itertools.product(ns,(2,6),(1,2,3),(0,1))
               for k in ((2,3,4,5) if o else (1,2,3,4))}
    for par in sorted(mandatory|fst.keys()|new.keys()):
        n,w,g,l,o,k=par
        data=matrix(geometry,*par);A,b,defs,keys,rails,meta=data
        c=objectives(keys,rails)
        add=read(new[par]) if par in new else [None,None,None]
        if par in fst:
            combined=parentlaw(fst[par])
            if add[0] is not None:
                assert validate(data,c[0],*add[0])==validate(data,c[0],*combined)
            add[0]=combined
            if not any(int(keys[j])==-1 for j,a,b in combined[0] if a):
                for i in (1,2):
                    if add[i] is None: add[i]=[combined[0],[]]
        tag=(n,w,g,l)
        if tag not in carrier:carrier[tag]=carrier_checks(n,w,g,b,defs)
        if tag not in registers and n in ns:registers[tag]=register_basis(data,n,w)
        maxima=[int(np.sum(b[(defs[:,0]==1)&(defs[:,1]==next(m for d,m,r in defs if d==1))],dtype=np.int64))]
        U=n*n+2*n;values=[];lens=[];bounds=[]
        for i,sol in enumerate(add):
            if sol is None:
                values.append(None);lens.append(None);bounds.append(None);continue
            v=validate(data,c[i],*sol)
            values.append(str(v));lens.append([len(a) for a in sol])
            if par in mandatory:aggregate[['combined','plus','minus'][i]]+=1
            if o and (n in ns or par in new):
                tab=tomography(keys,sol[0])
                breakdown.append({'row':key(par),'law':i,'cells':tab})
            bounds.append(pair(v/(U*U)))
        attr=carrier[tag]
        table.append({'row':key(par),'N':n,'W':w,'level':l,'side':o,'k':k,'track':'conditioned',
            'max_period':attr['maximum_raw_period'],'mandatory':par in mandatory,'optima':values,
            'catalan_lower':bounds,'witness_xy_sizes':lens,'lane_upper_after_h_gt_N_over_2_exchange':slide(data,n,add[0][0]) if add[0] else None,'feasible_upper_all':[0,maxima[0]],'shape':list(A.shape),
            'legal_smooth':meta[-1],'smooth_P2':meta[1],'matching_four':meta[2],
            'parent_witness':fst[par].name if par in fst else None,'lane_witness':new[par].name if par in new else None})
        if o and l==3:
            widths[(n,w,k)]=values
    groups=[]
    for n in ns[:6]:
        for w in (2,6):
            for lane in (0,1,2):
                rows=[(k,F(v[lane])) for (nn,ww,k),v in widths.items() if (n,w)==(nn,ww) and v[lane] is not None]
                positive=max((k for k,v in rows if v>0),default=1)
                zero=min((k for k,v in rows if v==0),default=None)
                if zero is not None:assert positive<zero
                groups.append(dict(N=n,W=w,lane=lane,last_positive_width=positive if positive>1 else None,
                                   first_certified_zero=zero,first_zero=zero if zero==positive+1 else None))
    guards=[]
    for x in read(seeds/'guard.data.gz'):
        n=x['N'];l=x['level']
        data=matrix(geometry,n,6,1,l,1,2)
        A,b,defs,keys,rails,meta=data
        assert validate(data,keys==-1,x['x'],[])==0
        vals=checked(x['x'],A.shape[1]);supply=[]
        assert len(x['heads_caps'])==len(set(h for h,c in x['heads_caps']))
        assert sorted(set(-int(v) for v in keys if v< -1))==[h for h,c in x['heads_caps']]
        for h,cc in x['heads_caps']:
            assert cc==cap(n,h)
            used=sum((vals.get(int(j),0) for j in np.flatnonzero(keys==-h)),F())
            assert 0<=used<=cc
            if h*3>n and all(h%r for r in range(2,int(__import__('math').isqrt(h))+1)):
                supply.append(cc)
        audit=carrier_checks(n,6,1,b,defs)
        guards.append(dict(N=n,level=l,capped_heads=len(x['heads_caps']),invisible_prime_head_capacity=sum(supply),
                           optimum='0',track='strict_raw',max_period=2*n,carrier=audit))
    face=[]
    for p in sorted(seeds.glob('ablation_*.data.gz')):
        _,sn,sw,sk,si=p.name.split('.')[0].split('_');n,w,k,i=map(int,(sn,sw,sk,si))
        d,cc=onface(n,w,k);x,y=read(p);v=validate(d,cc[i],x,y)
        face.append(dict(N=n,W=w,k=k,track='conditioned',max_period=carrier[(n,w,0,3)]['maximum_raw_period'],
                         objective=['minimum_Omega_ge_4','maximum_P3'][i],value=str(v if i==0 else -v),witness=p.name))
    optional_bracket={'N':32768,'W':2,'level':3,'side':0,'k':4,'lower':'0','upper':'276',
                      'proof':'nonnegative objective; nested support contains certified BUF(3) primal'}
    for r in table:
        if (r['N'],r['W'],r['level'],r['side'],r['k'])==(32768,2,3,0,4) and r['optima'][0] is not None:
            optional_bracket['lower']=optional_bracket['upper']=r['optima'][0]
    saveto(dest,1,dict(grid=table,mandatory_geometries=len(mandatory),certified_objectives=dict(aggregate),
        first_zero=groups,optional_32768=optional_bracket,guard_W6=guards,
        carrier_checks={key(t):v for t,v in carrier.items()},objective_order=['combined_count','plus_count','minus_count'],
        method='Unmodified source incidence polytope. Each objective reprices its own nonnegative primal and its matching signed dual. Parent combined witnesses rechecked on every original column.'))
    saveto(dest,2,dict(species_fields=['name','j','shared','j0','chiral_sign','mass','positive_Catalan_lane_mass'],
        smooth_donor_laws=breakdown,zero_face=face,
        register_track={'track':'species_register_prospective','raw_max':'2N','results':{key(t):v for t,v in registers.items()},
                        'new_independent_rows':0,'optimum_change':0,'first_zero_width_change':0,
                        'scope':'Exact raw per-lane p-adic threshold and exact valuation rows for p<60,e=1..5 and full disjoint LPF inclusion-exclusion before the product horizon. These augmented rows are explicit linear combinations of existing phase equalities on every surviving column. Full Carbonized j0 is measured only where source rows resolve all relevant prime exponents.'},
        carbonized_rule='j0=j-shared, where shared counts odd exponents >=5. P^k denotes k distinct singleton primes in the project tomography. P/Q is the P/SQ alias. Signed mass equals chiral sign times the supplied nonnegative lane mass.'))
if __name__=='__main__':main(Path(sys.argv[1]) if len(sys.argv)>1 else Path('forecasts'))
