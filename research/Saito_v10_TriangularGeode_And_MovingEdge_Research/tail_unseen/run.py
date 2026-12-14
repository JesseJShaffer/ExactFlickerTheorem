"""Unseen-bank sensitivity on the native physical product carrier."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as Q
from math import isqrt
import json
from pathlib import Path
import subprocess
import tempfile
from model import Chebyshev,small_mask,sieve
from prices import bit_table,BITS
from rational_lp import laminar_rational,critical

HERE=Path(__file__).resolve().parent
PART='partial_bank_constrained_lp'
FULL='full_sieve_target_eval'
CENSUS='complete_census'
CONFIG=((1000000,2310),(6000000,30030))
OFFSETS=(0,1,455,2160)
CS=(199,307,397)
NATIVE=(-2,-1,1,2,1,-1)
PARITY=(1,-1,1,-1,1,-1)

def sources(tab):
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'raster';out=Path(tmp)/'raw.txt'
        subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(HERE/'raster.cpp'),'-o',str(exe)],check=True)
        request=' '.join(map(str,tab))+'\n'+'\n'.join(f'{n+j} {isqrt(isqrt(isqrt((n+j)**9)))} {w}' for n,w in CONFIG for j in OFFSETS)+'\n'
        with out.open('w') as f:subprocess.run([str(exe)],input=request,text=True,stdout=f,check=True)
        rows=[]
        for line in out.read_text().splitlines():
            kind,*fields=line.split();v=list(map(int,fields))
            if kind=='S':
                n,h,total,*items=v
                row=dict(n=n,h=h,carrier_count=total,owner_split=items[:3],max_target=items[3],prime_bank_max=items[4],pronic_chiral_species=[],signed_cells=[],tiles=[],bins={},co={})
                rows.append(row)
            elif kind=='H':row['pronic_chiral_species'].append(v)
            elif kind=='Y':row['signed_cells'].append(v)
            elif kind=='T':row['tiles'].append(v)
            elif kind=='R':row['bins'][v[0]]=v[1:]
            else:assert kind=='V';row['co'][v[0]]=v[1:]
        for i,row in enumerate(rows):
            w=CONFIG[i//4][1]
            assert row['carrier_count']>0 and isqrt(row['max_target'])<=row['prime_bank_max']
            assert row['n']**2>w**3
            assert sum(row['owner_split'])==row['carrier_count']
        return rows

def structure(src,tar,C,cheb):
    h=max(src['h'],tar['h']);start=(C+1)**2;mask=small_mask(C,h)
    atoms=[];forced=[];counts=Counter();empty=(0,0,0,0,6)
    for b in range(2,h+1):
        if mask[b]:continue
        a=src['co'].get(b,empty);z=tar['co'].get(b,empty)
        value=tuple(x-y for x,y in zip(a[:4],z[:4]))
        if b<start:
            forced.append(value);continue
        key=(b.bit_length()-1,b%4,b%12,7*a[4]+z[4])
        atoms.append((b,key,value))
        for depth in range(5):counts[key[:depth]]+=1
    if not atoms:return dict(h=h,start=start,atoms=[],forced=forced,counts={},bounds={},means={},band_rows=[])
    bounds={k:(Q(0),Q(n)) for k,n in counts.items()}
    bands=[]
    for k,n in sorted(counts.items()):
        if len(k)>1:continue
        l,u=(start,h) if not k else (max(start,2**k[0]),min(h,2**(k[0]+1)-1))
        lo,hi=cheb.bracket(l,u);lo=max(0,lo);hi=min(n,hi)
        assert lo<=hi
        bounds[k]=(Q(lo),Q(hi))
        if k:bands.append([k[0],l,u,n,lo,hi])
    lower=sum((bounds[(r[0],)][0] for r in bands),Q(0));upper=sum((bounds[(r[0],)][1] for r in bands),Q(0))
    lo=max(lower,bounds[()][0]);hi=min(upper,bounds[()][1]);assert lo<=hi
    target=(lo+hi)/2
    ratio=(target-lower)/(upper-lower) if upper>lower else Q(0)
    centers={r[0]:bounds[(r[0],)][0]+ratio*(bounds[(r[0],)][1]-bounds[(r[0],)][0]) for r in bands}
    means={():target}
    for key,n in counts.items():
        if key:means[key]=n*centers[key[0]]/counts[(key[0],)]
    return dict(h=h,start=start,atoms=atoms,forced=forced,counts=counts,bounds=bounds,means=means,band_rows=bands)

def price_errors(src,tar,coeff,bit,truth=False):
    if not bit:return [0,0]
    index=2+3*int(truth);lo=hi=0
    for i,w in enumerate(coeff):
        a=src['bins'][i][index];b=tar['bins'][i][index]
        lo+=min(w,0)*b-max(w,0)*a;hi+=max(w,0)*b-min(w,0)*a
    return [lo,hi]

def project(src,tar,data,nn,dd,bit):
    coeff=[nn*x+dd*y for x,y in zip(NATIVE,PARITY)]
    den=(nn+dd)*(BITS if bit else 1)
    def value(row):return nn*row[bit]+dd*row[bit+2]
    fixed=sum(w*(tar['bins'][i][bit]-src['bins'][i][bit]) for i,w in enumerate(coeff))+sum(value(v) for v in data['forced'])
    errors=price_errors(src,tar,coeff,bit)
    groups=[defaultdict(Counter) for _ in range(5)]
    for _,key,row in data['atoms']:
        for depth in range(5):groups[depth][key[:depth]][value(row)]+=1
    count=data['counts'];means=data['means'];bounds=data['bounds']
    def estimate(depth,delta=None,negative=False):
        if not data['atoms']:return Q(fixed+errors[int(negative)])
        if depth==0:limits={():[Q(0),Q(count[()])]}
        else:
            limits={k:list(v) for k,v in bounds.items() if len(k)<=depth}
            if delta is not None:
                for key in limits:
                    radius=delta*count[key]
                    limits[key]=[max(limits[key][0],means[key]-radius),min(limits[key][1],means[key]+radius)]
        return fixed+laminar_rational(groups[depth],limits,negative)+errors[int(negative)]
    layers={}
    for label,depth in [('L0',0),('L1',1),('L2',3),('L3',4)]:
        layers[label]=dict(evidence_class=PART,at_center=[str(estimate(depth,Q(0),s)/den) for s in (False,True)],certified_without_phase_prediction=[str(estimate(depth,None,s)/den) for s in (False,True)])
    lo0=Q(layers['L0']['at_center'][0]);previous=lo0
    for label in ('L1','L2','L3'):
        now=Q(layers[label]['at_center'][0]);assert now>=previous;previous=now
    crossing=critical(lambda delta:estimate(4,delta)/den)
    crossing.update(evidence_class=PART,observable='lower outward native tail displacement',delta_units='maximum absolute eligible-slot density perturbation in every imposed marginal',conditional_on_phase_box=bool(data['atoms']))
    return dict(evidence_class=PART,denominator=den,fixed_numerator=fixed,price_error_numerators=errors,layers=layers,critical_tolerance=crossing)

def oracle(src,tar,data,projections,flags):
    totals=Counter()
    for b,key,_ in data['atoms']:
        if not flags[b]:
            for depth in range(5):totals[key[:depth]]+=1
    need={}
    for label,depth in [('L1',1),('L2',3),('L3',4)]:
        need[label]=str(max((abs(Q(totals[k])-data['means'][k])/n for k,n in data['counts'].items() if len(k)<=depth),default=Q(0)))
    results={}
    for name,(nn,dd,bit) in projections.items():
        coeff=[nn*x+dd*y for x,y in zip(NATIVE,PARITY)];den=(nn+dd)*(BITS if bit else 1)
        truth=sum(w*(tar['bins'][i][bit+3]-src['bins'][i][bit+3]) for i,w in enumerate(coeff))
        errors=price_errors(src,tar,coeff,bit,True)
        value=lambda row:nn*row[bit]+dd*row[bit+2]
        reconstruction=sum(w*(tar['bins'][i][bit]-src['bins'][i][bit]) for i,w in enumerate(coeff))+sum(value(v) for v in data['forced'])+sum(value(v) for b,_,v in data['atoms'] if not flags[b])
        assert truth==reconstruction
        results[name]=dict(evidence_class=FULL,surrogate_numerator=truth,denominator=den,outward=[str(Q(truth+e,den)) for e in errors])
    return dict(evidence_class=CENSUS,required_prediction_error_density=need,actual_displacements=results)

def main():
    tab=bit_table();rows=sources(tab);h=max(r['h'] for r in rows);cheb=Chebyshev(h,tab)
    projections={'native/unit':(1,0,0),'native/bits':(1,0,1),'lambda37_66/unit':(37,66,0),'lambda37_66/bits':(37,66,1)}
    cases=[]
    for index,(base,head) in enumerate(CONFIG):
        src=rows[index*4]
        for tar in rows[index*4+1:index*4+4]:
            for C in CS:
                data=structure(src,tar,C,cheb)
                series={key:project(src,tar,data,*parameters) for key,parameters in projections.items()}
                # Complete target truth is evaluated only after the prospective LPs finish.
                audit=oracle(src,tar,data,projections,sieve(data['h']))
                cases.append(dict(evidence_class=PART,source=base,target=tar['n'],W=head,C=C,max_cofactor=data['h'],unresolved_floor=data['start'],unresolved_slots=len(data['atoms']),prediction_basis='midpoint of compatible finite factorial-count brackets, allocated proportionally to eligible geometric slots',prediction_theorem='conditional diagnostic; v6 block mean supplies no individual phase-marginal guarantee',band_bounds=data['band_rows'],marginal_forecast=[dict(key=list(k),slots=n,center=str(data['means'][k]),evidence_class=PART) for k,n in sorted(data['counts'].items())],series=series,oracle=audit))
    carriers=[]
    for i,r in enumerate(rows):
        fields={k:v for k,v in r.items() if k not in ('bins','co')}
        fields.update(evidence_class=CENSUS,W=CONFIG[i//4][1],measurement_axis='physical_m',horizon_squared=r['n']**2,moving_threshold_cube=CONFIG[i//4][1]**3)
        carriers.append(fields)
    return dict(evidence_class=PART,configurations=[list(x) for x in CONFIG],offsets=list(OFFSETS),cutoffs=list(CS),carriers=carriers,cases=cases,source_scope='v9 signed two-shell tail receiver; whole-shell head/drift not included',tile_format=['period','interior_start','interior_end_exclusive','complete_tiles','start_sliver','end_sliver','unit_count_per_W','interior_physical_units'],prediction_scope='Exact rational sensitivity to an explicitly selected zero-PNT bracket-center model; no target truth enters that model. An independent all-shell bound for its phase discrepancy remains open.')

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    result=main();raw=json.dumps(result,separators=(',',':'))+'\n';dest=HERE/'receipt.json'
    if args.write:dest.write_text(raw)
    else:assert raw==dest.read_text()
    print('PASS 8 physical carriers, 18 cutoff transitions, 72 four-layer rational sensitivity series.')
