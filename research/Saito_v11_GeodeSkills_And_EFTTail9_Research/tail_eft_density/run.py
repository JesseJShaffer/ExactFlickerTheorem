"""Prospective EFT forecasts and laminar LPs, then separately launched truth."""
import argparse
import csv
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
import json
from io import StringIO
from pathlib import Path
import subprocess
import tempfile
from model import Chebyshev,small_mask,sieve
from predictors import make_forecasts,source_bank
from prices import bit_table,BITS
from rational_lp import laminar_rational,critical

HERE=Path(__file__).resolve().parent
PART='partial_bank_constrained_lp'
FULL='full_sieve_target_eval'
CENSUS='complete_census'
CONFIG=((1000000,2310),(6000000,30030),(20000000,30030))
OFFSETS=(0,1,455,2160)
NATIVE=(-2,-1,1,2,1,-1)
PARITY=(1,-1,1,-1,1,-1)
PROJECTIONS={'native/unit':(1,0,0),'native/bits':(1,0,1),'lambda37_66/unit':(37,66,0),'lambda37_66/bits':(37,66,1)}

def sources(tab,exe,config,audit=False):
    request=' '.join(map(str,tab))+'\n'+'\n'.join(f'{n+j} {isqrt(isqrt(isqrt((n+j)**9)))} {w}' for n,w in config for j in OFFSETS)+'\n'
    result=subprocess.run([str(exe),'--audit' if audit else '--prospective'],input=request,text=True,capture_output=True,check=True)
    rows=[]
    for line in result.stdout.splitlines():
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
    assert len(rows)==len(config)*len(OFFSETS)
    for i,row in enumerate(rows):
        w=config[i//4][1]
        assert row['carrier_count']>0 and isqrt(row['max_target'])<=row['prime_bank_max']
        assert row['n']**2>w**3
        if not audit:
            assert not row['pronic_chiral_species']
            assert row['owner_split']==[row['carrier_count'],0,0]
            assert all(not any(v[3:]) for v in row['bins'].values())
            del row['owner_split']
    return rows

def structure(src,tar,C):
    h=max(src['h'],tar['h']);P=source_bank(C)[1];start=P*P;mask=small_mask(C,h)
    atoms=[];forced=[];counts=Counter();empty=(0,0,0,0,6)
    def key_of(b):
        a=src['co'].get(b,empty);z=tar['co'].get(b,empty)
        return (b.bit_length()-1,b%4,b%12,7*a[4]+z[4])
    for b in range(2,h+1):
        if mask[b]:continue
        a=src['co'].get(b,empty);z=tar['co'].get(b,empty)
        value=tuple(x-y for x,y in zip(a[:4],z[:4]))
        if b<start:forced.append(value);continue
        key=key_of(b);atoms.append((b,key,value))
        for depth in range(5):counts[key[:depth]]+=1
    data=dict(h=h,P=P,start=start,atoms=atoms,forced=forced,counts=counts,key_of=key_of)
    data['means'],data['bounds'],data['predictor_proof']=make_forecasts(data,C)
    return data

def price_errors(src,tar,coeff,bit,truth=False):
    if not bit:return [0,0]
    index=2+3*int(truth);lo=hi=0
    for i,w in enumerate(coeff):
        a=src['bins'][i][index];b=tar['bins'][i][index]
        lo+=min(w,0)*b-max(w,0)*a;hi+=max(w,0)*b-min(w,0)*a
    return [lo,hi]

def project(src,tar,data,nn,dd,bit,predictor,r0):
    coeff=[nn*x+dd*y for x,y in zip(NATIVE,PARITY)]
    den=(nn+dd)*(BITS if bit else 1)
    def value(row):return nn*row[bit]+dd*row[bit+2]
    fixed=sum(w*(tar['bins'][i][bit]-src['bins'][i][bit]) for i,w in enumerate(coeff))+sum(value(v) for v in data['forced'])
    errors=price_errors(src,tar,coeff,bit)
    groups=[defaultdict(Counter) for _ in range(5)]
    for _,key,row in data['atoms']:
        for depth in range(5):groups[depth][key[:depth]][value(row)]+=1
    count=data['counts'];means=data['means'][predictor];bounds=data['bounds'][predictor]
    def estimate(depth,delta=None,negative=False):
        if not data['atoms']:return Q(fixed+errors[int(negative)])
        if depth==0:limits={():[Q(0),Q(count[()])]}
        else:
            limits={k:list(v) for k,v in bounds.items() if len(k)<=depth}
            if delta is not None:
                for key in limits:
                    radius=delta*count[key]+(r0 if len(key)==4 else 0)
                    limits[key]=[max(limits[key][0],means[key]-radius),min(limits[key][1],means[key]+radius)]
        return fixed+laminar_rational(groups[depth],limits,negative)+errors[int(negative)]
    layers={}
    for label,depth in [('L0',0),('L1',1),('L2',3),('L3',4)]:
        layers[label]=dict(evidence_class=PART,at_center=[str(estimate(depth,Q(0),s)/den) for s in (False,True)],source_valid_enclosure=[str(estimate(depth,None,s)/den) for s in (False,True)])
    previous=list(map(Q,layers['L0']['at_center']))
    for label in ('L1','L2','L3'):
        now=list(map(Q,layers[label]['at_center']));assert previous[0]<=now[0]<=now[1]<=previous[1];previous=now
    crossing=critical(lambda delta:estimate(4,delta)/den)
    crossing.update(evidence_class=PART,conditional_phase_boxes=bool(data['atoms']),r0=r0)
    return dict(evidence_class=PART,denominator=den,fixed_numerator=fixed,price_error_numerators=errors,layers=layers,critical_tolerance=crossing)

def observe(data,flags):
    totals=Counter()
    for b,key,_ in data['atoms']:
        if not flags[b]:
            for depth in range(5):totals[key[:depth]]+=1
    out={}
    for predictor,means in data['means'].items():
        rounds={}
        for r0 in (0,1):
            leaf={k:max(Q(0),abs(totals[k]-means[k])-r0)/n for k,n in data['counts'].items() if len(k)==4}
            allcells={k:max(Q(0),abs(totals[k]-means[k])-(r0 if len(k)==4 else 0))/n for k,n in data['counts'].items()}
            rounds[str(r0)]=dict(delta_obs=str(max(allcells.values(),default=Q(0))),
                bulk_leaf_delta_obs=str(max((v for k,v in leaf.items() if data['counts'][k]>=10),default=Q(0))),
                small_leaf_delta_obs=str(max((v for k,v in leaf.items() if data['counts'][k]<10),default=Q(0))),
                microscopic_leaf_delta_obs=str(max((v for k,v in leaf.items() if data['counts'][k]<=5),default=Q(0))))
        source_error=max((abs(totals[k]-means[k]) for k in means if len(k)<=3),default=Q(0))
        if predictor=='B':assert source_error==0
        out[predictor]=dict(evidence_class=FULL,rounding=rounds,maximum_band_residue_absolute_error=str(source_error),
             total_forecast=str(means.get((),Q(0))),actual_unknown_primes=totals[()],
             total_relative_error=str((means[()]-totals[()])/totals[()]) if totals[()] else '0')
    return out,totals

def direct_values(src,tar,data,flags):
    results={}
    for name,(nn,dd,bit) in PROJECTIONS.items():
        coeff=[nn*x+dd*y for x,y in zip(NATIVE,PARITY)];den=(nn+dd)*(BITS if bit else 1)
        truth=sum(w*(tar['bins'][i][bit+3]-src['bins'][i][bit+3]) for i,w in enumerate(coeff))
        errors=price_errors(src,tar,coeff,bit,True)
        value=lambda row:nn*row[bit]+dd*row[bit+2]
        reconstruction=sum(w*(tar['bins'][i][bit]-src['bins'][i][bit]) for i,w in enumerate(coeff))+sum(value(v) for v in data['forced'])+sum(value(v) for b,_,v in data['atoms'] if not flags[b])
        assert truth==reconstruction
        results[name]=dict(evidence_class=FULL,surrogate_numerator=truth,denominator=den,outward=[str(Q(truth+e,den)) for e in errors])
    return results

def build_case(request):
    base,head,src,tar,C=request
    data=structure(src,tar,C)
    series={pred:{str(r0):{name:project(src,tar,data,*params,pred,r0) for name,params in PROJECTIONS.items()} for r0 in (0,1)} for pred in ('A','B')}
    leaf=[n for k,n in data['counts'].items() if len(k)==4]
    case=dict(evidence_class=PART,source=base,target=tar['n'],W=head,C=C,P=data['P'],
        max_cofactor=data['h'],unresolved_floor=data['start'],unresolved_slots=len(data['atoms']),
        predictor_proof=data['predictor_proof'],leaf_size_counts=dict(microscopic=sum(n<=5 for n in leaf),small=sum(n<10 for n in leaf),bulk=sum(n>=10 for n in leaf)),
        forecasts={pred:[dict(evidence_class=PART,key=list(k),slots=data['counts'][k],center=str(v)) for k,v in sorted(means.items())] for pred,means in data['means'].items()},series=series)
    del data['key_of']
    return case,(src,tar,data)

def main():
    tab=bit_table()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/'raster'
        subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(HERE/'raster.cpp'),'-o',str(exe)],check=True)
        rows=sources(tab,exe,CONFIG)
        print('Prospective physical geometry complete; solving 30 isolated bank cases.',flush=True)
        requests=[]
        for index,(base,head) in enumerate(CONFIG):
            src=rows[index*4]
            for tar in rows[index*4+1:index*4+4]:
                for C in ((199,307,397,521) if base==20000000 else (199,307,397)):
                    requests.append((base,head,src,tar,C))
        cases=[];states=[]
        with ProcessPoolExecutor(max_workers=3) as pool:
            for case,state in pool.map(build_case,requests):
                cases.append(case);states.append(state)
                print('LP complete',case['source'],case['target'],case['C'],flush=True)
        # Commitment precedes any target truth read, full cofactor sieve, or audit process.
        commitment=sha256(json.dumps(cases,separators=(',',':')).encode()).hexdigest()
        (Path(tmp)/'prospective_commitment.txt').write_text(commitment+'\n')
        assert (Path(tmp)/'prospective_commitment.txt').read_text().strip()==commitment
        print('All LPs committed; opening truth stage.',flush=True)
        archived=json.loads((HERE/'archived_v10_truth.json').read_text())
        high=sources(tab,exe,CONFIG[2:],audit=True)
        old_actual={(c['source'],c['target']):c['actual_displacements'] for c in archived['truth']}
        high_lookup={r['n']:r for r in high};old_carriers={r['n']:r for r in archived['carriers']}
        local_cheb={};truth_cache={}
        for case,(src,tar,data) in zip(cases,states):
            h=data['h']
            if h not in truth_cache:truth_cache[h]=sieve(h)
            flags=truth_cache[h]
            observation,totals=observe(data,flags)
            if case['source']==20000000:
                actual=direct_values(high_lookup[src['n']],high_lookup[tar['n']],data,flags)
            else:
                actual=old_actual[(src['n'],tar['n'])]
                for name,(nn,dd,bit) in PROJECTIONS.items():
                    coeff=[nn*x+dd*y for x,y in zip(NATIVE,PARITY)]
                    val=lambda row:nn*row[bit]+dd*row[bit+2]
                    reconstruction=sum(w*(tar['bins'][i][bit]-src['bins'][i][bit]) for i,w in enumerate(coeff))+sum(val(v) for v in data['forced'])+sum(val(v) for b,_,v in data['atoms'] if not flags[b])
                    assert reconstruction==actual[name]['surrogate_numerator']
            if h not in local_cheb:local_cheb[h]=Chebyshev(h,tab)
            cheb=local_cheb[h];assert cheb.bound==isqrt(h)
            bounds=[]
            for k,n in sorted(data['counts'].items()):
                if len(k)!=1:continue
                lo,hi=max(data['start'],2**k[0]),min(h,2**(k[0]+1)-1)
                a,b=cheb.bracket(lo,hi);assert a<=totals[k]<=b
                bounds.append([k[0],lo,hi,a,b,totals[k]])
            case.update(oracle=dict(evidence_class=FULL,predictor_observations=observation,actual_displacements=actual),
                        isolated_chebyshev=dict(case_h=h,prime_ceiling=cheb.bound,role='post-LP source-valid diagnostic only; never a predictor center',band_brackets=bounds))
            for pred in ('A','B'):
                for r0 in (0,1):
                    obs=Q(observation[pred]['rounding'][str(r0)]['delta_obs'])
                    for name,serie in case['series'][pred][str(r0)].items():
                        t=serie['critical_tolerance'];t['delta_obs']=str(obs)
                        t['observed_box_certifies_positive']=Q(t['D0'])>0 and (t['delta_crit'] is None or obs<Q(t['delta_crit']))
                        lo,hi=map(Q,serie['layers']['L3']['source_valid_enclosure']);a,b=map(Q,actual[name]['outward'])
                        assert lo<=a<=b<=hi
        carriers=[]
        for i,r in enumerate(rows):
            truth=high_lookup[r['n']] if i>=8 else old_carriers[r['n']]
            assert truth['carrier_count']==r['carrier_count']
            fields={k:v for k,v in truth.items() if k not in ('bins','co','tiles')}
            fields.update(tiles=r['tiles'],evidence_class=CENSUS,W=CONFIG[i//4][1],measurement_axis='physical_m',
                          prime_bank_max=r['prime_bank_max'],
                          truth_bank_metadata=truth['prime_bank_max'],
                          prospective_prime_bank_max=r['prime_bank_max'],
                          prospective_head_jmax=(r['n']**2+2*r['n'])//(isqrt(isqrt(isqrt(r['n']**9)))+1),
                          truth_source='new_post_LP_audit' if i>=8 else 'SHA256_verified_v10_archive',
                          horizon_squared=r['n']**2,moving_threshold_cube=CONFIG[i//4][1]**3)
            carriers.append(fields)
    return dict(evidence_class=PART,configurations=[list(c) for c in CONFIG],offsets=list(OFFSETS),
        carriers=carriers,cases=cases,prospective_commitment=commitment,
        truth_execution=dict(all_LPs_before_archive_truth_read=True,all_LPs_before_target_sieve=True,
                             all_LPs_before_cpp_audit=True,old_static_truth_reused=True),
        source_scope='Native two-shell tail receiver only; head and whole-shell drift remain separate.',
        predictor_scope='A: requested first-incidence formula enclosed by integer ratios; B: exact forced-pair band/residue counts with uniform phase prediction. B exact source constraints remain fixed under perturbation.',
        tile_format=['period','start','end_exclusive','complete_periods','phase','single_sliver','units_per_W','interior_units'])

def csv_bytes(result):
    buf=StringIO();writer=csv.writer(buf,lineterminator='\n')
    writer.writerow(['N','offset','W','C','P','unresolved_slots','predictor','r0','projection','status','delta_crit','delta_obs','bulk_delta_obs','D0_lower','D1_lower','observed_box_certifies_positive','evidence_class'])
    for case in result['cases']:
        for pred in ('A','B'):
            for r0 in ('0','1'):
                obs=case['oracle']['predictor_observations'][pred]['rounding'][r0]
                for name,series in case['series'][pred][r0].items():
                    t=series['critical_tolerance']
                    writer.writerow([case['source'],case['target']-case['source'],case['W'],case['C'],case['P'],case['unresolved_slots'],pred,r0,name,t['status'],t['delta_crit'] if t['delta_crit'] is not None else 'unbounded_after_saturation',t['delta_obs'],obs['bulk_leaf_delta_obs'],t['D0'],t['D1'],t['observed_box_certifies_positive'],PART])
    return buf.getvalue().encode()

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--write',action='store_true');args=parser.parse_args()
    result=main();raw=json.dumps(result,separators=(',',':'))+'\n';dest=HERE/'receipt.json'
    if args.write:
        dest.write_text(raw);(HERE/'tolerances.csv').write_bytes(csv_bytes(result))
    else:
        assert raw==dest.read_text();assert (HERE/'tolerances.csv').read_bytes()==csv_bytes(result)
    print('PASS 12 physical carriers, 30 cutoff transitions, 480 four-layer exact rational series.')
