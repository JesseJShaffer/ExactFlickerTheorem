"""Strict two-stage Tail-9 replay at N=20M and the two owner cutoffs."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
import os
from pathlib import Path
import subprocess
import tempfile

from allocations import PROJECTIONS, build_case
from model import small_mask
from predictors import exact_aggregate_counts
from prices import bit_table
from rational_lp import laminar_rational

HERE=Path(__file__).resolve().parent
N=20_000_000
OFFSETS=(0,1,455,2160)
WHEELS=(30030,60060)
C=397
P=401

def encode(data):
    return (json.dumps(data,sort_keys=True,separators=(',',':'))+'\n').encode()

def save(path,data):
    raw=encode(data)
    pending=path.with_name(path.name+'.writing')
    with pending.open('wb') as out:
        out.write(raw)
        out.flush()
        os.fsync(out.fileno())
    pending.replace(path)
    assert path.read_bytes()==raw
    return sha256(raw).hexdigest()

def native_output(program, table, read_output, *, shell_indices=None, stretch=False):
    """Supply only source arithmetic and case sizes to the named executable."""
    with tempfile.TemporaryDirectory() as directory:
        build=Path(directory)
        executable=build/'native'
        extra=['-DSAITO_STRETCH'] if stretch else []
        subprocess.run(['c++','-std=c++17','-O3','-march=native','-Wall','-Wextra','-Werror',*extra,
                        str(HERE/program),'-o',str(executable)],check=True)
        if shell_indices is None:shell_indices=[N+offset for offset in OFFSETS]
        request=' '.join(map(str,table))+'\n'+''.join(
            f'{n} {isqrt(isqrt(isqrt(n**9)))}\n' for n in shell_indices)
        out=build/'output.txt'
        with out.open('w') as stream:
            subprocess.run([str(executable)],input=request,text=True,stdout=stream,check=True)
        with out.open() as stream:
            return read_output(stream)

def parse_geometry(stream,expected=8,first_unknown=P):
    rows={}
    for line in stream:
        key,*words=line.split()
        values=list(map(int,words))
        if key=='S':
            n,w,h,count,target,source_max=values
            assert (n,w) not in rows and isqrt(target)<=source_max<first_unknown**2
            row={'n':n,'h':h,'W':w,'max_target':target,'prime_bank_max':source_max,
                 'carrier_count':count,'bins':{},'co':{}}
            rows[n,w]=row
        elif key=='R':
            i,*bins=values;row['bins'][i]=bins
        else:
            assert key=='V'
            b,*coefficients=values
            assert len(coefficients)==6 and b<=row['h'] and b not in row['co']
            row['co'][b]=coefficients
    assert len(rows)==expected
    return rows

def phase_tiles(n,w):
    factors=(2,3,5,7,11,13)
    lo=n*n+1
    # Only wheel residues carry source tests; the physical origin enters as
    # an index into the cached prefix. No target address enters a factor test.
    wheel=30030
    prefix=[0]
    for r in range(wheel):
        prefix.append(prefix[-1]+int(all(r%p for p in factors)))
    def unit_prefix(ticks):
        periods,residue=divmod(ticks,wheel)
        return periods*prefix[-1]+prefix[residue]
    def units(begin,width):
        phase=begin%wheel
        return unit_prefix(phase+width)-unit_prefix(phase)
    out=[]
    for period in (w,2*w):
        periods,sliver=divmod(2*n,period)
        count=units(lo,period)
        remainder=units(lo+periods*period,sliver)
        assert count==units(0,period)
        out.append({'axis':'physical_m','anchor':lo,'phase':lo%period,'period':period,
                    'full':periods,'sliver':sliver,'interior_units':count*periods,
                    'sliver_units':remainder})
    return out

def absolute_count(row,cutoff=C,first_prime=P):
    """Optimize the number of retained prime-v witnesses on a single shell."""
    h=row['h'];mask=small_mask(cutoff,h);unknown=first_prime**2
    pre=sum(v[0] for v in row['bins'].values())
    forced=0
    count=Counter()
    scores=[defaultdict(Counter) for _ in range(5)]
    def key_of(b):
        entry=row['co'].get(b)
        return (b.bit_length()-1,b%4,b%12,entry[4] if entry else 6)
    for b in range(2,h+1):
        if mask[b]:continue
        entry=row['co'].get(b)
        hits=entry[5] if entry else 0
        if b<unknown:
            forced+=hits
            continue
        key=key_of(b)
        for depth in range(5):
            prefix=key[:depth]
            count[prefix]+=1;scores[depth][prefix][-hits]+=1
    fixed=pre-forced
    exact,proof=exact_aggregate_counts(cutoff,h,count,key_of)
    layers={}
    for name,depth in [('L0',0),('L1',1),('L2',3),('L3',4)]:
        if not count:bounds=[fixed,fixed]
        else:
            limits={}
            for key,size in count.items():
                if len(key)>depth:continue
                if depth!=0 and len(key)<=3:limits[key]=[Fraction(exact[key]),Fraction(exact[key])]
                else:limits[key]=[Fraction(0),Fraction(size)]
            bounds=[fixed+laminar_rational(scores[depth],limits,side) for side in (False,True)]
        layers[name]=[str(x) for x in bounds]
    return {'evidence_class':'CERTIFIED_FINITE','pre_head_survivors':pre,
            'fixed_prime_b_losses':forced,'unknown_slots':count[()],
            'conditional_phase_claim':False,'source_valid_layers':layers,
            'pair_count_scope':'Exact coarse B constraints. Phase allocations remain free.',
            'forced_pair_products':proof['ordered_products']}

def prospective(rows):
    carriers=[]
    for w in WHEELS:
        for offset in OFFSETS:
            n=N+offset;row=rows[n,w]
            assert sum(v[5] for v in row['co'].values())==row['carrier_count']
            assert row['h']==(n*n+2*n)//(w+1)**2
            assert (row['h']<P**2)==(n+1<=P*(w+1))
            assert n*n>w**3
            bank_scan=small_mask(C,C)
            assert [p for p in range(C+1,402) if all(p%d for d in range(2,isqrt(p)+1))]==[P]
            assert not bank_scan[C]
            carriers.append({'evidence_class':'CERTIFIED_FINITE','n':n,'W':w,'P':P,
                             'h':row['h'],'j_min':w+1,'q_min_strict':w+1,
                             'max_target':row['max_target'],'forced_geometry_bank_last_prime':row['prime_bank_max'],
                             'raw_tail_incidences':row['carrier_count'],'absolute_count_lp':absolute_count(row),
                             'physical_intervals':phase_tiles(n,w),'pre_by_quotient_mod6':row['bins']})
    cases=[]
    for w in WHEELS:
        for offset in OFFSETS[1:]:
            case,_=build_case((N,w,rows[N,w],rows[N+offset,w],C))
            cases.append(case)
    return {'mission':'v12-W4-tail','evidence_class':'CERTIFIED_FINITE',
            'known_sieve_max_source':C,'next_prime':P,'unknown_square':P*P,
            'above_C_geometry_source_rule':'candidate below P^2 forced by division using sources through C',
            'target_factor_queries_before_serialization':0,
            'stage':'prospective_complete','carriers':carriers,'signed_transition_LPs':cases,
            'definitions':{'n':'square-shell index','physical_shell':'n^2 < m <= n^2+2n',
                           'W':'numeric head and strict quotient/source cutoff j,q>W',
                           'z':'floor(n^(9/8))','raw':'m=j*q*b, W<q<=b, q prime, q*b>z',
                           'kept':'m=j*v, j>W, prime v>z','bit_price':'lower integer endpoint scaled by 2^20'},
            'all_scale_forecast':'square-onset A','below_cube_forecast':'forced-pair coarse B',
            'layers':['L0','L1','L2','L3'],'projections':list(PROJECTIONS)}

def parse_physical(stream,expected=8):
    rows={}
    for line in stream:
        typ,*words=line.split()
        v=list(map(int,words))
        if typ=='S':
            n,w,h,bank,*owners=v
            row={'n':n,'W':w,'h':h,'geometry_bank':bank,'owners':owners,
                 'truth':{},'physical_chirality':[],'cells':[],'even_owner':0,'odd_owners':[]}
            rows[n,w]=row
        elif typ=='R':
            j,*bins=v;row['truth'][j]=bins
        elif typ=='H':row['physical_chirality'].append(v)
        elif typ=='O':
            assert len(v)==2 and v[0]>=2 and v[1]>0
            if v[0]==2:row['even_owner']=v[1]
            else:row['odd_owners'].append(v)
        else:
            assert typ=='Y';row['cells'].append(v)
    assert len(rows)==expected
    return rows

def case_chebyshev(h,tab):
    # Each object is instantiated separately for its own h, after serialization.
    from model import Chebyshev
    obj=Chebyshev(h,tab)
    ranges=[]
    for band in range((P*P).bit_length()-1,h.bit_length()):
        lo=max(P*P,1<<band);hi=min(h,(1<<(band+1))-1)
        if lo<=hi:ranges.append([lo,hi,*obj.bracket(lo,hi)])
    return {'role':'post-commitment diagnostic','h':h,'factor_coverage':obj.bound,'ranges':ranges}

def audit(doc,commitment,truth,tab):
    from allocations import NATIVE,PARITY
    carriers=[]
    for prospective_row in doc['carriers']:
        n=prospective_row['n'];w=prospective_row['W'];row=truth[n,w]
        actual=sum(s[0] for s in row['truth'].values())
        a=prospective_row['absolute_count_lp'];bnds=list(map(Fraction,a['source_valid_layers']['L3']))
        assert bnds[0]<=actual<=bnds[1]
        assert a['pre_head_survivors']-row['owners'][2]==actual
        assert sum(row['owners'])==prospective_row['raw_tail_incidences'] and row['owners'][1]==0
        assert row['even_owner']+sum(r[1] for r in row['odd_owners'])==sum(row['owners'])
        assert row['even_owner']==sum(v[3] for v in row['cells'] if v[1]==0 and v[2] in (0,1,2))
        assert sum(v[2] for v in row['physical_chirality'])==actual
        if w==60060:assert bnds==[actual,actual] and not a['unknown_slots']
        assert all(sum(v[3] for v in row['cells'] if v[2]==i)==
                   (row['owners']+[actual])[i] for i in range(4))
        # Direct prime-v versus prospective head-minus-semi identity, including
        # every native/parity unit and bit-price sum.
        raw_moments=[sum(v[j] for v in row['cells'] if v[2] in (2,3)) for j in range(3,8)]
        pre=prospective_row['pre_by_quotient_mod6']
        rec=[sum(b[0] for b in pre.values())]
        for weights in (NATIVE,PARITY):
            for unit in (0,1):rec.append(sum(weights[int(i)]*b[unit] for i,b in pre.items()))
        assert raw_moments==rec
        assert row['h']==prospective_row['h'] and row['geometry_bank']==prospective_row['forced_geometry_bank_last_prime']
        row_out=dict(row,evidence_class='CERTIFIED_FINITE',physical_kept_witnesses=actual,
                     independent_physical_square_cutoff=n,
                     head_minus_semiprime_identity={'status':'exact','pre_aggregate':rec})
        carriers.append(row_out)
    results=[]
    for case in doc['signed_transition_LPs']:
        w=case['W'];src=truth[N,w];tar=truth[case['target'],w]
        measures={}
        for name,(nn,dd,bit) in PROJECTIONS.items():
            coeff=[nn*x+dd*y for x,y in zip(NATIVE,PARITY)]
            den=(nn+dd)*((1<<20) if bit else 1)
            raw=sum(v*(tar['truth'][i][bit]-src['truth'][i][bit]) for i,v in enumerate(coeff))
            errors=[0,0]
            if bit:
                for i,v in enumerate(coeff):
                    a,b=src['truth'][i][2],tar['truth'][i][2]
                    errors[0]+=min(0,v)*b-max(0,v)*a
                    errors[1]+=max(0,v)*b-min(0,v)*a
            actual=[Fraction(raw+err,den) for err in errors]
            comparisons={}
            for predictor in ('A','B'):
                for r0 in ('0','1'):
                    lp=case['series'][predictor][r0][name]
                    lo,hi=map(Fraction,lp['layers']['L3']['source_valid_enclosure'])
                    assert lo<=actual[0]<=actual[1]<=hi
                    bounds=list(map(Fraction,lp['layers']['L3']['at_center']))
                    if w==60060:
                        assert raw==lp['fixed_numerator']
                        if not bit:assert bounds==actual
                    comparisons[predictor+'/'+r0]={'center_lower':str(bounds[0]),'source_lower':str(lo),
                                                     'source_upper':str(hi)}
            measures[name]={'evidence_class':'CERTIFIED_FINITE','actual_surrogate':str(Fraction(raw,den)),
                            'actual_outward':[str(j) for j in actual], 'LP_comparisons':comparisons}
        results.append({'W':w,'source':N,'target':case['target'],'evidence_class':'CERTIFIED_FINITE',
                        'unseen':case['unresolved_slots'],'measures':measures,
                        'case_chebyshev':case_chebyshev(case['max_cofactor'],tab)})
    return {'mission':'v12-W4-tail','evidence_class':'CERTIFIED_FINITE','stage':'post_commitment',
            'prospective_sha256':commitment,'actual_carriers':carriers,'signed_results':results,
            'absolute_count_compared_to_signed_displacement':False,
            'guardrails':{'zero_unseen_at_60060':'KEEP','raw_population_at_60060':'KEEP',
                          'population_from_scale_inequality_alone':'REJECT',
                          'zero_unseen_implies_positive_signed_difference':'REJECT' if any(
                              r['W']==60060 and Fraction(r['measures']['native/unit']['actual_surrogate'])<=0
                              for r in results) else 'NARROW'}}

def main():
    parser=argparse.ArgumentParser()
    modes=parser.add_mutually_exclusive_group(required=True)
    for flag in ('--write','--prospective','--post','--check'):modes.add_argument(flag,action='store_true')
    args=parser.parse_args()
    if args.check:
        from checks import validate
        validate(HERE);return
    tab=bit_table()
    if args.write or args.prospective:
        rows=native_output('geometry.cpp',tab,parse_geometry)
        data=prospective(rows)
        digest=save(HERE/'prospective.json',data)
        print('Committed all prospective Tail-9 LPs:',digest,flush=True)
        del rows,data
    if args.write or args.post:
        raw=(HERE/'prospective.json').read_bytes()
        digest=sha256(raw).hexdigest();data=json.loads(raw)
        assert data['stage']=='prospective_complete'
        truth=native_output('verify_physical.cpp',tab,parse_physical)
        save(HERE/'receipt.json',audit(data,digest,truth,tab))
        from checks import validate
        validate(HERE)
        print('Verified all physical Tail-9 carriers against committed LPs.',flush=True)

if __name__=='__main__':
    main()
