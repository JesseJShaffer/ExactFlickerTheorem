"""Receipt certificates and targeted semantic mutation controls for v11-T4."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt
import copy,hashlib,importlib.util,json,sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))

def module(name,filename):
    spec=importlib.util.spec_from_file_location(name,HERE/filename)
    obj=importlib.util.module_from_spec(spec);spec.loader.exec_module(obj);return obj

discrete=module('_erh_v11_discrete','discrete.py')
sd=module('_erh_v11_spectral','spectral_decompose.py')
import band_energy
S=1<<54
OUTPUTS=('cubic_receipt.json','norm_receipt.json','decomposition_receipt.json')

def pair(x):
    a,b=map(F,x);assert a<=b;return [a,b]

def horizon(row):
    required=isqrt(row['max_target']);p=row['actual_max_source_prime']
    assert row['required_prime_root']==required
    assert row['prime_bank_max']==row['prime_bank_coverage_endpoint']==p>=required
    assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
    assert all(any(n%d==0 for d in range(2,isqrt(n)+1)) for n in range(required,p))
    assert row['axis']=='physical_m' and row['carrier_count']>0

def cubic_check(r):
    assert r['evidence_class']=='complete_census' and r['dyadic_scale']==S and r['display_ticks']==10**14
    assert r['census_counts_only_no_uniform_orientation_claim'] and len(r['rows'])==1
    for a in r['rows']:
        d=a['D'];assert d==643 and a['evidence_class']=='complete_census'
        horizon(a)
        assert a['full_pair_census'] and a['full_carrier_covered']
        assert a['census_scope']=='full_oriented_cubic_carrier'
        assert a['physical_product_cap']==d**6 and a['factor_prefix']==a['max_target']==d**6//(d*d+1)
        assert a['rank_upper_bound']==1 and a['source_frames']>0 and a['peeled_stride']==7
        cells=a['chiral_cells'];assert len(cells)==16 and all(x[0]>0 and 0<x[1]<x[2] for x in cells)
        raw=sum(x[0] for x in cells)
        assert a['first_owner_split']==dict(scope='enumerated_distinct_prime_pairs',raw_hits=raw,
                    earlier_owner=0,LPF_eq_q_composite_cofactor=0,LPF_eq_q_prime_cofactor=raw)
        assert a['same_character_pairs']==sum(cells[4*j+k][0] for j in range(4) for k in range(4) if j//2==k//2)
        def mass(offset,column):return F(sum(cells[4*j+k][column] for j in range(offset,offset+2) for k in range(offset,offset+2)),S*S)
        def ticks(x,y):return [x.numerator*10**14//x.denominator,-(-y.numerator*10**14//y.denominator)]
        p0,p1=mass(2,1),mass(2,2);i0,i1=mass(0,1),mass(0,2)
        assert a['split_mass_ticks']==ticks(p0,p1) and a['inert_mass_ticks']==ticks(i0,i1)
        assert a['ratio_ticks']==ticks((p0-i1)/(p0+i1),(p1-i0)/(p1+i0)) and a['ratio_ticks'][0]>0
        assert sum(x[1] for x in a['prime_classes'])==a['carrier_count']
        nu=a['norm_union_from_complete_split_bank'];sn=sum(x[1] for x in a['prime_classes'] if x[0]>=2)
        st=sum(x[2] for x in a['prime_classes'] if x[0]>=2)
        assert nu==dict(evidence_class='complete_census',physical_interval=[d*d+1,a['max_target']],unique_split_primes=sn,
                       harmonic_interval=[str(F(st,S)),str(F(st+sn,S))],coverage='exact_reduced_form_union_identity',
                       coordinates_individually_enumerated=False,complete_split_prime_bank=True,uniform_Omega_one_claim=False)
        assert len(a['physical_octants'])==16
        for key,p,q,lifts in a['physical_octants']:
            assert d*d<p<q and p*q<=d**6 and discrete.character(p*p-1,d)>=0
            j=2*int(discrete.character(p,d)==1)+int(p%4==3)
            k=2*int(discrete.character(q,d)==1)+int(q%4==3)
            assert key==4*j+k and len(lifts)==8
            for h,l,b,*stored in lifts:
                assert stored==discrete.locate(h*l*b*p*q,p,30*d)
    return True

def norm_check(r):
    assert r['evidence_class']=='complete_census' and r['dyadic_unit']==S
    assert r['two_independent_integer_coordinates'] and r['prime_values_deduplicated'] and r['no_uniform_Omega_one_claim']
    expected=[(d,'D2_floor_sqrtD') for d in (163,427,643,1007,1483,2683,4027,5923)]+[(643,'D3')]
    assert [(a['D'],a['window_policy']) for a in r['rows']]==expected
    floors=[F(17433,400000),F(36671,1000000)]
    for a in r['rows']:
        d=a['D'];horizon(a);assert a['evidence_class']=='complete_census'
        lo,hi=a['physical_interval'];assert lo==d*d+1 and hi==a['max_target']<=d**4
        assert hi==(d**3 if a['window_policy']=='D3' else d*d*isqrt(d))
        assert a['upper_below_D4'] and a['rough_head']==d*d
        phase=a['phase_anchored'];A=30*d
        assert phase==dict(lo=lo,lo_mod_A=lo%A,A=A,full_periods=(hi-lo+1)//A,sliver_width=(hi-lo+1)%A)
        assert a['physical_tiles']>0 and a['coordinate_checks']>0 and a['missing_split_primes']==0
        assert a['inverse_pairs_folded'] and a['inverse_folded_classes_disjoint_on_census']
        assert not a['uniform_positive_harmonic_mass_proved']
        catalog=[]
        for aa in range(1,isqrt(d//3)+1):
            for bb in range(-aa,aa+1):
                if (bb*bb+d)%(4*aa):continue
                cc=(bb*bb+d)//(4*aa)
                if aa>cc or (bb<0 and (abs(bb)==aa or aa==cc)):continue
                catalog.append([aa,bb,cc])
        assert a['full_reduced_catalog']==catalog and a['reduced_form_count']==len(catalog)
        assert [f['form'] for f in a['forms']]==[f for f in catalog if f[1]>=0]
        for f in a['forms']:
            assert f['evidence_class']=='complete_census' and f['distinct_y_with_prime_value']>1
            assert f['max_prime_y']>=f['distinct_y_with_prime_value']
            assert f['geometric_events']>=f['prime_representation_events']>=f['distinct_prime_values']>0
            cells=f['chiral_cells'];assert len(cells)==8
            count=cells[0]+cells[4];ticks=cells[1]+cells[5]
            deep=cells[2]+cells[6];dt=cells[3]+cells[7]
            assert f['distinct_prime_values']==count and f['y_ge2_unique_primes']==deep<=count
            assert pair(f['harmonic_interval'])==[F(ticks,S),F(ticks+count,S)]
            assert pair(f['y_ge2_harmonic_interval'])==[F(dt,S),F(dt+deep,S)]
        rails=a['chiral_union'];assert len(rails)==2
        assert all(v[1:3]==v[5:7] for v in rails)
        count=sum(v[1] for v in rails);ticks=sum(v[2] for v in rails)
        deep=sum(v[3] for v in rails);dt=sum(v[4] for v in rails)
        assert count==a['unique_split_primes']==sum(f['distinct_prime_values'] for f in a['forms'])
        assert deep==a['y_ge2_unique_primes']==sum(f['y_ge2_unique_primes'] for f in a['forms'])
        assert pair(a['H_seam_interval'])==[F(ticks,S),F(ticks+count,S)]
        assert pair(a['H_y_ge2_interval'])==[F(dt,S),F(dt+deep,S)]
        assert a['principal_H_interval']==a['forms'][0]['harmonic_interval']
        assert list(map(F,a['compared_floors']))==floors
        for key,interval_key in [('union_exceeds_floors','H_seam_interval'),('y_ge2_exceeds_floors','H_y_ge2_interval'),('principal_exceeds_floors','principal_H_interval')]:
            assert a[key]==[F(a[interval_key][0])>f for f in floors]
        assert len(a['physical_witnesses'])==2*len(a['forms'])
        for fi,ch,p,x,y,p2,x2,y2 in a['physical_witnesses']:
            aa,bb,cc=a['forms'][fi]['form']
            for q,xx,yy in ((p,x,y),(p2,x2,y2)):
                assert aa*xx*xx+bb*xx*yy+cc*yy*yy==q and lo<=q<=hi and xx!=0 and yy!=0
                assert discrete.character(q,d)==1 and int(q%4==3)==ch
                discrete.locate(q,d,A)
            assert y2>=2
        assert len(a['physical_octants'])==2
        for o in a['physical_octants']:
            assert int(o['prime']%4==3)==o['chiral'] and len(o['lifts'])==8
            for h,l,b,*stored in o['lifts']:assert stored==discrete.locate(h*l*b*o['prime'],d,A)
    return True

def enclosure_certificate(matrix,metric,bounds,bits):
    assert bounds[0]<bounds[1]
    assert sd.test_threshold(matrix,metric,bounds[0],bits=bits)
    assert not sd.test_threshold(matrix,metric,bounds[1],True,bits)

def decomposition_check(r):
    assert r['evidence_class']=='owner_free_gram' and r['matrix_dyadic_scale']==1<<96 and r['rayleigh_scale']==1<<30
    assert not r['Astra_specialization_pending'] and r['physical_frequency_band_status']=='supplied_DFT_and_Nyquist_implemented'
    assert r['static_prime_power_and_arch_quadrature_not_rerun'] and r['archived_chart_count']==35
    assert r['normalization']==dict(archived_code_kernel_to_literal_user_kernel_divisor=5040,
        archived_code_matches_actual_Run38_kernel=True,user_literal_kernel_has_additional_outer_divisor=5040,
        absolute_diagnostics_primary='literal_user_kernel',generalized_ratios_invariant=True,
        ordinary_eigenvectors_invariant=True,literal_E_over_W_equals_5040_times_code_E_over_W=True)
    assert r['band_spec']==band_energy.spec_receipt() and r['auxiliary_coordinate_frame']==sd.parseval_frame()
    raw=(HERE/'archived_arch0_charts.json').read_bytes();old=json.loads(raw)
    assert r['archived_input_sha256']==hashlib.sha256(raw).hexdigest() and len(r['rows'])==35
    unit=1<<96;lam=1<<30;refine=1<<50
    metric_lags=[[unit,unit]]+[[0,0] for _ in range(14)]
    for row,archive in zip(r['rows'],old['scaling_rows']):
        assert row['evidence_class']=='owner_free_gram' and (row['D'],row['c'],row['h_dyadic96'])==(archive['D'],archive['c'],archive['h_dyadic96'])
        assert not row['arithmetic_or_arch_quadrature_recomputed'] and not row['physical_frequency_band_missing']
        D=archive['matrix_lags']['D'];W=archive['matrix_lags']['W'];h=sd.interval(archive['h_dyadic96'])
        g=sd.gram_lags(h);lift=2*sd.iv.log(sd.iv.pi)+2*sd.iv.euler+4*sd.iv.log(2)
        liftg=[sd.endpoints(lift*x) for x in g]
        A=sd.add(D,liftg,-1);P=sd.add(W,A,-1);comp=sd.add(sd.multiple(D,2),W,-1)
        ac=sd.add(D,liftg);dmr=sd.add(sd.multiple(A,2),W,-1);cont=band_energy.continuous_lags(archive['h_dyadic96'])
        assert row['derived_lags']==dict(G0=[sd.endpoints(x) for x in g],DplusDed=A,RplusDed=P,continuous_Nyquist_code=cont)
        assert row['c_star_dyadic96']==sd.endpoints(lift)
        gap=[lam-archive['rho_dyadic30'][1],lam-archive['rho_dyadic30'][0]]
        assert row['reused_archived_contraction_gap_dyadic30']==gap and row['actual_strict_gap']==(gap[0]>0)
        arh=[];pn=[];minus=[]
        assert len(row['directions'])==4 and len(row['spectra'])==len(row['band_operator_bounds'])==2
        for si,even in enumerate((True,False)):
            name='even' if even else 'odd'
            dd=sd.sector(D,even);ww=sd.sector(W,even);aa=sd.sector(A,even);pp=sd.sector(P,even)
            metric=sd.sector(metric_lags,even);cc=sd.sector(cont,even)
            sp=row['spectra'][si];assert sp['sector']==name and sp['evidence_class']=='owner_free_gram'
            mapping={'DplusDed_over_Darch0_min':aa,'arch_complement_over_Darch0_min':sd.sector(ac,even),
                'RplusDed_over_Darch0_min':pp,'negative_RplusDed_over_Darch0_min':sd.sector(sd.multiple(P,-1),even),
                'DplusDed_minus_RplusDed_over_Darch0_min':sd.sector(dmr,even)}
            for key,matrix in mapping.items():enclosure_certificate(matrix,dd,sp[key],30)
            lower=sp['RplusDed_over_Darch0_min'];negative=sp['negative_RplusDed_over_Darch0_min']
            norm=[max(-lower[1],-negative[1]),max(-lower[0],-negative[0])]
            assert sp['prime_power_operator_norm']==norm;pn.append(norm)
            arh.extend((sp['DplusDed_over_Darch0_min'],sp['arch_complement_over_Darch0_min']))
            minus.append(sp['DplusDed_minus_RplusDed_over_Darch0_min'])
            op=row['band_operator_bounds'][si];assert op['sector']==name and op['evidence_class']=='owner_free_gram'
            opmap={'D_over_I_min':dd,'negative_D_over_I_min':sd.sector(sd.multiple(D,-1),even),
                   'continuous_code_over_I_min':cc,'negative_continuous_code_over_I_min':sd.sector(sd.multiple(cont,-1),even),
                   'W_code_over_I_min':ww,'negative_W_code_over_I_min':sd.sector(sd.multiple(W,-1),even)}
            for key,matrix in opmap.items():enclosure_certificate(matrix,metric,op['eigenvalues_dyadic50'][key],50)
            vals=op['eigenvalues_dyadic50']
            dmin=F(vals['D_over_I_min'][0],refine);dmax=F(-vals['negative_D_over_I_min'][0],refine)
            cmin=F(vals['continuous_code_over_I_min'][0],refine);cmax=F(-vals['negative_continuous_code_over_I_min'][0],refine)
            wmin=F(vals['W_code_over_I_min'][0],refine);wmax=F(-vals['negative_W_code_over_I_min'][0],refine)
            assert min(dmin,dmax,cmin,cmax,wmin,wmax)>0
            for is_comp in (False,True):
                item=row['directions'][2*si+int(is_comp)]
                assert item['sector']==name and item['target']==('2Darch0_minus_Wfull' if is_comp else 'Wfull')
                target=sd.sector(comp,even) if is_comp else ww
                arch=sd.sector(ac,even) if is_comp else aa
                signed_pp=sd.sector(sd.multiple(P,-1),even) if is_comp else pp
                for convention,kind in [('generalized','generalized_D_arch0'),('ordinary','ordinary_physical_Euclidean')]:
                    q=item[convention];v=q['vector_sector_integer'];assert len(v)==(8 if even else 7) and any(v)
                    assert q['evidence_class']=='owner_free_gram' and q['minimizer_convention']==kind
                    physical=v[:7]+([v[7]] if even else [0])+[(1 if even else -1)*v[i] for i in range(6,-1,-1)]
                    assert q['vector_physical_integer']==physical and q['E_band_exact']==sum(x*x for x in physical)
                    qt=sd.qform(target,v);qd=sd.qform(dd,v);qw=sd.qform(ww,v);qn=sd.qform(metric,v);qc=sd.qform(cc,v)
                    assert qn[0]==qn[1]==q['E_band_exact'] and min(qt+qd+qw+qn+qc)>0
                    chosen=dd if convention=='generalized' else metric
                    chosen_q=qd if convention=='generalized' else qn
                    qr=sd.quotient(qt,chosen_q)
                    assert pair(q['code_normalized_rayleigh_target_over_metric'])==qr
                    for field,numerator in [('target_over_D',qt),('arch_term_over_D',sd.qform(arch,v)),('signed_prime_power_term_over_D',sd.qform(signed_pp,v))]:
                        assert pair(q[field])==sd.quotient(numerator,qd)
                    enclosure_certificate(target,chosen,q['code_eigenvalue_dyadic30'],30)
                    refined=q['eigenvalue_refinement_dyadic50'];enclosure_certificate(target,chosen,refined,50)
                    second=q['second_eigenvalue_lower_dyadic50']
                    assert second>refined[1] and sd.negative_inertia(sd.threshold_matrix(target,chosen,second,bits=50))==1
                    separation=F(second-refined[1],refine);excess=qr[1]-F(refined[0],refine)
                    distance=sd.sqrt_upper(2*excess/separation)
                    assert F(q['certified_spectral_separation'])==separation and F(q['refined_Rayleigh_excess_upper'])==excess
                    assert F(q['normalized_distance_to_exact_simple_minimizer_upper'])==distance<F(1,1000)
                    divisor=1 if convention=='generalized' else 5040
                    literal_eigen=[F(x,refine)/divisor for x in refined]
                    mv=[x/5040 for x in qd] if convention=='generalized' else qn
                    multiplier=sd.endpoints(1/sd.iv.sqrt(sd.iv.mpf([sd.rational(mv[0]).a,sd.rational(mv[1]).b])))
                    assert q['normalization_multiplier_dyadic96']==multiplier and q['normalized_metric_energy_exact']=='1'
                    assert q['normalization_metric']==('literal_D_arch0' if convention=='generalized' else 'physical_Euclidean')
                    assert pair(q['rayleigh_target_over_metric'])==[x/divisor for x in qr]
                    assert q['primary_absolute_ratios_use_literal_user_kernel'] and q['rational_vector_is_near_minimizer_not_exact_eigenvector']
                    assert q['exact_eigenvector_band_bounds_use_certified_spectral_separation']
                    if not is_comp:exact_w=literal_eigen
                    elif convention=='generalized':exact_w=[2-literal_eigen[1],2-literal_eigen[0]]
                    else:
                        wn=sd.quotient([x/5040 for x in qw],qn);err=2*wmax/5040*distance
                        exact_w=[max(wmin/5040,wn[0]-err),wn[1]+err]
                    assert pair(q['exact_minimizer_W_full_normalized_interval'])==exact_w and exact_w[0]>0
                    norm_upper=5040/dmin if convention=='generalized' else F(1)
                    norm_lower=5040/dmax if convention=='generalized' else F(1)
                    cont_upper=cmax/dmin if convention=='generalized' else cmax/5040
                    cont_lower=cmin/dmax if convention=='generalized' else cmin/5040
                    raw_bands=band_energy.discrete_bands(physical,even);raw_bands['E_cont']=[x/5040 for x in qc]
                    assert set(q['band_diagnostics'])==set(raw_bands)
                    for b,raw_energy in raw_bands.items():
                        z=q['band_diagnostics'][b];assert z['evidence_class']=='owner_free_gram'
                        norm_energy=sd.quotient(raw_energy,mv);op_upper=cont_upper if b=='E_cont' else norm_upper
                        err=2*op_upper*distance
                        en=[max(F(),norm_energy[0]-err),min(op_upper,norm_energy[1]+err)]
                        if b=='B0' and not even:en=[F(),F()]
                        if b=='B_full':
                            en[0]=max(en[0],norm_lower)
                            if convention=='ordinary':en=[F(1),F(1)]
                        if b=='E_cont':en[0]=max(en[0],cont_lower)
                        assert pair(z['raw_energy_interval'])==raw_energy and pair(z['normalized_near_vector_energy'])==norm_energy
                        assert F(z['energy_operator_norm_upper'])==op_upper and F(z['comparison_error_bound'])==err
                        assert pair(z['exact_minimizer_energy_interval'])==en
                        assert z['exact_minimizer_strict_visibility_certified']==(en[0]>0)
                        assert pair(z['near_vector_energy_over_W_full'])==sd.quotient(raw_energy,[x/5040 for x in qw])
                        assert pair(z['near_vector_energy_over_own_target'])==sd.quotient(raw_energy,[x/5040 for x in qt])
                        assert pair(z['exact_minimizer_energy_over_W_full'])==sd.quotient(en,exact_w)
                        assert pair(z['exact_minimizer_energy_over_own_target'])==sd.quotient(en,literal_eigen)
                    assert q['E_band_over_W_full']==q['band_diagnostics']['B_full']['near_vector_energy_over_W_full']
        ag=[min(x[0] for x in arh),min(x[1] for x in arh)];ppnorm=[max(x[0] for x in pn),max(x[1] for x in pn)]
        assert row['arch_only_gap_dyadic30']==ag and row['prime_power_operator_norm_dyadic30']==ppnorm
        assert row['triangle_gap_lower_dyadic30']==ag[0]-ppnorm[1]
        assert row['arch_only_triangle_bound_suffices']==(ag[0]>ppnorm[1])
        assert row['separate_Dplus_minus_Rplus_min_dyadic30']==minus
    return True

def check_receipt(receipt,kind=None):
    if kind is None:
        kind='norm' if 'dyadic_unit' in receipt else 'decomposition' if 'band_spec' in receipt else 'cubic'
    return {'cubic':cubic_check,'norm':norm_check,'decomposition':decomposition_check}[kind](receipt)

def check_all(base=HERE):
    base=Path(base)
    for name in OUTPUTS:check_receipt(json.loads((base/name).read_text()))
    return dict(cubic_full_rows=1,two_variable_windows=9,decomposed_archived_charts=35,certified_band_directions=280)

def mutation_controls():
    receipts={name:json.loads((HERE/name).read_text()) for name in OUTPUTS};results={}
    cases=[
        ('cubic_full_domain','cubic_receipt.json',lambda r:r['rows'][0].__setitem__('full_carrier_covered',False)),
        ('cubic_rank','cubic_receipt.json',lambda r:r['rows'][0].__setitem__('rank_upper_bound',2)),
        ('actual_prime_horizon','norm_receipt.json',lambda r:r['rows'][0].__setitem__('prime_bank_max',1)),
        ('unique_prime_deduplication','norm_receipt.json',lambda r:r['rows'][0].__setitem__('unique_split_primes',0)),
        ('two_variable_support','norm_receipt.json',lambda r:r['rows'][0]['forms'][0].__setitem__('distinct_y_with_prime_value',1)),
        ('physical_axis','norm_receipt.json',lambda r:r['rows'][0].__setitem__('axis','reciprocal_v')),
        ('literal_kernel_factor','decomposition_receipt.json',lambda r:r['normalization'].__setitem__('archived_code_kernel_to_literal_user_kernel_divisor',1)),
        ('false_low_band_universality','decomposition_receipt.json',lambda r:r['band_spec'].__setitem__('low_band_not_universally_strict_on_odd',False)),
        ('rational_null_witness','decomposition_receipt.json',lambda r:r['band_spec']['rational_low_band_counterexample'].__setitem__('E_low',1)),
        ('W_denominator_separation','decomposition_receipt.json',lambda r:r['rows'][0]['directions'][1]['generalized']['band_diagnostics']['B_full'].__setitem__('near_vector_energy_over_W_full',['1','1'])),
        ('Dplus_minus_Rplus_identity','decomposition_receipt.json',lambda r:r['rows'][0]['spectra'][0].__setitem__('DplusDed_minus_RplusDed_over_Darch0_min',[1,2])),
        ('eigenvector_separation','decomposition_receipt.json',lambda r:r['rows'][0]['directions'][0]['generalized'].__setitem__('second_eigenvalue_lower_dyadic50',0))]
    for label,name,mutate in cases:
        changed=copy.deepcopy(receipts[name]);mutate(changed)
        try:check_receipt(changed)
        except AssertionError:results[label]=True
        else:raise AssertionError('mutation survived: '+label)
    return results

if __name__=='__main__':
    print(json.dumps(check_all(),sort_keys=True))
    print(json.dumps(mutation_controls(),sort_keys=True))
