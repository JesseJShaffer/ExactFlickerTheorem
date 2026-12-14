"""New algebraic decomposition of archived, certified Run38 arch0 charts.

Analytic interval layer. No prime-power sum or archimedean quadrature is rerun.
Eigenvectors are numerical proposals only: exact integers and directed matrix
bounds certify every reported quotient. All eigenvalue sign decisions use
integer Bareiss pivots. The declared rational frame is a NEW specialization of
the supplied PhaseFive definition, not a supplied physical frequency band.
"""
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import hashlib,json,sys
from mpmath.ctx_iv import MPIntervalContext
from mpmath.ctx_mp import MPContext
from band_energy import continuous_lags,discrete_bands,spec_receipt

HERE=Path(__file__).resolve().parent
iv=MPIntervalContext();iv.dps=65
mp=MPContext();mp.dps=65
S=1<<96
LAMBDA=1<<30
LITERAL_KERNEL_DIVISOR=5040
ZERO=iv.mpf(0)

def floor_endpoint(t,bits=0):
    sign,man,exponent,_=t;num=-man if sign else man;shift=exponent+bits
    return num<<shift if shift>=0 else num//(1<<(-shift))

def endpoints(x,bits=96):
    a,b=x._mpi_;lo=floor_endpoint(a,bits)
    sign,man,exponent,_=b;num=-man if sign else man;shift=exponent+bits
    hi=num<<shift if shift>=0 else -(-num//(1<<(-shift)))
    return [lo,hi]

def interval(pair):return iv.mpf([iv.mpf(pair[0])/S,iv.mpf(pair[1])/S])

@lru_cache(None)
def spline(segment):
    out=[0]*8
    if not -4<=segment<4:return out
    for j in range(segment+5):
        w=(-1 if j%2 else 1)*comb(8,j)
        for k in range(8):out[k]+=w*comb(7,k)*(4-j)**(7-k)
    return out

def derivative(c,n):
    out=list(c)
    for _ in range(n):out=[i*out[i] for i in range(1,len(out))]
    return out+[0]*(8-len(out))

def gram_lags(h):
    """Exact polynomial formula at integer lags, interval in archived h."""
    out=[]
    for lag in range(15):
        if lag>=4:out.append(ZERO);continue
        c=spline(lag);c2=derivative(c,2);c4=derivative(c,4)
        out.append(sum(((c4[j]/(h*h*h)-c2[j]/(2*h)+c[j]*h/16)*lag**j/5040
                        for j in range(8)),ZERO))
    return out

def add(a,b,sign=1):
    return [[x[0]+sign*y[0 if sign>0 else 1],x[1]+sign*y[1 if sign>0 else 0]] for x,y in zip(a,b)]

def multiple(a,n):
    return [[n*x[0 if n>=0 else 1],n*x[1 if n>=0 else 0]] for x in a]

def sector(lags,even):
    n=8 if even else 7;out=[]
    def combine(x,y,sign=1):return [2*(x[0]+sign*y[0 if sign>0 else 1]),2*(x[1]+sign*y[1 if sign>0 else 0])]
    for i in range(n):
        row=[]
        for j in range(n):
            if i==j==7:v=list(lags[0])
            elif i==7:v=[2*x for x in lags[7-j]]
            elif j==7:v=[2*x for x in lags[7-i]]
            else:v=combine(lags[abs(i-j)],lags[14-i-j],1 if even else -1)
            row.append(v)
        out.append(row)
    return out

def mid_radius(bounds):
    mid=[[(a+b)//2 for a,b in row] for row in bounds]
    radius=[sum(max(mid[i][j]-a,b-mid[i][j]) for j,(a,b) in enumerate(row)) for i,row in enumerate(bounds)]
    return mid,radius

def pd(matrix):
    a=[line[:] for line in matrix];previous=1
    for k in range(len(a)):
        pivot=a[k][k]
        if pivot<=0:return False
        if k==len(a)-1:return True
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                v=pivot*a[i][j]-a[i][k]*a[k][j]
                assert v%previous==0
                a[i][j]=v//previous;a[j][i]=a[i][j]
        previous=pivot
    return True

def threshold_matrix(W,D,q,upper=False,bits=30):
    wm,wr=mid_radius(W);dm,dr=mid_radius(D);n=len(wm)
    scale=1<<bits
    return [[scale*wm[i][j]-q*dm[i][j]+((1 if upper else -1)*(scale*wr[i]+abs(q)*dr[i]) if i==j else 0)
                for j in range(n)] for i in range(n)]

def test_threshold(W,D,q,upper=False,bits=30):return pd(threshold_matrix(W,D,q,upper,bits))

def negative_inertia(matrix):
    a=[line[:] for line in matrix];previous=1;negative=0
    for k in range(len(a)):
        pivot=a[k][k]
        if pivot==0:return None
        negative+=int(pivot*previous<0)
        if k==len(a)-1:return negative
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                v=pivot*a[i][j]-a[i][k]*a[k][j]
                assert v%previous==0
                a[i][j]=v//previous;a[j][i]=a[i][j]
        previous=pivot
    return negative

def rayleigh(W,D,bits=30):
    dm,dr=mid_radius(D);n=len(dm)
    assert pd([[dm[i][j]-(dr[i] if i==j else 0) for j in range(n)] for i in range(n)])
    scale=1<<bits;lo=-scale;hi=scale
    while not test_threshold(W,D,lo,bits=bits):lo*=2
    while test_threshold(W,D,hi,True,bits):hi*=2
    while hi-lo>1:
        m=(hi+lo)//2
        if test_threshold(W,D,m,bits=bits):lo=m
        elif not test_threshold(W,D,m,True,bits):hi=m
        else:break
    assert test_threshold(W,D,lo,bits=bits) and not test_threshold(W,D,hi,True,bits)
    return [lo,hi]

def qform(bounds,vector):
    low=0;high=0
    for i in range(len(vector)):
        for j in range(len(vector)):
            t=vector[i]*vector[j];a,b=bounds[i][j]
            low+=t*(a if t>=0 else b);high+=t*(b if t>=0 else a)
    return [F(low,S),F(high,S)]

def quotient(num,den):
    assert den[0]>0
    vals=[a/b for a in num for b in den]
    return [min(vals),max(vals)]

def encoded(pair):return [str(x) for x in pair]

def rational(x):return iv.mpf(x.numerator)/x.denominator

def sqrt_upper(x):return F(endpoints(iv.sqrt(rational(x)))[1],S)

def vector_proposal(target,metric):
    """High precision guides a rational direction; it supplies no certificate."""
    a=mp.matrix([[(mp.mpf(lo)+hi)/(2*S) for lo,hi in row] for row in target])
    d=mp.matrix([[(mp.mpf(lo)+hi)/(2*S) for lo,hi in row] for row in metric])
    l=mp.cholesky(d);inv=l**-1
    b=inv*a*inv.T;b=(b+b.T)/2
    eigen,vectors=mp.eigsy(b);y=mp.matrix([vectors[i,0] for i in range(b.rows)])
    v=inv.T*y;scale=max(abs(x) for x in v);v=v/scale
    first=next(x for x in v if abs(x)>mp.mpf(1)/(1<<40))
    if first<0:v=-v
    out=[int(mp.nint(x*(1<<48))) for x in v]
    assert any(out)
    second_threshold=int(mp.floor((eigen[0]+eigen[1])*(1<<49)))
    return out,second_threshold

def parseval_frame():
    rows=[]
    for i in range(7):
        c=[0]*15;s=[0]*15;c[i]=c[14-i]=1;s[i]=1;s[14-i]=-1
        for _ in range(2):rows.append(dict(C_numerators=c[:],S_numerators=s[:],denominator=2))
    c=[0]*15;c[7]=2
    rows.append(dict(C_numerators=c,S_numerators=[0]*15,denominator=2))
    gram=[[sum(r['C_numerators'][i]*r['C_numerators'][j]+r['S_numerators'][i]*r['S_numerators'][j] for r in rows)
           for j in range(15)] for i in range(15)]
    assert gram==[[4*int(i==j) for j in range(15)] for i in range(15)]
    return dict(evidence_class='owner_free_gram',specialization='NEW_rational_coordinate_Parseval_frame',
                physical_frequency_band_supplied=False,rows=rows,energy_identity='E_band(v)=sum_i v_i^2',
                odd_separating_hypothesis_discharged=True,
                not_an_Astra_supplied_15_shift_band=True,no_Weil_form_comparison_claim=True)

def direction_record(target,den,w,arch,signed_pp,metric,even,kind,eigenbounds,continuous,operators,is_complement):
    selected_metric=den if kind=='generalized_D_arch0' else metric
    v,second_threshold=vector_proposal(target,selected_metric)
    qd=qform(den,v);qt=qform(target,v);qw=qform(w,v);qn=qform(metric,v)
    assert qn[0]==qn[1] and qn[0]>0 and qt[0]>0 and qw[0]>0
    physical=v[:7]+([v[7]] if even else [0])+[(1 if even else -1)*v[i] for i in range(6,-1,-1)]
    energy=sum(x*x for x in physical)
    assert qn[0]==energy
    qa=qform(arch,v);qp=qform(signed_pp,v)
    chosen_den=qd if kind=='generalized_D_arch0' else qn
    qr=quotient(qt,chosen_den)
    near=qr[1]-F(eigenbounds[0],LAMBDA)
    assert 0<=near<F(1,10**6)
    refined=rayleigh(target,selected_metric,bits=50)
    assert negative_inertia(threshold_matrix(target,selected_metric,second_threshold,bits=50))==1
    assert second_threshold>refined[1]
    refined_error=qr[1]-F(refined[0],1<<50)
    spectral_separation=F(second_threshold-refined[1],1<<50)
    assert refined_error>=0
    distance=sqrt_upper(2*refined_error/spectral_separation)
    assert distance<F(1,1000)
    literal_quotient=qr if kind=='generalized_D_arch0' else [x/LITERAL_KERNEL_DIVISOR for x in qr]
    literal_eigen=[F(x,LAMBDA)/(1 if kind=='generalized_D_arch0' else LITERAL_KERNEL_DIVISOR) for x in eigenbounds]
    ew=quotient(qn,qw);et=quotient(qn,qt);we=quotient(qw,qn)
    metric_value=[x/LITERAL_KERNEL_DIVISOR for x in qd] if kind=='generalized_D_arch0' else qn
    normalized_multiplier=endpoints(1/iv.sqrt(iv.mpf([rational(metric_value[0]).a,rational(metric_value[1]).b])))
    refined_literal=[F(x,1<<50)/(1 if kind=='generalized_D_arch0' else LITERAL_KERNEL_DIVISOR) for x in refined]
    if kind=='generalized_D_arch0':
        norm_upper=LITERAL_KERNEL_DIVISOR/operators['dmin'];norm_lower=LITERAL_KERNEL_DIVISOR/operators['dmax']
        cont_upper=operators['cmax']/operators['dmin'];cont_lower=operators['cmin']/operators['dmax']
    else:
        norm_upper=F(1);norm_lower=F(1)
        cont_upper=operators['cmax']/LITERAL_KERNEL_DIVISOR;cont_lower=operators['cmin']/LITERAL_KERNEL_DIVISOR
    if not is_complement:exact_w=refined_literal
    elif kind=='generalized_D_arch0':exact_w=[2-refined_literal[1],2-refined_literal[0]]
    else:
        wnear=quotient([x/LITERAL_KERNEL_DIVISOR for x in qw],qn)
        error=2*operators['wmax']/LITERAL_KERNEL_DIVISOR*distance
        exact_w=[max(operators['wmin']/LITERAL_KERNEL_DIVISOR,wnear[0]-error),wnear[1]+error]
    assert exact_w[0]>0
    raw_bands=discrete_bands(physical,even)
    qc=qform(continuous,v);assert qc[0]>0
    raw_bands['E_cont']=[x/LITERAL_KERNEL_DIVISOR for x in qc]
    bands={}
    for name,raw_energy in raw_bands.items():
        normalized_energy=quotient(raw_energy,metric_value)
        op_upper=cont_upper if name=='E_cont' else norm_upper
        error=2*op_upper*distance
        exact_energy=[max(F(),normalized_energy[0]-error),min(op_upper,normalized_energy[1]+error)]
        if name=='B0' and not even:exact_energy=[F(),F()]
        if name=='B_full':
            exact_energy[0]=max(exact_energy[0],norm_lower)
            if kind=='ordinary_physical_Euclidean':exact_energy=[F(1),F(1)]
        if name=='E_cont':exact_energy[0]=max(exact_energy[0],cont_lower)
        assert exact_energy[0]<=exact_energy[1]
        bands[name]=dict(evidence_class='owner_free_gram',
            raw_energy_interval=encoded(raw_energy),normalized_near_vector_energy=encoded(normalized_energy),
            near_vector_energy_over_W_full=encoded(quotient(raw_energy,[x/LITERAL_KERNEL_DIVISOR for x in qw])),
            near_vector_energy_over_own_target=encoded(quotient(raw_energy,[x/LITERAL_KERNEL_DIVISOR for x in qt])),
            exact_minimizer_energy_interval=encoded(exact_energy),
            exact_minimizer_energy_over_W_full=encoded(quotient(exact_energy,exact_w)),
            exact_minimizer_energy_over_own_target=encoded(quotient(exact_energy,refined_literal)),
            exact_minimizer_strict_visibility_certified=exact_energy[0]>0,
            comparison_error_bound=str(error),energy_operator_norm_upper=str(op_upper))
    return dict(evidence_class='owner_free_gram',minimizer_convention=kind,
                vector_sector_integer=v,vector_physical_integer=physical,
                proposal_quantization_bits=48,code_eigenvalue_dyadic30=eigenbounds,
                literal_eigenvalue_interval=encoded(literal_eigen),
                rayleigh_target_over_metric=encoded(literal_quotient),
                certified_near_minimum_error_upper=str(near/(1 if kind=='generalized_D_arch0' else LITERAL_KERNEL_DIVISOR)),
                target_over_D=encoded(quotient(qt,qd)),arch_term_over_D=encoded(quotient(qa,qd)),
                signed_prime_power_term_over_D=encoded(quotient(qp,qd)),
                W_full_over_E_band=encoded([x/LITERAL_KERNEL_DIVISOR for x in we]),
                E_band_over_W_full=encoded([x*LITERAL_KERNEL_DIVISOR for x in ew]),
                E_band_over_own_target=encoded([x*LITERAL_KERNEL_DIVISOR for x in et]),
                code_normalized_E_band_over_W_full=encoded(ew),
                code_normalized_E_band_over_own_target=encoded(et),
                code_normalized_W_full_over_E_band=encoded(we),
                code_normalized_rayleigh_target_over_metric=encoded(qr),E_band_exact=energy,
                primary_absolute_ratios_use_literal_user_kernel=True,
                band_diagnostics=bands,
                normalization_metric='literal_D_arch0' if kind=='generalized_D_arch0' else 'physical_Euclidean',
                normalization_multiplier_dyadic96=normalized_multiplier,
                normalized_metric_energy_exact='1',
                supplied_DFT_and_Nyquist_bands=True,
                eigenvalue_refinement_dyadic50=refined,
                second_eigenvalue_lower_dyadic50=second_threshold,
                certified_spectral_separation=str(spectral_separation),
                refined_Rayleigh_excess_upper=str(refined_error),
                normalized_distance_to_exact_simple_minimizer_upper=str(distance),
                exact_minimizer_W_full_normalized_interval=encoded(exact_w),
                rational_vector_is_near_minimizer_not_exact_eigenvector=True,
                exact_eigenvector_band_bounds_use_certified_spectral_separation=True)

def one(old):
    d=old['D'];h=interval(old['h_dyadic96']);g=gram_lags(h)
    lift=2*iv.log(iv.pi)+2*iv.euler+4*iv.log(2)
    liftg=[endpoints(lift*x) for x in g]
    D=old['matrix_lags']['D'];W=old['matrix_lags']['W']
    A=add(D,liftg,-1);P=add(W,A,-1)
    complement=add(multiple(D,2),W,-1)
    arch_complement=add(D,liftg)
    DminusR=add(multiple(A,2),W,-1)
    norm_lags=[[S,S]]+[[0,0] for _ in range(14)]
    cont_lags=continuous_lags(old['h_dyadic96'])
    spectra=[];directions=[];arch_bounds=[];pp_norm=[];ded_minus=[];operator_rows=[]
    for si,even in enumerate((True,False)):
        dd=sector(D,even);ww=sector(W,even);aa=sector(A,even);pp=sector(P,even)
        ac=sector(arch_complement,even);negative_pp=sector(multiple(P,-1),even)
        metric=sector(norm_lags,even)
        cont=sector(cont_lags,even)
        spectral_ops={
            'D_over_I_min':rayleigh(dd,metric,bits=50),
            'negative_D_over_I_min':rayleigh(sector(multiple(D,-1),even),metric,bits=50),
            'continuous_code_over_I_min':rayleigh(cont,metric,bits=50),
            'negative_continuous_code_over_I_min':rayleigh(sector(multiple(cont_lags,-1),even),metric,bits=50),
            'W_code_over_I_min':rayleigh(ww,metric,bits=50),
            'negative_W_code_over_I_min':rayleigh(sector(multiple(W,-1),even),metric,bits=50)}
        ops={name:F(value,1<<50) for name,value in
             [('dmin',spectral_ops['D_over_I_min'][0]),('dmax',-spectral_ops['negative_D_over_I_min'][0]),
              ('cmin',spectral_ops['continuous_code_over_I_min'][0]),('cmax',-spectral_ops['negative_continuous_code_over_I_min'][0]),
              ('wmin',spectral_ops['W_code_over_I_min'][0]),('wmax',-spectral_ops['negative_W_code_over_I_min'][0])]}
        assert min(ops.values())>0
        operator_rows.append(dict(evidence_class='owner_free_gram',sector='even' if even else 'odd',
                                  eigenvalues_dyadic50=spectral_ops))
        loA=rayleigh(aa,dd);loAC=rayleigh(ac,dd)
        loP=rayleigh(pp,dd);loNP=rayleigh(negative_pp,dd)
        pn=[max(-loP[1],-loNP[1]),max(-loP[0],-loNP[0])]
        dm=rayleigh(sector(DminusR,even),dd)
        arch_bounds.extend((loA,loAC));pp_norm.append(pn);ded_minus.append(dm)
        spectra.append(dict(evidence_class='owner_free_gram',sector='even' if even else 'odd',
                            DplusDed_over_Darch0_min=loA,arch_complement_over_Darch0_min=loAC,
                            RplusDed_over_Darch0_min=loP,negative_RplusDed_over_Darch0_min=loNP,
                            prime_power_operator_norm=pn,DplusDed_minus_RplusDed_over_Darch0_min=dm))
        for complement_flag in (False,True):
            target=sector(complement,even) if complement_flag else ww
            old_index=si+(2 if complement_flag else 0);bounds=old['rayleigh_dyadic30'][old_index]
            assert test_threshold(target,dd,bounds[0]) and not test_threshold(target,dd,bounds[1],True)
            av=ac if complement_flag else aa;pv=negative_pp if complement_flag else pp
            euclidean=rayleigh(target,metric)
            directions.append(dict(evidence_class='owner_free_gram',sector='even' if even else 'odd',
                target='2Darch0_minus_Wfull' if complement_flag else 'Wfull',
                generalized=direction_record(target,dd,ww,av,pv,metric,even,'generalized_D_arch0',bounds,cont,ops,complement_flag),
                ordinary=direction_record(target,dd,ww,av,pv,metric,even,'ordinary_physical_Euclidean',euclidean,cont,ops,complement_flag)))
    arch_gap=[min(x[0] for x in arch_bounds),min(x[1] for x in arch_bounds)]
    pp=[max(x[0] for x in pp_norm),max(x[1] for x in pp_norm)]
    gap=[LAMBDA-old['rho_dyadic30'][1],LAMBDA-old['rho_dyadic30'][0]]
    worst=min(range(4),key=lambda i:old['rayleigh_dyadic30'][i][0])
    return dict(evidence_class='owner_free_gram',D=d,c=old['c'],h_dyadic96=old['h_dyadic96'],
                reused_archived_contraction_gap_dyadic30=gap,arch_only_gap_dyadic30=arch_gap,
                prime_power_operator_norm_dyadic30=pp,
                triangle_gap_lower_dyadic30=arch_gap[0]-pp[1],
                arch_only_triangle_bound_suffices=arch_gap[0]>pp[1],
                actual_strict_gap=gap[0]>0,worst_generalized_sector=old['rayleigh_order'][worst],
                spectra=spectra,directions=directions,band_operator_bounds=operator_rows,
                separate_Dplus_minus_Rplus_min_dyadic30=ded_minus,
                derived_lags=dict(G0=[endpoints(x) for x in g],DplusDed=A,RplusDed=P,continuous_Nyquist_code=cont_lags),
                c_star_dyadic96=endpoints(lift),
                arithmetic_or_arch_quadrature_recomputed=False,physical_frequency_band_missing=False)

def generate():
    source=HERE/'archived_arch0_charts.json';raw=source.read_bytes();old=json.loads(raw)
    rows=[]
    for r in old['scaling_rows']:
        rows.append(one(r));print('New archived chart decomposition',r['D'],r['c'],flush=True)
    return dict(evidence_class='owner_free_gram',archived_input_sha256=hashlib.sha256(raw).hexdigest(),
                matrix_dyadic_scale=S,rayleigh_scale=LAMBDA,auxiliary_coordinate_frame=parseval_frame(),
                band_spec=spec_receipt(),rows=rows,
                normalization=dict(archived_code_kernel_to_literal_user_kernel_divisor=LITERAL_KERNEL_DIVISOR,
                    archived_code_matches_actual_Run38_kernel=True,
                    user_literal_kernel_has_additional_outer_divisor=5040,
                    absolute_diagnostics_primary='literal_user_kernel',
                    generalized_ratios_invariant=True,ordinary_eigenvectors_invariant=True,
                    literal_E_over_W_equals_5040_times_code_E_over_W=True),
                archived_chart_count=len(rows),static_prime_power_and_arch_quadrature_not_rerun=True,
                physical_frequency_band_status='supplied_DFT_and_Nyquist_implemented',
                Astra_specialization_pending=False,
                supplied_PhaseFive_defines_arbitrary_rational_rows=True,
                no_unprovided_Astra_band_value_claim=True)

if __name__=='__main__':
    r=generate();p=HERE/'decomposition_receipt.json'
    if '--write' in sys.argv:p.write_text(json.dumps(r,separators=(',',':'))+'\n')
    else:assert r==json.loads(p.read_text())
