"""Cross-receiver scientific checks, deliberate comment mutations, and evidence validation."""
from pathlib import Path
from fractions import Fraction as F
from math import comb,isfinite
import json,hashlib,re
ROOT=Path(__file__).resolve().parent
NAMES={
'WheelInteriorVoidAndJumpingChampionBridge':('GapInterior','no_interior_prime_gap2 no_interior_prime_gap4 unique_interior_slot_gap6 primorial_wheel_interior_coprime_count'),
'GilbreathZeroTwoAbsorberBarrierBridge':('Gilbreath','zero_two_step_preserves_barrier zero_two_barrier_induction causal_lightcone_invariance even_tail_preserves_parity'),
'Mod30BilateralSquareImmunityAndChiralPolignacBridge':('ChiralRails','mod30_coprime_squares chiral_mod4_heterogeneous chiral_mod4_homogeneous mod30_bilateral_immune_counts'),
'NonAdditive2DGeodeAndSigned2DWickBridge':('Geode2D','p3_2d_opt_nonpos p5_2d_diag_tail_ineq f37_two_arm_residue_count')}
BANNED='sorry admit omega lia decide native_decide bv_decide axiom maxRecDepth maxHeartbeats'.split()
def hygiene():
    def clean(s):return all(k not in s for k in BANNED) and not any(k in s for k in ('ℝ','ℂ','Mathlib.Analysis','Data.Real','Data.Complex')) and len(s.splitlines())<90 and all(re.fullmatch(r'import Mathlib\.[\w.]+',l) for l in s.splitlines() if l.startswith('import '))
    rows={}
    assert {p.stem for p in (ROOT/'blueprints').glob('*.lean')}==NAMES.keys()
    for file,(ns,names) in NAMES.items():
        s=(ROOT/'blueprints'/(file+'.lean')).read_text()
        assert clean(s) and 'namespace Saito.TwinPolignac.'+ns in s
        assert re.findall(r'^theorem (\w+)',s,re.M)==names.split()
        assert all(not clean(s+'\n-- '+token) for token in BANNED)
        rows[file]=len(s.splitlines())
    return rows
def load(k):
    def refuse(s):raise ValueError(s)
    return json.loads((ROOT/k).read_bytes(),parse_constant=refuse)
def run():
    rec=lambda s:load('receipts/'+s+'.json')
    forecasts=[load(f'forecasts/F{i}.json') for i in range(1,9)]
    def walk(obj):
        if isinstance(obj,dict):
            if 'target_label_queries'in obj:assert obj['target_label_queries']==0
            for v in obj.values():walk(v)
        if isinstance(obj,list):
            for v in obj:walk(v)
        if isinstance(obj,float):assert isfinite(obj)
    for f in forecasts:
        assert f['target_label_queries']==0 and f['evidence_class']=='PROSPECTIVE_SEALED';walk(f)
    for r in (ROOT/'receipts').glob('*.json'):
        if r.stem!='artifact_audit':assert load(r.relative_to(ROOT))['evidence_class'] in ('CERTIFIED_FINITE','RETROSPECTIVE_CONTROL','OPEN','PROVED_EXACT','PROSPECTIVE_SEALED')
    D=rec('w3_census')['rows'];C=rec('w4_independent_gaps')
    groups=C['D_X_d_count'];assert len(groups)==7*105
    for x,d,v in groups:assert D[str(x)]['gaps'][str(d)]==v
    for x,d,*h in C['hist_X_d_r0_to_r5']:
        v=D[str(x)]['hist'][str(d)];assert v+[0]*(len(h)-len(v))==h
    moments=D['1000000000']['gap12_moments'];assert moments[3]==7221
    assert sum(v*(-1)**k for k,v in enumerate(moments))==D['1000000000']['gaps']['12']
    roots=rec('w3_unbounded_roots')['rows'];small={};cases=0
    for a in roots:
        key=a['X'],a['d'],a['degree'];v=F(a['exact_optimum_normalized'])
        if key in small:assert v>=small[key]
        small[key]=v;cases+=a['root_configurations']
    for r in rec('w3_crossovers')['rows']:
        if r['preceding_normalized_value'] is not None:
            assert F(r['normalized_bound_at_transition'])>0>=F(r['preceding_normalized_value'])
    labels=rec('w4_gilbreath')['lock_rows'];assert labels[-1]['k_lock']==248
    assert rec('w4_survival')['all_rows_verified']
    w1=rec('w1_artifacts')
    assert w1['independent_fraction_free_gram_signs']==w1['independent_collar_optima']==72
    assert not (w1['silent_fallbacks'] or w1['tiny_smooth_donors'])
    assert all(all(v==0 for v in row['term_conservation']) for row in rec('w1_omc')['rows'])
    w2=rec('w2_mutations');assert w2['faces']['wrong_base']['rejected'] and w2['omitted_tail_mutation']['rejected']
    dual=rec('w3_polynomial_duals')
    assert dual['certified_cells']==120 and dual['nonnegative_prices_at_positive_nodes']==960
    for key in small:
        scores={F(a['exact_optimum_normalized']) for a in roots if (a['X'],a['d'],a['degree'])==key}
        assert len(scores)==1
    direct=rec('w3_crossovers')['direct_triangular_event_checks']
    assert direct==159901386
    primitive_norm_examples=sum(len(sample['samples']) for sample in rec('w4_rails')['R14_TP3_samples'])
    assert primitive_norm_examples==160
    h=hygiene()
    obj=dict(evidence_class='CERTIFIED_FINITE',forecast_count=8,compared_gap_counts=len(groups),compared_interior_histograms=len(C['hist_X_d_r0_to_r5']),
          w1_collar_optima=72,w1_spectral_maxima=72,w2_faces=504,independent_verified_shells=rec('w4_survival')['shells'],
          integer_root_bank_checkpoint_certificates=len(roots),total_root_configurations_across_cells=cases,
          primitive_norm_examples=primitive_norm_examples,degree_optimal_duals=dual['certified_cells'],nonnegative_polynomial_prices=dual['nonnegative_prices_at_positive_nodes'],direct_triangular_event_checks=direct,blueprint_lines=h,public_theorems=15,synthetic_comment_mutations_rejected=len(h)*len(BANNED))
    (ROOT/'receipts/artifact_audit.json').write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':run()
