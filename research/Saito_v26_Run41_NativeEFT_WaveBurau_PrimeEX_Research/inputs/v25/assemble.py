"""Make the peer receipt from the numerical workstreams and check the exact supplied key tree."""
from pathlib import Path
import json
import re

ROOT=Path(__file__).resolve().parent
def load(name):
    return json.loads((ROOT/name).read_text())
def emit(path,data):
    path.write_text(json.dumps(data,indent=2,sort_keys=True,ensure_ascii=False)+'\n')
def shape(x):
    return {k:shape(v) for k,v in x.items()} if isinstance(x,dict) else None
def schema():
    mission=next((ROOT/'inputs/companion/00_mission').glob('*Run40B*')).read_text()
    return json.loads(re.search(r'```json\n(.*?)\n```',mission,re.S).group(1))
def summarize():
    w1=load('w1/peer_fields.json')
    r=load('w1/receipt.json')
    aa=r['anchors']
    w1['dims_evaluated']=[v['dim'] for v in aa[0]['pencils']]
    w1['lcm_anchor_ladder']=[v['anchor'] for v in aa]
    w1['bareiss_pd_all_pole_killed_gram_frames']=all(x['W_status']=='PD' and x['G_status']=='PD' for v in aa for x in v['pencils'])
    for label in w1['rayleigh_ratio_rho_by_dim']:
        n=int(label.split('_')[1]); values=[]
        for v in aa:
            x=next(x for x in v['pencils'] if x['dim']==n)
            val='unlifted D non-PD' if 'rho' not in x else '[%s,%s]/%s'%(*x['rho'],x['grid'])
            values.append(f"B={v['anchor']} "+val)
        w1['rayleigh_ratio_rho_by_dim'][label]='; '.join(values)
    w1['rho_strictly_below_1_all_tested_dims']=all('rho' in x and x['rho'][1]<x['grid'] for v in aa for x in v['pencils'])
    p=load('packet_frames/results.json')
    named=[r for r in p['frames'] if r['B']==360360 and r['kernel']!='equal_five']
    assert len(named)==5 and all(r['fixed_vector_1221_D_ticks'][1]<-3*int(p['lag_grid']) for r in named)
    w1['best_kernel_family']='SECH1 alone among five individual phase mixtures contracts at B=60, dim=16. At B=360360 the common vector (1,2,2,1) invalidates the unlifted metric across the whole normalized five-kernel simplex. The reference shift 41/10 certifies all 48 compact frames and their phase mixtures.'
    w1['w1_guards']+=['The phase mixture is a new coefficient-space action of the named kernels. The raw D witness extends to specified growing-support schedules by fixed mesh and, for raw Basis A, exact cubic-spline refinement.']
    w2=load('w2/PEER.json')
    s=load('w3/SPECTRUM.json')
    h=load('w3/HANDOFF.json')
    joint=load('w3/JOINT.json')
    hz=s['spectra']['pronic_4sqrt']['fourth_root']
    assert hz['medium_translation_mean_nonpositive']>0
    threshold={'theta_1_2_pronic':'sigma < 1/4','theta_2_3':'sigma < 1/3','theta_3_4':'sigma < 3/8','theta_7_8':'sigma < 7/16'}
    for k in threshold:threshold[k]+=' only under the separately priced global O(x^sigma log^k x) error and positive N^theta / polylog(N) margin. No equivalent concentric disk radius.'
    w3={
      'legendre_wave_segment_theta_grid':['1/2','2/3','3/4','7/8'],
      'wave_segment_main_term_positive_zero_parity_barrier':False,
      'sufficient_zfr_sigma0_for_wave_segment_by_theta':threshold,
      'legendre_qpd_gram_spectral_sqrtM_lift_ratio':'; '.join('N='+str(v['N'])+' '+str(tuple(v['sqrtM_single_shell_centered_ratio'])) for v in h['legendre']),
      'goldbach_anchored_tail_spectral_p2_margin_at_E518400':h['goldbach']['level2_P2_margin_to_one']+' (A=720, Run40A anchored Catalan frame; higher species charged separately)',
      'twin_cousin_7x7_t5_spectral_bilinear_vs_L1_1507':'Raw energy 162029; strict raw bound requires energy <2271049/24, decrease >=67402. GLS is a different signed unit-sum functional.',
      'unconditional_stage1_closure_reached':False,
      'w3_guards':['Translation, fixed-head translation, frozen pronic-index residue and physical growing-shell results are distinguished. Finite positive source margins do not prove that the double-translation main is positive at all heads.',
                   'All 999999 shells, five geometries and four heads. C* = 0 makes normalization undefined. The supplied ZFR alone prices neither the coupled prime-cofactor sum nor a uniform per-shell margin.',
                   'Square-root variance is proved on the full frozen phase ensemble. Physical pointwise control is open. Positive 23# evidence uses its own anchored frame.']
    }
    keys=list(schema())
    # Names are explicit so a changed upstream schema cannot silently redirect branches.
    out={'schema_id':'CROSSCHECK_R40B_S25','w1_gap_r1_pole_killed_weil_operator':w1,
         'w2_gap_r2_dedekind_anchored_bisection_and_harmonic_mass':w2,'w3_stage1_to_stage10_oscillatory_handoff':w3}
    assert shape(out)==shape(schema()) and len(joint['rows'])==5
    return out
if __name__=='__main__':emit(ROOT/'CROSSCHECK_R40B_S25.json',summarize())
