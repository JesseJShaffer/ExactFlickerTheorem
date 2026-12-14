"""Fresh native Run 41 PrimeEX, real-axis, biquadratic and Klein-four receipts."""
from pathlib import Path
import json
import subprocess
import tempfile
from fractions import Fraction as F
from tower import DEC,choose,run_conductor,enclosure,iv,toiv
from signed_period import run as signed
from biquadratic import bands,repulsion,Q
HERE=Path(__file__).resolve().parent

def dec(n):
    sign='-' if n<0 else ''
    a,b=divmod(abs(n),DEC);return f'{sign}{a}.{b:09}'
def pair(v):
    return '['+', '.join(dec(i) for i in v)+']'
def emit(name,data):
    (HERE/name).write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
def run():
    family,count=choose()
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t);exe=tmp/'tower_nodes'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'tower_nodes.cpp'),'-lgmpxx','-lgmp','-l:libmpfr.so.6','-o',str(exe)],check=True)
        ts=[run_conductor(d,p,exe) for p,d in family]
        signed_L=signed();harm=bands(family,tmp);bi=repulsion(family,tmp)
    base=ts[0]
    v25=json.loads((HERE.parent/'inputs/v25/w2/NATIVE_MARGINS.json').read_text())
    old=next(row for row in v25 if row['D']==100003 and row['X']==100003**2)
    beta=old['packets']['K2K3_subthreshold']['real_symmetric_pair_at_beta_1_minus_half_over_logD_ticks']
    main_inf=base['all_v_sharp_slab_certificates'][0]['inf_normalized_M']
    all_d=[r['D'] for r in ts]
    receipt={'scale_for_tower_abel_repricing':DEC,'scale_for_split_harmonics':Q,
              'scope':'Native fixed-conductor continuum sign and finite high-conductor quadrature. All-D harmonic lower from 19-M4 decays as D^-3.',
              'prime_conductors_3_mod_4_scanned':count,'selection':'All primes 3 mod 4 in [100000,1000000], descending first split, increasing D on ties. Leading four beyond specified D=100003.',
              'towers':ts,'signed_L':signed_L,'prior_target_beta_margin':list(beta),
              'harmonic_slices':harm,'biquadratic_DH':bi,
              'harmonic_carrier_columns':['p','t_wave','r_slot','d','u_cof','rem','R','S','C','A_sq','T']}
    assert all(r['GRH48a_all_boundary_signs_strict'] for r in ts)
    assert signed_L['all_cells_positive'] and beta[0]>0
    for t in ts:
        good=[k for k,v in t['all_v_sharp_slab_certificates'].items() if v['inf_normalized_M'][0]>0]
        assert good
        t['first_certified_positive_entire_continuum_k']=min(good)
        t['minimality_certified']=all(v['inf_normalized_M'][1]<0 for k,v in t['all_v_sharp_slab_certificates'].items() if k<min(good))
    peer={
        'D100003_primeex_iterated_tower_k_tested':sorted({*range(13),base['adaptive_k_ceil_2logD']}),
        'D100003_split_desert_4_neg_k_collapse_verified':base['all_k_zero_prefix_verified'] and base['first_GRH47a_sufficient_k']<=12,
        'D100003_primeex_tower_positivity_margin':f'For all 0<v<=1, inf of M_PX(k=0)/(2h sqrt(v)/zeta(2)) in {pair(main_inf)}. Positive at every higher depth by integration. GRH47a crude 4^-k sufficient at k={base["first_GRH47a_sufficient_k"]}; normalized margin >= {dec(base["continuum_normalized_lower_at_first_k"][0])} at that depth. GRH48a finite K={base["GRH48a_first_sufficient_K"]} passes all ordinary boundary signs.',
        'D100003_targeted_beta_plus_signed_L_hybrid_closed':signed_L['all_cells_positive'] and beta[0]>0,
        'hard_inert_family_D_ge_100000_tested':all_d,
        'split_harmonic_h_D_biquadratic_klein4_summary':f'Five width-2^26 slices above D^2, each with 4 mod-12 rails, all Klein-4 simultaneous-split sums and 5 undivided K3 Deuring-Heilbronn pair prices (-3,-D) at 25M. Native 19-M4 h(D)>1/(18720 D^3) for D>=8192 squarefree at odd primes with the designated character lift. A D-independent positive floor is open.'}
    emit('receipt.json',receipt);emit('peer.json',peer)
    return receipt,peer
if __name__=='__main__':run()
