from pathlib import Path
import re
ROOT=Path(__file__).resolve().parent
REQ={
'OneSidedCollarAndRadicalChiralLockBridge':('OneSidedChiral','one_sided_collar_forbids_all_four_prime_matching_donors one_sided_collar_smooth_log_nonpositive radical_locked_coprime_equiv single_law_zero_prime_selberg_impossibility'),
'ChiralRailGramAndProspectiveSelbergBreachBridge':('ChiralSelberg','chiral_rail_gram_decomposition_upper_valid prospective_chiral_breach_forces_positive_prime_mass two_by_two_ablation_monotone_tightening strict_raw_horizon_guard_monotonicity'),
'ShortChainWickParityAndWheeledThresholdBridge':('ChainWick','s_three_halves_integer_cube_criterion short_chain_chen_wick_prime_witness wheeled_reordered_wick_soundness pure_prime_chain_monotonicity_in_M'),
'FourWheelQuantileLawAndSquarorialPackingBridge':('FourWheelPacking','safe_upper_quantile_forces_pure_semiprime exact_quantile_cube_crossing_equiv squarorial_rail_packing_superadditive wheel_210_strict_exception_certificate_schema')}
BANNED='sorry admit omega lia decide native_decide bv_decide axiom maxRecDepth maxHeartbeats'.split()
def clean(text):
    return (all(k not in text for k in BANNED+['ℝ','ℂ','Mathlib.Data.Real','Mathlib.Data.Complex','Mathlib.Analysis'])
           and len(text.splitlines())<100 and all(re.fullmatch(r'import Mathlib\.[.\w]+',s) for s in text.splitlines() if s.startswith('import')))
def check():
    out={}
    for p in (ROOT/'blueprints').glob('*.lean'):
        ns,th=REQ[p.stem];s=p.read_text();assert clean(s) and f'namespace Saito.Run36.{ns}' in s
        assert re.findall(r'^theorem (\w+)',s,re.M)==th.split()
        assert all(not clean(s+'\n-- '+k) for k in BANNED)
        out[p.name]=dict(lines=len(s.splitlines()),theorems=th.split(),comment_traps=len(BANNED))
    assert len(out)==4;return out
if __name__=='__main__':print(check())
