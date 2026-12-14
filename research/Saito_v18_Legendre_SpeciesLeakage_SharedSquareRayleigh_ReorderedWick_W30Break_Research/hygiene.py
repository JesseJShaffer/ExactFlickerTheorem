from pathlib import Path
import re
ROOT=Path(__file__).resolve().parent
WANT={
'SpeciesLeakageParityFlowAndShiftLiftBridge':('reactionA_large_prime_D2N_and_log_kernel','reactionB_cycle_rank_parity_and_log_kernel','buf1_forbids_four_prime_matching_donor','p2_mix_crimp_forces_positive_target'),
'SharedSquareHyperbolaCouplingAndMinimaxBridge':('shared_square_dual_upper_sound','adaptive_gram_cut_nonnegative_valid','minimax_ratio_exceeds_one_forces_prime_mass','uniform_minorant_avoids_parallelogram_defect'),
'BranchReorderedSignedWickSoundnessBridge':('reordered_signed_branch_indicator_le','wheeled_coprime_rail_preserves_lower_bound','cube_threshold_excludes_omega_ge_three','species_aware_richert_chen_prime_floor'),
'ChiralSplitPackingAndExactQuantileThresholdBridge':('chiral_disjoint_rail_packing_superadditive','quantile_cube_margin_excludes_strict_tail_exceptions','first_exception_witness_minimality')}
def check():
    found={}
    assert {p.stem for p in (ROOT/'blueprints').glob('*.lean')}==WANT.keys()
    for f,names in WANT.items():
        s=(ROOT/'blueprints'/(f+'.lean')).read_text()
        assert not re.search(r'\b(sorry|admit|omega|lia|decide|native_decide|bv_decide|axiom)\b',s,flags=re.I)
        assert not any(t in s for t in ('ℝ','ℂ','Mathlib.Data.Real','Mathlib.Data.Complex','Mathlib.Analysis'))
        assert all(re.fullmatch(r'import Mathlib\.[\w.]+',r) for r in s.splitlines() if r.startswith('import'))
        assert ('namespace Saito.Run35.'+f) in s
        assert tuple(re.findall(r'^theorem (\w+)',s,re.M))==names
        assert len(s.splitlines())<90
        found[f]=len(s.splitlines())
    return found
if __name__=='__main__':print(check())
