from pathlib import Path
import re
from post.guard import ROOT,save
KEYS=[
('ChiralCatalanLaneSplitAndFiveUPSpeciesTomographyBridge','ChiralCatalanW1','chiral_lane_square_immunity_and_odd_partition carbonized_shared_source_species_separation smooth_flicker_set_equality_weight_preservation one_sided_collar_fiveup_species_exclusions'),
('FactorialSixAnchorAndChiralPackingPrimeFloorBridge','FactorialPackingW2','anchor_wheel_radical_slot_coprimality_iff chiral_unit_partition_of_mod_four_multiple disjoint_rail_star_overlap_capacity_sound factorial_packing_shortfall_forces_chiral_catalan_mass'),
('PureGeodeQuotientAndCatalanChiralWickChainBridge','CatalanGeodeW3','legendre_flicker_binary_species_and_chiral_catalan_factorization universal_even_triangular_geode_upper_valid geode_wick_catalan_surplus_forces_distinct_primes strict_lane_horizon_halving_bound'),
('FiveWheelQuantileScalingAndPureGeodeSafeSuffixBridge','FiveWheelW4','five_wheel_composite_shift_invariance pure_geode_bonferroni_safe_suffix_lower cube_in_chiral_lane_criterion wheel_2310_strict_exception_certificate_schema')]
BANNED='sorry admit omega lia decide native_decide bv_decide axiom maxRecDepth maxHeartbeats'.split()
def clean(s):
    return all(k not in s for k in BANNED+['ℝ','ℂ','Mathlib.Data.Real','Mathlib.Data.Complex','Mathlib.Analysis']) and 0<len(s.splitlines())<100 and all((re.fullmatch(r'import Mathlib\.[\w.]+',l) or l=='import Goldbach.Research.PairedContinuation.Batch19PhysicalUnionReleaseAndChiralPvenCatalan') for l in s.splitlines() if l.startswith('import'))
def run():
    rows=[]
    for name,ns,decl in KEYS:
        s=(ROOT/'blueprints'/(name+'.lean')).read_text()
        assert clean(s) and f'namespace Saito.Run37.{ns}' in s,name
        assert re.findall(r'^theorem (\w+)',s,re.M)==decl.split(),name
        assert all(not clean(s+'\n-- '+k) for k in BANNED)
        rows.append(dict(module=name,lines=len(s.splitlines()),theorems=decl.split(),comment_mutants_rejected=len(BANNED)))
    assert len(list((ROOT/'blueprints').glob('*.lean')))==4
    save('run37_static.json',dict(mode='static',modules=rows,theorems=16,comment_mutants_rejected=40))
if __name__=='__main__':run()
