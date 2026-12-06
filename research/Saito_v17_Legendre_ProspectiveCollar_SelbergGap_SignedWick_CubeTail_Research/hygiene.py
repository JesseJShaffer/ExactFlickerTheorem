import re
from pathlib import Path
ROOT=Path(__file__).resolve().parent
TOKENS=('sorry','admit','omega','lia','decide','axiom','maxrecdepth','maxheartbeats','ℝ','ℂ','Mathlib.Analysis','Mathlib.Data.Real','Mathlib.Data.Complex')
WANT={
 'ProspectiveCollarSmoothSupportBridge':('smooth_gt_square_not_prime','smooth_gt_square_not_semiprime','shell_subset_symmetric_collar','collar_dual_forces_positive_target'),
 'ForbiddenGapSelbergMajorantAndRayleighBridge':('head_part_forbidden_gap','majorant_upper_valid','rayleigh_positive_implies_prime_mass'),
 'SignedWickLowerTreeAndPurePrimeChainBridge':('signed_wick_soundness','multishell_seam_excision_count','pure_prime_chain_cutoff','cube_cutoff_forces_prime_or_semiprime'),
 'ExactCubeExceptionAndGeneralizedWheelBridge':('exact_cube_only_exception','strict_upper_cube_forces_semiprime','same_owner_fibonacci_jump_exclusion_one','same_owner_fibonacci_jump_exclusion_two')}
def check():
    files=sorted((ROOT/'blueprints').glob('*.lean'))
    assert {p.stem for p in files}==set(WANT)
    for p in files:
        s=p.read_text()
        assert len(s.splitlines())<90 and 'namespace Saito.Run34.' in s
        assert not any(t.casefold() in s.casefold() for t in TOKENS)
        assert all(re.fullmatch(r'import Mathlib\.[\w.]+',t) for t in s.splitlines() if t.startswith('import'))
        assert len(re.findall(r'^import ',s,re.M))>0
        assert all(re.search(r'^theorem '+n+r'\b',s,re.M) for n in WANT[p.stem])
    return sum(len(p.read_text().splitlines()) for p in files)
if __name__=='__main__':print('4/4 static blueprints;',check(),'lines')
