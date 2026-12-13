module

public import Goldbach.Research.PairedContinuation.LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge
public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (shellIoc)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreReciprocalWallKq2MultiShellAndSmoothnessBridge
  (multishell_cofactor_injectivity)

/-- One upper cofactor cannot pair with two distinct odd prime sources inside
one square shell. This is a physical shell claim, valid on every clipped
carrier contained in that shell. -/
theorem same_upper_cofactor_forces_same_source {N z p r u : ℕ}
    (hz : 2 ≤ z) (hp : p.Prime) (hr : r.Prime)
    (hzp : z < p) (hzr : z < r) (hpN : p ≤ N) (hrN : r ≤ N)
    (hNu : N < u)
    (hpu : p * u ∈ shellIoc N) (hru : r * u ∈ shellIoc N) : p = r := by
  have hoddp : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by nlinarith))
  have hoddr : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two (by nlinarith))
  have htop : (N + 1) * (N + 1) - 1 = N * N + 2 * N := by
    have hring : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by ring
    rw [hring, Nat.add_sub_cancel]
  have hlo1 := (Finset.mem_Ioc.mp hpu).1
  have hhi1 := (Finset.mem_Ioc.mp hpu).2
  have hlo2 := (Finset.mem_Ioc.mp hru).1
  have hhi2 := (Finset.mem_Ioc.mp hru).2
  rw [htop] at hhi1 hhi2
  have hlow1 : N ^ 2 < p * u := by simpa [pow_two] using hlo1
  have hlow2 : N ^ 2 < r * u := by simpa [pow_two] using hlo2
  have hhigh1 : p * u < (N + 1) ^ 2 := by nlinarith
  have hhigh2 : r * u < (N + 1) ^ 2 := by nlinarith
  exact multishell_cofactor_injectivity
    (m := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num)
    (hoddp.trans hoddr.symm) (hpN.trans (le_of_lt hNu))
    (hrN.trans (le_of_lt hNu)) hlow1 hhigh1 hlow2 hhigh2

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
