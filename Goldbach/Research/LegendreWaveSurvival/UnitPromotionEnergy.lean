import Goldbach.Research.LegendreWaveSurvival.PrefixUnitCrest
import FlickerWaveform.PrefixCoset_Definition
import LegendreClosure.KorialFTDMFilterBank
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FlickerWaveform.PrefixCoset_Definition LegendreClosure.KorialFTDMFilterBank

theorem unit_track {W q : ℕ} (hw : 1 ≤ W) (hq : q.Prime) (hf : ¬q ∣ W)
    (r k : ℕ) :
    unitJump (q*W) (k*W+r) = ((q:ℤ)-1)*unitJump W r -
      W*bFilterW W r*wOrthZ q (k*W+r) := by
  have h : bFilterW W (k*W+r) = bFilterW W r := by
    rw [add_comm,bFilterW,bFilterW,gcd_add_mul_self]
  rw [unitJump_promotion hw hq hf,unitJump,unitJump,h]

theorem promoted_unit_mean {W q : ℕ} (hw : 1 ≤ W) (hq : q.Prime) (hf : ¬q ∣ W)
    (r : ℕ) :
    (∑ k ∈ range q, unitJump (q*W) (k*W+r)) =
      q*((q:ℤ)-1)*unitJump W r := by
  simp only [unit_track hw hq hf,sum_sub_distrib,←mul_sum,
    wOrthZ_ac_zero_mean_on_uncaptured hq.pos (hq.coprime_iff_not_dvd.mpr hf),
    sum_const,card_range,nsmul_eq_mul]
  ring

theorem promoted_unit_cost {W q : ℕ} (hw : 1 ≤ W) (hq : q.Prime) (hf : ¬q ∣ W)
    (r : ℕ) :
    (∑ k ∈ range q, (unitJump (q*W) (k*W+r))^2) =
      q*((q:ℤ)-1)^2*(unitJump W r)^2 + q*((q:ℤ)-1)*(W:ℤ)^2*bFilterW W r := by
  let a := ((q:ℤ)-1)*unitJump W r
  let b := (W:ℤ)*bFilterW W r
  have row (k : ℕ) : (unitJump (q*W) (k*W+r))^2 =
      (a^2+((q:ℤ)-1)*b^2) + (((q:ℤ)-2)*b^2-2*a*b)*wOrthZ q (k*W+r) := by
    rw [unit_track hw hq hf]
    change (a-b*wOrthZ q (k*W+r))^2 = _
    rw [wOrthZ_eq_ite_dvd]
    split <;> ring
  simp only [row,sum_add_distrib,←mul_sum,
    wOrthZ_ac_zero_mean_on_uncaptured hq.pos (hq.coprime_iff_not_dvd.mpr hf),
    sum_const,card_range,nsmul_eq_mul]
  dsimp [a,b]
  rw [prefix_indicator]
  split <;> push_cast <;> ring

/-- Mean square per slot after normalization of the unit jump to one. -/
def unitCost (W : ℕ) := (W.totient:ℚ) / ((W:ℚ)-W.totient)

theorem promoted_cost_drop {W q : ℕ} (hw : 1 < W) (hq : q.Prime) (hf : ¬q ∣ W) :
    (q:ℚ)*unitCost (q*W) < ((q:ℚ)-1)*unitCost W := by
  have h := card_prefixSurvivors_mul_prime (le_of_lt hw) hq hf
  rw [unitResidueFinset_card_eq_totient,unitResidueFinset_card_eq_totient] at h
  have hp : 0 < (W.totient:ℚ) := by exact_mod_cast Nat.totient_pos.mpr (show 0<W by linarith)
  have hd : (W.totient:ℚ) < W := by exact_mod_cast Nat.totient_lt W hw
  have hh : 1 < (q:ℚ) := by exact_mod_cast hq.one_lt
  have hq' : 0 < (q:ℚ)*W-((q:ℚ)-1)*W.totient := by nlinarith
  rw [unitCost,unitCost,h,Nat.cast_mul,Nat.cast_sub hq.pos,Nat.cast_one,Nat.cast_mul,
    ←mul_div_assoc,←mul_div_assoc,div_lt_div_iff₀ hq' (sub_pos.mpr hd)]
  linarith only [mul_pos (sub_pos.mpr hh) (pow_pos hp 2)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
