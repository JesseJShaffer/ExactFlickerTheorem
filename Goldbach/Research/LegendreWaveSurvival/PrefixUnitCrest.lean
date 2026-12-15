import FlickerWaveform.PrefixCoset_Definition
import LegendreClosure.KorialFTDMFilterBank
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FlickerWaveform.PrefixCoset_Definition LegendreClosure.KorialFTDMFilterBank

def unitJump (W j : ℕ) : ℤ := (W:ℤ)*bFilterW W j - W.totient

theorem prefix_indicator (W j : ℕ) :
    bFilterW W j = if j.Coprime W then 1 else 0 := by
  simp only [bFilterW,beq_iff_eq,Nat.Coprime]

theorem unitJump_one (W : ℕ) : unitJump W 1 = (W:ℤ) - W.totient := by
  simp [unitJump,prefix_indicator]

theorem unitJump_earlier {W p : ℕ} (hp : W < p) (hp' : p.Prime) (hw : 1 ≤ W)
    (j : ℕ) : unitJump W (p*j) = unitJump W j := by
  have hc := hp'.coprime_iff_not_dvd.mpr (show ¬p ∣ W from
    fun hd => hp.not_ge (Nat.le_of_dvd hw hd))
  have he : (p*j).Coprime W ↔ j.Coprime W :=
    Nat.coprime_mul_iff_left.trans (and_iff_right hc)
  simp only [unitJump,prefix_indicator,he]

theorem unitJump_zero {W : ℕ} (hw : 1 ≤ W) (m : ℕ) :
    (∑ j ∈ range (W*m), unitJump W j) = 0 := by
  simp only [unitJump,sum_sub_distrib,← mul_sum,← Nat.cast_sum,
    sum_bFilterW_eq_conditionalAnchorCapacity hw (dvd_mul_right W m),
    conditionalAnchorCapacity,Nat.mul_div_cancel_left m hw,sum_const,card_range,
    nsmul_eq_mul]
  push_cast
  ring

theorem unitJump_square {W : ℕ} (hw : 1 ≤ W) (m : ℕ) :
    (∑ j ∈ range (W*m), unitJump W j ^ 2) =
      W*m*(W.totient:ℤ)*((W:ℤ)-W.totient) := by
  have h (j : ℕ) : unitJump W j ^ 2 =
      ((W:ℤ)-2*W.totient)*unitJump W j+W.totient*((W:ℤ)-W.totient) := by
    rw [unitJump,prefix_indicator]
    split <;> push_cast <;> ring
  simp only [h,sum_add_distrib,← mul_sum,unitJump_zero hw m,sum_const,card_range,
    nsmul_eq_mul,Nat.cast_mul]
  ring

theorem unitJump_promotion {W q : ℕ} (hw : 1 ≤ W) (hq : q.Prime) (hf : ¬q ∣ W)
    (j : ℕ) : unitJump (q*W) j =
      ((q:ℤ)-1)*unitJump W j - W*bFilterW W j*wOrthZ q j := by
  have h := card_prefixSurvivors_mul_prime hw hq hf
  rw [unitResidueFinset_card_eq_totient,unitResidueFinset_card_eq_totient] at h
  rw [unitJump,unitJump,h,wOrthZ_eq_ite_dvd,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq.pos]
  have he : j.Coprime (q*W) ↔ ¬q ∣ j ∧ j.Coprime W := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_comm (m := q) (n := j),hq.coprime_iff_not_dvd]
  simp only [prefix_indicator,he]
  split_ifs with h₁ h₂ h₃ h₄ h₅ <;> first | tauto | (push_cast; ring)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
