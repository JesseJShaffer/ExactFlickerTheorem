import RankRulerSchedule
import CrossingRulerThreshold

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

/-- Length of the common shift interval on the full shell. -/
def innerShiftLength (N : ℕ) := N / (Nat.log 2 N + 2)

/-- Sources above this cut are read together over the moving quotient intervals. -/
def shortStart (N : ℕ) := N / phaseFactor N ^ 3

variable {N : ℕ}

theorem rank_power_fits (hl : 568000 ≤ Nat.log 2 N) :
    rankRuler N ^ 100 ≤ phaseFactor N := by
  rw [rankRuler, phaseFactor, ←pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  linarith only [(bank_scale hl).1,Nat.zero_le (bankExponent N)]

theorem short_scale_room (hl : 568000 ≤ Nat.log 2 N) :
    16 ≤ phaseFactor N ∧ phaseFactor N^9 ≤ N ∧
    phaseFactor N^6 ≤ shortStart N ∧ N ≤ shortStart N * (2 * phaseFactor N^3) ∧
    N*N + 2*N < (shortStart N + 1)^3 := by
  obtain ⟨hf,hv,e,he,hh⟩ := phase_factor_room (le_trans (by norm_num) hl)
  let F := phaseFactor N
  let A := shortStart N
  have hf1 : 0 < F := Nat.zero_lt_of_lt hf
  have hh' : F^9 ≤ N := by
    apply le_trans _ hh
    exact Nat.pow_le_pow_right hf1 (le_trans (by norm_num) he)
  have h1 : 16 ≤ F := by
    have h : 0 < (Nat.log 2 N+2)^2 := by positivity
    linarith only [hv,h]
  have h2 : F^6 ≤ A := by
    apply (Nat.le_div_iff_mul_le (show 0 < F^3 by positivity)).mpr
    rw [←pow_add]
    exact hh'
  have h3 : N+1 ≤ (A+1)*F^3 := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ N (by positivity)
  have h4 : 1 ≤ A := le_trans (by positivity : 0 < F^6) h2
  refine ⟨h1,hh',h2,?_,?_⟩
  · calc
      _ ≤ (A+1)*F^3 := (Nat.le_succ _).trans h3
      _ ≤ (A*2)*F^3 := Nat.mul_le_mul_right _ (by linarith)
      _ = _ := mul_assoc ..
  calc
    N*N+2*N < (N+1)^2 := by nlinarith
    _ ≤ ((A+1)*F^3)^2 := Nat.pow_le_pow_left h3 _
    _ = (A+1)^2*F^6 := by rw [mul_pow,←pow_mul]
    _ ≤ (A+1)^2*(A+1) := Nat.mul_le_mul_left _ (h2.trans (Nat.le_succ _))
    _ = _ := (pow_succ _ _).symm

theorem shifted_strip_room (hl : 568000 ≤ Nat.log 2 N) :
    1 ≤ innerShiftLength N ∧ innerShiftLength N ≤ N ∧ innerShiftLength N*(Nat.log 2 N+2) ≤ N ∧
    15200*(Nat.log 2 N+2)*N ≤ phaseFactor N*innerShiftLength N := by
  obtain ⟨h,hf,e,he,hg⟩ := phase_factor_room (le_trans (by norm_num) hl)
  let B := Nat.log 2 N + 2
  let L := innerShiftLength N
  have hb : 1 ≤ B := by unfold B; linarith
  have hb' : B ≤ N := calc
    B ≤ 117600000*B^2 := by nlinarith only [hb]
    _ ≤ phaseFactor N := hf
    _ ≤ N := (Nat.le_self_pow (by linarith : e ≠ 0) _).trans hg
  have h1 : 1 ≤ L := (Nat.le_div_iff_mul_le hb).mpr (by simpa only [one_mul] using hb')
  have h2 : N ≤ 2*L*B := calc
    _ ≤ B*(L+1) := (Nat.lt_mul_div_succ _ hb).le
    _ ≤ B*(2*L) := Nat.mul_le_mul_left _ (by linarith only [h1])
    _ = _ := mul_comm ..
  refine ⟨h1,Nat.div_le_self ..,Nat.div_mul_le_self ..,?_⟩
  calc
    _ ≤ 15200*B*(2*L*B) := Nat.mul_le_mul_left _ h2
    _ = 30400*B^2*L := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (by norm_num :
      30400 ≤ 117600000)).trans hf)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
