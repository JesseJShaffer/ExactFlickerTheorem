import CrossingRulerThreshold
import ReciprocalBankScale

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

def lagScale (N : ℕ) := Nat.log 2 N + 2
def lagShift (N : ℕ) := N / (lagScale N)^2

variable {N D : ℕ}

theorem lag_quartic_room (hl : 568000 ≤ Nat.log 2 N) :
    304 * (lagScale N)^4 ≤ phaseFactor N := by
  let k := Nat.log 2 N / 2840
  let j := k / 2
  have hk : 200 ≤ k := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2840)).mpr hl
  have hj : 64 ≤ j := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr (by linarith)
  have h : lagScale N ≤ 2*(2840*(j+1)+2) := by
    have h1 : Nat.log 2 N < 2840*(k+1) := Nat.lt_mul_div_succ _ (by norm_num)
    have h2 : k < 2*(j+1) := Nat.lt_mul_div_succ _ (by norm_num)
    unfold lagScale
    linarith only [h1,h2]
  have hh : 20*(lagScale N)^2 ≤ 2^j := by
    refine le_trans ?_ (ruler_square_control hj)
    nlinarith only [Nat.pow_le_pow_left h 2, Nat.zero_le j, Nat.zero_le (j^2)]
  calc
    _ ≤ (20*(lagScale N)^2)^2 := by nlinarith only [Nat.zero_le (lagScale N ^ 4)]
    _ ≤ (2^j)^2 := Nat.pow_le_pow_left hh _
    _ ≤ phaseFactor N := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self k 2)

theorem lag_div_room (hd : 1 ≤ D) (hn : D ≤ N) :
    1 ≤ N/D ∧ N ≤ N/D*(2*D) := by
  have h : 1 ≤ N/D := (Nat.le_div_iff_mul_le hd).mpr (by simpa only [one_mul] using hn)
  refine ⟨h,?_⟩
  calc
    _ ≤ D*(N/D+1) := (Nat.lt_mul_div_succ _ hd).le
    _ ≤ D*(2*(N/D)) := Nat.mul_le_mul_left _ (by linarith)
    _ = _ := by ring

theorem lag_shift_room (hl : 568000 ≤ Nat.log 2 N) :
    1 ≤ lagShift N ∧ lagShift N ≤ N ∧ lagShift N * (lagScale N)^2 ≤ N ∧
    152*(lagScale N)^2*N ≤ phaseFactor N * lagShift N := by
  have h := lag_quartic_room hl
  have h1 : 1 ≤ lagScale N := by unfold lagScale; linarith
  have hn : lagScale N ^ 2 ≤ N := calc
    _ ≤ lagScale N ^ 4 := Nat.pow_le_pow_right h1 (by norm_num)
    _ ≤ phaseFactor N := (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 304)).trans h
    _ ≤ _ := (Nat.le_self_pow (by norm_num : (9:ℕ) ≠ 0) _).trans (short_scale_room hl).2.1
  obtain ⟨hl',hn'⟩ := lag_div_room (by positivity : 0 < lagScale N ^ 2) hn
  refine ⟨hl',Nat.div_le_self ..,Nat.div_mul_le_self ..,?_⟩
  calc
    _ ≤ 152*lagScale N^2*(lagShift N*(2*lagScale N^2)) := Nat.mul_le_mul_left _ hn'
    _ = 304*lagScale N^4*lagShift N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
