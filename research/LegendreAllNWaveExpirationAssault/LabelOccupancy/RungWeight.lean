import RungPacking
import Mathlib.NumberTheory.Primorial

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

variable {a s z d : ℕ} {S : Finset ℕ}

theorem key_single_layer (hs : ∀ t ∈ S, t < z) (hp : ∀ t ∈ S, (t+1).Prime) :
    (∏ t ∈ S, (t+1)) ≤ 2^(2*z) := by
  rw [pow_mul]
  refine le_trans (Nat.le_of_dvd (primorial_pos z) ?_) (primorial_le_four_pow z)
  have he := independent_rung_pulses (v:=fun _ => 1) (D:=primorial z) hp
    (fun t ht => by simpa only [pow_one] using (hp t ht).dvd_primorial_iff.mpr (hs t ht))
  simpa using he

theorem key_whole_pulses (w : ℕ → ℕ) (ha : ∀ t ∈ S, 2^(w t) ≤ t+1) (hs : S ⊆ Ico s z)
    (hp : ∀ t ∈ S, (t+1).Prime) (d : ℕ) :
    (∑ t ∈ S, w t*(2^d*s/(t+1)+1)) ≤ d*(2^d*s)+2*z := by
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by norm_num)).mp
  rw [←prod_pow_eq_pow_sum,pow_add]
  simp only [pow_mul 2 (w _) _]
  have lo (t) (ht : t ∈ S) := (mem_Ico.mp (hs ht)).1
  have hi (t) (ht : t ∈ S) := (mem_Ico.mp (hs ht)).2
  refine le_trans (prod_le_prod (g:=fun t => (t+1)^(2^d*s/(t+1)+1))
    fun t ht => Nat.pow_le_pow_left (ha t ht) _) ?_
  simp only [pow_succ,prod_mul_distrib]
  exact Nat.mul_le_mul (rung_floor_budget d lo hp) (key_single_layer hi hp)

/-- Transfer one reciprocal key onto integer marks, retaining the predecessor shift. -/
theorem predecessor_pulse (t M : ℕ) (hs : 0 < s) (ht : s ≤ t) :
    (s:ℚ)*M*(1/(t:ℚ)) ≤ (s+1:ℚ)*((M/(t+1):ℕ)+1:ℚ) := by
  have ht' := hs.trans_le ht
  rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (t:ℚ))]
  have h : s*M ≤ (s+1)*(M/(t+1)+1)*t := by
    have h1 := Nat.mul_le_mul_left s (Nat.lt_mul_div_succ M (Nat.succ_pos t)).le
    have h2 := Nat.mul_le_mul_right (M/(t+1)+1) ht
    nlinarith only [h1,h2]
  exact_mod_cast h

/-- The floor terms use the doubled factorial. The rounding term uses just one primorial. -/
theorem valued_rung_bound (w : ℕ → ℕ) (hw : ∀ t ∈ S, 2^(w t) ≤ t+1)
    (h0 : 0 < s) (hs : S ⊆ Ico s z)
    (hp : ∀ t ∈ S, (t+1).Prime) (hd : z ≤ 2^d*s) :
    (s:ℚ)*(∑ t ∈ S, (w t:ℚ)*(1/(t:ℚ))) ≤ (s+1:ℚ)*(d+2:ℚ) := by
  let M := 2^d*s
  have hm : 0 < M := Nat.mul_pos (Nat.two_pow_pos d) h0
  have h : (∑ t ∈ S, (w t:ℚ)*((M/(t+1):ℕ)+1:ℚ)) ≤ (d+2:ℚ)*M := by
    have h1 := key_whole_pulses w hw hs hp d
    have h2 : (∑ t ∈ S, w t*(M/(t+1)+1)) ≤ (d+2)*M :=
      h1.trans (by dsimp only [M]; nlinarith)
    exact_mod_cast h2
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < M)
  calc
    _ = ∑ t ∈ S, (w t:ℚ)*((s:ℚ)*M*(1/(t:ℚ))) := by
      rw [mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ t ∈ S, (w t:ℚ)*((s+1:ℚ)*((M/(t+1):ℕ)+1:ℚ)) :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
        (predecessor_pulse t M h0 (mem_Ico.mp (hs ht)).1) (by positivity)
    _ = (s+1:ℚ)*(∑ t ∈ S, (w t:ℚ)*((M/(t+1):ℕ)+1:ℚ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm ..
    _ ≤ _ := by rw [mul_assoc (s+1:ℚ)]; exact mul_le_mul_of_nonneg_left h (by positivity)

theorem rung_predecessor_bound (ha : 2^a ≤ s) (hs : S ⊆ Ico s z)
    (hp : ∀ t ∈ S, (t+1).Prime) (hd : z ≤ 2^d*s) :
    (a:ℚ)*s*(∑ t ∈ S, (1:ℚ)/t) ≤ (s+1:ℚ)*(d+2:ℚ) := by
  have he := valued_rung_bound (fun _ => a)
    (fun t ht => (ha.trans (mem_Ico.mp (hs ht)).1).trans t.le_succ)
    ((Nat.two_pow_pos a).trans_le ha) hs hp hd
  rwa [←mul_sum,←mul_assoc,mul_comm (s:ℚ)] at he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
