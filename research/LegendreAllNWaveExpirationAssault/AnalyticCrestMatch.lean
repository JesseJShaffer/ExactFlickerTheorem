import AnalyticGridComb
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem crest_integer_shift {a b : ℕ} {k : ℤ} (he : (a:ℤ) = b+30*k) :
    crest30 a = crest30 b := by
  have per (n r : ℕ) : crest30 (n+30*r) = crest30 n := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.mul_succ,←Nat.add_assoc,crest_period,ih]
  rcases le_total 0 k with hk|hk
  · have hr : a = b+30*k.toNat := by
      zify
      rw [Int.toNat_of_nonneg hk,he]
    rw [hr,per]
  have hr : b = a+30*(-k).toNat := by
    zify
    rw [Int.toNat_of_nonneg (neg_nonneg.mpr hk),he]
    ring
  rw [hr,per]

theorem grid_floor_mark (z : ℕ) {p : ℕ} (hp : 0 < p) :
    (z/p:ℝ) = ((z/p:ℕ):ℝ) + (z%p:ℕ)/(p:ℝ) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  rw [div_eq_iff hp'.ne',add_mul,div_mul_cancel₀ _ hp'.ne']
  exact_mod_cast (by rw [mul_comm,add_comm,Nat.mod_add_div] : z = z/p*p+z%p)

theorem unit_grid_floor (z : ℕ) {p : ℕ} (hp : 0 < p) :
    ((z/p:ℕ):ℝ) ≤ (z/p:ℝ) ∧ (z/p:ℝ) < ((z/p:ℕ):ℝ)+1 := by
  rw [grid_floor_mark _ hp]
  exact ⟨le_add_of_nonneg_right (by positivity),add_lt_add_right
    ((div_lt_one (show (0:ℝ)<p by exact_mod_cast hp)).mpr (by exact_mod_cast Nat.mod_lt z hp)) _⟩

theorem crest_near_sample {B m p z : ℕ} (hm : 0 < m) (hp : 0 < p) (hb : 0 < B)
    (hl : p ≤ B*(z%p)) (hu : B*(z%p)+p ≤ B*p)
    (j : ℕ) (k : ℤ) (hk : (30:ℝ)*B*|j/(m:ℝ)-z/(30*p)-k| < 1) :
    crest30 (30*j/m) = crest30 (z/p) := by
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hl' : (1:ℝ)/B ≤ (z%p:ℕ)/(p:ℝ) := by
    rw [div_le_div_iff₀ hb' hp',one_mul,mul_comm]
    exact_mod_cast hl
  have hu' : (z%p:ℕ)/(p:ℝ) ≤ 1-1/(B:ℝ) := by
    rw [show (1:ℝ)-1/B=(B-1:ℝ)/B by field_simp,div_le_div_iff₀ hp' hb']
    have hf : (B:ℝ)*(z%p:ℕ)+p ≤ (B:ℝ)*p := by exact_mod_cast hu
    linarith
  have h' : |(30*j:ℕ)/(m:ℝ) - z/(p:ℝ) - 30*k| < 1/(B:ℝ) := by
    rw [show (30*j:ℕ)/(m:ℝ) - z/(p:ℝ) - 30*k = 30*(j/(m:ℝ)-z/(30*p)-k) by
      push_cast; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<30),lt_div_iff₀ hb']
    linarith
  rw [grid_floor_mark z hp,abs_lt] at h'
  have h1 := unit_grid_floor (30*j) hm
  apply crest_integer_shift (k:=k)
  have h2 : ((30*j/m:ℕ):ℝ) < ((z/p:ℕ):ℝ)+30*k+1 := by linarith
  have h3 : ((z/p:ℕ):ℝ)+30*k < ((30*j/m:ℕ):ℝ)+1 := by linarith
  exact le_antisymm (Int.lt_add_one_iff.mp (by apply (Int.cast_lt (R:=ℝ)).mp; push_cast; exact h2))
    (Int.lt_add_one_iff.mp (by apply (Int.cast_lt (R:=ℝ)).mp; push_cast; exact h3))

theorem mismatched_sample {B m p z : ℕ} (hm : 0 < m) (hp : 0 < p) (hb : 0 < B)
    (hl : p ≤ B*(z%p)) (hu : B*(z%p)+p ≤ B*p) (j : ℕ)
    (he : crest30 (30*j/m) ≠ crest30 (z/p)) :
    ‖gridComb m (j/(m:ℝ)-z/(30*p))‖^2 ≤ ((30:ℝ)*B)^2 := by
  refine grid_comb_far (by positivity) m _ (le_of_not_gt ?_)
  exact fun h => he (crest_near_sample hm hp hb hl hu j _ h)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
