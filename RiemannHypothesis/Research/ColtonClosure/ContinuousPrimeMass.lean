module

public import RiemannHypothesis.Research.ColtonClosure.PrimeBracketCases

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

theorem shifted_floor {n : ℕ} (h : 17 ≤ n) :
    0.957*((n:ℝ)+1) ≤ n.primeCounting * log n := by
  have hn : (17:ℝ) ≤ n := by exact_mod_cast h
  have hh : PrimeLower n 0.18 := by
    by_cases he : n < 65536
    · have a := (piStage65536.2 n hn (by exact_mod_cast he)).1
      unfold PrimeLower at *
      rw [Nat.floor_natCast] at a ⊢
      have b : (0.18:ℝ) ≤ gridScale (bonus n) := by
        have b : (180000:ℝ) ≤ bonus n := by exact_mod_cast bonus_lower n
        unfold gridScale; linarith
      nlinarith
    · have a := prime_lower_14 n (by exact_mod_cast le_of_not_gt he)
      unfold PrimeLower at *
      nlinarith
  have e : log 16 ≤ 2.78 := by
    rw [show (16:ℝ) = 2^4 by norm_num,log_pow]; push_cast;linarith [log_two_lt_d9]
  have u := log_tangent (show (0:ℝ) < 16 by norm_num) (show 0 < (n:ℝ) by linarith)
  unfold PrimeLower at hh
  rw [Nat.floor_natCast] at hh
  apply le_of_mul_le_mul_right _ (log_pos (show 1 < (n:ℝ) by linarith))
  linarith

theorem continuous_abel_step {n : ℕ} (hn : 17 ≤ n) :
    0.957*(log (log ((n:ℝ)+1))-log (log n)) ≤
      (n.primeCounting:ℝ)/n - n.primeCounting/((n:ℝ)+1) := by
  have h : (17:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have l := log_pos (show 1 < (n:ℝ) by linarith)
  have a := log_tangent l (log_pos (show 1 < (n:ℝ)+1 by linarith))
  have b := log_tangent hp (show 0 < (n:ℝ)+1 by linarith)
  have w : (n:ℝ)*log n*(log (log ((n:ℝ)+1))-log (log n)) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left a hp.le]
  have k := mul_le_mul_of_nonneg_right w (show 0 ≤ (n:ℝ)+1 by positivity)
  field_simp
  apply le_of_mul_le_mul_right _ l
  linarith [shifted_floor hn]

/-- The Abel variable is continuous in the outer endpoints. No subdivision
of the log-log difference is required. -/
theorem abel_mass_interval {b j : ℕ} (hb : 17 ≤ b) (h : b ≤ j) :
    0.957*(log (log j)-log (log b)) + j.primeCounting/(j:ℝ) - b.primeCounting/(b:ℝ)
      ≤ mass j - mass b := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have a := abel_step n
    push_cast
    linarith [continuous_abel_step (hb.trans hn)]

theorem log_symmetric {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    2*(b-a)/(b+a) ≤ log b - log a := by
  have hp := ha.trans_le hb
  have e := Real.le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr hb) ha.le)
  rw [show 1+(b-a)/a=b/a by field_simp;ring,log_div hp.ne' ha.ne'] at e
  convert e using 1
  field_simp
  ring

/-- Closed endpoint estimate for any penultimate prime cutoff j,
including the integer fourth-ninths cutoff. -/
theorem abel_closed_lower {b j : ℕ} (hb : 17 ≤ b) (h : b ≤ j) :
    0.957*(2*(log j-log b)/(log j+log b) + 1/log j) - b.primeCounting/(b:ℝ)
      ≤ mass j - mass b := by
  have h0 : 1 < (b:ℝ) := by exact_mod_cast (by linarith : 1 < b)
  have h1 : (b:ℝ) ≤ j := by exact_mod_cast h
  have l := log_symmetric (log_pos h0) (log_le_log (by linarith) h1)
  have k : (0.957:ℝ)/log j ≤ j.primeCounting/(j:ℝ) := by
    rw [div_le_div_iff₀ (log_pos (by linarith)) (by linarith)]
    linarith [shifted_floor (hb.trans h)]
  refine le_trans ?_ (abel_mass_interval hb h)
  rw [mul_add,← mul_div_assoc _ 1,mul_one]
  linarith

theorem fresh_mass_cell {d b j p : ℕ} (hg : gpfOf d ≤ b) (h : 50000 < d*(b+1))
    (hp : p ∈ j.primesLE \ b.primesLE) : Fresh d p ∧ 50000 < d*p := by
  rw [mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE] at hp
  have e : b < p := lt_of_not_ge fun l => hp.2 ⟨l,hp.1.2⟩
  exact ⟨⟨hp.1.2,hg.trans_lt e⟩,lt_of_lt_of_le h (Nat.mul_le_mul_left d e)⟩

theorem mass_slice {b j : ℕ} (h : b ≤ j) :
    (∑ p ∈ j.primesLE \ b.primesLE, 1/(p:ℝ)) = mass j - mass b := by
  rw [mass,mass,eq_sub_iff_add_eq,sum_sdiff (Nat.primesLE_mono h)]

end
end
end ExactFlickerTheorem.Research.PegBoard
