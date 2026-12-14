module

public import Goldbach.Research.FLogCurves.CurvePincer
public import Goldbach.Research.FLogCurves.RulerSandwich
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FLogPLogGLogCurves

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GCircuitDiodeAndRationalWeierstrassBridge
open ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures

/-- The argument is a rung index. The common value at 0 and 1 is intentional. -/
def gLogQ (k : ℕ) : ℚ := (k.factorial : ℚ)⁻¹ - 1

theorem gLogQ_initial : gLogQ 0 = 0 ∧ gLogQ 1 = 0 := by
  norm_num [gLogQ]

theorem reciprocal_mark (k : ℕ) : 1 + gLogQ k = 1 / (flexp k : ℚ) := by
  rw [gLogQ, flexp_eq_factorial, one_div]
  ring

theorem reciprocal_shift (k : ℕ) :
    (1 + gLogQ (k+1)) * ((k:ℚ)+1) = 1 + gLogQ k := by
  rw [reciprocal_mark, reciprocal_mark, flexp_eq_factorial,
    flexp_eq_factorial, Nat.factorial_succ]
  have hw : 0 < (k.factorial:ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  push_cast
  field_simp

theorem gLogQ_strict_anti : StrictAntiOn gLogQ (Set.Ici 1) := by
  intro i hi j _ hij
  have h : (i.factorial:ℚ) < j.factorial :=
    Nat.cast_lt.mpr ((Nat.factorial_lt (show 0 < i from hi)).mpr hij)
  have hp : 0 < (i.factorial:ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  unfold gLogQ
  simpa only [one_div] using sub_lt_sub_right (one_div_lt_one_div_of_lt hp h) 1

theorem gLogQ_drop (k : ℕ) :
    gLogQ k - gLogQ (k+1) = k / ((k+1).factorial:ℚ) := by
  have he := reciprocal_shift k
  have hh := reciprocal_mark (k+1)
  rw [flexp_eq_factorial] at hh
  rw [show (k:ℚ) / (k+1).factorial = k * (1/(k+1).factorial:ℚ) by ring, ← hh]
  linarith

/-- The reciprocal curve decreases with shrinking drops from index 1 onward. -/
theorem gLogQ_strict_convex {k : ℕ} (hk : 0 < k) :
    2*gLogQ (k+1) < gLogQ k + gLogQ (k+2) := by
  have h0 : (1:ℚ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
  have h1 : 0 < ((k+1).factorial:ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : 0 < ((k+1+1).factorial:ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hl : gLogQ (k+1) - gLogQ (k+1+1) < gLogQ k - gLogQ (k+1) := by
    rw [gLogQ_drop (k+1), gLogQ_drop k, div_lt_div_iff₀ h2 h1, Nat.factorial_succ (k+1)]
    push_cast
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by nlinarith) h1
  change 2*gLogQ (k+1) < gLogQ k + gLogQ (k+1+1)
  linarith

theorem gLogQ_bracket {N : ℕ} (hn : 0 < N) :
    1 + gLogQ (flog N + 1) < 1 / (N:ℚ) ∧ 1 / (N:ℚ) ≤ 1 + gLogQ (flog N) := by
  rw [reciprocal_mark, reciprocal_mark]
  obtain ⟨hl, hu⟩ := flog_bracket hn
  exact ⟨one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hn) (Nat.cast_lt.mpr hu),
    one_div_le_one_div_of_le (Nat.cast_pos.mpr (factorialRuler.pos _)) (Nat.cast_le.mpr hl)⟩

theorem five_ruler_read {N : ℕ} (hn : 0 < N) :
    ⌊fLogQ N⌋₊ = flog N ∧ ⌊pLogQ N⌋₊ = plog N ∧
    ⌊sqFlogQ N⌋₊ = sqFlog N ∧ ⌊sqPlogQ N⌋₊ = sqPlog N ∧
    ⌊fLogQ N⌋₊ / 2 ≤ ⌊pLogQ N⌋₊ ∧ ⌊pLogQ N⌋₊ + 1 ≤ ⌊fLogQ N⌋₊ ∧
    1 + gLogQ (⌊fLogQ N⌋₊ + 1) < 1 / (N:ℚ) ∧ 1 / (N:ℚ) ≤ 1 + gLogQ ⌊fLogQ N⌋₊ := by
  have h : (1:ℚ) ≤ N := by exact_mod_cast (show 1 ≤ N from hn)
  simp only [fLogQ, pLogQ, sqFlogQ, sqPlogQ, curve_floor _ h, Nat.floor_natCast]
  exact ⟨rfl, rfl, rfl, rfl, (inverse_ruler_sandwich hn).1, (inverse_ruler_sandwich hn).2,
    gLogQ_bracket hn⟩

theorem reciprocal_width {N : ℕ} (hn : 0 < N) (a : ℤ) :
    ∃ h : 0 < flog N, pincerWidthQ (eulerTailPincer a (flog N) h) =
      (1 + gLogQ (flog N)) / (flog N:ℚ) ∧ (1 + gLogQ (flog N)) / (flog N:ℚ) < 2 / (N:ℚ) := by
  obtain ⟨h, he, _, _, hu⟩ := euler_curve_pincer hn a
  have hw : pincerWidthQ (eulerTailPincer a (flog N) h) = (1 + gLogQ (flog N)) / (flog N:ℚ) := by
    rw [he, reciprocal_mark, flexp_eq_factorial]
    ring
  exact ⟨h,hw,hw ▸ hu⟩

end

end ExactFlickerTheorem.Research.FLogPLogGLogCurves
