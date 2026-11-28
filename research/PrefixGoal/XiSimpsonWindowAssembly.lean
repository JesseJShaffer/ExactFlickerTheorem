module

public import RiemannHypothesis.Research.FixedPoint36SimpsonEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PrefixGoal.XiWindows

open ExactFlickerTheorem.RiemannHypothesis.Research
open FixedPoint36SimpsonEngine
open scoped BigOperators

@[expose] public section

private theorem append_panels (f : ℝ → ℝ) (a m b : ℝ) (n₁ n₂ : ℕ)
    (hn : 0 < n₁)
    (left_step : (m - a) / (2 * (n₁ : ℝ)) = (b - a) / (2 * ((n₁ + n₂ : ℕ) : ℝ)))
    (right_step : (b - m) / (2 * (n₂ : ℝ)) = (b - a) / (2 * ((n₁ + n₂ : ℕ) : ℝ))) :
    compositeSimpsonAB f a m n₁ + compositeSimpsonAB f m b n₂ =
      compositeSimpsonAB f a b (n₁ + n₂) := by
  unfold compositeSimpsonAB CubicTuranBrascampLiebEngine.compositeSimpson
  dsimp only
  set h := (b - a) / (2 * ((n₁ + n₂ : ℕ) : ℝ))
  have hm : m = a + 2 * (n₁ : ℝ) * h := by
    have hnR : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn
    have heq : m - a = h * (2 * (n₁ : ℝ)) := (div_eq_iff (by positivity)).mp left_step
    linarith
  rw [left_step, right_step, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpt (c : ℝ) : m + (2 * (j : ℝ) + c) * h =
      a + (2 * ((n₁ + j : ℕ) : ℝ) + c) * h := by rw [hm]; push_cast; ring
  have hpt0 : m + 2 * (j : ℝ) * h = a + 2 * ((n₁ + j : ℕ) : ℝ) * h := by
    rw [hm]; push_cast; ring
  rw [hpt0, hpt 1, hpt 2]

/-- Exact concatenation of equal-width windows with the same panel count. -/
theorem simpson_windows (f : ℝ → ℝ) (W N : ℕ) (width : ℝ) (hN : 0 < N) :
    compositeSimpsonAB f 0 (W * width) (W * N) =
      ∑ w ∈ Finset.range W, compositeSimpsonAB f (w * width) (((w : ℝ) + 1) * width) N := by
  induction W with
  | zero => simp [compositeSimpsonAB, CubicTuranBrascampLiebEngine.compositeSimpson]
  | succ w ih =>
    rw [Finset.sum_range_succ, ← ih]
    cases w with
    | zero => simp [compositeSimpsonAB, CubicTuranBrascampLiebEngine.compositeSimpson]
    | succ j =>
      rw [Nat.succ_mul]
      simp only [Nat.cast_succ]
      symm
      apply append_panels
      · exact Nat.mul_pos (Nat.succ_pos j) hN
      all_goals
        push_cast
        field_simp
        ring

/-- The sum with physical half-step h and N panels per window. -/
theorem sum_equal_windows (f : ℝ → ℝ) (W N : ℕ) (h : ℝ) (hN : 0 < N) :
    (∑ w ∈ Finset.range W, compositeSimpsonAB f (2 * (w : ℝ) * N * h)
        (2 * ((w + 1 : ℕ) : ℝ) * N * h) N) =
      compositeSimpsonAB f 0 (2 * (W : ℝ) * N * h) (W * N) := by
  simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm] using
    (simpson_windows f W N (2 * (N : ℝ) * h) hN).symm

/-- Transfer window bounds, a global quadrature error, and a one-sided tail to a moment. -/
theorem moment_of_simpson_windows (f : ℝ → ℝ) (W N : ℕ) (width : ℝ) (hN : 0 < N)
    (lo hi : ℕ → ℝ) {main moment err tail : ℝ}
    (bounds : ∀ w < W, lo w ≤ compositeSimpsonAB f (w * width) (((w : ℝ) + 1) * width) N ∧
      compositeSimpsonAB f (w * width) (((w : ℝ) + 1) * width) N ≤ hi w)
    (quadrature : |main - compositeSimpsonAB f 0 (W * width) (W * N)| ≤ err)
    (remainder : main ≤ moment ∧ moment ≤ main + tail) :
    (∑ w ∈ Finset.range W, lo w) - err ≤ moment ∧
      moment ≤ (∑ w ∈ Finset.range W, hi w) + err + tail := by
  rw [simpson_windows f W N width hN] at quadrature
  obtain ⟨hm, hp⟩ := abs_le.mp quadrature
  have hl := Finset.sum_le_sum (s := Finset.range W) fun w hw =>
    (bounds w (Finset.mem_range.mp hw)).1
  have hh := Finset.sum_le_sum (s := Finset.range W) fun w hw =>
    (bounds w (Finset.mem_range.mp hw)).2
  constructor <;> linarith only [hm, hp, hl, hh, remainder.1, remainder.2]

end

#print axioms sum_equal_windows
#print axioms simpson_windows
#print axioms moment_of_simpson_windows

end ExactFlickerTheorem.Research.PrefixGoal.XiWindows
