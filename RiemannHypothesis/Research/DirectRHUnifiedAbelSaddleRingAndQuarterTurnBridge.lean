module

public import Operations.ReciprocityRules.ComplexReciprocalRules
public import RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge

open Complex Finset
open scoped BigOperators
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
open ExactFlickerTheorem.RiemannHypothesis.Research.ZetaEulerTailStabilizationBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.DirichletEulerTailGRHBridge (dirichletEulerTail)
open ExactFlickerTheorem.RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge

@[expose] public section

/-! # Direct Original RH: Unified `#084 + #159` Abel–Saddle Ring, `X_strict` Iff, `#085` Lorentzian Comb & `#148` Quarter-Turn Bridge
Unconditional building blocks for `RH-SEAM-Z2Z1` (`v3.25`–`v3.27`): (1) Unified `#084 + #159` Finite-Weight Smoothed
Abel–Saddle Ring (`T5-1`) + `#159` `C²`-quintic `w_5`; (2) Pure-`ℕ` `X_strict = k(k+1)` sharpness iff;
(3) `#084 ↔ #085` `q²`-free Lorentzian law, `kRootTower` uniform vertical comb, Zone-1 `< 21/5` & `O(√X)` compression;
(4) `#148` Quarter-Turn reciprocal lock `P_QT(s/2) R_PX(s) = 1`, `#023` `D*T²`, `#084` hyperbola & `!0` Abel–Mertens. -/

-- SECTION 1: UNIFIED `#084 + #159` FINITE-WEIGHT SMOOTHED ABEL–SADDLE RING (`T5-1`)

/-- Finite partial harmonic sum `H_Q(p) = ∑_{q=1}^Q p(q)`. -/
def harmonicPartial {R : Type*} [AddCommMonoid R] (p : ℕ → R) (Q : ℕ) : R := ∑ q ∈ Finset.Icc 1 Q, p q
/-- Weighted tail Dirichlet sum `G_q(I, c, w) = ∑_{d ∈ I} c(d) * w(q * d)`. -/
def weightedTailSum {R : Type*} [CommRing R] (I : Finset ℕ) (c w : ℕ → R) (q : ℕ) : R := ∑ d ∈ I, c d * w (q * d)
/-- Post-saddle tail term `T_saddle^{(w)} = (ζ_val - H_Q) * ∑_{d ∈ I} c(d) * w(d)`. -/
def saddleTerm {R : Type*} [CommRing R] (I : Finset ℕ) (c p w : ℕ → R) (Q : ℕ) (zetaVal : R) : R :=
  (zetaVal - harmonicPartial p Q) * weightedTailSum I c w 1
/-- `ζ`-free reciprocal Abel correlation `T_Abel^{(w)} = ∑_{q=2}^Q p(q) * ∑_{d ∈ I} c(d) * (w(d) - w(q*d))`. -/
def abelTerm {R : Type*} [CommRing R] (I : Finset ℕ) (c p w : ℕ → R) (Q : ℕ) : R :=
  ∑ q ∈ Finset.Icc 2 Q, p q * (∑ d ∈ I, c d * (w d - w (q * d)))
/-- `#159` smoothed-bump block sum `∑_{q=1}^Q (ζ_val - H_q) * ∑_{d ∈ I} c(d) * (w(q*d) - w((q+1)*d))`. -/
def smoothedBumpSum {R : Type*} [CommRing R] (I : Finset ℕ) (c p w : ℕ → R) (Q : ℕ) (zetaVal : R) : R :=
  ∑ q ∈ Finset.Icc 1 Q, (zetaVal - harmonicPartial p q) * (∑ d ∈ I, c d * (w (q * d) - w ((q + 1) * d)))

/-- Exact pointwise telescoping partition-of-unity identity for `#159` smoothed bumps. -/
theorem smoothedBump_partition_of_unity {R : Type*} [CommRing R] (w : ℕ → R) (Q d : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, (w (q * d) - w ((q + 1) * d)) = w d - w ((Q + 1) * d) := by
  induction Q with
  | zero => rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty, zero_add, one_mul, sub_self]
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih]; ring

private lemma icc_one_succ_eq_insert (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
  exact ⟨fun ⟨h1, hm⟩ => (Nat.eq_or_lt_of_le h1).elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h, hm⟩),
    fun h => h.elim (fun h => by rw [h]; exact ⟨le_rfl, Nat.succ_pos m⟩) (fun ⟨h2, hm⟩ => ⟨Nat.le_of_succ_le h2, hm⟩)⟩

private lemma weightedTailSum_sub {R : Type*} [CommRing R] (I : Finset ℕ) (c w : ℕ → R) (q₁ q₂ : ℕ) :
    ∑ d ∈ I, c d * (w (q₁ * d) - w (q₂ * d)) = weightedTailSum I c w q₁ - weightedTailSum I c w q₂ := by
  unfold weightedTailSum; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Unified `#084 + #159` Finite-Weight Smoothed Abel–Saddle Ring Theorem (`T5-1`):**
    Exact identity in ANY commutative ring `R` unifying sharp and `#159` smoothed-bump sums. -/
theorem unified_abel_saddle_ring_identity {R : Type*} [CommRing R]
    (I : Finset ℕ) (c p w : ℕ → R) (Q : ℕ) (zetaVal : R) :
    (weightedTailSum I c w 1 * zetaVal - ∑ q ∈ Finset.Icc 1 Q, p q * weightedTailSum I c w q =
      saddleTerm I c p w Q zetaVal + abelTerm I c p w Q) ∧
    (smoothedBumpSum I c p w Q zetaVal + (zetaVal - harmonicPartial p Q) * weightedTailSum I c w (Q + 1) =
      weightedTailSum I c w 1 * zetaVal - ∑ q ∈ Finset.Icc 1 Q, p q * weightedTailSum I c w q) ∧
    ((∀ d ∈ I, w ((Q + 1) * d) = 0) →
      smoothedBumpSum I c p w Q zetaVal = saddleTerm I c p w Q zetaVal + abelTerm I c p w Q) := by
  have h1 : weightedTailSum I c w 1 * zetaVal - ∑ q ∈ Finset.Icc 1 Q, p q * weightedTailSum I c w q =
      saddleTerm I c p w Q zetaVal + abelTerm I c p w Q := by
    have habel : abelTerm I c p w Q =
        ∑ q ∈ Finset.Icc 1 Q, p q * (weightedTailSum I c w 1 - weightedTailSum I c w q) := by
      unfold abelTerm
      cases Q with
      | zero => rw [Finset.Icc_eq_empty (by norm_num), Finset.Icc_eq_empty (by norm_num)]; simp
      | succ m =>
        rw [icc_one_succ_eq_insert m, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 (m + 1)),
          sub_self, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun q _ => by
          rw [show ∑ d ∈ I, c d * (w d - w (q * d)) = weightedTailSum I c w 1 - weightedTailSum I c w q from
            by simpa only [one_mul] using weightedTailSum_sub I c w 1 q]
    have hexp : ∑ q ∈ Finset.Icc 1 Q, p q * (weightedTailSum I c w 1 - weightedTailSum I c w q) =
        harmonicPartial p Q * weightedTailSum I c w 1 - ∑ q ∈ Finset.Icc 1 Q, p q * weightedTailSum I c w q := by
      unfold harmonicPartial; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [habel, hexp]; unfold saddleTerm; ring
  have h2 : smoothedBumpSum I c p w Q zetaVal + (zetaVal - harmonicPartial p Q) * weightedTailSum I c w (Q + 1) =
      weightedTailSum I c w 1 * zetaVal - ∑ q ∈ Finset.Icc 1 Q, p q * weightedTailSum I c w q := by
    clear h1
    induction Q with
    | zero => unfold smoothedBumpSum harmonicPartial; rw [Finset.Icc_eq_empty (by norm_num)]; simp only [Finset.sum_empty, zero_add, sub_zero]; ring
    | succ m ih =>
      have hle : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hH : harmonicPartial p (m + 1) = harmonicPartial p m + p (m + 1) := Finset.sum_Icc_succ_top hle p
      have hS : smoothedBumpSum I c p w (m + 1) zetaVal = smoothedBumpSum I c p w m zetaVal +
          (zetaVal - harmonicPartial p (m + 1)) * (weightedTailSum I c w (m + 1) - weightedTailSum I c w (m + 2)) := by
        unfold smoothedBumpSum; rw [Finset.sum_Icc_succ_top hle, weightedTailSum_sub I c w (m + 1) (m + 2)]
      have hP : ∑ q ∈ Finset.Icc 1 (m + 1), p q * weightedTailSum I c w q =
          (∑ q ∈ Finset.Icc 1 m, p q * weightedTailSum I c w q) + p (m + 1) * weightedTailSum I c w (m + 1) :=
        Finset.sum_Icc_succ_top hle (fun q => p q * weightedTailSum I c w q)
      rw [hS, hP, hH]; linear_combination ih
  refine ⟨h1, h2, fun hsupp => ?_⟩
  rw [show weightedTailSum I c w (Q + 1) = 0 from Finset.sum_eq_zero fun d hd => by rw [hsupp d hd, mul_zero],
    mul_zero, add_zero] at h2
  exact h2.trans h1

/-- Concrete `ℂ` Dirichlet-series specialization of the Unified `#084 + #159` Abel–Saddle Ring Theorem
    with exact support vanishing when `q_max_end = X_end / (S_end + 1)` and `w` vanishes above `X_end`. -/
theorem unified_abel_saddle_complex_dirichlet
    (S_end X_end q_max_end : ℕ) (μ_w w : ℕ → ℂ) (s ζ_val : ℂ) :
    let I := Finset.Icc (S_end + 1) X_end
    let H := ∑ q ∈ Finset.Icc 1 q_max_end, (q : ℂ) ^ (-s)
    ((∑ d ∈ I, μ_w d * (d : ℂ) ^ (-s) * w d) * ζ_val -
        ∑ q ∈ Finset.Icc 1 q_max_end, (q : ℂ) ^ (-s) * (∑ d ∈ I, μ_w d * (d : ℂ) ^ (-s) * w (q * d)) =
      (ζ_val - H) * (∑ d ∈ I, μ_w d * (d : ℂ) ^ (-s) * w d) +
        ∑ q ∈ Finset.Icc 2 q_max_end, (q : ℂ) ^ (-s) *
          (∑ d ∈ I, μ_w d * (d : ℂ) ^ (-s) * (w d - w (q * d)))) ∧
    ((∀ n : ℕ, X_end < n → w n = 0) → q_max_end = X_end / (S_end + 1) →
      smoothedBumpSum I (fun d => μ_w d * (d : ℂ) ^ (-s)) (fun q => (q : ℂ) ^ (-s)) w q_max_end ζ_val =
        (ζ_val - H) * (∑ d ∈ I, μ_w d * (d : ℂ) ^ (-s) * w d) +
          ∑ q ∈ Finset.Icc 2 q_max_end, (q : ℂ) ^ (-s) *
            (∑ d ∈ I, μ_w d * (d : ℂ) ^ (-s) * (w d - w (q * d)))) := by
  intro I H
  have hring := unified_abel_saddle_ring_identity I (fun d => μ_w d * (d : ℂ) ^ (-s))
    (fun q => (q : ℂ) ^ (-s)) w q_max_end ζ_val
  refine ⟨by simpa only [weightedTailSum, saddleTerm, abelTerm, harmonicPartial, one_mul] using hring.1,
    fun hsupp hqeq => ?_⟩
  have hvan : ∀ d ∈ I, w ((q_max_end + 1) * d) = 0 := fun d hd => hsupp _ (by
    have hlt : X_end < (X_end / (S_end + 1) + 1) * (S_end + 1) :=
      calc X_end = (S_end + 1) * (X_end / (S_end + 1)) + X_end % (S_end + 1) := (Nat.div_add_mod _ _).symm
        _ < (S_end + 1) * (X_end / (S_end + 1)) + (S_end + 1) :=
            Nat.add_lt_add_left (Nat.mod_lt X_end (Nat.succ_pos S_end)) _
        _ = (X_end / (S_end + 1) + 1) * (S_end + 1) := by ring
    rw [hqeq]; exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ (Finset.mem_Icc.mp hd).1))
  simpa only [weightedTailSum, saddleTerm, abelTerm, harmonicPartial, one_mul] using hring.2.2 hvan

/-- `#159` Outward `C²`-quintic Wave-Tail smoothstep `w_5(u) = 1 - 10 u³ + 15 u⁴ - 6 u⁵`. -/
def quinticSmoothstep (u : ℝ) : ℝ := 1 - 10 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5

/-- **Exact `#159` `C²`-Quintic Boundary Smoothness & Global Monotonicity Theorem:**
    `w_5(0) = 1`, `w_5(1) = 0`, `w_5'(0) = w_5'(1) = 0`, `w_5''(0) = w_5''(1) = 0`,
    `Antitone quinticSmoothstep` on `ℝ`, and `0 ≤ w_5(u) ≤ 1` on `[0, 1]`. -/
theorem quinticSmoothstep_c2_boundary_and_monotone :
    (quinticSmoothstep 0 = 1 ∧ quinticSmoothstep 1 = 0) ∧
    (∀ u : ℝ, HasDerivAt quinticSmoothstep (-30 * u ^ 2 * (1 - u) ^ 2) u) ∧
    (deriv quinticSmoothstep 0 = 0 ∧ deriv quinticSmoothstep 1 = 0) ∧
    (∀ u : ℝ, HasDerivAt (deriv quinticSmoothstep) (-60 * u * (1 - u) * (1 - 2 * u)) u) ∧
    (deriv (deriv quinticSmoothstep) 0 = 0 ∧ deriv (deriv quinticSmoothstep) 1 = 0) ∧
    Antitone quinticSmoothstep ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ quinticSmoothstep u ∧ quinticSmoothstep u ≤ 1) := by
  have hd1 : ∀ u : ℝ, HasDerivAt quinticSmoothstep (-30 * u ^ 2 * (1 - u) ^ 2) u := fun u => by
    unfold quinticSmoothstep
    convert (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 3 u).const_mul 10)).add
      ((hasDerivAt_pow 4 u).const_mul 15)).sub ((hasDerivAt_pow 5 u).const_mul 6) using 1
    norm_num; ring
  have hd2 : ∀ u : ℝ, HasDerivAt (deriv quinticSmoothstep) (-60 * u * (1 - u) * (1 - 2 * u)) u := fun u => by
    rw [show deriv quinticSmoothstep = fun x : ℝ => -30 * x ^ 2 + 60 * x ^ 3 - 30 * x ^ 4 from
      funext fun x => by rw [(hd1 x).deriv]; ring]
    convert (((hasDerivAt_pow 2 u).const_mul (-30)).add ((hasDerivAt_pow 3 u).const_mul 60)).sub
      ((hasDerivAt_pow 4 u).const_mul 30) using 1
    norm_num; ring
  have hanti : Antitone quinticSmoothstep :=
    antitone_of_deriv_nonpos (fun u => (hd1 u).differentiableAt) fun u => by
      rw [(hd1 u).deriv]; nlinarith [sq_nonneg u, sq_nonneg (1 - u)]
  refine ⟨⟨by unfold quinticSmoothstep; norm_num, by unfold quinticSmoothstep; norm_num⟩, hd1,
    ⟨by rw [(hd1 0).deriv]; norm_num, by rw [(hd1 1).deriv]; norm_num⟩, hd2,
    ⟨by rw [(hd2 0).deriv]; norm_num, by rw [(hd2 1).deriv]; norm_num⟩, hanti, fun u hu0 hu1 => ?_⟩
  have h1m : 0 ≤ 1 - u := by linarith
  refine ⟨by rw [show quinticSmoothstep u = (1 - u) ^ 3 * (1 + 3 * u + 6 * u ^ 2) by
      unfold quinticSmoothstep; ring]; positivity, ?_⟩
  have hge : 0 ≤ 1 - quinticSmoothstep u := by
    rw [show 1 - quinticSmoothstep u = u ^ 3 * (6 * (u - 1) ^ 2 + 3 * (1 - u) + 1) by
      unfold quinticSmoothstep; ring]; positivity
  linarith

-- SECTION 2: EXACT PURE-`ℕ` `X_strict(t) = k * (k + 1)` SHARPNESS IFF (`T5-1`)

/-- **Exact Pure-`ℕ` `X_strict` Horizon Equivalence (`T5-1`):** `k ≤ X / (√X + 1) ↔ k(k + 1) ≤ X`. -/
theorem xStrict_div_succ_sqrt_iff (X k : ℕ) : k ≤ X / (Nat.sqrt X + 1) ↔ k * (k + 1) ≤ X := by
  set s := Nat.sqrt X
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmul : k * (s + 1) ≤ X := (Nat.le_div_iff_mul_le (Nat.succ_pos s)).mp h
    have hks : k < s + 1 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul (Nat.lt_succ_sqrt X))
    exact le_trans (Nat.mul_le_mul_left k (Nat.succ_le_of_lt hks)) hmul
  · have hks : k ≤ s := Nat.le_sqrt.mpr (le_trans (Nat.mul_le_mul_left k (Nat.le_succ k)) h)
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos s)).mpr
    rcases Nat.eq_or_lt_of_le hks with rfl | hlt
    · exact h
    · calc k * (s + 1) = k * s + k := Nat.mul_succ k s
        _ ≤ k * s + s := Nat.add_le_add_left (le_of_lt hlt) (k * s)
        _ = (k + 1) * s := (Nat.succ_mul k s).symm
        _ ≤ s * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hlt)
        _ ≤ X := Nat.sqrt_le X

/-- Exact evaluation and sharpness witness at `X = k * (k + 1)` vs. `X = k * (k + 1) - 1`. -/
theorem xStrict_exact_eval_and_sharpness (k : ℕ) :
    Nat.sqrt (k * (k + 1)) = k ∧ (k * (k + 1)) / (Nat.sqrt (k * (k + 1)) + 1) = k ∧
    (1 ≤ k → (k * (k + 1) - 1) / (Nat.sqrt (k * (k + 1) - 1) + 1) < k) := by
  have hsq : Nat.sqrt (k * (k + 1)) = k :=
    (Nat.eq_sqrt.mpr ⟨Nat.mul_le_mul_left k (Nat.le_succ k),
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (Nat.succ_pos k)⟩).symm
  refine ⟨hsq, by rw [hsq, Nat.mul_div_cancel k (Nat.succ_pos k)], fun hk => Nat.lt_of_not_ge fun hge =>
    Nat.not_lt_of_ge ((xStrict_div_succ_sqrt_iff (k * (k + 1) - 1) k).mp hge)
      (Nat.sub_lt (Nat.mul_pos hk (Nat.succ_pos k)) Nat.zero_lt_one)⟩

/-- Post-saddle horizon lock: `X_strict(t) = k(k + 1)` (`k = ⌈t/(2π)⌉`) forces `q_max(X_strict) ≥ t/(2π)`. -/
theorem xStrict_ceil_real_horizon_lock (t : ℝ) :
    let k := Nat.ceil (t / (2 * Real.pi)); let X := k * (k + 1)
    t / (2 * Real.pi) ≤ ((X / (Nat.sqrt X + 1) : ℕ) : ℝ) := by
  intro k X; rw [(xStrict_exact_eval_and_sharpness k).2.1]; exact Nat.le_ceil _

-- SECTION 3: `#084 ↔ #085` `q²`-FREE LORENTZIAN LAW, `kRootTower` COMB & `O(√X)` BOUND

/-- **Exact `#084 ↔ #085` `q²`-Free Cauchy–Lorentzian Identity (`v3.26`):**
    On `#085`'s `signedHilbert90GridSwitch`, `q²` cancels identically leaving a pure function
    of `r / q`, and stepping `d ↦ d + 1` in a constant-`q` block shifts `r / q ↦ r / q - 1`. -/
theorem signedHilbert90_qSq_free_cauchy_lorentzian {q : ℕ} (hq : 1 ≤ q) (r : ℤ) :
    signedHilbert90GridSwitch (q : ℤ) r = -1 + 2 / (1 + Complex.I * ((r : ℂ) / (q : ℂ))) ∧
    (signedHilbert90GridSwitch (q : ℤ) r).re = -1 + 2 / (1 + ((r : ℝ) / (q : ℝ)) ^ 2) ∧
    (signedHilbert90GridSwitch (q : ℤ) r).im = -(2 * ((r : ℝ) / (q : ℝ))) / (1 + ((r : ℝ) / (q : ℝ)) ^ 2) ∧
    (∀ d r_next X : ℕ, (d : ℤ) * (q : ℤ) + r = (X : ℤ) → (d + 1) * q + r_next = X →
      (r_next : ℝ) / (q : ℝ) = (r : ℝ) / (q : ℝ) - 1) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  set z : ℂ := signedComplexGridEmbed (q : ℤ) r
  have hz_def : z = (q : ℂ) + Complex.I * (r : ℂ) := by dsimp only [z]; unfold signedComplexGridEmbed; simp
  have hz_ne : (q : ℂ) + Complex.I * (r : ℂ) ≠ 0 := fun h0 => by
    have hre := congrArg Complex.re h0
    rw [← hz_def, (signedComplexGridEmbed_re_im (q : ℤ) r).1, Complex.zero_re] at hre
    linarith [show (q : ℝ) = 0 by simpa using hre]
  set u : ℝ := (r : ℝ) / (q : ℝ)
  have huC : (u : ℂ) = (r : ℂ) / (q : ℂ) := by dsimp only [u]; push_cast; rfl
  have h1 : signedHilbert90GridSwitch (q : ℤ) r = -1 + 2 / (1 + Complex.I * ((r : ℂ) / (q : ℂ))) := by
    unfold signedHilbert90GridSwitch; change starRingEnd ℂ z / z = _
    have hconj : starRingEnd ℂ z = (q : ℂ) - Complex.I * (r : ℂ) := by
      rw [hz_def, map_add, map_mul, Complex.conj_I, map_natCast, map_intCast]; ring
    have hsub_u : (1 : ℂ) + Complex.I * (u : ℂ) = ((q : ℂ) + Complex.I * (r : ℂ)) / (q : ℂ) := by
      rw [huC]; field_simp [hqC]
    rw [hconj, hz_def, ← huC, hsub_u]; field_simp [hqC, hz_ne]; ring
  have hns : Complex.normSq ((1 : ℂ) + Complex.I * (u : ℂ)) = 1 + u ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  refine ⟨h1, by rw [h1, ← huC, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.div_re, hns]; simp,
    by rw [h1, ← huC, Complex.add_im, Complex.neg_im, Complex.one_im, Complex.div_im, hns]; simp; ring,
    fun d r_next X hX1 hX2 => ?_⟩
  have hX2Z : ((d : ℤ) + 1) * (q : ℤ) + (r_next : ℤ) = (X : ℤ) := by exact_mod_cast hX2
  have hdiff : (r_next : ℝ) = (r : ℝ) - (q : ℝ) := by exact_mod_cast (show (r_next : ℤ) = r - q by linarith)
  rw [hdiff, sub_div, div_self hqR.ne']

/-- **Exact `#085` `kRootTowerGridLift` Uniform Vertical Comb (`v3.26`):**
    Stepping `r_d` by `-q` keeps `Re(s) = 1 / (2k)` while shifting `Im(s)` by uniform `Δt = -1 / (2k)`,
    and hits the real axis `t = 0` at `X % q` iff `q ∣ X`. -/
theorem kRootTowerGridLift_uniform_vertical_comb {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (∀ r_d r_next : ℕ, r_d = r_next + q →
      (mobiusUnitInversionInv (kRootTowerGridLift k q r_next)).re = 1 / (2 * (k : ℝ)) ∧
      (mobiusUnitInversionInv (kRootTowerGridLift k q r_d)).re = 1 / (2 * (k : ℝ)) ∧
      (mobiusUnitInversionInv (kRootTowerGridLift k q r_next)).im -
        (mobiusUnitInversionInv (kRootTowerGridLift k q r_d)).im = -(1 / (2 * (k : ℝ)))) ∧
    (∀ X : ℕ, (mobiusUnitInversionInv (kRootTowerGridLift k q (X % q))).im = 0 ↔ q ∣ X) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have heval : ∀ r : ℕ, (mobiusUnitInversionInv (kRootTowerGridLift k q r)).re = 1 / (2 * (k : ℝ)) ∧
      (mobiusUnitInversionInv (kRootTowerGridLift k q r)).im = (r : ℝ) / (2 * (k : ℝ) * (q : ℝ)) := fun r => by
    rw [(kRootTowerGridLift_maps_to_evenRoot_line (r_slot := r) hk hq).2,
      show (1 / (2 * (k : ℂ))) = ((1 / (2 * (k : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
      show ((r : ℂ) / (2 * (k : ℂ) * (q : ℂ))) = (((r : ℝ) / (2 * (k : ℝ) * (q : ℝ)) : ℝ) : ℂ) by push_cast; rfl]
    exact ⟨by simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero],
      by simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add]⟩
  refine ⟨fun r_d r_next hstep => ⟨(heval r_next).1, (heval r_d).1, by
      rw [(heval r_next).2, (heval r_d).2, hstep, Nat.cast_add]; field_simp [hkR.ne', hqR.ne']; ring⟩,
    fun X => ?_⟩
  rw [(heval (X % q)).2, div_eq_zero_iff]
  have hden : 2 * (k : ℝ) * (q : ℝ) ≠ 0 := by positivity
  simp only [hden, or_false, Nat.cast_eq_zero, Nat.dvd_iff_mod_eq_zero]

private lemma lorentzian_step_le_half_telescope {r : ℕ} (hr : 1 ≤ r) :
    (2 : ℝ) / (1 + (r : ℝ) ^ 2) ≤ 2 / ((r : ℝ) - 1 / 2) - 2 / ((r : ℝ) + 1 / 2) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rw [show 2 / ((r : ℝ) - 1 / 2) - 2 / ((r : ℝ) + 1 / 2) = 2 / ((r : ℝ) ^ 2 - 1 / 4) by
    rw [div_sub_div _ _ (by linarith : (r : ℝ) - 1 / 2 ≠ 0) (by linarith : (r : ℝ) + 1 / 2 ≠ 0)]
    congr 1 <;> ring]
  exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by linarith)

private lemma lorentzian_tail_sum_le (N : ℕ) :
    ∑ j ∈ Finset.range N, (2 : ℝ) / (1 + ((j + 3 : ℕ) : ℝ) ^ 2) ≤ 4 / 5 - 2 / ((N : ℝ) + 5 / 2) := by
  induction N with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep := lorentzian_step_le_half_telescope (r := m + 3) (Nat.succ_le_succ (Nat.zero_le _))
    rw [show ((m + 3 : ℕ) : ℝ) - 1 / 2 = (m : ℝ) + 5 / 2 by push_cast; ring,
      show ((m + 3 : ℕ) : ℝ) + 1 / 2 = ((m + 1 : ℕ) : ℝ) + 5 / 2 by push_cast; ring] at hstep
    linarith

/-- **Elementary Universal Cauchy–Lorentzian Partial-Sum Ceiling (`< 21 / 5 < 5`):**
    For EVERY `M : ℕ`, `∑_{r=0}^{M-1} 2 / (1 + r²) < 21 / 5` (matching `1 + π coth π ≈ 4.1533`). -/
theorem lorentzian_zone1_sum_lt_twentyOne_fifths (M : ℕ) :
    ∑ r ∈ Finset.range M, (2 : ℝ) / (1 + (r : ℝ) ^ 2) < 21 / 5 := by
  match M with
  | 0 => norm_num
  | 1 => rw [Finset.sum_range_one]; norm_num
  | 2 => rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  | N + 3 =>
    have hsplit : ∑ r ∈ Finset.range (N + 3), (2 : ℝ) / (1 + (r : ℝ) ^ 2) =
        (∑ r ∈ Finset.range 3, (2 : ℝ) / (1 + (r : ℝ) ^ 2)) +
          ∑ j ∈ Finset.range N, (2 : ℝ) / (1 + ((j + 3 : ℕ) : ℝ) ^ 2) := by
      rw [add_comm N 3, Finset.sum_range_add]
      exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [add_comm 3 j])
    have hhead : ∑ r ∈ Finset.range 3, (2 : ℝ) / (1 + (r : ℝ) ^ 2) = 17 / 5 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    have hpos : (0 : ℝ) < 2 / ((N : ℝ) + 5 / 2) := by positivity
    linarith [lorentzian_tail_sum_le N]

private lemma lorentzian_sub_image_sum_lt (B : Finset ℕ) (M : ℕ) (hM : ∀ d ∈ B, d ≤ M) :
    ∑ d ∈ B, (2 : ℝ) / (1 + ((M - d : ℕ) : ℝ) ^ 2) < 21 / 5 := by
  have hinj : Set.InjOn (fun d : ℕ => M - d) (B : Set ℕ) := fun a ha b hb hab => by
    have h1 := Nat.sub_add_cancel (hM a (Finset.mem_coe.mp ha))
    have h2 := Nat.sub_add_cancel (hM b (Finset.mem_coe.mp hb))
    dsimp only at hab; linarith
  have hsub : B.image (fun d => M - d) ⊆ Finset.range (M + 1) := fun r hr => by
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le M d))
  calc ∑ d ∈ B, (2 : ℝ) / (1 + ((M - d : ℕ) : ℝ) ^ 2)
      = ∑ r ∈ B.image (fun d => M - d), (2 : ℝ) / (1 + (r : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun r : ℕ => (2 : ℝ) / (1 + (r : ℝ) ^ 2)) hinj).symm
    _ ≤ ∑ r ∈ Finset.range (M + 1), (2 : ℝ) / (1 + (r : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ < 21 / 5 := lorentzian_zone1_sum_lt_twentyOne_fifths (M + 1)

/-- Exact `#085` Zone-1 `O(1)` bound `|P90_z1| < 21 / 5 < 5` for every `X` and `|μ_w d| ≤ 1`,
    paired with the reference floor `414 / 100 < 1 + π * coth π`. -/
theorem p90_zone1_abs_lt_twentyOne_fifths {μ_w : ℕ → ℝ} (hμ : ∀ d, |μ_w d| ≤ 1) (X : ℕ) :
    let lo1 := max (Nat.sqrt X) (X / 2) + 1
    |∑ d ∈ Finset.Icc lo1 X, μ_w d * (2 / (1 + ((X - d : ℕ) : ℝ) ^ 2))| < 21 / 5 ∧
    (414 / 100 : ℝ) < 1 + Real.pi * (Real.cosh Real.pi / Real.sinh Real.pi) := by
  intro lo1; refine ⟨?_, ?_⟩
  · have htri : |∑ d ∈ Finset.Icc lo1 X, μ_w d * (2 / (1 + ((X - d : ℕ) : ℝ) ^ 2))| ≤
        ∑ d ∈ Finset.Icc lo1 X, (2 : ℝ) / (1 + ((X - d : ℕ) : ℝ) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      have hpos : (0 : ℝ) < 2 / (1 + ((X - d : ℕ) : ℝ) ^ 2) := by positivity
      rw [abs_mul, abs_of_pos hpos]; simpa only [one_mul] using mul_le_mul_of_nonneg_right (hμ d) hpos.le
    exact lt_of_le_of_lt htri (lorentzian_sub_image_sum_lt _ X fun d hd => (Finset.mem_Icc.mp hd).2)
  · have hgt1 : 1 < Real.cosh Real.pi / Real.sinh Real.pi := by
      rw [one_lt_div (Real.sinh_pos_iff.mpr Real.pi_pos), Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-Real.pi)]
    nlinarith [Real.pi_gt_d4]

/-- `#085` Mertens / weighted sum `M_PX(X) = ∑_{d=1}^X μ_w(d)`. -/
def mSumX (μ_w : ℕ → ℝ) (X : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 X, μ_w d
/-- `#085` Hilbert-90 real-part sum `H90_Re(X) = ∑_{d=1}^X μ_w(d) * Re(h₉₀(⌊X/d⌋, X % d))`. -/
noncomputable def h90ReSumX (μ_w : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 X, μ_w d * (hilbert90GridUnit (X / d) (X % d)).re
/-- `#085` Cauchy–Lorentzian pivot `P_90(X) = ∑_{d=1}^X μ_w(d) * (2 q_d² / (q_d² + r_d²))`. -/
noncomputable def p90PivotX (μ_w : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 X, μ_w d * (2 * ((X / d : ℕ) : ℝ) ^ 2 / (((X / d : ℕ) : ℝ) ^ 2 + ((X % d : ℕ) : ℝ) ^ 2))

/-- **Unconditional `#084 ↔ #085` `O(√X)` Compression Theorem:**
    Exact identity `M_PX(X) + H90_Re(X) = P_90(X)` and unconditional `|P_90(X)| ≤ (31 / 5) * √X`. -/
theorem p90_unconditional_sqrt_compression_bound {μ_w : ℕ → ℝ} (hμ : ∀ d, |μ_w d| ≤ 1) (X : ℕ) :
    mSumX μ_w X + h90ReSumX μ_w X = p90PivotX μ_w X ∧ |p90PivotX μ_w X| ≤ (31 / 5 : ℝ) * Real.sqrt (X : ℝ) := by
  have hid : mSumX μ_w X + h90ReSumX μ_w X = p90PivotX μ_w X := by
    unfold mSumX h90ReSumX p90PivotX; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hq1 : 1 ≤ X / d := Nat.div_pos (Finset.mem_Icc.mp hd).2 (Finset.mem_Icc.mp hd).1
    have hqR : (0 : ℝ) < ((X / d : ℕ) : ℝ) := by exact_mod_cast hq1
    rw [(hilbert90GridUnit_normSq_and_secant_re_im (r_slot := X % d) hq1).2.1]
    field_simp [show ((X / d : ℕ) : ℝ) ^ 2 + ((X % d : ℕ) : ℝ) ^ 2 ≠ 0 by positivity]; ring
  refine ⟨hid, ?_⟩
  set S := Nat.sqrt X; set q_max := X / (S + 1)
  have hSX : S ≤ X := Nat.sqrt_le_self X
  have hqmax_le_S : q_max ≤ S :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos S)).mpr (Nat.lt_succ_sqrt X))
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 S ∪ Finset.Icc (S + 1) X := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ => (le_or_gt d S).elim (fun h => Or.inl ⟨h1, h⟩) (fun h => Or.inr ⟨h, h2⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, h2.trans hSX⟩)
        (fun ⟨h1, h2⟩ => ⟨le_trans (Nat.succ_le_succ (Nat.zero_le S)) h1, h2⟩)⟩
  have hdisj : Disjoint (Finset.Icc 1 S) (Finset.Icc (S + 1) X) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => Nat.not_lt_of_ge (Finset.mem_Icc.mp h1).2 (Finset.mem_Icc.mp h2).1
  let lor : ℕ → ℝ := fun d => 2 * ((X / d : ℕ) : ℝ) ^ 2 / (((X / d : ℕ) : ℝ) ^ 2 + ((X % d : ℕ) : ℝ) ^ 2)
  have hlor_nn : ∀ d, 0 ≤ lor d := fun d => by dsimp only [lor]; positivity
  have htri : |p90PivotX μ_w X| ≤ ∑ d ∈ Finset.Icc 1 X, lor d := by
    unfold p90PivotX
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    rw [abs_mul, abs_of_nonneg (hlor_nn d)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hμ d) (hlor_nn d)
  have hz3 : ∑ d ∈ Finset.Icc 1 S, lor d ≤ 2 * (S : ℝ) := by
    refine (Finset.sum_le_sum fun d hd => ?_).trans (le_of_eq (by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]))
    have hqR : (0 : ℝ) < ((X / d : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos ((Finset.mem_Icc.mp hd).2.trans hSX) (Finset.mem_Icc.mp hd).1
    dsimp only [lor]; rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg ((X % d : ℕ) : ℝ)]
  have hmaps : ∀ d ∈ Finset.Icc (S + 1) X, X / d ∈ Finset.Icc 1 q_max := fun d hd =>
    Finset.mem_Icc.mpr ⟨Nat.div_pos (Finset.mem_Icc.mp hd).2 (lt_of_lt_of_le (Nat.succ_pos S) (Finset.mem_Icc.mp hd).1),
      (Nat.le_div_iff_mul_le (Nat.succ_pos S)).mpr
        (le_trans (Nat.mul_le_mul_left (X / d) (Finset.mem_Icc.mp hd).1) (by rw [mul_comm]; exact Nat.mul_div_le X d))⟩
  have hblock : ∀ q ∈ Finset.Icc 1 q_max,
      ∑ d ∈ (Finset.Icc (S + 1) X).filter (fun d => X / d = q), lor d ≤ 21 / 5 := fun q hq => by
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    set B := (Finset.Icc (S + 1) X).filter (fun d => X / d = q)
    have hd_le_div : ∀ d ∈ B, d ≤ X / q := fun d hd =>
      (Nat.le_div_iff_mul_le hq1).mpr (by rw [← (Finset.mem_filter.mp hd).2]; exact Nat.mul_div_le X d)
    refine (Finset.sum_le_sum fun d hd => ?_).trans (lorentzian_sub_image_sum_lt B (X / q) hd_le_div).le
    have hqeq : X / d = q := (Finset.mem_filter.mp hd).2
    have hdm : d * q + X % d = X := by rw [← hqeq]; exact Nat.div_add_mod X d
    have hsub : q * (X / q - d) + d * q = q * (X / q) := by
      rw [mul_comm d q, ← Nat.mul_add, Nat.sub_add_cancel (hd_le_div d hd)]
    have hr_geR : (q : ℝ) * ((X / q - d : ℕ) : ℝ) ≤ ((X % d : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_of_add_le_add_right (b := d * q) (by rw [hsub, add_comm (X % d), hdm]; exact Nat.mul_div_le X q)
    have hr_nn : 0 ≤ (q : ℝ) * ((X / q - d : ℕ) : ℝ) := by positivity
    have hden_le : (q : ℝ) ^ 2 * (1 + ((X / q - d : ℕ) : ℝ) ^ 2) ≤ (q : ℝ) ^ 2 + ((X % d : ℕ) : ℝ) ^ 2 := by
      linarith [pow_le_pow_left₀ hr_nn hr_geR 2,
        show ((q : ℝ) * ((X / q - d : ℕ) : ℝ)) ^ 2 = (q : ℝ) ^ 2 * ((X / q - d : ℕ) : ℝ) ^ 2 by ring]
    dsimp only [lor]; rw [hqeq]
    calc 2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + ((X % d : ℕ) : ℝ) ^ 2)
        ≤ 2 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 * (1 + ((X / q - d : ℕ) : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
      _ = 2 / (1 + ((X / q - d : ℕ) : ℝ) ^ 2) := by
          field_simp [hqR.ne', show (1 : ℝ) + ((X / q - d : ℕ) : ℝ) ^ 2 ≠ 0 by positivity]
  have hz12 : ∑ d ∈ Finset.Icc (S + 1) X, lor d ≤ (21 / 5 : ℝ) * (S : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps lor]
    calc ∑ q ∈ Finset.Icc 1 q_max, ∑ d ∈ Finset.Icc (S + 1) X with X / d = q, lor d
        ≤ ∑ _ ∈ Finset.Icc 1 q_max, (21 / 5 : ℝ) := Finset.sum_le_sum hblock
      _ = (q_max : ℝ) * (21 / 5 : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (S : ℝ) * (21 / 5 : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hqmax_le_S) (by norm_num)
      _ = (21 / 5 : ℝ) * (S : ℝ) := mul_comm _ _
  have hS_le_sqrt : (S : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg S)]
    exact Real.sqrt_le_sqrt (by simpa [sq, Nat.cast_mul] using (show ((S * S : ℕ) : ℝ) ≤ (X : ℝ) by exact_mod_cast Nat.sqrt_le X))
  have htot : ∑ d ∈ Finset.Icc 1 X, lor d ≤ (31 / 5 : ℝ) * (S : ℝ) := by
    rw [hsplit, Finset.sum_union hdisj]; linarith
  exact htri.trans (htot.trans (mul_le_mul_of_nonneg_left hS_le_sqrt (by norm_num)))

-- SECTION 4: `#148` QUARTER-TURN RECIPROCAL, `#023` `D*T²` & `!0` ABEL–MERTENS

/-- **Exact `#148` Quarter-Turn & `#023` `D * T²` Local Euler-Factor Identities (`‖z‖ < 1`).** -/
theorem quarterTurn_local_and_dt2_factor_identities {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - Complex.I * z)⁻¹ * (1 + Complex.I * z)⁻¹ = (1 + z ^ 2)⁻¹ ∧
    (1 + z ^ 2)⁻¹ = (1 - z ^ 2) / (1 - z ^ 4) ∧
    (1 + z ^ 2)⁻¹ * ((1 - z ^ 2)⁻¹ / (1 - z ^ 4)⁻¹) = 1 ∧ (1 - z)⁻¹ = (1 + z) / (1 - z ^ 2) := by
  have hz2_lt : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  have hz4_lt : ‖z ^ 4‖ < 1 := by rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, norm_pow]; nlinarith [norm_nonneg (z ^ 2)]
  have h1mz := one_sub_ne_zero_of_norm_lt_one hz
  have h1mz2 := one_sub_ne_zero_of_norm_lt_one hz2_lt
  have h1mz4 := one_sub_ne_zero_of_norm_lt_one hz4_lt
  have h1pz2 : 1 + z ^ 2 ≠ 0 := by
    simpa [sub_neg_eq_add] using one_sub_ne_zero_of_norm_lt_one (z := -(z ^ 2)) (by rwa [norm_neg])
  have hprodI : (1 + Complex.I * z) * (1 - Complex.I * z) = 1 + z ^ 2 := by
    linear_combination -(z ^ 2) * Complex.I_sq
  refine ⟨by rw [← mul_inv_rev, hprodI], by rw [inv_eq_one_div, div_eq_div_iff h1pz2 h1mz4]; ring,
    by have hfac : (1 + z ^ 2) * (1 - z ^ 2) = 1 - z ^ 4 := by ring
       rw [div_inv_eq_mul, ← mul_assoc, ← mul_inv_rev, mul_comm (1 - z ^ 2), hfac, inv_mul_cancel₀ h1mz4],
    by rw [inv_eq_one_div, div_eq_div_iff h1mz h1mz2]; ring⟩

/-- Finite `#148` Quarter-Turn paired product `P_QT,S(s) = Z_{i^Ω,S}(s) * Z_{(-i)^Ω,S}(s)`. -/
noncomputable def qtEulerPair (S : Finset ℕ) (s : ℂ) : ℂ :=
  (∏ p ∈ S, (1 - Complex.I * (p : ℂ) ^ (-s))⁻¹) * (∏ p ∈ S, (1 + Complex.I * (p : ℂ) ^ (-s))⁻¹)
/-- Finite `#023` PrimeEX ratio Euler product `R_PX,S(s) = ζ_S(s) / ζ_S(2s)`. -/
noncomputable def pxRatioEuler (S : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ S, ((1 - (p : ℂ) ^ (-s))⁻¹ / (1 - (p : ℂ) ^ (-(2 * s)))⁻¹)

/-- **Exact `#148` Quarter-Turn Reciprocal & `#023` `D * T²` Finite-Euler-Product Theorem:**
    `P_QT,S(s) = ζ_S(4s) / ζ_S(2s)`, `P_QT,S(s / 2) * R_PX,S(s) = 1`, and `#023` `D * T²` split. -/
theorem quarterTurn_finite_euler_reciprocal_lock (S : Finset ℕ)
    (hS : ∀ p ∈ S, 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    qtEulerPair S s = ∏ p ∈ S, ((1 - (p : ℂ) ^ (-(2 * s))) / (1 - (p : ℂ) ^ (-(4 * s)))) ∧
    qtEulerPair S (s / 2) * pxRatioEuler S s = 1 ∧
    (∏ p ∈ S, (1 - (p : ℂ) ^ (-s))⁻¹) =
      (∏ p ∈ S, (1 + (p : ℂ) ^ (-s))) * (∏ p ∈ S, (1 - (p : ℂ) ^ (-(2 * s)))⁻¹) := by
  have hp0 : ∀ p ∈ S, (p : ℂ) ≠ 0 := fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two (hS p hp)))
  have hcpow2 : ∀ p ∈ S, ∀ w : ℂ, ((p : ℂ) ^ (-w)) ^ 2 = (p : ℂ) ^ (-(2 * w)) := fun p hp w => by
    rw [sq, ← Complex.cpow_add _ _ (hp0 p hp)]; congr 1; ring
  have hcpow4 : ∀ p ∈ S, ∀ w : ℂ, ((p : ℂ) ^ (-w)) ^ 4 = (p : ℂ) ^ (-(4 * w)) := fun p hp w => by
    rw [show ((p : ℂ) ^ (-w)) ^ 4 = (((p : ℂ) ^ (-w)) ^ 2) ^ 2 by ring, hcpow2 p hp w, sq,
      ← Complex.cpow_add _ _ (hp0 p hp)]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold qtEulerPair; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hloc := quarterTurn_local_and_dt2_factor_identities
      (norm_nat_cpow_neg_lt_one_of_re_pos (lt_of_lt_of_le one_lt_two (hS p hp)) hs)
    rw [hloc.1, hloc.2.1, hcpow2 p hp s, hcpow4 p hp s]
  · unfold qtEulerPair pxRatioEuler; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hs2 : 0 < (s / 2).re := by
      rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; linarith
    refine (Finset.prod_congr rfl fun p hp => ?_).trans Finset.prod_const_one
    have hloc := quarterTurn_local_and_dt2_factor_identities
      (norm_nat_cpow_neg_lt_one_of_re_pos (lt_of_lt_of_le one_lt_two (hS p hp)) hs2)
    rw [hloc.1, show (p : ℂ) ^ (-s) = ((p : ℂ) ^ (-(s / 2))) ^ 2 by rw [hcpow2 p hp (s / 2), show 2 * (s / 2) = s by ring],
      show (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-(s / 2))) ^ 4 by rw [hcpow4 p hp (s / 2), show 4 * (s / 2) = 2 * s by ring]]
    exact hloc.2.2.1
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(quarterTurn_local_and_dt2_factor_identities
      (norm_nat_cpow_neg_lt_one_of_re_pos (lt_of_lt_of_le one_lt_two (hS p hp)) hs)).2.2.2,
      hcpow2 p hp s, div_eq_mul_inv]

/-- **Exact `#084` Möbius Hyperbola Conservation (`∑_{d=1}^X μ(d) * ⌊X / d⌋ = 1`):**
    Pure-`ℤ` Dirichlet hyperbola identity valid for every `X ≥ 1`. -/
theorem moebius_hyperbola_sum_eq_one {X : ℕ} (hX : 1 ≤ X) :
    ∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℤ) * ((X / d : ℕ) : ℤ) = 1 := by
  let S_dk : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 X).sigma (fun d => Finset.Icc 1 (X / d))
  let S_nd : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 X).sigma (fun n => n.divisors)
  have h1 : ∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℤ) * ((X / d : ℕ) : ℤ) =
      ∑ x ∈ S_dk, (ArithmeticFunction.moebius x.1 : ℤ) := by
    dsimp only [S_dk]; rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => by dsimp only; rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hbij : ∑ x ∈ S_dk, (ArithmeticFunction.moebius x.1 : ℤ) = ∑ y ∈ S_nd, (ArithmeticFunction.moebius y.2 : ℤ) := by
    refine Finset.sum_bij (fun x _ => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx; rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
      have hpos : 1 ≤ x.1 * x.2 := Nat.mul_pos hx.1.1 hx.2.1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (Nat.mul_le_mul_left x.1 hx.2.2).trans (Nat.mul_div_le X x.1)⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_right x.1 x.2, Nat.ne_of_gt hpos⟩⟩
    · intro x hx y _ heq; rw [Finset.mem_sigma, Finset.mem_Icc] at hx
      have hd_eq : x.1 = y.1 := congrArg Sigma.snd heq
      have hmul_eq : x.1 * x.2 = y.1 * y.2 := congrArg Sigma.fst heq
      rw [hd_eq] at hmul_eq
      have hk_eq : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left (hd_eq ▸ hx.1.1) hmul_eq
      rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
      dsimp only at hd_eq hk_eq; subst hd_eq; subst hk_eq; rfl
    · intro y hy; rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy
      obtain ⟨⟨hn1, hnX⟩, ⟨hdvd, _⟩⟩ := hy
      have hd_pos : 0 < y.2 := Nat.pos_of_dvd_of_pos hdvd hn1
      have hd_le_n : y.2 ≤ y.1 := Nat.le_of_dvd hn1 hdvd
      refine ⟨⟨y.2, y.1 / y.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le_n.trans hnX⟩,
        Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le_n hd_pos, Nat.div_le_div_right hnX⟩⟩, ?_⟩
      rcases y with ⟨n, d⟩; dsimp only at hdvd ⊢; rw [Nat.mul_div_cancel' hdvd]
  have h2 : ∑ y ∈ S_nd, (ArithmeticFunction.moebius y.2 : ℤ) = ∑ n ∈ Finset.Icc 1 X, (if n = 1 then (1 : ℤ) else 0) := by
    dsimp only [S_nd]; rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  rw [h1, hbij, h2, Finset.sum_ite_eq']; simp only [Finset.mem_Icc.mpr ⟨le_rfl, hX⟩, ↓reduceIte]

/-- **Exact `!0` Abel–Mertens Leading-Jump Cancellation Identity (`v3.26`–`v3.27`):**
    For any `μ_w`, `∑ μ_w(d)(1 - (X % d)/d) = M(X) + ∑ μ_w(d)⌊X/d⌋ - X m(X)`, collapsing for Möbius
    via `#084` hyperbola conservation to `μ_omc(X) = M_PX(X) + 1 - X * m_PX(X)`. -/
theorem bangZero_abel_mertens_cancellation (X : ℕ) :
    (∀ μ_w : ℕ → ℝ,
      ∑ d ∈ Finset.Icc 1 X, μ_w d * (1 - ((X % d : ℕ) : ℝ) / (d : ℝ)) =
        (∑ d ∈ Finset.Icc 1 X, μ_w d) + (∑ d ∈ Finset.Icc 1 X, μ_w d * ((X / d : ℕ) : ℝ)) -
          (X : ℝ) * (∑ d ∈ Finset.Icc 1 X, μ_w d / (d : ℝ))) ∧
    (1 ≤ X →
      ∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℝ) * (1 - ((X % d : ℕ) : ℝ) / (d : ℝ)) =
        (∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℝ)) + 1 -
          (X : ℝ) * (∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))) := by
  have hgen : ∀ μ_w : ℕ → ℝ,
      ∑ d ∈ Finset.Icc 1 X, μ_w d * (1 - ((X % d : ℕ) : ℝ) / (d : ℝ)) =
        (∑ d ∈ Finset.Icc 1 X, μ_w d) + (∑ d ∈ Finset.Icc 1 X, μ_w d * ((X / d : ℕ) : ℝ)) -
          (X : ℝ) * (∑ d ∈ Finset.Icc 1 X, μ_w d / (d : ℝ)) := fun μ_w => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    have hdm : ((d : ℝ) * ((X / d : ℕ) : ℝ)) + ((X % d : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast Nat.div_add_mod X d
    rw [show ((X % d : ℕ) : ℝ) = (X : ℝ) - (d : ℝ) * ((X / d : ℕ) : ℝ) by linarith]; field_simp [hdR.ne']; ring
  refine ⟨hgen, fun hX => ?_⟩
  have hhyp : ∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℝ) * ((X / d : ℕ) : ℝ) = 1 := by
    have hcast : ((∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℤ) * ((X / d : ℕ) : ℤ) : ℤ) : ℝ) = 1 := by
      rw [moebius_hyperbola_sum_eq_one hX]; norm_num
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcast
  rw [hgen, hhyp]

/-- **`#085` Post-Horizon Euler-Ball Nonvanishing Weld:**
    Ties any weighted Dirichlet approximant `Z` to `ζ ≠ 0` via `‖Z * ζ - 1‖ < 1` or `Re(Z * ζ) > 0`,
    paired with `dirichletL_ne_zero_of_eulerTail_unitBall`. -/
theorem eulerBall_re_pos_nonvanishing_weld :
    (∀ Z ζ : ℂ, ‖Z * ζ - 1‖ < 1 → 0 < (Z * ζ).re ∧ ζ ≠ 0) ∧
    (∀ Z ζ : ℂ, 0 < (Z * ζ).re → ζ ≠ 0) ∧
    (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℕ) {s : ℂ},
      0 < s.re → ‖dirichletEulerTail χ B s - 1‖ < 1 →
        0 < (dirichletEulerTail χ B s).re ∧ DirichletCharacter.LFunction χ s ≠ 0) := by
  have hre_ne : ∀ Z ζ : ℂ, 0 < (Z * ζ).re → ζ ≠ 0 := fun _ _ hre h0 => by
    rw [h0, mul_zero, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  refine ⟨fun Z ζ hball => ?_, hre_ne, fun {_} _ χ B {_} hs hb => dirichletL_ne_zero_of_eulerTail_unitBall χ B hs hb⟩
  have habs : |(Z * ζ - 1).re| < 1 := (Complex.abs_re_le_norm (Z * ζ - 1)).trans_lt hball
  rw [Complex.sub_re, Complex.one_re] at habs
  have hre : 0 < (Z * ζ).re := by linarith [(abs_lt.mp habs).1]
  exact ⟨hre, hre_ne Z ζ hre⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.DirectRHUnifiedAbelSaddleRingAndQuarterTurnBridge
