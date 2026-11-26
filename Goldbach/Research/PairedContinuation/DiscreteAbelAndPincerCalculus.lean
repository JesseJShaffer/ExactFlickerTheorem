import Topologies.EuclideanFractionSignatures
import Goldbach.Research.PairedContinuation.BitmapShearCompulsoryCrossingCredit
import Goldbach.Research.PairedContinuation.CompressedAnchorsAndReciprocityArchiveImport

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus

open scoped BigOperators
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
  (RationalPincer pincerWidthQ eulerTailPincer ef25_factorial_tail_pincer)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BitmapShearCompulsoryCrossingCredit
  (strikeMult pairCrossingSum bs2_symmetric_rcap_pairwise_witness_floor)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CompressedAnchorsAndReciprocityArchiveImport
  (lcmAnchor f0342_lcmAnchor_no_jump_of_coprime_split)

/-!
# Tier 1 + Tier 2 Pure-Discrete Constructive Calculus (`ℕ / ℤ / ℚ`, `LAW-4` Clean)

Builds practical constructive calculus directly on top of canonical `#150`
(`Topologies.EuclideanFractionSignatures.RationalPincer`) with strictly discrete
`ℕ / ℤ / ℚ` imports, zero forbidden tactics, and zero kernel overrides (`LAW-4` & `LAW-5` clean):

1. **Tier 1 — Discrete & Abel Calculus (`ℕ / ℤ / ℚ`):**
   - `fwdDiff`, `secondDiff`, `partialSum`, discrete FTC (`sum_range_fwdDiff`, `sum_Ico_fwdDiff`).
   - Exact finite Abel summation by parts (`abel_summation_by_parts_Z`,
     `abel_summation_by_parts_Q`) + monotone lower/upper partial-sum envelopes.
   - Discrete convexity (`secondDiff ≥ 0`) & exact rational discrete trapezoidal / curvature
     remainder identities (discrete Euler–Maclaurin).
2. **Tier 2 — `RationalPincer` Closed Algebra, `pincerRebracket P` & Pure-`ℚ` MVT:**
   - Exact endpoints (`pincerLoQ`, `pincerHiQ`), containment (`memPincerQ`), `pincerWidthQ_eq_sub`.
   - Closed computable `ℤ/ℕ` algebra (`pincerPoint`, `pincerAdd`, `pincerNeg`, `pincerSub`,
     `pincerMul`, `pincerInvPos`, `pincerDivPos`, `pincerNonnegSq`) with containment soundness.
   - Fixed-scale outward rebracketing `pincerRebracket P hP I` (`width ≤ width(I) + 2 / P`).
   - Pure-`ℚ` slope-enclosure Mean Value Theorem (`HasSlopePincer`).
3. **Elementary Pure-`ℚ` Pincers & Number-Theory Payoffs:**
   - `artanh(1/3)` `ln 2` pincer `[6931/10000, 6932/10000]` & `R027` margin `1/2 < 1 - x^2`.
   - `exp(1)` partial-sum enclosure wired directly to `#150`'s `eulerTailPincer` (`ef25`).
   - Quadratic-contraction Heron/Newton `√a` pincer (`sqrtNewtonStep_quadratic_contraction`).
   - Conductor-weighted `H6`/`BS-3` Abel floor & `lcmAnchor` (`ψ(B)`) Chebyshev Abel envelope.
-/

-- ============================================================================
-- Section 1: Tier 1 — Discrete & Abel Calculus (`ℕ / ℤ / ℚ`)
-- ============================================================================

/-- Forward difference `Δ f(k) = f(k + 1) - f(k)`. -/
def fwdDiff {α : Type*} [Sub α] (f : ℕ → α) (k : ℕ) : α := f (k + 1) - f k

/-- Second forward difference `Δ² f(k) = Δ(Δ f)(k) = f(k + 2) - 2 f(k + 1) + f(k)`. -/
def secondDiff {α : Type*} [Sub α] (f : ℕ → α) (k : ℕ) : α := fwdDiff (fwdDiff f) k

/-- Cumulative prefix sum `A(n) = ∑_{j < n} a(j)`. -/
def partialSum {α : Type*} [AddCommMonoid α] (a : ℕ → α) (n : ℕ) : α :=
  ∑ j ∈ Finset.range n, a j

theorem partialSum_zero {α : Type*} [AddCommMonoid α] (a : ℕ → α) : partialSum a 0 = 0 := by
  simp [partialSum]

theorem partialSum_succ {α : Type*} [AddCommMonoid α] (a : ℕ → α) (n : ℕ) :
    partialSum a (n + 1) = partialSum a n + a n := by
  simp [partialSum, Finset.sum_range_succ]

/-- **Discrete Fundamental Theorem of Calculus on `[0, n)` (`ℤ` and `ℚ`).** -/
theorem sum_range_fwdDiff_Z (f : ℕ → ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range n, fwdDiff f k) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; unfold fwdDiff; ring

theorem sum_range_fwdDiff_Q (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, fwdDiff f k) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; unfold fwdDiff; ring

/-- **Discrete Fundamental Theorem of Calculus on `[a, b)` (`a ≤ b`, pure `ℚ`).** -/
theorem sum_Ico_fwdDiff_Q (f : ℕ → ℚ) {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Finset.Ico a b, fwdDiff f k) = f b - f a := by
  have hsplit : (∑ k ∈ Finset.range a, fwdDiff f k) + (∑ k ∈ Finset.Ico a b, fwdDiff f k) =
      ∑ k ∈ Finset.range b, fwdDiff f k := by
    have hu : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; lia
    have hd : Disjoint (Finset.range a) (Finset.Ico a b) :=
      Finset.disjoint_left.mpr fun k h1 h2 => by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; lia
    rw [← Finset.sum_union hd, hu]
  rw [sum_range_fwdDiff_Q, sum_range_fwdDiff_Q] at hsplit
  linarith

/-- **Exact Finite Abel Summation by Parts (`ℤ`):**
    `∑_{k < n} a(k) b(k) = A(n) b(n) - ∑_{k < n} A(k + 1) Δb(k)`. -/
theorem abel_summation_by_parts_Z (a b : ℕ → ℤ) (n : ℕ) :
    (∑ k ∈ Finset.range n, a k * b k) =
      partialSum a n * b n - ∑ k ∈ Finset.range n, partialSum a (k + 1) * fwdDiff b k := by
  induction n with
  | zero => simp [partialSum]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, partialSum_succ]
    unfold fwdDiff; ring

/-- **Exact Finite Abel Summation by Parts (`ℚ`):**
    `∑_{k < n} a(k) b(k) = A(n) b(n) - ∑_{k < n} A(k + 1) Δb(k)`. -/
theorem abel_summation_by_parts_Q (a b : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.range n, a k * b k) =
      partialSum a n * b n - ∑ k ∈ Finset.range n, partialSum a (k + 1) * fwdDiff b k := by
  induction n with
  | zero => simp [partialSum]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, partialSum_succ]
    unfold fwdDiff; ring

/-- **Monotone Abel Lower Envelope (`ℚ`):**
    If `b` is nonincreasing on `[0, n]` with `0 ≤ b n` and `L(k) ≤ A(k)` for all `k ≤ n`,
    then `L(n) b(n) - ∑_{k < n} L(k + 1) Δb(k) ≤ ∑_{k < n} a(k) b(k)`. -/
theorem abel_sum_ge_of_partialSum_lower_Q (a b L : ℕ → ℚ) (n : ℕ)
    (hb_anti : ∀ k < n, b (k + 1) ≤ b k) (hbn_nn : 0 ≤ b n)
    (hL : ∀ k ≤ n, L k ≤ partialSum a k) :
    L n * b n - (∑ k ∈ Finset.range n, L (k + 1) * fwdDiff b k) ≤
      ∑ k ∈ Finset.range n, a k * b k := by
  rw [abel_summation_by_parts_Q a b n]
  have hsum_le : (∑ k ∈ Finset.range n, partialSum a (k + 1) * fwdDiff b k) ≤
      ∑ k ∈ Finset.range n, L (k + 1) * fwdDiff b k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hdiff_np : fwdDiff b k ≤ 0 := by unfold fwdDiff; linarith [hb_anti k hk_lt]
    have hLk : L (k + 1) ≤ partialSum a (k + 1) := hL (k + 1) hk_lt
    nlinarith
  have htop : L n * b n ≤ partialSum a n * b n := mul_le_mul_of_nonneg_right (hL n (le_refl _)) hbn_nn
  linarith

/-- **Monotone Abel Upper Envelope (`ℚ`):**
    Dual upper bound whenever `A(k) ≤ U(k)` for all `k ≤ n`. -/
theorem abel_sum_le_of_partialSum_upper_Q (a b U : ℕ → ℚ) (n : ℕ)
    (hb_anti : ∀ k < n, b (k + 1) ≤ b k) (hbn_nn : 0 ≤ b n)
    (hU : ∀ k ≤ n, partialSum a k ≤ U k) :
    (∑ k ∈ Finset.range n, a k * b k) ≤
      U n * b n - ∑ k ∈ Finset.range n, U (k + 1) * fwdDiff b k := by
  rw [abel_summation_by_parts_Q a b n]
  have hsum_ge : (∑ k ∈ Finset.range n, U (k + 1) * fwdDiff b k) ≤
      ∑ k ∈ Finset.range n, partialSum a (k + 1) * fwdDiff b k := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hdiff_np : fwdDiff b k ≤ 0 := by unfold fwdDiff; linarith [hb_anti k hk_lt]
    have hUk : partialSum a (k + 1) ≤ U (k + 1) := hU (k + 1) hk_lt
    nlinarith
  have htop : partialSum a n * b n ≤ U n * b n := mul_le_mul_of_nonneg_right (hU n (le_refl _)) hbn_nn
  linarith

/-- **Discrete Convexity (`Δ² f ≥ 0`):**
    Nonnegative second differences imply monotone forward differences, midpoint convexity,
    and exact secant bounds across any interval `[a, b]`. -/
theorem discrete_convexity_Q (f : ℕ → ℚ) (hconv : ∀ k : ℕ, 0 ≤ secondDiff f k) :
    Monotone (fwdDiff f) ∧
    (∀ k : ℕ, 2 * f (k + 1) ≤ f k + f (k + 2)) ∧
    (∀ a b : ℕ, a < b →
      ((b - a : ℕ) : ℚ) * fwdDiff f a ≤ f b - f a ∧
      f b - f a ≤ ((b - a : ℕ) : ℚ) * fwdDiff f (b - 1)) := by
  have hstep : ∀ k : ℕ, fwdDiff f k ≤ fwdDiff f (k + 1) := fun k => by
    have h := hconv k; unfold secondDiff fwdDiff at h; unfold fwdDiff; linarith
  have hmono : Monotone (fwdDiff f) := monotone_nat_of_le_succ hstep
  refine ⟨hmono, fun k => by have := hstep k; unfold fwdDiff at this; linarith, fun a b hab => ?_⟩
  have hftc := sum_Ico_fwdDiff_Q f (Nat.le_of_lt hab)
  have hcard : (Finset.Ico a b).card = b - a := Nat.card_Ico a b
  have hlo : ((b - a : ℕ) : ℚ) * fwdDiff f a ≤ ∑ k ∈ Finset.Ico a b, fwdDiff f k := by
    calc ((b - a : ℕ) : ℚ) * fwdDiff f a
        = ∑ _k ∈ Finset.Ico a b, fwdDiff f a := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico a b, fwdDiff f k :=
          Finset.sum_le_sum fun k hk => hmono (Finset.mem_Ico.mp hk).1
  have hhi : (∑ k ∈ Finset.Ico a b, fwdDiff f k) ≤ ((b - a : ℕ) : ℚ) * fwdDiff f (b - 1) := by
    calc (∑ k ∈ Finset.Ico a b, fwdDiff f k)
        ≤ ∑ _k ∈ Finset.Ico a b, fwdDiff f (b - 1) :=
          Finset.sum_le_sum fun k hk => hmono (Nat.le_sub_one_of_lt (Finset.mem_Ico.mp hk).2)
      _ = ((b - a : ℕ) : ℚ) * fwdDiff f (b - 1) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hftc] at hlo hhi; exact ⟨hlo, hhi⟩

/-- **Exact Rational Discrete Trapezoidal & Curvature Remainder Identities (Discrete Euler–Maclaurin):**
    1. `∑_{k < n} (f(k) + f(k + 1)) / 2 = (f(0) + f(n)) / 2 + ∑_{1 ≤ k < n} f(k)` (`n ≥ 1`);
    2. `∑_{k < n} (k + 1) Δ² f(k) = n Δf(n) - (f(n) - f(0))`. -/
theorem discrete_trapezoidal_and_curvature_Q (f : ℕ → ℚ) (n : ℕ) :
    (1 ≤ n →
      (∑ k ∈ Finset.range n, (f k + f (k + 1)) / 2) =
        (f 0 + f n) / 2 + ∑ k ∈ Finset.Ico 1 n, f k) ∧
    (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℚ) * secondDiff f k) =
      (n : ℚ) * fwdDiff f n - (f n - f 0) := by
  constructor
  · intro hn1
    induction n with
    | zero => lia
    | succ m ih =>
      cases m with
      | zero => simp
      | succ r =>
        have hIco : Finset.Ico 1 (r + 2) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; lia
        rw [Finset.sum_range_succ, ih (Nat.succ_pos r), hIco, Finset.sum_insert (by simp)]
        ring
  · induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; unfold secondDiff fwdDiff; push_cast; ring

-- ============================================================================
-- Section 2: Tier 2 — `RationalPincer` Algebra, `pincerRebracket P` & Pure-`ℚ` MVT
-- ============================================================================

/-- Exact lower rational endpoint `loNum / loDen` of a `#150` `RationalPincer`. -/
def pincerLoQ (I : RationalPincer) : ℚ := Rat.divInt I.loNum (I.loDen : ℤ)

/-- Exact upper rational endpoint `hiNum / hiDen` of a `#150` `RationalPincer`. -/
def pincerHiQ (I : RationalPincer) : ℚ := Rat.divInt I.hiNum (I.hiDen : ℤ)

/-- Containment predicate `q ∈ [loNum/loDen, hiNum/hiDen]` in pure `ℚ`. -/
def memPincerQ (q : ℚ) (I : RationalPincer) : Prop := pincerLoQ I ≤ q ∧ q ≤ pincerHiQ I

private theorem divInt_nat_eq_div (u : ℤ) (v : ℕ) :
    Rat.divInt u (v : ℤ) = (u : ℚ) / (v : ℚ) := by
  rw [Rat.divInt_eq_div]; norm_cast

theorem pincerLoQ_eq_div (I : RationalPincer) :
    pincerLoQ I = (I.loNum : ℚ) / (I.loDen : ℚ) := divInt_nat_eq_div I.loNum I.loDen

theorem pincerHiQ_eq_div (I : RationalPincer) :
    pincerHiQ I = (I.hiNum : ℚ) / (I.hiDen : ℚ) := divInt_nat_eq_div I.hiNum I.hiDen

theorem pincerLoQ_le_hiQ (I : RationalPincer) : pincerLoQ I ≤ pincerHiQ I := by
  rw [pincerLoQ_eq_div, pincerHiQ_eq_div,
    div_le_div_iff₀ (Nat.cast_pos.mpr I.hlo) (Nat.cast_pos.mpr I.hhi)]
  exact_mod_cast I.hord

/-- Connects `#150`'s `pincerWidthQ` identically to `pincerHiQ I - pincerLoQ I`. -/
theorem pincerWidthQ_eq_sub (I : RationalPincer) :
    pincerWidthQ I = pincerHiQ I - pincerLoQ I := by
  unfold pincerWidthQ; rw [divInt_nat_eq_div, pincerLoQ_eq_div, pincerHiQ_eq_div]
  have hlo : (I.loDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt I.hlo)
  have hhi : (I.hiDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt I.hhi)
  push_cast; field_simp [hlo, hhi]

theorem pincerWidthQ_nonneg (I : RationalPincer) : 0 ≤ pincerWidthQ I := by
  rw [pincerWidthQ_eq_sub]; linarith [pincerLoQ_le_hiQ I]

/-- Degenerate exact rational point pincer `[u/v, u/v]` (width `0`). -/
def pincerPoint (u : ℤ) (v : ℕ) (hv : 0 < v) : RationalPincer where
  loNum := u; loDen := v; hiNum := u; hiDen := v; hlo := hv; hhi := hv; hord := le_refl _

theorem pincerPoint_mem (u : ℤ) (v : ℕ) (hv : 0 < v) :
    memPincerQ ((u : ℚ) / (v : ℚ)) (pincerPoint u v hv) := by
  unfold memPincerQ; rw [pincerLoQ_eq_div, pincerHiQ_eq_div]; exact ⟨le_refl _, le_refl _⟩

/-- Closed `RationalPincer` addition (`I + J`). -/
def pincerAdd (I J : RationalPincer) : RationalPincer where
  loNum := I.loNum * (J.loDen : ℤ) + J.loNum * (I.loDen : ℤ)
  loDen := I.loDen * J.loDen
  hiNum := I.hiNum * (J.hiDen : ℤ) + J.hiNum * (I.hiDen : ℤ)
  hiDen := I.hiDen * J.hiDen
  hlo := Nat.mul_pos I.hlo J.hlo
  hhi := Nat.mul_pos I.hhi J.hhi
  hord := by
    have h1 := mul_le_mul_of_nonneg_right I.hord (Int.natCast_nonneg (J.loDen * J.hiDen))
    have h2 := mul_le_mul_of_nonneg_right J.hord (Int.natCast_nonneg (I.loDen * I.hiDen))
    push_cast at h1 h2 ⊢; nlinarith

theorem pincerAdd_endpoints (I J : RationalPincer) :
    pincerLoQ (pincerAdd I J) = pincerLoQ I + pincerLoQ J ∧
    pincerHiQ (pincerAdd I J) = pincerHiQ I + pincerHiQ J := by
  have h1 : (I.loDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt I.hlo)
  have h2 : (J.loDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt J.hlo)
  have h3 : (I.hiDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt I.hhi)
  have h4 : (J.hiDen : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt J.hhi)
  constructor
  · rw [pincerLoQ_eq_div, pincerLoQ_eq_div, pincerLoQ_eq_div]; unfold pincerAdd; dsimp only
    push_cast; field_simp [h1, h2]
  · rw [pincerHiQ_eq_div, pincerHiQ_eq_div, pincerHiQ_eq_div]; unfold pincerAdd; dsimp only
    push_cast; field_simp [h3, h4]

theorem pincerAdd_mem {x y : ℚ} {I J : RationalPincer}
    (hx : memPincerQ x I) (hy : memPincerQ y J) : memPincerQ (x + y) (pincerAdd I J) := by
  have ⟨hlo, hhi⟩ := pincerAdd_endpoints I J
  unfold memPincerQ at hx hy ⊢; rw [hlo, hhi]; exact ⟨by linarith, by linarith⟩

theorem pincerWidthQ_add (I J : RationalPincer) :
    pincerWidthQ (pincerAdd I J) = pincerWidthQ I + pincerWidthQ J := by
  have ⟨hlo, hhi⟩ := pincerAdd_endpoints I J
  rw [pincerWidthQ_eq_sub, pincerWidthQ_eq_sub, pincerWidthQ_eq_sub, hlo, hhi]; ring

/-- Closed `RationalPincer` negation (`-I`). -/
def pincerNeg (I : RationalPincer) : RationalPincer where
  loNum := -I.hiNum; loDen := I.hiDen; hiNum := -I.loNum; hiDen := I.loDen
  hlo := I.hhi; hhi := I.hlo; hord := by linarith [I.hord]

theorem pincerNeg_endpoints (I : RationalPincer) :
    pincerLoQ (pincerNeg I) = -pincerHiQ I ∧ pincerHiQ (pincerNeg I) = -pincerLoQ I := by
  rw [pincerLoQ_eq_div, pincerHiQ_eq_div, pincerLoQ_eq_div, pincerHiQ_eq_div]
  unfold pincerNeg; dsimp only; push_cast; exact ⟨by ring, by ring⟩

theorem pincerNeg_mem {x : ℚ} {I : RationalPincer} (hx : memPincerQ x I) :
    memPincerQ (-x) (pincerNeg I) := by
  have ⟨hlo, hhi⟩ := pincerNeg_endpoints I
  unfold memPincerQ at hx ⊢; rw [hlo, hhi]; exact ⟨by linarith, by linarith⟩

/-- Closed `RationalPincer` subtraction (`I - J`). -/
def pincerSub (I J : RationalPincer) : RationalPincer := pincerAdd I (pincerNeg J)

theorem pincerSub_mem {x y : ℚ} {I J : RationalPincer}
    (hx : memPincerQ x I) (hy : memPincerQ y J) : memPincerQ (x - y) (pincerSub I J) := by
  rw [sub_eq_add_neg]; exact pincerAdd_mem hx (pincerNeg_mem hy)

private theorem mul_mem_endpoints_left_Q {b1 b2 v : ℚ} (u : ℚ) (hv1 : b1 ≤ v) (hv2 : v ≤ b2) :
    min (u * b1) (u * b2) ≤ u * v ∧ u * v ≤ max (u * b1) (u * b2) := by
  rcases le_total 0 u with hu | hu
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hv1 hu),
      le_trans (mul_le_mul_of_nonneg_left hv2 hu) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hv2 hu),
      le_trans (mul_le_mul_of_nonpos_left hv1 hu) (le_max_left _ _)⟩

private theorem mul_mem_corners_Q {a1 a2 b1 b2 u v : ℚ}
    (hu1 : a1 ≤ u) (hu2 : u ≤ a2) (hv1 : b1 ≤ v) (hv2 : v ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ u * v ∧
    u * v ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have huv := mul_mem_endpoints_left_Q u hv1 hv2
  have hb1 := mul_mem_endpoints_left_Q b1 hu1 hu2
  have hb2 := mul_mem_endpoints_left_Q b2 hu1 hu2
  rw [mul_comm b1 a1, mul_comm b1 a2, mul_comm b1 u] at hb1
  rw [mul_comm b2 a1, mul_comm b2 a2, mul_comm b2 u] at hb2
  constructor
  · refine le_trans ?_ huv.1
    refine le_min (le_trans ?_ hb1.1) (le_trans ?_ hb2.1)
    · exact le_min (le_trans (min_le_left _ _) (min_le_left _ _))
        (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_min (le_trans (min_le_left _ _) (min_le_right _ _))
        (le_trans (min_le_right _ _) (min_le_right _ _))
  · refine le_trans huv.2 ?_
    refine max_le (le_trans hb1.2 ?_) (le_trans hb2.2 ?_)
    · exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Closed arbitrary-sign `RationalPincer` multiplication (`I * J`) over common scaled corners. -/
def pincerMul (I J : RationalPincer) : RationalPincer :=
  let a1 : ℤ := I.loNum * (I.hiDen : ℤ); let a2 : ℤ := I.hiNum * (I.loDen : ℤ)
  let b1 : ℤ := J.loNum * (J.hiDen : ℤ); let b2 : ℤ := J.hiNum * (J.loDen : ℤ)
  let c1 := a1 * b1; let c2 := a1 * b2; let c3 := a2 * b1; let c4 := a2 * b2
  let D : ℕ := (I.loDen * I.hiDen) * (J.loDen * J.hiDen)
  { loNum := min (min c1 c2) (min c3 c4), loDen := D
    hiNum := max (max c1 c2) (max c3 c4), hiDen := D
    hlo := Nat.mul_pos (Nat.mul_pos I.hlo I.hhi) (Nat.mul_pos J.hlo J.hhi)
    hhi := Nat.mul_pos (Nat.mul_pos I.hlo I.hhi) (Nat.mul_pos J.hlo J.hhi)
    hord := mul_le_mul_of_nonneg_right
      (le_trans (min_le_left _ _) (le_trans (min_le_left _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))) (Int.natCast_nonneg D) }

theorem pincerMul_mem {x y : ℚ} {I J : RationalPincer}
    (hx : memPincerQ x I) (hy : memPincerQ y J) : memPincerQ (x * y) (pincerMul I J) := by
  have hIlo : (0 : ℚ) < (I.loDen : ℚ) := Nat.cast_pos.mpr I.hlo
  have hIhi : (0 : ℚ) < (I.hiDen : ℚ) := Nat.cast_pos.mpr I.hhi
  have hJlo : (0 : ℚ) < (J.loDen : ℚ) := Nat.cast_pos.mpr J.hlo
  have hJhi : (0 : ℚ) < (J.hiDen : ℚ) := Nat.cast_pos.mpr J.hhi
  set DI : ℚ := (I.loDen : ℚ) * (I.hiDen : ℚ)
  set DJ : ℚ := (J.loDen : ℚ) * (J.hiDen : ℚ)
  have hx' : (I.loNum : ℚ) * (I.hiDen : ℚ) ≤ x * DI ∧ x * DI ≤ (I.hiNum : ℚ) * (I.loDen : ℚ) := by
    unfold memPincerQ at hx; rw [pincerLoQ_eq_div, pincerHiQ_eq_div] at hx
    exact ⟨by have := (div_le_iff₀ hIlo).mp hx.1; dsimp only [DI]; nlinarith,
           by have := (le_div_iff₀ hIhi).mp hx.2; dsimp only [DI]; nlinarith⟩
  have hy' : (J.loNum : ℚ) * (J.hiDen : ℚ) ≤ y * DJ ∧ y * DJ ≤ (J.hiNum : ℚ) * (J.loDen : ℚ) := by
    unfold memPincerQ at hy; rw [pincerLoQ_eq_div, pincerHiQ_eq_div] at hy
    exact ⟨by have := (div_le_iff₀ hJlo).mp hy.1; dsimp only [DJ]; nlinarith,
           by have := (le_div_iff₀ hJhi).mp hy.2; dsimp only [DJ]; nlinarith⟩
  have hc := mul_mem_corners_Q hx'.1 hx'.2 hy'.1 hy'.2
  rw [show (x * DI) * (y * DJ) = (x * y) * (DI * DJ) by ring] at hc
  unfold memPincerQ; rw [pincerLoQ_eq_div, pincerHiQ_eq_div]; unfold pincerMul; dsimp only
  have hDcast : (((I.loDen * I.hiDen) * (J.loDen * J.hiDen) : ℕ) : ℚ) = DI * DJ := by
    dsimp only [DI, DJ]; push_cast; ring
  rw [hDcast, div_le_iff₀ (mul_pos (mul_pos hIlo hIhi) (mul_pos hJlo hJhi)),
      le_div_iff₀ (mul_pos (mul_pos hIlo hIhi) (mul_pos hJlo hJhi))]
  push_cast; exact hc

private theorem hiNum_pos_of_loNum_pos (I : RationalPincer) (hpos : 0 < I.loNum) : 0 < I.hiNum := by
  have hmul : 0 < I.hiNum * (I.loDen : ℤ) :=
    lt_of_lt_of_le (Int.mul_pos hpos (Int.natCast_pos.mpr I.hhi)) I.hord
  by_contra hle
  have hnp : I.hiNum * (I.loDen : ℤ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (Int.natCast_nonneg I.loDen)
  linarith

/-- Tight positive-interval reciprocal `I⁻¹` (`0 < I.loNum`). -/
def pincerInvPos (I : RationalPincer) (hpos : 0 < I.loNum) : RationalPincer :=
  let hhi_pos : 0 < I.hiNum := hiNum_pos_of_loNum_pos I hpos
  { loNum := (I.hiDen : ℤ), loDen := I.hiNum.toNat
    hiNum := (I.loDen : ℤ), hiDen := I.loNum.toNat
    hlo := Int.lt_toNat.mpr hhi_pos, hhi := Int.lt_toNat.mpr hpos
    hord := by
      rw [Int.toNat_of_nonneg (le_of_lt hpos), Int.toNat_of_nonneg (le_of_lt hhi_pos)]
      linarith [I.hord] }

theorem pincerInvPos_mem {x : ℚ} {I : RationalPincer} (hpos : 0 < I.loNum)
    (hx : memPincerQ x I) : memPincerQ x⁻¹ (pincerInvPos I hpos) := by
  have hhi_pos : 0 < I.hiNum := hiNum_pos_of_loNum_pos I hpos
  have hlo_pos : 0 < pincerLoQ I := by
    rw [pincerLoQ_eq_div]; exact div_pos (Int.cast_pos.mpr hpos) (Nat.cast_pos.mpr I.hlo)
  have hx_pos : 0 < x := lt_of_lt_of_le hlo_pos hx.1
  have h1 : ((I.loNum.toNat : ℕ) : ℚ) = (I.loNum : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hpos)
  have h2 : ((I.hiNum.toNat : ℕ) : ℚ) = (I.hiNum : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hhi_pos)
  have heq_lo : pincerLoQ (pincerInvPos I hpos) = (pincerHiQ I)⁻¹ := by
    rw [pincerLoQ_eq_div, pincerHiQ_eq_div]; unfold pincerInvPos; dsimp only
    rw [h2]; push_cast; rw [inv_div]
  have heq_hi : pincerHiQ (pincerInvPos I hpos) = (pincerLoQ I)⁻¹ := by
    rw [pincerHiQ_eq_div, pincerLoQ_eq_div]; unfold pincerInvPos; dsimp only
    rw [h1]; push_cast; rw [inv_div]
  unfold memPincerQ; rw [heq_lo, heq_hi]
  exact ⟨inv_anti₀ hx_pos hx.2, inv_anti₀ hlo_pos hx.1⟩

/-- Safe positive-divisor `RationalPincer` division (`I / J` for `0 < J.loNum`). -/
def pincerDivPos (I J : RationalPincer) (hpos : 0 < J.loNum) : RationalPincer :=
  pincerMul I (pincerInvPos J hpos)

theorem pincerDivPos_mem {x y : ℚ} {I J : RationalPincer} (hpos : 0 < J.loNum)
    (hx : memPincerQ x I) (hy : memPincerQ y J) :
    memPincerQ (x / y) (pincerDivPos I J hpos) := by
  rw [div_eq_mul_inv]; exact pincerMul_mem hx (pincerInvPos_mem hpos hy)

/-- Tight squaring of a nonnegative pincer (`0 ≤ I.loNum`, zero corner over-estimation). -/
def pincerNonnegSq (I : RationalPincer) (hnn : 0 ≤ I.loNum) : RationalPincer where
  loNum := I.loNum ^ 2; loDen := I.loDen ^ 2; hiNum := I.hiNum ^ 2; hiDen := I.hiDen ^ 2
  hlo := pow_pos I.hlo 2; hhi := pow_pos I.hhi 2
  hord := by
    have h1 : 0 ≤ I.loNum * (I.hiDen : ℤ) := mul_nonneg hnn (Int.natCast_nonneg I.hiDen)
    have h2 : (I.loNum * (I.hiDen : ℤ)) ^ 2 ≤ (I.hiNum * (I.loDen : ℤ)) ^ 2 :=
      pow_le_pow_left₀ h1 I.hord 2
    push_cast at h2 ⊢; nlinarith

theorem pincerNonnegSq_mem {x : ℚ} {I : RationalPincer} (hnn : 0 ≤ I.loNum)
    (hx : memPincerQ x I) : memPincerQ (x ^ 2) (pincerNonnegSq I hnn) := by
  have hlo_nn : 0 ≤ pincerLoQ I := by
    rw [pincerLoQ_eq_div]; exact div_nonneg (by exact_mod_cast hnn) (Nat.cast_nonneg _)
  unfold memPincerQ; rw [pincerLoQ_eq_div, pincerHiQ_eq_div]; unfold pincerNonnegSq; dsimp only
  push_cast; rw [← div_pow, ← div_pow, ← pincerLoQ_eq_div, ← pincerHiQ_eq_div]
  exact ⟨pow_le_pow_left₀ hlo_nn hx.1 2, pow_le_pow_left₀ (le_trans hlo_nn hx.1) hx.2 2⟩

/-- **Fixed-Scale Outward Rebracketing (`pincerRebracket P`):**
    Snaps ANY signed `#150` `RationalPincer` back to fixed denominator `P > 0` via exact
    Euclidean `Int.ediv` outward rounding, eliminating denominator blowup in chained calculations. -/
def pincerRebracket (P : ℕ) (hP : 0 < P) (I : RationalPincer) : RationalPincer where
  loNum := ((P : ℤ) * I.loNum) / (I.loDen : ℤ)
  loDen := P
  hiNum := ((P : ℤ) * I.hiNum + (I.hiDen : ℤ) - 1) / (I.hiDen : ℤ)
  hiDen := P
  hlo := hP
  hhi := hP
  hord := by
    have hloD : (0 : ℤ) < (I.loDen : ℤ) := Int.natCast_pos.mpr I.hlo
    have hhiD : (0 : ℤ) < (I.hiDen : ℤ) := Int.natCast_pos.mpr I.hhi
    have hP_nn : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg P
    have hdiv_lo : (((P : ℤ) * I.loNum) / (I.loDen : ℤ)) * (I.loDen : ℤ) ≤ (P : ℤ) * I.loNum := by
      have hdm := Int.mul_ediv_add_emod ((P : ℤ) * I.loNum) (I.loDen : ℤ)
      have hr := Int.emod_nonneg ((P : ℤ) * I.loNum) (ne_of_gt hloD); linarith
    have hdiv_hi : (P : ℤ) * I.hiNum ≤
        (((P : ℤ) * I.hiNum + (I.hiDen : ℤ) - 1) / (I.hiDen : ℤ)) * (I.hiDen : ℤ) := by
      have hdm := Int.mul_ediv_add_emod ((P : ℤ) * I.hiNum + (I.hiDen : ℤ) - 1) (I.hiDen : ℤ)
      have hr := Int.emod_lt_of_pos ((P : ℤ) * I.hiNum + (I.hiDen : ℤ) - 1) hhiD; linarith
    have hmul_ord : ((P : ℤ) * I.loNum) * (I.hiDen : ℤ) ≤ ((P : ℤ) * I.hiNum) * (I.loDen : ℤ) := by
      have := mul_le_mul_of_nonneg_left I.hord hP_nn; linarith
    have h1 := mul_le_mul_of_nonneg_right hdiv_lo (le_of_lt hhiD)
    have h2 := mul_le_mul_of_nonneg_right hdiv_hi (le_of_lt hloD)
    have hprod_pos : (0 : ℤ) < (I.loDen : ℤ) * (I.hiDen : ℤ) := Int.mul_pos hloD hhiD
    have hle_num : ((P : ℤ) * I.loNum) / (I.loDen : ℤ) ≤
        ((P : ℤ) * I.hiNum + (I.hiDen : ℤ) - 1) / (I.hiDen : ℤ) := by nlinarith
    exact mul_le_mul_of_nonneg_right hle_num hP_nn

/-- **Soundness & Width Ceiling of `pincerRebracket P`:**
    1. Every `q ∈ I` remains contained in `pincerRebracket P hP I`;
    2. `pincerWidthQ (pincerRebracket P hP I) ≤ pincerWidthQ I + 2 / P`. -/
theorem pincerRebracket_sound_and_width (P : ℕ) (hP : 0 < P) (I : RationalPincer) :
    (∀ q : ℚ, memPincerQ q I → memPincerQ q (pincerRebracket P hP I)) ∧
    pincerWidthQ (pincerRebracket P hP I) ≤ pincerWidthQ I + 2 / (P : ℚ) := by
  have hloD : (0 : ℤ) < (I.loDen : ℤ) := Int.natCast_pos.mpr I.hlo
  have hhiD : (0 : ℤ) < (I.hiDen : ℤ) := Int.natCast_pos.mpr I.hhi
  have hPQ : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP
  have hloDQ : (0 : ℚ) < (I.loDen : ℚ) := Nat.cast_pos.mpr I.hlo
  have hhiDQ : (0 : ℚ) < (I.hiDen : ℚ) := Nat.cast_pos.mpr I.hhi
  set qlo : ℤ := ((P : ℤ) * I.loNum) / (I.loDen : ℤ)
  set qhi : ℤ := ((P : ℤ) * I.hiNum + (I.hiDen : ℤ) - 1) / (I.hiDen : ℤ)
  have hlo_Z : qlo * (I.loDen : ℤ) ≤ (P : ℤ) * I.loNum ∧
      (P : ℤ) * I.loNum ≤ (qlo + 1) * (I.loDen : ℤ) := by
    have hdm := Int.mul_ediv_add_emod ((P : ℤ) * I.loNum) (I.loDen : ℤ)
    have hr0 := Int.emod_nonneg ((P : ℤ) * I.loNum) (ne_of_gt hloD)
    have hr1 := Int.emod_lt_of_pos ((P : ℤ) * I.loNum) hloD
    exact ⟨by dsimp only [qlo]; linarith, by dsimp only [qlo]; linarith⟩
  have hhi_Z : (P : ℤ) * I.hiNum ≤ qhi * (I.hiDen : ℤ) ∧
      qhi * (I.hiDen : ℤ) ≤ (P : ℤ) * I.hiNum + (I.hiDen : ℤ) := by
    have hdm := Int.mul_ediv_add_emod ((P : ℤ) * I.hiNum + (I.hiDen : ℤ) - 1) (I.hiDen : ℤ)
    have hr0 := Int.emod_nonneg ((P : ℤ) * I.hiNum + (I.hiDen : ℤ) - 1) (ne_of_gt hhiD)
    have hr1 := Int.emod_lt_of_pos ((P : ℤ) * I.hiNum + (I.hiDen : ℤ) - 1) hhiD
    exact ⟨by dsimp only [qhi]; linarith, by dsimp only [qhi]; linarith⟩
  have hlo_le : pincerLoQ (pincerRebracket P hP I) ≤ pincerLoQ I := by
    rw [pincerLoQ_eq_div, pincerLoQ_eq_div]; unfold pincerRebracket; dsimp only
    rw [div_le_div_iff₀ hPQ hloDQ]
    have hZ : qlo * (I.loDen : ℤ) ≤ I.loNum * (P : ℤ) := by linarith [hlo_Z.1]
    exact_mod_cast hZ
  have hlo_ge : pincerLoQ I - 1 / (P : ℚ) ≤ pincerLoQ (pincerRebracket P hP I) := by
    rw [pincerLoQ_eq_div, pincerLoQ_eq_div]; unfold pincerRebracket; dsimp only
    have hQ : (P : ℚ) * (I.loNum : ℚ) ≤ ((qlo : ℚ) + 1) * (I.loDen : ℚ) := by exact_mod_cast hlo_Z.2
    have hmul : ((I.loNum : ℚ) / (I.loDen : ℚ) - 1 / (P : ℚ)) * ((P : ℚ) * (I.loDen : ℚ)) ≤
        ((qlo : ℚ) / (P : ℚ)) * ((P : ℚ) * (I.loDen : ℚ)) := by
      have hL : ((I.loNum : ℚ) / (I.loDen : ℚ) - 1 / (P : ℚ)) * ((P : ℚ) * (I.loDen : ℚ)) =
          (P : ℚ) * (I.loNum : ℚ) - (I.loDen : ℚ) := by field_simp [hPQ.ne', hloDQ.ne']
      have hR : ((qlo : ℚ) / (P : ℚ)) * ((P : ℚ) * (I.loDen : ℚ)) =
          (qlo : ℚ) * (I.loDen : ℚ) := by field_simp [hPQ.ne']
      rw [hL, hR]; linarith
    exact le_of_mul_le_mul_right hmul (mul_pos hPQ hloDQ)
  have hhi_ge : pincerHiQ I ≤ pincerHiQ (pincerRebracket P hP I) := by
    rw [pincerHiQ_eq_div, pincerHiQ_eq_div]; unfold pincerRebracket; dsimp only
    rw [div_le_div_iff₀ hhiDQ hPQ]
    have hZ : I.hiNum * (P : ℤ) ≤ qhi * (I.hiDen : ℤ) := by linarith [hhi_Z.1]
    exact_mod_cast hZ
  have hhi_le : pincerHiQ (pincerRebracket P hP I) ≤ pincerHiQ I + 1 / (P : ℚ) := by
    rw [pincerHiQ_eq_div, pincerHiQ_eq_div]; unfold pincerRebracket; dsimp only
    have hQ : (qhi : ℚ) * (I.hiDen : ℚ) ≤ (P : ℚ) * (I.hiNum : ℚ) + (I.hiDen : ℚ) := by
      exact_mod_cast hhi_Z.2
    have hmul : ((qhi : ℚ) / (P : ℚ)) * ((P : ℚ) * (I.hiDen : ℚ)) ≤
        ((I.hiNum : ℚ) / (I.hiDen : ℚ) + 1 / (P : ℚ)) * ((P : ℚ) * (I.hiDen : ℚ)) := by
      have hL : ((qhi : ℚ) / (P : ℚ)) * ((P : ℚ) * (I.hiDen : ℚ)) =
          (qhi : ℚ) * (I.hiDen : ℚ) := by field_simp [hPQ.ne']
      have hR : ((I.hiNum : ℚ) / (I.hiDen : ℚ) + 1 / (P : ℚ)) * ((P : ℚ) * (I.hiDen : ℚ)) =
          (P : ℚ) * (I.hiNum : ℚ) + (I.hiDen : ℚ) := by field_simp [hPQ.ne', hhiDQ.ne']
      rw [hL, hR]; exact hQ
    exact le_of_mul_le_mul_right hmul (mul_pos hPQ hhiDQ)
  refine ⟨fun q hq => ⟨le_trans hlo_le hq.1, le_trans hq.2 hhi_ge⟩, ?_⟩
  have h2P : (1 : ℚ) / (P : ℚ) + 1 / (P : ℚ) = 2 / (P : ℚ) := by ring
  rw [pincerWidthQ_eq_sub, pincerWidthQ_eq_sub]; linarith

/-- **Pure-`ℚ` Constructive Slope-Enclosure Mean Value Predicate (`HasSlopePincer`):**
    Certifies `D_lo * (y - x) ≤ f(y) - f(x) ≤ D_hi * (y - x)` for all `x ≤ y` in `I`,
    delivering MVT, monotonicity, and Taylor-1 value enclosures in pure `ℚ`. -/
def HasSlopePincer (f : ℚ → ℚ) (I D : RationalPincer) : Prop :=
  ∀ x y : ℚ, memPincerQ x I → memPincerQ y I → x ≤ y →
    pincerLoQ D * (y - x) ≤ f y - f x ∧ f y - f x ≤ pincerHiQ D * (y - x)

theorem monotone_of_nonneg_slopePincer {f : ℚ → ℚ} {I D : RationalPincer}
    (hD : HasSlopePincer f I D) (hnn : 0 ≤ D.loNum) {x y : ℚ}
    (hx : memPincerQ x I) (hy : memPincerQ y I) (hxy : x ≤ y) : f x ≤ f y := by
  have hlo_nn : 0 ≤ pincerLoQ D := by
    rw [pincerLoQ_eq_div]; exact div_nonneg (by exact_mod_cast hnn) (Nat.cast_nonneg _)
  have := (hD x y hx hy hxy).1; nlinarith

theorem antitone_of_nonpos_slopePincer {f : ℚ → ℚ} {I D : RationalPincer}
    (hD : HasSlopePincer f I D) (hnp : D.hiNum ≤ 0) {x y : ℚ}
    (hx : memPincerQ x I) (hy : memPincerQ y I) (hxy : x ≤ y) : f y ≤ f x := by
  have hhi_np : pincerHiQ D ≤ 0 := by
    rw [pincerHiQ_eq_div]
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hnp) (Nat.cast_nonneg _)
  have := (hD x y hx hy hxy).2; nlinarith

theorem hasSlopePincer_add {f g : ℚ → ℚ} {I D₁ D₂ : RationalPincer}
    (hf : HasSlopePincer f I D₁) (hg : HasSlopePincer g I D₂) :
    HasSlopePincer (fun x => f x + g x) I (pincerAdd D₁ D₂) := by
  intro x y hx hy hxy
  have h1 := hf x y hx hy hxy; have h2 := hg x y hx hy hxy
  have ⟨hlo, hhi⟩ := pincerAdd_endpoints D₁ D₂
  rw [hlo, hhi]; exact ⟨by linarith, by linarith⟩

theorem hasSlopePincer_sub {f g : ℚ → ℚ} {I D₁ D₂ : RationalPincer}
    (hf : HasSlopePincer f I D₁) (hg : HasSlopePincer g I D₂) :
    HasSlopePincer (fun x => f x - g x) I (pincerSub D₁ D₂) := by
  intro x y hx hy hxy
  have h1 := hf x y hx hy hxy; have h2 := hg x y hx hy hxy
  unfold pincerSub
  have ⟨hloA, hhiA⟩ := pincerAdd_endpoints D₁ (pincerNeg D₂)
  have ⟨hloN, hhiN⟩ := pincerNeg_endpoints D₂
  rw [hloA, hhiA, hloN, hhiN]; exact ⟨by linarith, by linarith⟩

/-- **Pure-`ℚ` First-Order Taylor / MVT Value Enclosure:**
    Given `f(x₀) ∈ F₀` and `y - x₀ ∈ H` (`x₀ ≤ y`, both in `I`), `f(y) ∈ F₀ + D * H`. -/
theorem hasSlopePincer_enclose_right {f : ℚ → ℚ} {I D F₀ H : RationalPincer}
    (hD : HasSlopePincer f I D) {x₀ y : ℚ}
    (hx₀ : memPincerQ x₀ I) (hy : memPincerQ y I) (hxy : x₀ ≤ y)
    (hF₀ : memPincerQ (f x₀) F₀) (hH : memPincerQ (y - x₀) H) :
    memPincerQ (f y) (pincerAdd F₀ (pincerMul D H)) := by
  have hslope := hD x₀ y hx₀ hy hxy
  have hd_lo := pincerMul_mem (x := pincerLoQ D) (y := y - x₀) ⟨le_refl _, pincerLoQ_le_hiQ D⟩ hH
  have hd_hi := pincerMul_mem (x := pincerHiQ D) (y := y - x₀) ⟨pincerLoQ_le_hiQ D, le_refl _⟩ hH
  have hdiff : memPincerQ (f y - f x₀) (pincerMul D H) :=
    ⟨le_trans hd_lo.1 hslope.1, le_trans hslope.2 hd_hi.2⟩
  simpa [add_sub_cancel] using pincerAdd_mem hF₀ hdiff

/-- Exact quadratic slope enclosure: `f(x) = x²` has slope pincer `2 I = pincerAdd I I` on `I`. -/
theorem hasSlopePincer_sq (I : RationalPincer) :
    HasSlopePincer (fun x => x ^ 2) I (pincerAdd I I) := by
  intro x y hx hy hxy
  have ⟨hlo, hhi⟩ := pincerAdd_endpoints I I
  rw [hlo, hhi, show y ^ 2 - x ^ 2 = (x + y) * (y - x) by ring]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [hx.1, hy.1]) (by linarith),
    mul_le_mul_of_nonneg_right (by linarith [hx.2, hy.2]) (by linarith)⟩

-- ============================================================================
-- Section 3: Pure-`ℚ` Elementary Pincers (`ln 2`, `e`, `√a`) & Number-Theory Payoffs
-- ============================================================================

/-- Pure-`ℚ` `artanh(1/3)` partial sum converging rapidly to `ln 2`:
    `2 ∑_{j < m} 1 / ((2j + 1) · 3^(2j + 1))`. -/
def ln2ArtanhPartial (m : ℕ) : ℚ :=
  2 * ∑ j ∈ Finset.range m, (1 : ℚ) / (((2 * j + 1 : ℕ) : ℚ) * (3 : ℚ) ^ (2 * j + 1))

/-- Certified pure-`ℚ` `RationalPincer` `[6931/10000, 6932/10000]` for `ln 2` (`width = 10⁻⁴`). -/
def ln2Pincer : RationalPincer where
  loNum := 6931; loDen := 10000; hiNum := 6932; hiDen := 10000
  hlo := by norm_num
  hhi := by norm_num
  hord := by norm_num

private theorem geom_sum_one_ninth (k : ℕ) :
    (∑ i ∈ Finset.range k, ((1 : ℚ) / 9) ^ i) ≤ 9 / 8 := by
  have hident : (1 - (1 : ℚ) / 9) * (∑ i ∈ Finset.range k, ((1 : ℚ) / 9) ^ i) =
      1 - ((1 : ℚ) / 9) ^ k := by
    induction k with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hnn : (0 : ℚ) ≤ ((1 : ℚ) / 9) ^ k := by positivity
  linarith

/-- **Pure-`ℚ` `ln 2` Enclosure & Unconditional `R027` Margin `1/2 < 1 - (ln 2)^2`:**
    1. Every partial sum `ln2ArtanhPartial m` for `m ≥ 4` lies inside `ln2Pincer = [6931/10000, 6932/10000]`;
    2. For EVERY `x ∈ ln2Pincer`, `1 / 2 < 1 - x ^ 2` (since `(6932/10000)^2 < 1/2`). -/
theorem ln2ArtanhPartial_mem_and_r027_margin :
    (∀ m : ℕ, 4 ≤ m → memPincerQ (ln2ArtanhPartial m) ln2Pincer) ∧
    (∀ x : ℚ, memPincerQ x ln2Pincer → (1 : ℚ) / 2 < 1 - x ^ 2) := by
  have h4_val : ln2ArtanhPartial 4 = 53056 / 76545 := by
    unfold ln2ArtanhPartial; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hmono : Monotone ln2ArtanhPartial := monotone_nat_of_le_succ fun k => by
    unfold ln2ArtanhPartial; rw [Finset.sum_range_succ, mul_add]
    have hpos : (0 : ℚ) ≤ 2 * (1 / (((2 * k + 1 : ℕ) : ℚ) * (3 : ℚ) ^ (2 * k + 1))) := by positivity
    linarith
  constructor
  · intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    unfold memPincerQ; rw [pincerLoQ_eq_div, pincerHiQ_eq_div]; unfold ln2Pincer; dsimp only
    constructor
    · have hge := hmono (Nat.le_add_right 4 k); rw [h4_val] at hge; linarith
    · have hdiff : ln2ArtanhPartial (4 + k) - ln2ArtanhPartial 4 =
          2 * ∑ i ∈ Finset.range k, (1 : ℚ) / (((2 * (4 + i) + 1 : ℕ) : ℚ) * (3 : ℚ) ^ (2 * (4 + i) + 1)) := by
        unfold ln2ArtanhPartial; rw [Finset.sum_range_add]; ring
      have hterm : ∀ i ∈ Finset.range k,
          (1 : ℚ) / (((2 * (4 + i) + 1 : ℕ) : ℚ) * (3 : ℚ) ^ (2 * (4 + i) + 1)) ≤
            (1 / (9 * (3 : ℚ) ^ 9)) * ((1 : ℚ) / 9) ^ i := fun i _ => by
        have hpow : (3 : ℚ) ^ (2 * (4 + i) + 1) = (3 : ℚ) ^ 9 * (9 : ℚ) ^ i := by
          rw [show 2 * (4 + i) + 1 = 9 + 2 * i by ring, pow_add, pow_mul]; norm_num
        have hden : (9 : ℚ) ≤ ((2 * (4 + i) + 1 : ℕ) : ℚ) := by push_cast; linarith
        have h9pos : (0 : ℚ) < (3 : ℚ) ^ 9 * (9 : ℚ) ^ i := by positivity
        rw [hpow, one_div_pow, show (1 / (9 * (3 : ℚ) ^ 9)) * (1 / (9 : ℚ) ^ i) =
            1 / (9 * ((3 : ℚ) ^ 9 * (9 : ℚ) ^ i)) by ring]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right hden (le_of_lt h9pos))
      have hsum_le : (∑ i ∈ Finset.range k,
            (1 : ℚ) / (((2 * (4 + i) + 1 : ℕ) : ℚ) * (3 : ℚ) ^ (2 * (4 + i) + 1))) ≤
          (1 / (9 * (3 : ℚ) ^ 9)) * (∑ i ∈ Finset.range k, ((1 : ℚ) / 9) ^ i) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      have hcomb := le_trans hsum_le (mul_le_mul_of_nonneg_left (geom_sum_one_ninth k) (by positivity))
      have hnum : 2 * ((1 / (9 * (3 : ℚ) ^ 9)) * (9 / 8 : ℚ)) = 1 / 78732 := by norm_num
      linarith [h4_val]
  · intro x hx
    unfold memPincerQ at hx; rw [pincerLoQ_eq_div, pincerHiQ_eq_div] at hx
    unfold ln2Pincer at hx; dsimp only at hx
    have hsq : x ^ 2 ≤ ((6932 : ℚ) / 10000) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hx.1]) hx.2 2
    norm_num at hsq; linarith

/-- Exact integer numerator `m! * ∑_{j ≤ m} 1 / j!` for `#150`'s `eulerTailPincer`. -/
def expPartialNum : ℕ → ℤ
  | 0 => 1
  | m + 1 => ((m + 1 : ℕ) : ℤ) * expPartialNum m + 1

/-- Pure-`ℚ` partial sum `∑_{j ≤ m} 1 / j!` for Euler's constant `e`. -/
def expUnitPartial (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (m + 1), (1 : ℚ) / (Nat.factorial j : ℚ)

theorem expPartialNum_eq (m : ℕ) :
    (expPartialNum m : ℚ) / (Nat.factorial m : ℚ) = expUnitPartial m := by
  induction m with
  | zero => simp [expPartialNum, expUnitPartial]
  | succ k ih =>
    have hstep : expUnitPartial (k + 1) = expUnitPartial k + 1 / (Nat.factorial (k + 1) : ℚ) := by
      unfold expUnitPartial; rw [Finset.sum_range_succ]
    rw [hstep, ← ih]; simp only [expPartialNum, Nat.factorial_succ]
    have hk_ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hf_ne : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos k))
    push_cast; field_simp [hk_ne, hf_ne]

/-- **Pure-`ℚ` `e` Enclosure Wired Directly to `#150` `eulerTailPincer` (`ef25`):**
    For every `m ≥ 1` and every future partial sum `expUnitPartial (m + k)`,
    `expUnitPartial (m + k) ∈ eulerTailPincer (expPartialNum m) m hm` (width `1 / (m · m!)`). -/
theorem expUnitPartial_mem_eulerTailPincer {m : ℕ} (hm : 0 < m) (k : ℕ) :
    memPincerQ (expUnitPartial (m + k)) (eulerTailPincer (expPartialNum m) m hm) := by
  have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hlo_eq : pincerLoQ (eulerTailPincer (expPartialNum m) m hm) = expUnitPartial m := by
    rw [pincerLoQ_eq_div]; unfold eulerTailPincer; dsimp only; exact expPartialNum_eq m
  have hhi_eq : pincerHiQ (eulerTailPincer (expPartialNum m) m hm) =
      expUnitPartial m + 1 / ((m : ℚ) * (Nat.factorial m : ℚ)) := by
    have hw := (ef25_factorial_tail_pincer (expPartialNum m) m hm).2
    rw [pincerWidthQ_eq_sub, hlo_eq, divInt_nat_eq_div] at hw; push_cast at hw; linarith
  have hdiff : expUnitPartial (m + k) - expUnitPartial m =
      ∑ i ∈ Finset.range k, (1 : ℚ) / (Nat.factorial (m + 1 + i) : ℚ) := by
    unfold expUnitPartial
    rw [show m + k + 1 = (m + 1) + k by lia, Finset.sum_range_add]; ring
  have htail_ge : 0 ≤ expUnitPartial (m + k) - expUnitPartial m := by
    rw [hdiff]; exact Finset.sum_nonneg fun _ _ => by positivity
  have hfac_ge : ∀ i : ℕ, (Nat.factorial m : ℚ) * ((m + 1 : ℚ)) ^ (i + 1) ≤
      (Nat.factorial (m + 1 + i) : ℚ) := by
    intro i
    induction i with
    | zero => rw [Nat.add_zero, pow_one, Nat.factorial_succ]; push_cast; linarith
    | succ r ih =>
      rw [show m + 1 + (r + 1) = (m + 1 + r) + 1 by lia, Nat.factorial_succ, pow_succ]
      have hmr : (m + 1 : ℚ) ≤ ((m + 1 + r + 1 : ℕ) : ℚ) := by push_cast; linarith
      have hmul := mul_le_mul hmr ih (by positivity) (by positivity)
      push_cast at hmul ⊢; linarith
  have hsum_geom : ∀ n : ℕ, (∑ i ∈ Finset.range n, (1 : ℚ) / ((m + 1 : ℚ) ^ (i + 1))) ≤ 1 / (m : ℚ) := by
    intro n
    have htele : (m : ℚ) * (∑ i ∈ Finset.range n, (1 : ℚ) / ((m + 1 : ℚ) ^ (i + 1))) =
        1 - 1 / ((m + 1 : ℚ) ^ n) := by
      induction n with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        have hm1 : (m + 1 : ℚ) ≠ 0 := by linarith
        have hp : (m + 1 : ℚ) ^ r ≠ 0 := pow_ne_zero r hm1
        field_simp [hm1, hp]; ring
    have hnn : (0 : ℚ) ≤ 1 / ((m + 1 : ℚ) ^ n) := by positivity
    rw [le_div_iff₀ hmQ]; linarith
  have htail_le : expUnitPartial (m + k) - expUnitPartial m ≤
      1 / ((m : ℚ) * (Nat.factorial m : ℚ)) := by
    rw [hdiff]
    calc (∑ i ∈ Finset.range k, (1 : ℚ) / (Nat.factorial (m + 1 + i) : ℚ))
        ≤ ∑ i ∈ Finset.range k, (1 : ℚ) / ((Nat.factorial m : ℚ) * (m + 1 : ℚ) ^ (i + 1)) :=
          Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le (by positivity) (hfac_ge i)
      _ = (1 / (Nat.factorial m : ℚ)) * ∑ i ∈ Finset.range k, (1 : ℚ) / ((m + 1 : ℚ) ^ (i + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [one_div_mul_one_div]
      _ ≤ (1 / (Nat.factorial m : ℚ)) * (1 / (m : ℚ)) :=
          mul_le_mul_of_nonneg_left (hsum_geom k) (by positivity)
      _ = 1 / ((m : ℚ) * (Nat.factorial m : ℚ)) := by rw [one_div_mul_one_div, mul_comm]
  unfold memPincerQ; rw [hlo_eq, hhi_eq]; exact ⟨by linarith, by linarith⟩

/-- Pure-`ℚ` Heron/Newton square-root step `x ↦ (x + a / x) / 2`. -/
def sqrtNewtonStep (a x : ℚ) : ℚ := (x + a / x) / 2

/-- **Exact Quadratic Contraction of Heron/Newton `√a` Pincers (Pure `ℚ`):**
    1. `(sqrtNewtonStep a x)^2 - a = (x^2 - a)^2 / (4 x^2) ≥ 0`;
    2. For `0 < a`, `0 < x`, `a ≤ x^2`: `[a/x, x]` contracts strictly inside itself with
       exact quadratic width decay `x' - a/x' = (x - a/x)^2 / (4 x')`. -/
theorem sqrtNewtonStep_quadratic_contraction {a x : ℚ} (ha : 0 < a) (hx : 0 < x) (hsq : a ≤ x ^ 2) :
    let x' := sqrtNewtonStep a x
    (x' ^ 2 - a = (x ^ 2 - a) ^ 2 / (4 * x ^ 2)) ∧
    (0 < x' ∧ a ≤ x' ^ 2 ∧ a / x ≤ a / x' ∧ a / x' ≤ x' ∧ x' ≤ x) ∧
    (x' - a / x' = (x - a / x) ^ 2 / (4 * x')) := by
  intro x'
  have hx'pos : 0 < x' := by dsimp only [x', sqrtNewtonStep]; positivity
  have h1 : x' ^ 2 - a = (x ^ 2 - a) ^ 2 / (4 * x ^ 2) := by
    dsimp only [x', sqrtNewtonStep]; field_simp [hx.ne']; ring
  have hsq' : a ≤ x' ^ 2 := by
    have hnn : 0 ≤ (x ^ 2 - a) ^ 2 / (4 * x ^ 2) := by positivity
    linarith
  have hle_x : x' ≤ x := by
    dsimp only [x', sqrtNewtonStep]
    have hax : a / x ≤ x := (div_le_iff₀ hx).mpr (by nlinarith)
    linarith
  have hlo_inc : a / x ≤ a / x' := div_le_div_of_nonneg_left (le_of_lt ha) hx'pos hle_x
  have hlo_le_hi : a / x' ≤ x' := (div_le_iff₀ hx'pos).mpr (by nlinarith)
  have hwidth : x' - a / x' = (x - a / x) ^ 2 / (4 * x') := by
    have hnum : x' ^ 2 - a = (x - a / x) ^ 2 / 4 := by rw [h1]; field_simp [hx.ne']
    rw [show x' - a / x' = (x' ^ 2 - a) / x' by field_simp [hx'pos.ne'], hnum]; ring
  exact ⟨h1, ⟨hx'pos, hsq', hlo_inc, hlo_le_hi, hle_x⟩, hwidth⟩

/-- **Payoff A — Conductor-Weighted `H6` (`BS-3`) Abel Floor (`Pure ℚ`):**
    Pairs Tier-1 Abel summation directly with `BitmapShearCompulsoryCrossingCredit` (`BS-2`/`BS-3`):
    for any carrier `F`, channels `S`, multiplicity cap `R`, and nonincreasing conductor weights `w`
    with `1 ≤ w m`, any upper bound `U_env k` on cumulative raw strikes `∑_{j < k} |F ∩ S_j|`
    (`∀ k ≤ m`) certifies an explicit pure-`ℚ` Abel witness floor. -/
theorem bs3_abel_weighted_witness_floor (F : Finset ℕ) (S : ℕ → Finset ℕ) {m R : ℕ}
    (hCap : ∀ a ∈ F, strikeMult S m a ≤ R)
    (w U_env : ℕ → ℚ)
    (hw_anti : ∀ k < m, w (k + 1) ≤ w k) (hw_end : 1 ≤ w m)
    (hU_ub : ∀ k ≤ m, partialSum (fun j => ((F ∩ S j).card : ℚ)) k ≤ U_env k) :
    let W := (F.filter (fun a => strikeMult S m a = 0)).card
    (R : ℚ) * ((F.card : ℚ) - (U_env m * w m - ∑ k ∈ Finset.range m, U_env (k + 1) * fwdDiff w k)) +
      2 * (pairCrossingSum F S m : ℚ) ≤ (R : ℚ) * (W : ℚ) := by
  intro W
  have h2Z := bs2_symmetric_rcap_pairwise_witness_floor F S hCap
  have h2Q : (R : ℚ) * ((F.card : ℚ) - ∑ j ∈ Finset.range m, ((F ∩ S j).card : ℚ)) +
      2 * (pairCrossingSum F S m : ℚ) ≤ (R : ℚ) * (W : ℚ) := by
    have hcast : (((R : ℤ) * ((F.card : ℤ) - ((∑ j ∈ Finset.range m, (F ∩ S j).card : ℕ) : ℤ)) +
        2 * (pairCrossingSum F S m : ℤ) : ℤ) : ℚ) ≤ (((R : ℤ) * (W : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast h2Z
    push_cast at hcast; exact hcast
  have hw_ge1 : ∀ j ≤ m, (1 : ℚ) ≤ w j := by
    intro j hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing j with
    | zero => rw [Nat.add_zero] at hd; rw [← hd]; exact hw_end
    | succ r ih =>
      have hjm : j < m := by lia
      exact le_trans (ih (j + 1) (by lia) (by lia)) (hw_anti j hjm)
  have hraw_le_w : (∑ j ∈ Finset.range m, ((F ∩ S j).card : ℚ)) ≤
      ∑ j ∈ Finset.range m, ((F ∩ S j).card : ℚ) * w j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hnn : (0 : ℚ) ≤ ((F ∩ S j).card : ℚ) := Nat.cast_nonneg _
    have := hw_ge1 j (Nat.le_of_lt (Finset.mem_range.mp hj)); nlinarith
  have habel := abel_sum_le_of_partialSum_upper_Q (fun j => ((F ∩ S j).card : ℚ)) w U_env m
    hw_anti (by linarith) hU_ub
  have hRnn : (0 : ℚ) ≤ (R : ℚ) := Nat.cast_nonneg R
  nlinarith

/-- **Payoff B — Pure-`ℚ` Chebyshev `lcmAnchor` (`ψ(B)`) Abel Summation Envelope:**
    For any pure-`ℚ` step-weight `lam : ℕ → ℚ` vanishing wherever `lcmAnchor (k + 1) = lcmAnchor k`:
    1. Exact vanishing at every coprime composite `k + 1 = u * v` (`f0342`);
    2. Exact two-sided Abel linear-Chebyshev envelope when `c_lo * k ≤ ψ_ℚ(k) ≤ c_hi * k`. -/
theorem lcmAnchor_chebyshev_abel_envelope (lam w : ℕ → ℚ) (n : ℕ)
    (hvanish : ∀ k : ℕ, lcmAnchor (k + 1) = lcmAnchor k → lam k = 0)
    (hw_anti : ∀ k < n, w (k + 1) ≤ w k) (hwn_nn : 0 ≤ w n)
    (c_lo c_hi : ℚ)
    (hcheb : ∀ k ≤ n, c_lo * (k : ℚ) ≤ partialSum lam k ∧ partialSum lam k ≤ c_hi * (k : ℚ)) :
    (∀ k u v : ℕ, 1 < u → 1 < v → Nat.Coprime u v → k + 1 = u * v → lam k = 0) ∧
    (c_lo * (∑ k ∈ Finset.range n, w k) ≤ ∑ k ∈ Finset.range n, lam k * w k ∧
     ∑ k ∈ Finset.range n, lam k * w k ≤ c_hi * (∑ k ∈ Finset.range n, w k)) := by
  have hconst_abel : ∀ c : ℚ,
      c * (n : ℚ) * w n - (∑ k ∈ Finset.range n, (c * ((k + 1 : ℕ) : ℚ)) * fwdDiff w k) =
        c * (∑ k ∈ Finset.range n, w k) := fun c => by
    have h1 := abel_summation_by_parts_Q (fun _ => c) w n
    have hps : ∀ m : ℕ, partialSum (fun _ => c) m = c * (m : ℚ) := fun m => by
      unfold partialSum; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    rw [hps n] at h1
    have hsum_eq : (∑ k ∈ Finset.range n, partialSum (fun _ => c) (k + 1) * fwdDiff w k) =
        ∑ k ∈ Finset.range n, (c * ((k + 1 : ℕ) : ℚ)) * fwdDiff w k :=
      Finset.sum_congr rfl fun k _ => by rw [hps (k + 1)]
    rw [hsum_eq, ← Finset.mul_sum] at h1; exact h1.symm
  refine ⟨fun k u v hu hv hcop hprod =>
      hvanish k (f0342_lcmAnchor_no_jump_of_coprime_split hu hv hcop hprod), ?_, ?_⟩
  · have hlo := abel_sum_ge_of_partialSum_lower_Q lam w (fun k => c_lo * (k : ℚ)) n
      hw_anti hwn_nn (fun k hk => (hcheb k hk).1)
    rwa [hconst_abel c_lo] at hlo
  · have hhi := abel_sum_le_of_partialSum_upper_Q lam w (fun k => c_hi * (k : ℚ)) n
      hw_anti hwn_nn (fun k hk => (hcheb k hk).2)
    rwa [hconst_abel c_hi] at hhi

#print axioms sum_range_fwdDiff_Z
#print axioms sum_Ico_fwdDiff_Q
#print axioms abel_summation_by_parts_Z
#print axioms abel_summation_by_parts_Q
#print axioms abel_sum_ge_of_partialSum_lower_Q
#print axioms abel_sum_le_of_partialSum_upper_Q
#print axioms discrete_convexity_Q
#print axioms discrete_trapezoidal_and_curvature_Q
#print axioms pincerWidthQ_eq_sub
#print axioms pincerAdd_mem
#print axioms pincerSub_mem
#print axioms pincerMul_mem
#print axioms pincerInvPos_mem
#print axioms pincerDivPos_mem
#print axioms pincerNonnegSq_mem
#print axioms pincerRebracket_sound_and_width
#print axioms monotone_of_nonneg_slopePincer
#print axioms hasSlopePincer_enclose_right
#print axioms hasSlopePincer_sq
#print axioms ln2ArtanhPartial_mem_and_r027_margin
#print axioms expUnitPartial_mem_eulerTailPincer
#print axioms sqrtNewtonStep_quadratic_contraction
#print axioms bs3_abel_weighted_witness_floor
#print axioms lcmAnchor_chebyshev_abel_envelope

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus
