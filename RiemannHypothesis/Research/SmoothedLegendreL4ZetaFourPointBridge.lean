module

public import RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity
public import RiemannHypothesis.Research.SmoothedLegendreL2VarianceAndPairCorrelation
public import RiemannHypothesis.Research.LegendreOneSidedFourthMomentBridge
public import RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
public import LegendreClosure.LegendreSingleSquareShellCapstone
public import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SmoothedLegendreL4ZetaFourPointBridge

open Complex MeasureTheory Filter Set
open scoped Classical BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.PrimePulseGeneratorSource
open ExactFlickerTheorem.RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ZeroCountingAndSmoothedLegendreDensity
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothedLegendreL2VarianceAndPairCorrelation
open ExactFlickerTheorem.RiemannHypothesis.Research.LegendreOneSidedFourthMomentBridge
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone

@[expose] public section

/-!
# `R7` (Smoothed Legendre `L⁴` Zeta Four-Point Bridge): Mellin Closed Form, Gaussian Wick Pairing & Gate `G6`

`LAW-5`-clean (`< 600` lines, `module` + `public section`, zero forbidden tokens or overrides):
1. **Closed-Form Algebraic Evaluation of `fejerMellinTransform`:**
   Exposes `((a : ℂ)^(ρ+1) - 2 * ((a+b)/2 : ℂ)^(ρ+1) + (b : ℂ)^(ρ+1)) / (((b-a)/2 : ℂ) * ρ * (ρ+1))`
   for `0 < a < b`, `0 < ρ.re ≤ 1`, conjugate symmetry, quadratic decay, and the `(S², (S+1)²)` shell form.
2. **Exact 4-Point `L⁴` Algebraic Decomposition & Gaussian Paired Diagonal:**
   Expands `(2 * ∑ k ∈ I, (w k).re) ^ 4` into `I ×ˢ I ×ˢ I ×ˢ I` (`16` sign combinations), proves the exact
   Gaussian Wick-pairing identity `3 * V^2 - 6 * ∑ k ∈ I, ‖w k‖^4` (`V = 2 * ∑ k ∈ I, ‖w k‖^2`) with
   multiplicity correction on `k₁ = k₂ = k₃ = k₄`, and disjointly partitions non-paired off-diagonal 4-tuples
   into near-resonant (`|γ₁+γ₂+γ₃+γ₄| ≤ 2`, sub-bands `≤ 1/2` and `(1/2, 2]`) vs. oscillatory (`> 2`) clusters.
3. **Dyadic `L⁴` Pairing Bound & `Gate G6` Wiring:**
   Transfers dyadic paired-diagonal + absolute cluster-remainder bounds `< 1` on `[S₀, 2 * S₀]` (`S₀ ≥ 33`)
   to `DyadicFourPointZeroCorrelationContract`, `LegendreConjectureTarget`, `FirstIncidenceFloor`, and strict
   `lcmAnchor` shell jumps, linked to `GRH33`'s `fejerDiagL2Envelope`.
-/

-- ============================================================================
-- SECTION 1: CLOSED-FORM FEJER MELLIN EVALUATION, SYMMETRY & DECAY
-- ============================================================================

/-- **`R7.1a` (Closed-Form Fejér Mellin Evaluation, Conjugate Symmetry & Decay Bounds):** -/
theorem fejerMellinTransform_closed_form_and_symmetry {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    fejerMellinTransform a b ρ =
      ((a : ℂ) ^ (ρ + 1) - 2 * (((a + b) / 2 : ℝ) : ℂ) ^ (ρ + 1) + (b : ℂ) ^ (ρ + 1)) /
        ((((b - a) / 2 : ℝ) : ℂ) * ρ * (ρ + 1)) ∧
    fejerMellinTransform a b (starRingEnd ℂ ρ) = starRingEnd ℂ (fejerMellinTransform a b ρ) ∧
    ‖fejerMellinTransform a b (starRingEnd ℂ ρ)‖ = ‖fejerMellinTransform a b ρ‖ ∧
    fejerMellinTransform a b ρ + fejerMellinTransform a b (starRingEnd ℂ ρ) =
      ((2 * (fejerMellinTransform a b ρ).re : ℝ) : ℂ) ∧
    ‖fejerMellinTransform a b ρ‖ ≤ ((b - a) / 2) * a ^ (ρ.re - 1) ∧
    ‖fejerMellinTransform a b ρ‖ ≤ 4 * b ^ (ρ.re + 1) / (((b - a) / 2) * ‖ρ‖ * ‖ρ + 1‖) ∧
    ‖fejerMellinTransform a b ρ‖ ≤
      9 * ((b - a) / 2) * a ^ (ρ.re - 1) / (1 + |ρ.im| * (((b - a) / 2) / b)) ^ 2 := by
  have hex := fejerMellinTransform_exact_and_quadratic_decay ha hab hρ0 hρ1; dsimp only at hex
  have hconj := fejerMellinTransform_conj_symmetry ha hab ρ
  refine ⟨?_, hconj.1, hconj.2.1, hconj.2.2.1, hex.2.1, hex.2.2.1, hex.2.2.2⟩
  rw [hex.1]; ring

/-- **`R7.1b` (Legendre Shell `(S², (S+1)²)` Closed-Form Fejér Mellin Evaluation):** -/
theorem fejerMellinTransform_shell_closed_form {S : ℕ} (hS : 1 ≤ S) {ρ : ℂ} (hρ0 : 0 < ρ.re) (hρ1 : ρ.re ≤ 1) :
    let a : ℝ := ((S * S : ℕ) : ℝ); let b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
    fejerMellinTransform a b ρ =
      ((a : ℂ) ^ (ρ + 1) - 2 * (((S : ℝ) ^ 2 + (S : ℝ) + 1 / 2 : ℝ) : ℂ) ^ (ρ + 1) +
        (b : ℂ) ^ (ρ + 1)) / ((((S : ℝ) + 1 / 2 : ℝ) : ℂ) * ρ * (ρ + 1)) ∧
    fejerMellinTransform a b (starRingEnd ℂ ρ) = starRingEnd ℂ (fejerMellinTransform a b ρ) ∧
    ‖fejerMellinTransform a b ρ‖ ≤ ((S : ℝ) + 1 / 2) * ((S : ℝ) ^ 2) ^ (ρ.re - 1) ∧
    ‖fejerMellinTransform a b ρ‖ ≤
      9 * ((S : ℝ) + 1 / 2) * ((S : ℝ) ^ 2) ^ (ρ.re - 1) /
        (1 + |ρ.im| * (((S : ℝ) + 1 / 2) / (((S : ℝ) + 1) ^ 2))) ^ 2 := by
  dsimp only; set a : ℝ := ((S * S : ℕ) : ℝ); set b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
  have ha_pos : 0 < a := by dsimp only [a]; exact_mod_cast Nat.mul_pos hS hS
  have hab : a < b := by dsimp only [a, b]; exact_mod_cast (by nlinarith : S * S < (S + 1) * (S + 1))
  have ha_eq : a = (S : ℝ) ^ 2 := by dsimp only [a]; push_cast; ring
  have hb_eq : b = ((S : ℝ) + 1) ^ 2 := by dsimp only [b]; push_cast; ring
  have hM_eq : (a + b) / 2 = (S : ℝ) ^ 2 + (S : ℝ) + 1 / 2 := by rw [ha_eq, hb_eq]; ring
  have hD_eq : (b - a) / 2 = (S : ℝ) + 1 / 2 := by rw [ha_eq, hb_eq]; ring
  have hc := fejerMellinTransform_closed_form_and_symmetry ha_pos hab hρ0 hρ1
  refine ⟨?_, hc.2.1, ?_, ?_⟩
  · rw [hc.1, hM_eq, hD_eq]
  · rw [← ha_eq, ← hD_eq]; exact hc.2.2.2.2.1
  · rw [← ha_eq, ← hb_eq, ← hD_eq]; exact hc.2.2.2.2.2.2

-- ============================================================================
-- SECTION 2: 4-POINT L⁴ EXPANSION, GAUSSIAN WICK PAIRING & CLUSTER PARTITION
-- ============================================================================

def signBoolSet : Finset Bool := insert false {true}
def sign4Set : Finset (Bool × Bool × Bool × Bool) := signBoolSet ×ˢ signBoolSet ×ˢ signBoolSet ×ˢ signBoolSet
def fourTuples {ι : Type*} (I : Finset ι) : Finset (ι × ι × ι × ι) := I ×ˢ I ×ˢ I ×ˢ I
def signedVal (s : Bool) (z : ℂ) : ℂ := if s then z else starRingEnd ℂ z
def signedOrd (s : Bool) (x : ℝ) : ℝ := if s then x else -x
def signedFourProd {ι : Type*} (w : ι → ℂ) (t : ι × ι × ι × ι) (σ : Bool × Bool × Bool × Bool) : ℂ :=
  signedVal σ.1 (w t.1) * signedVal σ.2.1 (w t.2.1) * signedVal σ.2.2.1 (w t.2.2.1) * signedVal σ.2.2.2 (w t.2.2.2)
def ordSum4 {ι : Type*} (γ : ι → ℝ) (t : ι × ι × ι × ι) : ℝ := γ t.1 + γ t.2.1 + γ t.2.2.1 + γ t.2.2.2
def signedOrdSum4 {ι : Type*} (γ : ι → ℝ) (t : ι × ι × ι × ι) (σ : Bool × Bool × Bool × Bool) : ℝ :=
  signedOrd σ.1 (γ t.1) + signedOrd σ.2.1 (γ t.2.1) + signedOrd σ.2.2.1 (γ t.2.2.1) + signedOrd σ.2.2.2 (γ t.2.2.2)
def isWickPaired4Tuple {ι : Type*} (t : ι × ι × ι × ι) : Prop :=
  (t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2) ∨ (t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2) ∨ (t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1)
def isWickBalanced {ι : Type*} (t : ι × ι × ι × ι) (σ : Bool × Bool × Bool × Bool) : Prop :=
  (t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2 ∧ σ.1 ≠ σ.2.1 ∧ σ.2.2.1 ≠ σ.2.2.2) ∨
  (t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2 ∧ σ.1 ≠ σ.2.2.1 ∧ σ.2.1 ≠ σ.2.2.2) ∨
  (t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1 ∧ σ.1 ≠ σ.2.2.2 ∧ σ.2.1 ≠ σ.2.2.1)
noncomputable def pairedGaussianVariance {ι : Type*} (I : Finset ι) (w : ι → ℂ) : ℝ := 2 * ∑ k ∈ I, ‖w k‖ ^ 2
noncomputable def wickBalancedPairs {ι : Type*} (I : Finset ι) : Finset ((ι × ι × ι × ι) × (Bool × Bool × Bool × Bool)) :=
  ((fourTuples I) ×ˢ sign4Set).filter (fun p => isWickBalanced p.1 p.2)
noncomputable def nonWickSignedPairs {ι : Type*} (I : Finset ι) : Finset ((ι × ι × ι × ι) × (Bool × Bool × Bool × Bool)) :=
  ((fourTuples I) ×ˢ sign4Set).filter (fun p => ¬ isWickBalanced p.1 p.2)
noncomputable def wickPaired4Tuples {ι : Type*} (I : Finset ι) : Finset (ι × ι × ι × ι) := (fourTuples I).filter isWickPaired4Tuple
noncomputable def pairedUnbalancedPairs {ι : Type*} (I : Finset ι) : Finset ((ι × ι × ι × ι) × (Bool × Bool × Bool × Bool)) :=
  ((wickPaired4Tuples I) ×ˢ sign4Set).filter (fun p => ¬ isWickBalanced p.1 p.2)
noncomputable def offDiag4Tuples {ι : Type*} (I : Finset ι) : Finset (ι × ι × ι × ι) :=
  (fourTuples I).filter (fun t => ¬ isWickPaired4Tuple t)
noncomputable def nearResonantHalf4Tuples {ι : Type*} (I : Finset ι) (γ : ι → ℝ) : Finset (ι × ι × ι × ι) :=
  (offDiag4Tuples I).filter (fun t => |ordSum4 γ t| ≤ 1 / 2)
noncomputable def nearResonantMid4Tuples {ι : Type*} (I : Finset ι) (γ : ι → ℝ) : Finset (ι × ι × ι × ι) :=
  (offDiag4Tuples I).filter (fun t => 1 / 2 < |ordSum4 γ t| ∧ |ordSum4 γ t| ≤ 2)
noncomputable def nearResonant4Tuples {ι : Type*} (I : Finset ι) (γ : ι → ℝ) : Finset (ι × ι × ι × ι) :=
  (offDiag4Tuples I).filter (fun t => |ordSum4 γ t| ≤ 2)
noncomputable def oscillatory4Tuples {ι : Type*} (I : Finset ι) (γ : ι → ℝ) : Finset (ι × ι × ι × ι) :=
  (offDiag4Tuples I).filter (fun t => 2 < |ordSum4 γ t|)
noncomputable def fourRealProd {ι : Type*} (w : ι → ℂ) (t : ι × ι × ι × ι) : ℝ :=
  16 * (w t.1).re * (w t.2.1).re * (w t.2.2.1).re * (w t.2.2.2).re
noncomputable def fourPointOffDiagClusterAbsBound {ι : Type*} (I : Finset ι) (w : ι → ℂ) (γ : ι → ℝ) : ℝ :=
  |∑ p ∈ pairedUnbalancedPairs I, (signedFourProd w p.1 p.2).re| +
  |∑ t ∈ nearResonantHalf4Tuples I γ, fourRealProd w t| +
  |∑ t ∈ nearResonantMid4Tuples I γ, fourRealProd w t| +
  |∑ t ∈ oscillatory4Tuples I γ, fourRealProd w t|

private noncomputable def diag12 {ι : Type*} (w : ι → ℂ) (t : ι × ι × ι × ι) : ℝ :=
  if t.1 = t.2.1 ∧ t.2.2.1 = t.2.2.2 then 4 * ‖w t.1‖ ^ 2 * ‖w t.2.2.1‖ ^ 2 else 0
private noncomputable def diag13 {ι : Type*} (w : ι → ℂ) (t : ι × ι × ι × ι) : ℝ :=
  if t.1 = t.2.2.1 ∧ t.2.1 = t.2.2.2 then 4 * ‖w t.1‖ ^ 2 * ‖w t.2.1‖ ^ 2 else 0
private noncomputable def diag14 {ι : Type*} (w : ι → ℂ) (t : ι × ι × ι × ι) : ℝ :=
  if t.1 = t.2.2.2 ∧ t.2.1 = t.2.2.1 then 4 * ‖w t.1‖ ^ 2 * ‖w t.2.1‖ ^ 2 else 0
private noncomputable def diagAll {ι : Type*} (w : ι → ℂ) (t : ι × ι × ι × ι) : ℝ :=
  if t.1 = t.2.1 ∧ t.1 = t.2.2.1 ∧ t.1 = t.2.2.2 then 6 * ‖w t.1‖ ^ 4 else 0

private theorem b_ft : (false : Bool) ≠ true := fun h => by cases h
private theorem b_tf : (true : Bool) ≠ false := fun h => by cases h

private theorem sum_signBoolSet {α : Type*} [AddCommMonoid α] (f : Bool → α) :
    ∑ b ∈ signBoolSet, f b = f false + f true := by
  rw [signBoolSet, Finset.sum_insert (by simp), Finset.sum_singleton]

private theorem sum_sign4Set {α : Type*} [CommRing α] (f : Bool × Bool × Bool × Bool → α) :
    ∑ σ ∈ sign4Set, f σ =
      f (false, false, false, false) + f (false, false, false, true) + f (false, false, true, false) +
      f (false, false, true, true) + f (false, true, false, false) + f (false, true, false, true) +
      f (false, true, true, false) + f (false, true, true, true) + f (true, false, false, false) +
      f (true, false, false, true) + f (true, false, true, false) + f (true, false, true, true) +
      f (true, true, false, false) + f (true, true, false, true) + f (true, true, true, false) +
      f (true, true, true, true) := by
  unfold sign4Set; rw [Finset.sum_product, sum_signBoolSet]; simp_rw [Finset.sum_product, sum_signBoolSet]; ring

private theorem sum_fourTuples {ι α : Type*} [AddCommMonoid α] (I : Finset ι) (f : ι × ι × ι × ι → α) :
    ∑ t ∈ fourTuples I, f t = ∑ k₁ ∈ I, ∑ k₂ ∈ I, ∑ k₃ ∈ I, ∑ k₄ ∈ I, f (k₁, k₂, k₃, k₄) := by
  unfold fourTuples; rw [Finset.sum_product]; refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_product]; refine Finset.sum_congr rfl fun k₂ _ => ?_; rw [Finset.sum_product]

private theorem signedVal_pair_mul {s₁ s₂ : Bool} (h : s₁ ≠ s₂) (z : ℂ) :
    signedVal s₁ z * signedVal s₂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  cases s₁ <;> cases s₂
  · exact False.elim (h rfl)
  · simp only [signedVal, Bool.false_eq_true, ↓reduceIte]; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp only [signedVal, Bool.false_eq_true, ↓reduceIte]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · exact False.elim (h rfl)

private theorem signedOrd_pair_add {s₁ s₂ : Bool} (h : s₁ ≠ s₂) (x : ℝ) : signedOrd s₁ x + signedOrd s₂ x = 0 := by
  cases s₁ <;> cases s₂ <;> simp_all [signedOrd]

private theorem signedFourProd_pair12 {ι : Type*} (w : ι → ℂ) {k₁ k₂ : ι} {s₁ s₂ s₃ s₄ : Bool}
    (h12 : s₁ ≠ s₂) (h34 : s₃ ≠ s₄) :
    (signedFourProd w (k₁, k₁, k₂, k₂) (s₁, s₂, s₃, s₄)).re = ‖w k₁‖ ^ 2 * ‖w k₂‖ ^ 2 := by
  unfold signedFourProd; rw [mul_assoc (signedVal s₁ (w k₁) * signedVal s₂ (w k₁)),
    signedVal_pair_mul h12, signedVal_pair_mul h34, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem signedFourProd_pair13 {ι : Type*} (w : ι → ℂ) {k₁ k₂ : ι} {s₁ s₂ s₃ s₄ : Bool}
    (h13 : s₁ ≠ s₃) (h24 : s₂ ≠ s₄) :
    (signedFourProd w (k₁, k₂, k₁, k₂) (s₁, s₂, s₃, s₄)).re = ‖w k₁‖ ^ 2 * ‖w k₂‖ ^ 2 := by
  unfold signedFourProd
  rw [show signedVal s₁ (w k₁) * signedVal s₂ (w k₂) * signedVal s₃ (w k₁) * signedVal s₄ (w k₂) =
      (signedVal s₁ (w k₁) * signedVal s₃ (w k₁)) * (signedVal s₂ (w k₂) * signedVal s₄ (w k₂)) by ring,
    signedVal_pair_mul h13, signedVal_pair_mul h24, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem signedFourProd_pair14 {ι : Type*} (w : ι → ℂ) {k₁ k₂ : ι} {s₁ s₂ s₃ s₄ : Bool}
    (h14 : s₁ ≠ s₄) (h23 : s₂ ≠ s₃) :
    (signedFourProd w (k₁, k₂, k₂, k₁) (s₁, s₂, s₃, s₄)).re = ‖w k₁‖ ^ 2 * ‖w k₂‖ ^ 2 := by
  unfold signedFourProd
  rw [show signedVal s₁ (w k₁) * signedVal s₂ (w k₂) * signedVal s₃ (w k₂) * signedVal s₄ (w k₁) =
      (signedVal s₁ (w k₁) * signedVal s₄ (w k₁)) * (signedVal s₂ (w k₂) * signedVal s₃ (w k₂)) by ring,
    signedVal_pair_mul h14, signedVal_pair_mul h23, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem sum_sign4Set_signedFourProd {ι : Type*} (w : ι → ℂ) (t : ι × ι × ι × ι) :
    (∑ σ ∈ sign4Set, (signedFourProd w t σ).re) = fourRealProd w t := by
  have h1 : ∀ z : ℂ, signedVal false z + signedVal true z = ((2 * z.re : ℝ) : ℂ) := fun z => by
    simp only [signedVal, Bool.false_eq_true, ↓reduceIte, add_comm, Complex.add_conj]
  have hc : ∑ σ ∈ sign4Set, signedFourProd w t σ =
      ((2 * (w t.1).re : ℝ) : ℂ) * ((2 * (w t.2.1).re : ℝ) : ℂ) *
        ((2 * (w t.2.2.1).re : ℝ) : ℂ) * ((2 * (w t.2.2.2).re : ℝ) : ℂ) := by
    rw [sum_sign4Set]; unfold signedFourProd; rw [← h1 (w t.1), ← h1 (w t.2.1), ← h1 (w t.2.2.1), ← h1 (w t.2.2.2)]; ring
  have hc_re : (∑ σ ∈ sign4Set, signedFourProd w t σ).re = fourRealProd w t := by
    rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; unfold fourRealProd; ring
  rw [← Complex.re_sum, hc_re]

/-- **`R7.2a` (Exact 4-Point `L⁴` Expansion & `16`-Sign Decomposition):** -/
theorem l4_four_point_expansion {ι : Type*} (I : Finset ι) (w : ι → ℂ) :
    (2 * ∑ k ∈ I, (w k).re) ^ 4 =
      ∑ k₁ ∈ I, ∑ k₂ ∈ I, ∑ k₃ ∈ I, ∑ k₄ ∈ I, fourRealProd w (k₁, k₂, k₃, k₄) ∧
    (2 * ∑ k ∈ I, (w k).re) ^ 4 = ∑ t ∈ fourTuples I, ∑ σ ∈ sign4Set, (signedFourProd w t σ).re ∧
    (2 * ∑ k ∈ I, (w k).re) ^ 4 = ∑ p ∈ (fourTuples I) ×ˢ sign4Set, (signedFourProd w p.1 p.2).re := by
  set g : ι → ℂ := fun k => w k + starRingEnd ℂ (w k)
  have hsum_cast : ((2 * ∑ k ∈ I, (w k).re : ℝ) : ℂ) = ∑ k ∈ I, g k := by
    rw [Finset.mul_sum, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun k _ => (Complex.add_conj (w k)).symm
  have hpow4 : (((2 * ∑ k ∈ I, (w k).re) ^ 4 : ℝ) : ℂ) = (∑ k ∈ I, g k) ^ 4 := by rw [Complex.ofReal_pow, hsum_cast]
  have hexp : (∑ k ∈ I, g k) ^ 4 = ∑ k₁ ∈ I, ∑ k₂ ∈ I, ∑ k₃ ∈ I, ∑ k₄ ∈ I, g k₁ * g k₂ * g k₃ * g k₄ := by
    set S := ∑ k ∈ I, g k; rw [show S ^ 4 = S * (S * (S * S)) by ring, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_; rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_; rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₃ _ => ?_; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₄ _ => by ring
  have hg_re : ∀ t : ι × ι × ι × ι, (g t.1 * g t.2.1 * g t.2.2.1 * g t.2.2.2).re = fourRealProd w t := fun t => by
    have hgt : ∀ k : ι, g k = ((2 * (w k).re : ℝ) : ℂ) := fun k => Complex.add_conj (w k)
    rw [hgt t.1, hgt t.2.1, hgt t.2.2.1, hgt t.2.2.2, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re]; unfold fourRealProd; ring
  have h4 : (2 * ∑ k ∈ I, (w k).re) ^ 4 = ∑ k₁ ∈ I, ∑ k₂ ∈ I, ∑ k₃ ∈ I, ∑ k₄ ∈ I, fourRealProd w (k₁, k₂, k₃, k₄) := by
    have hre := congrArg Complex.re hpow4; rw [Complex.ofReal_re, hexp, Complex.re_sum] at hre; rw [hre]
    refine Finset.sum_congr rfl fun k₁ _ => ?_; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k₃ _ => ?_; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun k₄ _ => hg_re (k₁, k₂, k₃, k₄)
  have htup : (2 * ∑ k ∈ I, (w k).re) ^ 4 = ∑ t ∈ fourTuples I, ∑ σ ∈ sign4Set, (signedFourProd w t σ).re := by
    rw [h4, ← sum_fourTuples I (fourRealProd w)]
    exact Finset.sum_congr rfl fun t _ => (sum_sign4Set_signedFourProd w t).symm
  exact ⟨h4, htup, htup.trans (Finset.sum_product (fourTuples I) sign4Set (fun p => (signedFourProd w p.1 p.2).re)).symm⟩

private theorem inner_wick_sum_eq {ι : Type*} (w : ι → ℂ) (t : ι × ι × ι × ι) :
    ∑ σ ∈ sign4Set.filter (isWickBalanced t), (signedFourProd w t σ).re =
      diag12 w t + diag13 w t + diag14 w t - diagAll w t := by
  rcases t with ⟨k₁, k₂, k₃, k₄⟩
  have htf : ((true : Bool) = false) = False := eq_false b_tf
  have hft : ((false : Bool) = true) = False := eq_false b_ft
  have htt : ((true : Bool) = true) = True := eq_true rfl
  have hff : ((false : Bool) = false) = True := eq_true rfl
  rw [Finset.sum_filter, sum_sign4Set]
  by_cases hall : k₁ = k₂ ∧ k₁ = k₃ ∧ k₁ = k₄
  · obtain ⟨rfl, rfl, rfl⟩ := hall
    simp [isWickBalanced, diag12, diag13, diag14, diagAll]
    rw [signedFourProd_pair13 w (s₁ := false) (s₂ := false) (s₃ := true) (s₄ := true) b_ft b_ft,
      signedFourProd_pair12 w (s₁ := false) (s₂ := true) (s₃ := false) (s₄ := true) b_ft b_ft,
      signedFourProd_pair12 w (s₁ := false) (s₂ := true) (s₃ := true) (s₄ := false) b_ft b_tf,
      signedFourProd_pair12 w (s₁ := true) (s₂ := false) (s₃ := false) (s₄ := true) b_tf b_ft,
      signedFourProd_pair12 w (s₁ := true) (s₂ := false) (s₃ := true) (s₄ := false) b_tf b_tf,
      signedFourProd_pair13 w (s₁ := true) (s₂ := true) (s₃ := false) (s₄ := false) b_tf b_tf]; ring
  · by_cases h12_34 : k₁ = k₂ ∧ k₃ = k₄
    · obtain ⟨rfl, rfl⟩ := h12_34; have hne : k₁ ≠ k₃ := fun h => hall ⟨rfl, h, h⟩
      simp [isWickBalanced, diag12, diag13, diag14, diagAll, hne]
      rw [signedFourProd_pair12 w (s₁ := false) (s₂ := true) (s₃ := false) (s₄ := true) b_ft b_ft,
        signedFourProd_pair12 w (s₁ := false) (s₂ := true) (s₃ := true) (s₄ := false) b_ft b_tf,
        signedFourProd_pair12 w (s₁ := true) (s₂ := false) (s₃ := false) (s₄ := true) b_tf b_ft,
        signedFourProd_pair12 w (s₁ := true) (s₂ := false) (s₃ := true) (s₄ := false) b_tf b_tf]; ring
    · by_cases h13_24 : k₁ = k₃ ∧ k₂ = k₄
      · obtain ⟨rfl, rfl⟩ := h13_24; have hne : k₁ ≠ k₂ := fun h => hall ⟨h, rfl, h⟩
        simp [isWickBalanced, diag12, diag13, diag14, diagAll, hne, hne.symm]
        rw [signedFourProd_pair13 w (s₁ := false) (s₂ := false) (s₃ := true) (s₄ := true) b_ft b_ft,
          signedFourProd_pair13 w (s₁ := false) (s₂ := true) (s₃ := true) (s₄ := false) b_ft b_tf,
          signedFourProd_pair13 w (s₁ := true) (s₂ := false) (s₃ := false) (s₄ := true) b_tf b_ft,
          signedFourProd_pair13 w (s₁ := true) (s₂ := true) (s₃ := false) (s₄ := false) b_tf b_tf]; ring
      · by_cases h14_23 : k₁ = k₄ ∧ k₂ = k₃
        · obtain ⟨rfl, rfl⟩ := h14_23; have hne : k₁ ≠ k₂ := fun h => hall ⟨h, h, rfl⟩
          simp [isWickBalanced, diag12, diag13, diag14, diagAll, hne, hne.symm]
          rw [signedFourProd_pair14 w (s₁ := false) (s₂ := false) (s₃ := true) (s₄ := true) b_ft b_ft,
            signedFourProd_pair14 w (s₁ := false) (s₂ := true) (s₃ := false) (s₄ := true) b_ft b_tf,
            signedFourProd_pair14 w (s₁ := true) (s₂ := false) (s₃ := true) (s₄ := false) b_tf b_ft,
            signedFourProd_pair14 w (s₁ := true) (s₂ := true) (s₃ := false) (s₄ := false) b_tf b_tf]; ring
        · have hnot : ∀ σ, ¬ isWickBalanced (k₁, k₂, k₃, k₄) σ := fun σ h => by
            rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
            · exact h12_34 ⟨h1, h2⟩
            · exact h13_24 ⟨h1, h2⟩
            · exact h14_23 ⟨h1, h2⟩
          simp only [diag12, diag13, diag14, diagAll, eq_false (hnot _), eq_false h12_34,
            eq_false h13_24, eq_false h14_23, eq_false hall, ite_false]; ring

private theorem sum_ite_two_eq {ι : Type*} (I : Finset ι) {a b : ι} (ha : a ∈ I) (hb : b ∈ I) (c : ℝ) :
    ∑ k₁ ∈ I, ∑ k₂ ∈ I, (if a = k₁ ∧ b = k₂ then c else 0) = c := by
  have h : ∀ k₁ : ι, (∑ k₂ ∈ I, if a = k₁ ∧ b = k₂ then c else 0) = if a = k₁ then c else 0 := fun k₁ => by
    by_cases h1 : a = k₁
    · have hc : ∀ k₂ : ι, (if a = k₁ ∧ b = k₂ then c else 0) = if b = k₂ then c else 0 :=
        fun k₂ => by by_cases h2 : b = k₂ <;> simp [h1, h2]
      simp_rw [hc]; rw [Finset.sum_ite_eq]; simp [h1, hb]
    · simp [h1]
  rw [Finset.sum_congr rfl fun k₁ _ => h k₁, Finset.sum_ite_eq]; simp [ha]

private theorem sum_diag12_13_14_all {ι : Type*} (I : Finset ι) (w : ι → ℂ) :
    ∑ t ∈ fourTuples I, diag12 w t = pairedGaussianVariance I w ^ 2 ∧
    ∑ t ∈ fourTuples I, diag13 w t = pairedGaussianVariance I w ^ 2 ∧
    ∑ t ∈ fourTuples I, diag14 w t = pairedGaussianVariance I w ^ 2 ∧
    ∑ t ∈ fourTuples I, diagAll w t = 6 * ∑ k ∈ I, ‖w k‖ ^ 4 := by
  have hV2 : 4 * ∑ k₁ ∈ I, ∑ k₂ ∈ I, ‖w k₁‖ ^ 2 * ‖w k₂‖ ^ 2 = pairedGaussianVariance I w ^ 2 := by
    calc 4 * ∑ k₁ ∈ I, ∑ k₂ ∈ I, ‖w k₁‖ ^ 2 * ‖w k₂‖ ^ 2
        = 4 * ∑ k₁ ∈ I, ‖w k₁‖ ^ 2 * ∑ k₂ ∈ I, ‖w k₂‖ ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun k₁ _ => by rw [Finset.mul_sum]
      _ = 4 * ((∑ k₁ ∈ I, ‖w k₁‖ ^ 2) * ∑ k₂ ∈ I, ‖w k₂‖ ^ 2) := by rw [← Finset.sum_mul]
      _ = pairedGaussianVariance I w ^ 2 := by unfold pairedGaussianVariance; ring
  have hd12 : ∑ t ∈ fourTuples I, diag12 w t = pairedGaussianVariance I w ^ 2 := by
    rw [sum_fourTuples, ← hV2, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ hk₁ => ?_; rw [Finset.mul_sum]
    have hi : ∀ k₂ : ι, (∑ k₃ ∈ I, ∑ k₄ ∈ I, diag12 w (k₁, k₂, k₃, k₄)) =
        if k₁ = k₂ then ∑ k₃ ∈ I, 4 * ‖w k₁‖ ^ 2 * ‖w k₃‖ ^ 2 else 0 := fun k₂ => by
      by_cases h12 : k₁ = k₂
      · subst h12; simp; refine Finset.sum_congr rfl fun k₃ hk₃ => ?_
        simp_rw [show ∀ k₄ : ι, diag12 w (k₁, k₁, k₃, k₄) = if k₃ = k₄ then 4 * ‖w k₁‖ ^ 2 * ‖w k₃‖ ^ 2 else 0
          from fun k₄ => by unfold diag12; by_cases h34 : k₃ = k₄ <;> simp [h34]]
        rw [Finset.sum_ite_eq]; simp [hk₃]
      · simp [h12]; exact Finset.sum_eq_zero fun k₃ _ => Finset.sum_eq_zero fun k₄ _ => by unfold diag12; simp [h12]
    rw [Finset.sum_congr rfl fun k₂ _ => hi k₂, Finset.sum_ite_eq]; simp [hk₁]
    exact Finset.sum_congr rfl fun k₃ _ => by ring
  have hd13 : ∑ t ∈ fourTuples I, diag13 w t = pairedGaussianVariance I w ^ 2 := by
    rw [sum_fourTuples, ← hV2, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ hk₁ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
    simp_rw [diag13]; rw [sum_ite_two_eq I hk₁ hk₂ (4 * ‖w k₁‖ ^ 2 * ‖w k₂‖ ^ 2)]; ring
  have hd14 : ∑ t ∈ fourTuples I, diag14 w t = pairedGaussianVariance I w ^ 2 := by
    rw [sum_fourTuples, ← hV2, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ hk₁ => ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
    have hcon : ∀ k₃ k₄ : ι, diag14 w (k₁, k₂, k₃, k₄) = if k₂ = k₃ ∧ k₁ = k₄ then 4 * ‖w k₁‖ ^ 2 * ‖w k₂‖ ^ 2 else 0 :=
      fun k₃ k₄ => by by_cases h1 : k₂ = k₃ <;> by_cases h2 : k₁ = k₄ <;> simp [diag14, h1, h2]
    rw [Finset.sum_congr rfl fun k₃ _ => Finset.sum_congr rfl fun k₄ _ => hcon k₃ k₄,
      sum_ite_two_eq I hk₂ hk₁ (4 * ‖w k₁‖ ^ 2 * ‖w k₂‖ ^ 2)]; ring
  have hdAll : ∑ t ∈ fourTuples I, diagAll w t = 6 * ∑ k ∈ I, ‖w k‖ ^ 4 := by
    rw [sum_fourTuples, Finset.mul_sum]; refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
    have h3 : ∀ k₂ : ι, (∑ k₃ ∈ I, ∑ k₄ ∈ I, diagAll w (k₁, k₂, k₃, k₄)) = if k₁ = k₂ then 6 * ‖w k₁‖ ^ 4 else 0 :=
      fun k₂ => by
        by_cases h12 : k₁ = k₂
        · subst h12; simp
          have hcon : ∀ k₃ k₄ : ι, diagAll w (k₁, k₁, k₃, k₄) = if k₁ = k₃ ∧ k₁ = k₄ then 6 * ‖w k₁‖ ^ 4 else 0 :=
            fun k₃ k₄ => by unfold diagAll; simp
          rw [Finset.sum_congr rfl fun k₃ _ => Finset.sum_congr rfl fun k₄ _ => hcon k₃ k₄,
            sum_ite_two_eq I hk₁ hk₁ (6 * ‖w k₁‖ ^ 4)]
        · simp [h12]; exact Finset.sum_eq_zero fun k₃ _ => Finset.sum_eq_zero fun k₄ _ => by unfold diagAll; simp [h12]
    rw [Finset.sum_congr rfl fun k₂ _ => h3 k₂, Finset.sum_ite_eq]; simp [hk₁]
  exact ⟨hd12, hd13, hd14, hdAll⟩

private theorem isWickPaired_of_balanced {ι : Type*} {t : ι × ι × ι × ι}
    {σ : Bool × Bool × Bool × Bool} (h : isWickBalanced t σ) : isWickPaired4Tuple t := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- **`R7.2b` (Gaussian Wick-Pairing Diagonal Identity & Off-Diagonal Decomposition):** -/
theorem l4_gaussian_wick_pairing_identity {ι : Type*} (I : Finset ι) (w : ι → ℂ) (γ : ι → ℝ) :
    let V := pairedGaussianVariance I w
    (∑ p ∈ wickBalancedPairs I, (signedFourProd w p.1 p.2).re = 3 * V ^ 2 - 6 * ∑ k ∈ I, ‖w k‖ ^ 4) ∧
    (∀ p ∈ wickBalancedPairs I, signedOrdSum4 γ p.1 p.2 = 0) ∧
    (2 * ∑ k ∈ I, (w k).re) ^ 4 =
      (3 * V ^ 2 - 6 * ∑ k ∈ I, ‖w k‖ ^ 4) + ∑ p ∈ nonWickSignedPairs I, (signedFourProd w p.1 p.2).re ∧
    (2 * ∑ k ∈ I, (w k).re) ^ 4 =
      (3 * V ^ 2 - 6 * ∑ k ∈ I, ‖w k‖ ^ 4) +
        (∑ p ∈ pairedUnbalancedPairs I, (signedFourProd w p.1 p.2).re) + ∑ t ∈ offDiag4Tuples I, fourRealProd w t := by
  dsimp only
  have hwick_sum : ∑ p ∈ wickBalancedPairs I, (signedFourProd w p.1 p.2).re =
      3 * pairedGaussianVariance I w ^ 2 - 6 * ∑ k ∈ I, ‖w k‖ ^ 4 := by
    unfold wickBalancedPairs; rw [Finset.sum_filter, Finset.sum_product]
    have hcon : ∀ t ∈ fourTuples I, (∑ σ ∈ sign4Set, if isWickBalanced t σ then (signedFourProd w t σ).re else 0) =
        diag12 w t + diag13 w t + diag14 w t - diagAll w t := fun t _ => by rw [← Finset.sum_filter]; exact inner_wick_sum_eq w t
    rw [Finset.sum_congr rfl hcon]; simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    obtain ⟨h12, h13, h14, hAll⟩ := sum_diag12_13_14_all I w; linarith
  have hord0 : ∀ p ∈ wickBalancedPairs I, signedOrdSum4 γ p.1 p.2 = 0 := fun p hp => by
    have hbal := (Finset.mem_filter.mp hp).2; unfold signedOrdSum4
    rcases hbal with ⟨h1, h2, hs1, hs2⟩ | ⟨h1, h2, hs1, hs2⟩ | ⟨h1, h2, hs1, hs2⟩
    · rw [← h1, ← h2]; linarith [signedOrd_pair_add hs1 (γ p.1.1), signedOrd_pair_add hs2 (γ p.1.2.2.1)]
    · rw [← h1, ← h2]; linarith [signedOrd_pair_add hs1 (γ p.1.1), signedOrd_pair_add hs2 (γ p.1.2.1)]
    · rw [← h1, ← h2]; linarith [signedOrd_pair_add hs1 (γ p.1.1), signedOrd_pair_add hs2 (γ p.1.2.1)]
  have hsplit_nonwick : (2 * ∑ k ∈ I, (w k).re) ^ 4 =
      (3 * pairedGaussianVariance I w ^ 2 - 6 * ∑ k ∈ I, ‖w k‖ ^ 4) +
        ∑ p ∈ nonWickSignedPairs I, (signedFourProd w p.1 p.2).re := by
    rw [(l4_four_point_expansion I w).2.2,
      ← Finset.sum_filter_add_sum_filter_not ((fourTuples I) ×ˢ sign4Set) (fun p => isWickBalanced p.1 p.2)]
    change (∑ p ∈ wickBalancedPairs I, (signedFourProd w p.1 p.2).re) +
        ∑ p ∈ nonWickSignedPairs I, (signedFourProd w p.1 p.2).re = _; rw [hwick_sum]
  have hdisj_rem : Disjoint (pairedUnbalancedPairs I) ((offDiag4Tuples I) ×ˢ sign4Set) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 =>
      (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
        (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1).2
  have hunion_rem : pairedUnbalancedPairs I ∪ (offDiag4Tuples I) ×ˢ sign4Set = nonWickSignedPairs I := by
    ext p; simp only [pairedUnbalancedPairs, wickPaired4Tuples, offDiag4Tuples, nonWickSignedPairs,
      Finset.mem_union, Finset.mem_filter, Finset.mem_product]; constructor
    · rintro (⟨⟨⟨h1, _⟩, hs⟩, hnb⟩ | ⟨⟨h1, h2⟩, hs⟩)
      · exact ⟨⟨h1, hs⟩, hnb⟩
      · exact ⟨⟨h1, hs⟩, fun hb => h2 (isWickPaired_of_balanced hb)⟩
    · rintro ⟨⟨h1, hs⟩, hnb⟩; by_cases hp : isWickPaired4Tuple p.1
      · exact Or.inl ⟨⟨⟨h1, hp⟩, hs⟩, hnb⟩
      · exact Or.inr ⟨⟨h1, hp⟩, hs⟩
  have hoff_eq : ∑ p ∈ (offDiag4Tuples I) ×ˢ sign4Set, (signedFourProd w p.1 p.2).re =
      ∑ t ∈ offDiag4Tuples I, fourRealProd w t := by
    rw [Finset.sum_product]; exact Finset.sum_congr rfl fun t _ => sum_sign4Set_signedFourProd w t
  refine ⟨hwick_sum, hord0, hsplit_nonwick, ?_⟩
  rw [hsplit_nonwick, ← hunion_rem, Finset.sum_union hdisj_rem, hoff_eq]; ring

private theorem sum_cluster_partition {α : Type*} (S : Finset α) (ord : α → ℝ) (f : α → ℝ) :
    let bandHalf := S.filter (fun x => |ord x| ≤ 1 / 2); let bandMid := S.filter (fun x => 1 / 2 < |ord x| ∧ |ord x| ≤ 2)
    let nearRes := S.filter (fun x => |ord x| ≤ 2); let osc := S.filter (fun x => 2 < |ord x|)
    Disjoint bandHalf bandMid ∧ bandHalf ∪ bandMid = nearRes ∧ Disjoint nearRes osc ∧ nearRes ∪ osc = S ∧
    ∑ x ∈ nearRes, f x = (∑ x ∈ bandHalf, f x) + (∑ x ∈ bandMid, f x) ∧
    ∑ x ∈ S, f x = (∑ x ∈ nearRes, f x) + (∑ x ∈ osc, f x) ∧
    ∑ x ∈ S, f x = (∑ x ∈ bandHalf, f x) + (∑ x ∈ bandMid, f x) + (∑ x ∈ osc, f x) := by
  dsimp only; set bandHalf := S.filter (fun x => |ord x| ≤ 1 / 2)
  set bandMid := S.filter (fun x => 1 / 2 < |ord x| ∧ |ord x| ≤ 2)
  set nearRes := S.filter (fun x => |ord x| ≤ 2); set osc := S.filter (fun x => 2 < |ord x|)
  have hd1 : Disjoint bandHalf bandMid := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    simp only [bandHalf, bandMid, Finset.mem_filter] at hx1 hx2; linarith
  have hu1 : bandHalf ∪ bandMid = nearRes := by
    ext x; simp only [bandHalf, bandMid, nearRes, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (⟨hS, hle⟩ | ⟨hS, _, hle⟩) <;> exact ⟨hS, by linarith⟩
    · rintro ⟨hS, hle⟩; by_cases h12 : |ord x| ≤ 1 / 2
      · exact Or.inl ⟨hS, h12⟩
      · exact Or.inr ⟨hS, lt_of_not_ge h12, hle⟩
  have hd2 : Disjoint nearRes osc := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    simp only [nearRes, osc, Finset.mem_filter] at hx1 hx2; linarith
  have hu2 : nearRes ∪ osc = S := by
    ext x; simp only [nearRes, osc, Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
    · intro hS; by_cases h2 : |ord x| ≤ 2
      · exact Or.inl ⟨hS, h2⟩
      · exact Or.inr ⟨hS, lt_of_not_ge h2⟩
  have hs1 : ∑ x ∈ nearRes, f x = (∑ x ∈ bandHalf, f x) + (∑ x ∈ bandMid, f x) := by rw [← hu1, Finset.sum_union hd1]
  have hs2 : ∑ x ∈ S, f x = (∑ x ∈ nearRes, f x) + (∑ x ∈ osc, f x) := by rw [← hu2, Finset.sum_union hd2]
  exact ⟨hd1, hu1, hd2, hu2, hs1, hs2, by rw [hs2, hs1]⟩

/-- **`R7.2c` (Disjoint Near-Resonant / Oscillatory 4-Tuple Partition & `L⁴` Upper Bound):** -/
theorem offDiag4Tuples_cluster_partition_and_l4_bound {ι : Type*} (I : Finset ι) (w : ι → ℂ) (γ : ι → ℝ) :
    Disjoint (nearResonantHalf4Tuples I γ) (nearResonantMid4Tuples I γ) ∧
    nearResonantHalf4Tuples I γ ∪ nearResonantMid4Tuples I γ = nearResonant4Tuples I γ ∧
    Disjoint (nearResonant4Tuples I γ) (oscillatory4Tuples I γ) ∧
    nearResonant4Tuples I γ ∪ oscillatory4Tuples I γ = offDiag4Tuples I ∧
    (∀ f : ι × ι × ι × ι → ℝ, ∑ t ∈ offDiag4Tuples I, f t =
      (∑ t ∈ nearResonantHalf4Tuples I γ, f t) +
      (∑ t ∈ nearResonantMid4Tuples I γ, f t) + (∑ t ∈ oscillatory4Tuples I γ, f t)) ∧
    (2 * ∑ k ∈ I, (w k).re) ^ 4 =
      (3 * (pairedGaussianVariance I w) ^ 2 - 6 * ∑ k ∈ I, ‖w k‖ ^ 4) +
        (∑ p ∈ pairedUnbalancedPairs I, (signedFourProd w p.1 p.2).re) +
        (∑ t ∈ nearResonantHalf4Tuples I γ, fourRealProd w t) +
        (∑ t ∈ nearResonantMid4Tuples I γ, fourRealProd w t) +
        (∑ t ∈ oscillatory4Tuples I γ, fourRealProd w t) ∧
    (2 * ∑ k ∈ I, (w k).re) ^ 4 ≤ 3 * (pairedGaussianVariance I w) ^ 2 + fourPointOffDiagClusterAbsBound I w γ := by
  have hpart := fun f => sum_cluster_partition (offDiag4Tuples I) (ordSum4 γ) f
  have eHalf : {x ∈ offDiag4Tuples I | |ordSum4 γ x| ≤ 1 / 2} = nearResonantHalf4Tuples I γ := by ext x; simp [nearResonantHalf4Tuples]
  have eMid : {x ∈ offDiag4Tuples I | 1 / 2 < |ordSum4 γ x| ∧ |ordSum4 γ x| ≤ 2} = nearResonantMid4Tuples I γ := by ext x; simp [nearResonantMid4Tuples]
  have eNear : {x ∈ offDiag4Tuples I | |ordSum4 γ x| ≤ 2} = nearResonant4Tuples I γ := by ext x; simp [nearResonant4Tuples]
  have eOsc : {x ∈ offDiag4Tuples I | 2 < |ordSum4 γ x|} = oscillatory4Tuples I γ := by ext x; simp [oscillatory4Tuples]
  have h0 := hpart (fourRealProd w); dsimp only at h0
  rw [eHalf, eMid, eNear, eOsc] at h0
  have hdecomp : (2 * ∑ k ∈ I, (w k).re) ^ 4 =
      (3 * (pairedGaussianVariance I w) ^ 2 - 6 * ∑ k ∈ I, ‖w k‖ ^ 4) +
        (∑ p ∈ pairedUnbalancedPairs I, (signedFourProd w p.1 p.2).re) +
        (∑ t ∈ nearResonantHalf4Tuples I γ, fourRealProd w t) +
        (∑ t ∈ nearResonantMid4Tuples I γ, fourRealProd w t) +
        (∑ t ∈ oscillatory4Tuples I γ, fourRealProd w t) := by
    have h4 := (l4_gaussian_wick_pairing_identity I w γ).2.2.2
    rw [h4]; change _ + _ + ∑ t ∈ offDiag4Tuples I, fourRealProd w t = _; rw [h0.2.2.2.2.2.2]; ring
  have h4nn : 0 ≤ 6 * ∑ k ∈ I, ‖w k‖ ^ 4 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => pow_nonneg (norm_nonneg (w k)) 4)
  have hub : (2 * ∑ k ∈ I, (w k).re) ^ 4 ≤
      3 * (pairedGaussianVariance I w) ^ 2 + fourPointOffDiagClusterAbsBound I w γ := by
    rw [hdecomp]; unfold fourPointOffDiagClusterAbsBound
    linarith [h4nn, le_abs_self (∑ p ∈ pairedUnbalancedPairs I, (signedFourProd w p.1 p.2).re),
      le_abs_self (∑ t ∈ nearResonantHalf4Tuples I γ, fourRealProd w t),
      le_abs_self (∑ t ∈ nearResonantMid4Tuples I γ, fourRealProd w t),
      le_abs_self (∑ t ∈ oscillatory4Tuples I γ, fourRealProd w t)]
  refine ⟨h0.1, ?_, h0.2.2.1, ?_, fun f => by have hf := (hpart f).2.2.2.2.2.2; rwa [eHalf, eMid, eOsc] at hf, hdecomp, hub⟩
  · convert h0.2.1
  · convert h0.2.2.2.1

-- ============================================================================
-- SECTION 3: DYADIC L⁴ PAIRING BOUND, GRH33 ENVELOPE & GATE G6 WIRING
-- ============================================================================

/-- Dyadic paired-diagonal + off-diagonal cluster remainder hypothesis (`S₀ ≥ 33`). -/
abbrev DyadicFourPointPairingHyp {ι : Type*} (I : ℕ → Finset ι) (w : ℕ → ι → ℂ) (γ : ι → ℝ) : Prop :=
  (∀ S₀ : ℕ, 33 ≤ S₀ →
    (∀ s ∈ Finset.Icc S₀ (2 * S₀), -(smoothedShellPsiSum s - ((s : ℝ) + 1 / 2)) ≤ |2 * ∑ k ∈ I s, (w s k).re|) ∧
    ∑ s ∈ Finset.Icc S₀ (2 * S₀),
      (3 * (pairedGaussianVariance (I s) (w s)) ^ 2 + fourPointOffDiagClusterAbsBound (I s) (w s) γ) / shellMargin s ^ 4 < 1) ∨
  (∀ S₀ : ℕ, 33 ≤ S₀ →
    (∀ s ∈ Finset.Icc S₀ (2 * S₀), -(hannShellPsiSum s - ((s : ℝ) + 1 / 2)) ≤ |2 * ∑ k ∈ I s, (w s k).re|) ∧
    ∑ s ∈ Finset.Icc S₀ (2 * S₀),
      (3 * (pairedGaussianVariance (I s) (w s)) ^ 2 + fourPointOffDiagClusterAbsBound (I s) (w s) γ) / shellMargin s ^ 4 < 1)

/-- **`R7.3a` (Pointwise & Dyadic Normalized `L⁴` Bound from Paired Diagonal + Cluster Remainder):** -/
theorem dyadic_l4_sum_lt_one_of_pairing_bound {ι : Type*}
    (Δ : ℕ → ℝ) (I : ℕ → Finset ι) (w : ℕ → ι → ℂ) (γ : ι → ℝ) {S₀ : ℕ} (_hS₀ : 33 ≤ S₀)
    (hDef : ∀ s ∈ Finset.Icc S₀ (2 * S₀), -(Δ s) ≤ |2 * ∑ k ∈ I s, (w s k).re|)
    (hBound : ∑ s ∈ Finset.Icc S₀ (2 * S₀),
      (3 * (pairedGaussianVariance (I s) (w s)) ^ 2 + fourPointOffDiagClusterAbsBound (I s) (w s) γ) / shellMargin s ^ 4 < 1) :
    ∑ s ∈ Finset.Icc S₀ (2 * S₀), (max 0 (-(Δ s)) / shellMargin s) ^ 4 < 1 := by
  have hpt : ∀ s ∈ Finset.Icc S₀ (2 * S₀), (max 0 (-(Δ s)) / shellMargin s) ^ 4 ≤
      (3 * (pairedGaussianVariance (I s) (w s)) ^ 2 + fourPointOffDiagClusterAbsBound (I s) (w s) γ) / shellMargin s ^ 4 :=
    fun s hs => by
      have hs1 : 1 ≤ s := by have := (Finset.mem_Icc.mp hs).1; linarith
      have hm_pos : 0 < shellMargin s := shellMargin_pos hs1
      have hpow_le : max 0 (-(Δ s)) ^ 4 ≤ (2 * ∑ k ∈ I s, (w s k).re) ^ 4 :=
        (pow_le_pow_left₀ (le_max_left 0 _) (max_le (abs_nonneg _) (hDef s hs)) 4).trans_eq
          (by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs])
      rw [div_pow]
      exact div_le_div_of_nonneg_right
        (hpow_le.trans (offDiag4Tuples_cluster_partition_and_l4_bound (I s) (w s) γ).2.2.2.2.2.2) (pow_nonneg hm_pos.le 4)
  exact (Finset.sum_le_sum hpt).trans_lt hBound

/-- **`R7.3b` (Dyadic 4-Point Pairing Bound Discharges `DyadicFourPointZeroCorrelationContract`):** -/
theorem dyadic_l4_pairing_bound_implies_contract {ι : Type*}
    (I : ℕ → Finset ι) (w : ℕ → ι → ℂ) (γ : ι → ℝ) (hHyp : DyadicFourPointPairingHyp I w γ) :
    DyadicFourPointZeroCorrelationContract := by
  rcases hHyp with hFej | hHan
  · exact Or.inl fun S₀ hS₀ => dyadic_l4_sum_lt_one_of_pairing_bound
      (fun s => smoothedShellPsiSum s - ((s : ℝ) + 1 / 2)) I w γ hS₀ (hFej S₀ hS₀).1 (hFej S₀ hS₀).2
  · exact Or.inr fun S₀ hS₀ => dyadic_l4_sum_lt_one_of_pairing_bound
      (fun s => hannShellPsiSum s - ((s : ℝ) + 1 / 2)) I w γ hS₀ (hHan S₀ hS₀).1 (hHan S₀ hS₀).2

/-- **`R7.3c` (Full `Gate G6` Closure Wiring: `LegendreConjectureTarget`, `FirstIncidenceFloor` & `lcmAnchor`):** -/
theorem legendre_gateG6_closure_of_dyadic_l4_pairing {ι : Type*}
    (I : ℕ → Finset ι) (w : ℕ → ι → ℂ) (γ : ι → ℝ) (hHyp : DyadicFourPointPairingHyp I w γ) :
    DyadicFourPointZeroCorrelationContract ∧ LegendreConjectureTarget ∧
    (∀ {p : ℕ}, p.Prime →
      (∃ q : ℕ, p < q ∧ q < 2 * p ∧ q ≤ p + 4 * Nat.sqrt p + 2 ∧ q.Prime) ∧
      (∀ primes : List ℕ, (∀ r ∈ primes, 2 ≤ r ∧ r ≤ p) →
        nextPrimeGapNat primes p ≤ 4 * Nat.sqrt p + 2 ∧ nextPrimeNat primes p ≤ p + 4 * Nat.sqrt p + 2)) ∧
    (∀ {g : ℕ}, 3 ≤ g → FirstIncidenceFloor g (((g - 3) / 4 + 1) ^ 2 + 1)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ p₁ p₂ : ℕ, p₁.Prime → p₂.Prime →
      p₁ ≤ N * N → (N + 1) * (N + 1) ≤ p₂ → ∃ q : ℕ, p₁ < q ∧ q < p₂ ∧ q.Prime) ∧
    (∀ S : ℕ, 33 ≤ S → lcmAnchor (S * S) < lcmAnchor ((S + 1) * (S + 1) - 1)) ∧
    (∀ S₀ : ℕ, 33 ≤ S₀ → ((S₀ : ℝ) + 1 / 2) ^ 2 < (1 / 3 : ℝ) * (S₀ : ℝ) ^ 2 * Real.log (S₀ : ℝ)) :=
  let hC := dyadic_l4_pairing_bound_implies_contract I w γ hHyp
  ⟨hC, legendreConjectureTarget_of_dyadicFourPointZeroCorrelationContract hC⟩

/-- **`R7.3d` (`GRH33` Critical-Line Diagonal Link: `pairedGaussianVariance = fejerPairedDiagEnergy`):** -/
theorem fejer_criticalLine_pairedGaussianVariance_eq_and_grh33_bound
    (Z_pos : Finset ℂ) {S : ℕ} (hS : 36 ≤ S)
    (hEnv : fejerPairedDiagEnergy Z_pos ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ) ≤ 2 * fejerDiagL2Envelope S) :
    pairedGaussianVariance Z_pos (fejerMellinTransform ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ)) =
      fejerPairedDiagEnergy Z_pos ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ) ∧
    pairedGaussianVariance Z_pos (fejerMellinTransform ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ)) ≤
      (31 / 5 : ℝ) * (S : ℝ) * Real.log (S : ℝ) ∧
    3 * (pairedGaussianVariance Z_pos (fejerMellinTransform ((S * S : ℕ) : ℝ) (((S + 1) * (S + 1) : ℕ) : ℝ))) ^ 2 ≤
      3 * ((31 / 5 : ℝ) * (S : ℝ) * Real.log (S : ℝ)) ^ 2 := by
  set a : ℝ := ((S * S : ℕ) : ℝ); set b : ℝ := (((S + 1) * (S + 1) : ℕ) : ℝ)
  have heq : pairedGaussianVariance Z_pos (fejerMellinTransform a b) = fejerPairedDiagEnergy Z_pos a b := rfl
  have hle : pairedGaussianVariance Z_pos (fejerMellinTransform a b) ≤ (31 / 5 : ℝ) * (S : ℝ) * Real.log (S : ℝ) :=
    heq ▸ hEnv.trans (fejerDiagL2Envelope_le_three_point_one_S_log_S_and_beats_mainSq hS).2.2.1
  have hnn : 0 ≤ pairedGaussianVariance Z_pos (fejerMellinTransform a b) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨heq, hle, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle 2) (by norm_num)⟩

-- ============================================================================
-- SECTION 4: MASTER SUMMARY
-- ============================================================================

/-- **Master Summary (`R7`): Smoothed Legendre `L⁴` Zeta Four-Point Bridge (`fejerMellin`, Wick Pairing & `Gate G6`):** -/
theorem smoothed_legendre_l4_zeta_four_point_summary :
    (∀ {a b : ℝ}, 0 < a → a < b → ∀ {ρ : ℂ}, 0 < ρ.re → ρ.re ≤ 1 →
      fejerMellinTransform a b ρ =
        ((a : ℂ) ^ (ρ + 1) - 2 * (((a + b) / 2 : ℝ) : ℂ) ^ (ρ + 1) + (b : ℂ) ^ (ρ + 1)) /
          ((((b - a) / 2 : ℝ) : ℂ) * ρ * (ρ + 1)) ∧
      fejerMellinTransform a b (starRingEnd ℂ ρ) = starRingEnd ℂ (fejerMellinTransform a b ρ) ∧
      ‖fejerMellinTransform a b ρ‖ ≤ 9 * ((b - a) / 2) * a ^ (ρ.re - 1) / (1 + |ρ.im| * (((b - a) / 2) / b)) ^ 2) ∧
    (∀ {ι : Type*} (I : Finset ι) (w : ι → ℂ) (γ : ι → ℝ),
      let V := pairedGaussianVariance I w
      ∑ p ∈ wickBalancedPairs I, (signedFourProd w p.1 p.2).re = 3 * V ^ 2 - 6 * ∑ k ∈ I, ‖w k‖ ^ 4 ∧
      (2 * ∑ k ∈ I, (w k).re) ^ 4 =
        (3 * V ^ 2 - 6 * ∑ k ∈ I, ‖w k‖ ^ 4) +
          (∑ p ∈ pairedUnbalancedPairs I, (signedFourProd w p.1 p.2).re) +
          (∑ t ∈ nearResonantHalf4Tuples I γ, fourRealProd w t) +
          (∑ t ∈ nearResonantMid4Tuples I γ, fourRealProd w t) +
          (∑ t ∈ oscillatory4Tuples I γ, fourRealProd w t) ∧
      (2 * ∑ k ∈ I, (w k).re) ^ 4 ≤ 3 * V ^ 2 + fourPointOffDiagClusterAbsBound I w γ) ∧
    (∀ {ι : Type*} (I : ℕ → Finset ι) (w : ℕ → ι → ℂ) (γ : ι → ℝ),
      DyadicFourPointPairingHyp I w γ →
      DyadicFourPointZeroCorrelationContract ∧ LegendreConjectureTarget ∧
      (∀ {g : ℕ}, 3 ≤ g → FirstIncidenceFloor g (((g - 3) / 4 + 1) ^ 2 + 1)) ∧
      (∀ S : ℕ, 33 ≤ S → lcmAnchor (S * S) < lcmAnchor ((S + 1) * (S + 1) - 1))) := by
  refine ⟨fun {_ _} ha hab {_} hρ0 hρ1 => ?_, fun {ι} I w γ => ?_, fun {ι} I w γ hHyp => ?_⟩
  · have h := fejerMellinTransform_closed_form_and_symmetry ha hab hρ0 hρ1
    exact ⟨h.1, h.2.1, h.2.2.2.2.2.2⟩
  · exact ⟨(l4_gaussian_wick_pairing_identity I w γ).1,
      (offDiag4Tuples_cluster_partition_and_l4_bound I w γ).2.2.2.2.2⟩
  · have hg := legendre_gateG6_closure_of_dyadic_l4_pairing I w γ hHyp
    exact ⟨hg.1, hg.2.1, hg.2.2.2.1, hg.2.2.2.2.2.1⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.SmoothedLegendreL4ZetaFourPointBridge
