module

public import RiemannHypothesis.Research.SquierPsi1BurauLocalEulerFactorBridge
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SquierLDLMetricTransportAndNewtonBridge

open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryFiveUPDualProcessionBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.RiemannHypothesis.Research.SquierPsi1BurauLocalEulerFactorBridge
open Matrix

/-! # Squier `LDL^†` Metric Transport, Decoupled Blocks & Complex Newton Annihilation

Pure-discrete algebraic bridge (`LAW-4`, `0` `ℝ`/`ℂ` imports):
1. Formal `R6-GUARD-S3` untransported moving-seed defect (`4 + i` vs `5 + 2i`);
2. Pure-`GaussRat` `LDL^†` factorization `squierH3 s = squierL3 s * squierD3 (2 * s.re) * (squierL3 s)†`,
   explicit inverses, diagonal sheared unitarity, moving-prime metric transport
   `T₁₂† * H₂⁻¹ * T₁₂ = H₁⁻¹`, and closed moving-prime loop laws;
3. Formal `R6-GUARD-S2` fixed-seed decoupled blocks `W_R ⊕ W_S ⊕ W_C`;
4. Order-`(e + 1)` Complex Newton twisted-difference annihilation `(twistedDiff ω)^[e + 1]` on
   polynomial-modulated sequences `j ↦ ω^j * P(j)` over `CommRing`, `GaussRat`, and `EisenRat`. -/

private lemma forall_fin1 {P : Fin 1 → Prop} (h0 : P 0) : ∀ i : Fin 1, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, fun i => i.elim0⟩
private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, forall_fin1 h1⟩
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, forall_fin2 h1 h2⟩

theorem gaussMatDag_dag {m n : ℕ} (A : Matrix (Fin m) (Fin n) GaussRat) :
    gaussMatDag (gaussMatDag A) = A := by apply Matrix.ext; intro i j; simp [gaussMatDag]

theorem gaussMatDag_one (n : ℕ) : gaussMatDag (1 : Matrix (Fin n) (Fin n) GaussRat) = 1 := by
  apply Matrix.ext; intro i j; by_cases hij : i = j
  · subst hij; simp [gaussMatDag]
  · simp [gaussMatDag, Matrix.one_apply, hij, Ne.symm hij]

theorem gaussMatDag_mul {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) GaussRat) (B : Matrix (Fin k) (Fin n) GaussRat) :
    gaussMatDag (A * B) = gaussMatDag B * gaussMatDag A := by
  apply Matrix.ext; intro i j; simp only [gaussMatDag, Matrix.of_apply, Matrix.mul_apply]
  have hsum : ∀ (s : Finset (Fin k)) (f : Fin k → GaussRat),
      gaussRatConj (∑ r ∈ s, f r) = ∑ r ∈ s, gaussRatConj (f r) := fun s f => by
    induction s using Finset.induction with | empty => simp | insert a s ha ih => simp [ha, ih]
  rw [hsum]; refine Finset.sum_congr rfl fun r _ => ?_; rw [gaussRatConj_mul, mul_comm]

theorem gaussMatDag_diagonal {n : ℕ} (d : Fin n → GaussRat) :
    gaussMatDag (Matrix.diagonal d) = Matrix.diagonal (fun i => gaussRatConj (d i)) := by
  apply Matrix.ext; intro i j; by_cases hij : i = j
  · subst hij; simp [gaussMatDag]
  · simp [gaussMatDag, Matrix.diagonal_apply_ne, hij, Ne.symm hij]

-- ============================================================================
-- SECTION 1: FORMAL `R6-GUARD-S3` UNTRANSPORTED MOVING-SEED DEFECT
-- ============================================================================

/-- Untransported two-prime Burau word mixing `4 + i` (`p = 17`) and `5 + 2i` (`p = 29`). -/
def wBadMovingSeed : Matrix (Fin 3) (Fin 3) GaussRat :=
  burauMat 3 0 (squierSplitS ⟨4, 1⟩ ^ 2) * burauMat 3 1 (squierSplitS ⟨5, 2⟩ ^ 2)

/-- Hermitian metric defect `W * H_3(s) * W† - H_3(s)` with respect to a fixed seed `s`. -/
def squierDefect (s : GaussRat) (W : Matrix (Fin 3) (Fin 3) GaussRat) :
    Matrix (Fin 3) (Fin 3) GaussRat :=
  W * squierH3 s * gaussMatDag W - squierH3 s

theorem squierSplitS_5_2_sq :
    squierSplitS ⟨5, 2⟩ = ⟨21 / 29, 20 / 29⟩ ∧ squierSplitS ⟨5, 2⟩ ^ 2 = ⟨41 / 841, 840 / 841⟩ := by
  have hs52 : squierSplitS ⟨5, 2⟩ = ⟨21 / 29, 20 / 29⟩ := by
    unfold squierSplitS gaussRatOfInt gaussRatScaleQ gaussNormSq; rw [pow_two]; ext <;> simp <;> norm_num
  refine ⟨hs52, ?_⟩; rw [hs52, pow_two]; ext <;> simp <;> norm_num

/-- Exact trace, determinant, and self-inversive quadratic defect for `wBadMovingSeed`. -/
theorem wBadMovingSeed_trace_det :
    let tA := squierSplitS ⟨4, 1⟩ ^ 2; let tB := squierSplitS ⟨5, 2⟩ ^ 2
    Matrix.trace wBadMovingSeed - 1 = -tB ∧ wBadMovingSeed.det = tA * tB ∧
    (Matrix.trace wBadMovingSeed - 1) -
      wBadMovingSeed.det * gaussRatConj (Matrix.trace wBadMovingSeed - 1) = tA - tB ∧
    tA - tB = ⟨123552 / 243049, -40920 / 243049⟩ := by
  intro tA tB
  have htA : tA = ⟨161 / 289, 240 / 289⟩ := squierSplitS_cone_and_17_witness.2.2.1
  have htB : tB = ⟨41 / 841, 840 / 841⟩ := squierSplitS_5_2_sq.2
  have htr : Matrix.trace wBadMovingSeed - 1 = -tB := by
    change Matrix.trace (burauMat 3 0 tA * burauMat 3 1 tB) - 1 = -tB
    rw [(burauMat_three_eq tA).1, (burauMat_three_eq tB).2.1]
    unfold Matrix.trace; simp [Matrix.diag_apply, Fin.sum_univ_three]
  have hdet : wBadMovingSeed.det = tA * tB := by
    change (burauMat 3 0 tA * burauMat 3 1 tB).det = tA * tB
    rw [Matrix.det_mul, burauMat_det, burauMat_det]; ring
  have hmulB : tB * gaussRatConj tB = 1 :=
    gaussRat_unit_mul_conj (by rw [htB]; unfold gaussRatNormSq; norm_num)
  have hdef : (Matrix.trace wBadMovingSeed - 1) -
      wBadMovingSeed.det * gaussRatConj (Matrix.trace wBadMovingSeed - 1) = tA - tB := by
    rw [htr, hdet, gaussRatConj_neg]
    calc -tB - (tA * tB) * (-gaussRatConj tB) = -tB + tA * (tB * gaussRatConj tB) := by ring
      _ = tA - tB := by rw [hmulB]; ring
  exact ⟨htr, hdet, hdef, by rw [htA, htB]; ext <;> simp <;> norm_num⟩

/-- **`R6-GUARD-S3` (Moving-Seed Without Transport Breaks Unit-Circle & Metric Invariance):** -/
theorem r6_guard_s3_moving_seed_defect :
    ((Matrix.trace wBadMovingSeed - 1) -
      wBadMovingSeed.det * gaussRatConj (Matrix.trace wBadMovingSeed - 1) =
        ⟨123552 / 243049, -40920 / 243049⟩) ∧
    ((Matrix.trace wBadMovingSeed - 1) -
      wBadMovingSeed.det * gaussRatConj (Matrix.trace wBadMovingSeed - 1) ≠ 0) ∧
    squierDefect (squierSplitS ⟨4, 1⟩) wBadMovingSeed ≠ 0 := by
  have htd := wBadMovingSeed_trace_det
  have hself := htd.2.2.1.trans htd.2.2.2
  have hself_ne : (Matrix.trace wBadMovingSeed - 1) -
      wBadMovingSeed.det * gaussRatConj (Matrix.trace wBadMovingSeed - 1) ≠ 0 := fun h0 => by
    have hre := congrArg GaussRat.re h0; rw [hself] at hre; norm_num at hre
  have hsA : squierSplitS ⟨4, 1⟩ = ⟨15 / 17, 8 / 17⟩ := squierSplitS_cone_and_17_witness.2.1
  have htA : squierSplitS ⟨4, 1⟩ ^ 2 = ⟨161 / 289, 240 / 289⟩ := squierSplitS_cone_and_17_witness.2.2.1
  have htB : squierSplitS ⟨5, 2⟩ ^ 2 = ⟨41 / 841, 840 / 841⟩ := squierSplitS_5_2_sq.2
  have hmat : wBadMovingSeed =
      !![-⟨161 / 289, 240 / 289⟩, 0, 0; ⟨161 / 289, 240 / 289⟩, 1, 0; 0, 0, 1] *
      !![1, 1, 0; 0, -⟨41 / 841, 840 / 841⟩, 0; 0, ⟨41 / 841, 840 / 841⟩, 1] := by
    unfold wBadMovingSeed; rw [htA, htB, (burauMat_three_eq _).1, (burauMat_three_eq _).2.1]
  refine ⟨hself, hself_ne, fun h0 => ?_⟩
  have hre := congrArg GaussRat.re (show squierDefect (squierSplitS ⟨4, 1⟩) wBadMovingSeed 0 2 = 0 by rw [h0]; rfl)
  simp only [squierDefect, hmat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three,
    squierH3, gaussMatDag, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, hsA, gaussRatConj,
    gaussRat_zero_re, gaussRat_one_re, gaussRat_one_im, gaussRat_add_re,
    gaussRat_add_im, gaussRat_neg_re, gaussRat_neg_im, gaussRat_sub_re,
    gaussRat_mul_re, gaussRat_mul_im] at hre
  norm_num at hre

-- ============================================================================
-- SECTION 2: `LDL^†` FACTORIZATION, SHEARED UNITARITY & MOVING-PRIME TRANSPORT
-- ============================================================================

/-- Diagonal metric `D_3(a) = diag(a, (a^2 - 1)/a, a(a^2 - 2)/(a^2 - 1))` (`a = 2 * s.re`). -/
def squierD3 (a : ℚ) : Matrix (Fin 3) (Fin 3) GaussRat :=
  Matrix.diagonal ![⟨a, 0⟩, ⟨(a ^ 2 - 1) / a, 0⟩, ⟨a * (a ^ 2 - 2) / (a ^ 2 - 1), 0⟩]

/-- Explicit inverse diagonal metric `D_3(a)⁻¹`. -/
def squierD3Inv (a : ℚ) : Matrix (Fin 3) (Fin 3) GaussRat :=
  Matrix.diagonal ![⟨a⁻¹, 0⟩, ⟨a / (a ^ 2 - 1), 0⟩, ⟨(a ^ 2 - 1) / (a * (a ^ 2 - 2)), 0⟩]

/-- Unit lower-triangular Cholesky/LDL factor `L_3(s)` for `H_3(s)`. -/
def squierL3 (s : GaussRat) : Matrix (Fin 3) (Fin 3) GaussRat :=
  let a := 2 * s.re
  !![1, 0, 0; gaussRatScaleQ (-a⁻¹) s, 1, 0; 0, gaussRatScaleQ (-a / (a ^ 2 - 1)) s, 1]

/-- Exact symbolic inverse `L_3(s)⁻¹` of `L_3(s)`. -/
def squierL3Inv (s : GaussRat) : Matrix (Fin 3) (Fin 3) GaussRat :=
  let a := 2 * s.re; let x := gaussRatScaleQ (-a⁻¹) s; let y := gaussRatScaleQ (-a / (a ^ 2 - 1)) s
  !![1, 0, 0; -x, 1, 0; y * x, -y, 1]

/-- Explicit inverse Squier Hermitian metric `H_3(s)⁻¹ = (L_3(s)⁻¹)† * D_3(a)⁻¹ * L_3(s)⁻¹`. -/
def squierH3Inv (s : GaussRat) : Matrix (Fin 3) (Fin 3) GaussRat :=
  gaussMatDag (squierL3Inv s) * squierD3Inv (2 * s.re) * squierL3Inv s

/-- Sheared Burau generator `B_j(s) = L_3(s)⁻¹ * M_j(s^2) * L_3(s)` preserving diagonal `D_3`. -/
def shearedBurau (s : GaussRat) (j : Fin 3) : Matrix (Fin 3) (Fin 3) GaussRat :=
  squierL3Inv s * burauMat 3 j (s ^ 2) * squierL3 s

theorem squierD3_hermitian (a : ℚ) : gaussMatDag (squierD3 a) = squierD3 a := by
  rw [squierD3, gaussMatDag_diagonal]; congr 1; funext i; revert i; refine forall_fin3 ?_ ?_ ?_ <;> simp [gaussRatConj]

theorem squierD3Inv_hermitian (a : ℚ) : gaussMatDag (squierD3Inv a) = squierD3Inv a := by
  rw [squierD3Inv, gaussMatDag_diagonal]; congr 1; funext i; revert i; refine forall_fin3 ?_ ?_ ?_ <;> simp [gaussRatConj]

theorem squierL3_mul_inv (s : GaussRat) : squierL3 s * squierL3Inv s = 1 := by
  apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    simp [squierL3, squierL3Inv, Matrix.mul_apply, Fin.sum_univ_three]

theorem squierL3Inv_mul (s : GaussRat) : squierL3Inv s * squierL3 s = 1 := by
  apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    simp [squierL3, squierL3Inv, Matrix.mul_apply, Fin.sum_univ_three]

private lemma rat_div_mul_div_self {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) : (x / y) * (y / x) = 1 := by
  rw [div_mul_div_cancel₀ hy, div_self hx]

private lemma diag3_mul_eq_one {x₀ x₁ x₂ y₀ y₁ y₂ : ℚ}
    (h₀ : x₀ * y₀ = 1) (h₁ : x₁ * y₁ = 1) (h₂ : x₂ * y₂ = 1) :
    Matrix.diagonal (![⟨x₀, 0⟩, ⟨x₁, 0⟩, ⟨x₂, 0⟩] : Fin 3 → GaussRat) *
      Matrix.diagonal (![⟨y₀, 0⟩, ⟨y₁, 0⟩, ⟨y₂, 0⟩] : Fin 3 → GaussRat) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;> simp
  · ext
    · simp [h₀]
    · simp
  · ext
    · simp [h₁]
    · simp
  · ext
    · simp [h₂]
    · simp

theorem squierD3_mul_inv {a : ℚ} (ha0 : a ≠ 0) (ha1 : a ^ 2 - 1 ≠ 0) (ha2 : a ^ 2 - 2 ≠ 0) :
    squierD3 a * squierD3Inv a = 1 :=
  diag3_mul_eq_one (mul_inv_cancel₀ ha0) (rat_div_mul_div_self ha1 ha0)
    (rat_div_mul_div_self (mul_ne_zero ha0 ha2) ha1)

theorem squierD3Inv_mul {a : ℚ} (ha0 : a ≠ 0) (ha1 : a ^ 2 - 1 ≠ 0) (ha2 : a ^ 2 - 2 ≠ 0) :
    squierD3Inv a * squierD3 a = 1 :=
  diag3_mul_eq_one (inv_mul_cancel₀ ha0) (rat_div_mul_div_self ha0 ha1)
    (rat_div_mul_div_self ha1 (mul_ne_zero ha0 ha2))

/-- **Exact Pure-`GaussRat` `H_3(s) = L_3(s) * D_3(2 * s.re) * L_3(s)†` Factorization:** -/
theorem squierH3_eq_LDL {s : GaussRat} (hs : gaussRatNormSq s = 1)
    (ha0 : 2 * s.re ≠ 0) (ha1 : (2 * s.re) ^ 2 - 1 ≠ 0) :
    squierH3 s = squierL3 s * squierD3 (2 * s.re) * gaussMatDag (squierL3 s) := by
  set a : ℚ := 2 * s.re
  have hadd : s + gaussRatConj s = ⟨a, 0⟩ := gaussRat_add_conj s
  have hss_re : s.re ^ 2 + s.im ^ 2 = 1 := by rw [sq, sq]; exact hs
  have hx_mul : gaussRatScaleQ (-a⁻¹) s * ⟨a, 0⟩ = -s := by
    ext
    · simp [gaussRatScaleQ]; rw [mul_right_comm, inv_mul_cancel₀ ha0, one_mul]
    · simp [gaussRatScaleQ]; rw [mul_right_comm, inv_mul_cancel₀ ha0, one_mul]
  have hx_conj : ⟨a, 0⟩ * gaussRatConj (gaussRatScaleQ (-a⁻¹) s) = -gaussRatConj s := by
    have hm := congrArg gaussRatConj hx_mul; rw [gaussRatConj_mul, gaussRatConj_neg] at hm
    simpa [gaussRatConj, mul_comm] using hm
  have hy_mul : gaussRatScaleQ (-a / (a ^ 2 - 1)) s * ⟨(a ^ 2 - 1) / a, 0⟩ = -s := by
    ext
    · simp [gaussRatScaleQ]
      calc -a / (a ^ 2 - 1) * s.re * ((a ^ 2 - 1) / a)
          = -((a / (a ^ 2 - 1)) * ((a ^ 2 - 1) / a) * s.re) := by ring
        _ = -s.re := by rw [rat_div_mul_div_self ha0 ha1, one_mul]
    · simp [gaussRatScaleQ]
      calc -a / (a ^ 2 - 1) * s.im * ((a ^ 2 - 1) / a)
          = -((a / (a ^ 2 - 1)) * ((a ^ 2 - 1) / a) * s.im) := by ring
        _ = -s.im := by rw [rat_div_mul_div_self ha0 ha1, one_mul]
  have hy_conj : ⟨(a ^ 2 - 1) / a, 0⟩ * gaussRatConj (gaussRatScaleQ (-a / (a ^ 2 - 1)) s) =
      -gaussRatConj s := by
    have hm := congrArg gaussRatConj hy_mul; rw [gaussRatConj_mul, gaussRatConj_neg] at hm
    simpa [gaussRatConj, mul_comm] using hm
  have h11 : gaussRatScaleQ (-a⁻¹) s * ⟨a, 0⟩ * gaussRatConj (gaussRatScaleQ (-a⁻¹) s) +
      ⟨(a ^ 2 - 1) / a, 0⟩ = s + gaussRatConj s := by
    rw [hx_mul, hadd]
    have h1 : (-s) * gaussRatConj (gaussRatScaleQ (-a⁻¹) s) = ⟨a⁻¹, 0⟩ := by
      ext
      · simp [gaussRatScaleQ, gaussRatConj]
        calc s.im * (a⁻¹ * s.im) + s.re * (a⁻¹ * s.re) = a⁻¹ * (s.re ^ 2 + s.im ^ 2) := by ring
          _ = a⁻¹ := by rw [hss_re, mul_one]
      · simp [gaussRatScaleQ, gaussRatConj]; ring
    rw [h1]; ext
    · simp; rw [inv_eq_one_div, ← add_div, show 1 + (a ^ 2 - 1) = a * a by ring, mul_div_cancel_right₀ a ha0]
    · simp
  have h22 : gaussRatScaleQ (-a / (a ^ 2 - 1)) s * ⟨(a ^ 2 - 1) / a, 0⟩ *
      gaussRatConj (gaussRatScaleQ (-a / (a ^ 2 - 1)) s) + ⟨a * (a ^ 2 - 2) / (a ^ 2 - 1), 0⟩ =
      s + gaussRatConj s := by
    rw [hy_mul, hadd]
    have h2 : (-s) * gaussRatConj (gaussRatScaleQ (-a / (a ^ 2 - 1)) s) = ⟨a / (a ^ 2 - 1), 0⟩ := by
      ext
      · simp [gaussRatScaleQ, gaussRatConj]
        calc -(s.im * (-a / (a ^ 2 - 1) * s.im)) + -(s.re * (-a / (a ^ 2 - 1) * s.re))
            = (a / (a ^ 2 - 1)) * (s.re ^ 2 + s.im ^ 2) := by ring
          _ = a / (a ^ 2 - 1) := by rw [hss_re, mul_one]
      · simp [gaussRatScaleQ, gaussRatConj]; ring
    rw [h2]; ext
    · simp; rw [← add_div, show a + a * (a ^ 2 - 2) = a * (a ^ 2 - 1) by ring, mul_div_cancel_right₀ a ha1]
    · simp
  symm; apply Matrix.ext
  refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_three];
     simp [squierL3, squierD3, gaussMatDag, squierH3];
     try simp only [← mul_inv_rev 2 s.re])
  · exact hadd.symm
  · exact hx_conj
  · exact hx_mul
  · exact h11
  · exact hy_conj
  · exact hy_mul
  · exact h22

theorem squierH3_mul_inv {s : GaussRat} (hs : gaussRatNormSq s = 1)
    (ha0 : 2 * s.re ≠ 0) (ha1 : (2 * s.re) ^ 2 - 1 ≠ 0) (ha2 : (2 * s.re) ^ 2 - 2 ≠ 0) :
    squierH3 s * squierH3Inv s = 1 := by
  rw [squierH3_eq_LDL hs ha0 ha1]; unfold squierH3Inv
  have hdag : gaussMatDag (squierL3 s) * gaussMatDag (squierL3Inv s) = 1 := by
    rw [← gaussMatDag_mul, squierL3Inv_mul, gaussMatDag_one]
  calc (squierL3 s * squierD3 (2 * s.re) * gaussMatDag (squierL3 s)) *
        (gaussMatDag (squierL3Inv s) * squierD3Inv (2 * s.re) * squierL3Inv s)
      = squierL3 s * (squierD3 (2 * s.re) * (gaussMatDag (squierL3 s) * gaussMatDag (squierL3Inv s)) *
          squierD3Inv (2 * s.re)) * squierL3Inv s := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hdag, Matrix.mul_one, squierD3_mul_inv ha0 ha1 ha2, Matrix.mul_one, squierL3_mul_inv]

theorem squierH3Inv_mul {s : GaussRat} (hs : gaussRatNormSq s = 1)
    (ha0 : 2 * s.re ≠ 0) (ha1 : (2 * s.re) ^ 2 - 1 ≠ 0) (ha2 : (2 * s.re) ^ 2 - 2 ≠ 0) :
    squierH3Inv s * squierH3 s = 1 := by
  rw [squierH3_eq_LDL hs ha0 ha1]; unfold squierH3Inv
  have hdag : gaussMatDag (squierL3Inv s) * gaussMatDag (squierL3 s) = 1 := by
    rw [← gaussMatDag_mul, squierL3_mul_inv, gaussMatDag_one]
  calc (gaussMatDag (squierL3Inv s) * squierD3Inv (2 * s.re) * squierL3Inv s) *
        (squierL3 s * squierD3 (2 * s.re) * gaussMatDag (squierL3 s))
      = gaussMatDag (squierL3Inv s) * (squierD3Inv (2 * s.re) * (squierL3Inv s * squierL3 s) *
          squierD3 (2 * s.re)) * gaussMatDag (squierL3 s) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [squierL3Inv_mul, Matrix.mul_one, squierD3Inv_mul ha0 ha1 ha2, Matrix.mul_one, hdag]

/-- **Diagonal Sheared Burau Unitarity (`B_j(s) * D_3(a) * B_j(s)† = D_3(a)`):** -/
theorem sheared_unitarity {s : GaussRat} (hs : gaussRatNormSq s = 1)
    (ha0 : 2 * s.re ≠ 0) (ha1 : (2 * s.re) ^ 2 - 1 ≠ 0) (j : Fin 3) :
    shearedBurau s j * squierD3 (2 * s.re) * gaussMatDag (shearedBurau s j) = squierD3 (2 * s.re) := by
  unfold shearedBurau; rw [gaussMatDag_mul, gaussMatDag_mul]
  calc (squierL3Inv s * burauMat 3 j (s ^ 2) * squierL3 s) * squierD3 (2 * s.re) *
        (gaussMatDag (squierL3 s) * (gaussMatDag (burauMat 3 j (s ^ 2)) * gaussMatDag (squierL3Inv s)))
      = squierL3Inv s * (burauMat 3 j (s ^ 2) * (squierL3 s * squierD3 (2 * s.re) *
          gaussMatDag (squierL3 s)) * gaussMatDag (burauMat 3 j (s ^ 2))) *
          gaussMatDag (squierL3Inv s) := by simp only [Matrix.mul_assoc]
    _ = (squierL3Inv s * squierL3 s) * squierD3 (2 * s.re) *
          (gaussMatDag (squierL3 s) * gaussMatDag (squierL3Inv s)) := by
          rw [← squierH3_eq_LDL hs ha0 ha1, squierH3_burau_unitary hs j, squierH3_eq_LDL hs ha0 ha1]
          simp only [Matrix.mul_assoc]
    _ = squierD3 (2 * s.re) := by
          rw [squierL3Inv_mul, Matrix.one_mul, ← gaussMatDag_mul, squierL3Inv_mul, gaussMatDag_one, Matrix.mul_one]

/-- Explicit inverse `M_j(t)⁻¹` for `3 × 3` reduced Burau generators when `t * tInv = 1`. -/
def burauMat3Inv (j : Fin 3) (tInv : GaussRat) : Matrix (Fin 3) (Fin 3) GaussRat :=
  if j = 0 then !![-tInv, 0, 0; 1, 1, 0; 0, 0, 1]
  else if j = 1 then !![1, tInv, 0; 0, -tInv, 0; 0, 1, 1]
  else !![1, 0, 0; 0, 1, tInv; 0, 0, -tInv]

theorem burauMat3_mul_inv {t tInv : GaussRat} (ht : t * tInv = 1) (j : Fin 3) :
    burauMat 3 j t * burauMat3Inv j tInv = 1 ∧ burauMat3Inv j tInv * burauMat 3 j t = 1 := by
  have ht' : tInv * t = 1 := by rw [mul_comm, ht]
  have heq := burauMat_three_eq t
  have h10 : (1 : Fin 3) ≠ 0 := by simp
  have h20 : (2 : Fin 3) ≠ 0 := by simp
  have h21 : (2 : Fin 3) ≠ 1 := by simp
  revert j; refine forall_fin3 ?_ ?_ ?_
  · refine ⟨?_, ?_⟩ <;> [rw [heq.1]; rw [heq.1]] <;> simp only [burauMat3Inv, ite_true] <;>
      (apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, ht, ht'])
  · refine ⟨?_, ?_⟩ <;> [rw [heq.2.1]; rw [heq.2.1]] <;>
      simp only [burauMat3Inv, h10, ite_false, ite_true] <;>
      (apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, ht, ht'])
  · refine ⟨?_, ?_⟩ <;> [rw [heq.2.2]; rw [heq.2.2]] <;>
      simp only [burauMat3Inv, h20, h21, ite_false] <;>
      (apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, ht, ht'])

/-- Contragredient Burau unitarity: `M_j(s^2)† * H_3(s)⁻¹ * M_j(s^2) = H_3(s)⁻¹`. -/
theorem squierH3Inv_burau_unitary {s : GaussRat} (hs : gaussRatNormSq s = 1)
    (ha0 : 2 * s.re ≠ 0) (ha1 : (2 * s.re) ^ 2 - 1 ≠ 0) (ha2 : (2 * s.re) ^ 2 - 2 ≠ 0) (j : Fin 3) :
    gaussMatDag (burauMat 3 j (s ^ 2)) * squierH3Inv s * burauMat 3 j (s ^ 2) = squierH3Inv s := by
  obtain ⟨hMinv, hinvM⟩ := burauMat3_mul_inv (t := s ^ 2) (tInv := gaussRatConj s ^ 2)
    (by rw [← mul_pow, gaussRat_unit_mul_conj hs, one_pow]) j
  set M := burauMat 3 j (s ^ 2); set Minv := burauMat3Inv j (gaussRatConj s ^ 2)
  have hH_inv_conj : Minv * squierH3 s * gaussMatDag Minv = squierH3 s := by
    calc Minv * squierH3 s * gaussMatDag Minv
        = Minv * (M * squierH3 s * gaussMatDag M) * gaussMatDag Minv := by
          rw [squierH3_burau_unitary hs j]
      _ = (Minv * M) * squierH3 s * (gaussMatDag M * gaussMatDag Minv) := by
          simp only [Matrix.mul_assoc]
      _ = squierH3 s := by rw [hinvM, Matrix.one_mul, ← gaussMatDag_mul, hinvM, gaussMatDag_one, Matrix.mul_one]
  have hprod : (gaussMatDag M * squierH3Inv s * M) * squierH3 s = 1 := by
    rw [← hH_inv_conj]
    calc (gaussMatDag M * squierH3Inv s * M) * (Minv * squierH3 s * gaussMatDag Minv)
        = gaussMatDag M * (squierH3Inv s * ((M * Minv) * squierH3 s)) * gaussMatDag Minv := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMinv, Matrix.one_mul, squierH3Inv_mul hs ha0 ha1 ha2, Matrix.mul_one,
          ← gaussMatDag_mul, hinvM, gaussMatDag_one]
  calc gaussMatDag M * squierH3Inv s * M
      = (gaussMatDag M * squierH3Inv s * M) * (squierH3 s * squierH3Inv s) := by
        rw [squierH3_mul_inv hs ha0 ha1 ha2, Matrix.mul_one]
    _ = ((gaussMatDag M * squierH3Inv s * M) * squierH3 s) * squierH3Inv s := by
        simp only [Matrix.mul_assoc]
    _ = squierH3Inv s := by rw [hprod, Matrix.one_mul]

/-- Every split Gaussian integer on the `d = 3` Squier cone satisfies `a ≠ 0`, `a^2 - 1 ≠ 0`, `a^2 - 2 ≠ 0`. -/
theorem squierCone_nonzero_denoms {d : GaussInt} (him : 0 < d.im) (hlt : d.im < d.re)
    (hcone : 6 * d.re ^ 2 * d.im ^ 2 < d.re ^ 4 + d.im ^ 4) :
    let s := squierSplitS d
    gaussRatNormSq s = 1 ∧ 2 * s.re ≠ 0 ∧ (2 * s.re) ^ 2 - 1 ≠ 0 ∧ (2 * s.re) ^ 2 - 2 ≠ 0 := by
  intro s
  have hd_ne : d ≠ 0 := fun h0 => by rw [h0] at him; simp at him
  have hns : gaussRatNormSq s = 1 := (squierSplitS_cone_and_17_witness.1 d him hlt).1
  have him_q : (0 : ℚ) < (d.im : ℚ) := by exact_mod_cast him
  have hlt_q : (d.im : ℚ) < (d.re : ℚ) := by exact_mod_cast hlt
  obtain ⟨ha_pos, h2_pos, h3_pos⟩ := (squierCone_equiv hd_ne).1.mpr ⟨by nlinarith, by exact_mod_cast hcone⟩
  have ha0_pos : 0 < 2 * s.re := by have h := ha_pos; rw [gaussRat_add_conj] at h; exact h
  have ha1_pos : 0 < (2 * s.re) ^ 2 - 1 := by
    have hdet2 : (squierH2 s).det.re = 4 * s.re ^ 2 - 1 := by rw [squierH2_det hns]
    linarith
  have ha2_pos : 0 < (2 * s.re) ^ 2 - 2 := by
    have hns_re : s.re ^ 2 + s.im ^ 2 = 1 := by rw [sq, sq]; exact hns
    have hid : (squierH3 s).det.re = (2 * s.re) * ((2 * s.re) ^ 2 - 2) := by
      rw [squierH3_det hns]
      calc 4 * s.re * (s.re ^ 2 - s.im ^ 2) = 2 * s.re * (4 * s.re ^ 2 - 2 * (s.re ^ 2 + s.im ^ 2)) := by ring
        _ = (2 * s.re) * ((2 * s.re) ^ 2 - 2) := by rw [hns_re]; ring
    rw [hid] at h3_pos; nlinarith
  exact ⟨hns, ha0_pos.ne', ha1_pos.ne', ha2_pos.ne'⟩

/-- **General Algebraic Moving-Prime Metric Transport (`T₁₂† * H₂⁻¹ * T₁₂ = H₁⁻¹`):** -/
theorem moving_prime_metric_transport
    (_L₁ L₁Inv L₂ L₂Inv D₁Inv D₂Inv S : Matrix (Fin 3) (Fin 3) GaussRat)
    (hL₂ : L₂Inv * L₂ = 1) (hS : gaussMatDag S * D₂Inv * S = D₁Inv) :
    let H₁Inv := gaussMatDag L₁Inv * D₁Inv * L₁Inv; let H₂Inv := gaussMatDag L₂Inv * D₂Inv * L₂Inv
    let T₁₂ := L₂ * S * L₁Inv; gaussMatDag T₁₂ * H₂Inv * T₁₂ = H₁Inv := by
  intro H₁Inv H₂Inv T₁₂
  have hdagL₂ : gaussMatDag L₂ * gaussMatDag L₂Inv = 1 := by rw [← gaussMatDag_mul, hL₂, gaussMatDag_one]
  dsimp only [T₁₂, H₂Inv, H₁Inv]; rw [gaussMatDag_mul, gaussMatDag_mul]
  calc (gaussMatDag L₁Inv * (gaussMatDag S * gaussMatDag L₂)) *
        (gaussMatDag L₂Inv * D₂Inv * L₂Inv) * (L₂ * S * L₁Inv)
      = gaussMatDag L₁Inv * (gaussMatDag S * (gaussMatDag L₂ * gaussMatDag L₂Inv) *
          D₂Inv * (L₂Inv * L₂) * S) * L₁Inv := by simp only [Matrix.mul_assoc]
    _ = gaussMatDag L₁Inv * D₁Inv * L₁Inv := by rw [hdagL₂, Matrix.mul_one, hL₂, Matrix.mul_one, hS]

/-- Specialized Squier `H_3⁻¹` transport `T₁₂ = L_3(s₂) * S * L_3(s₁)⁻¹`. -/
theorem squierH3Inv_moving_prime_transport (s₁ s₂ : GaussRat) (S : Matrix (Fin 3) (Fin 3) GaussRat)
    (hS : gaussMatDag S * squierD3Inv (2 * s₂.re) * S = squierD3Inv (2 * s₁.re)) :
    let T₁₂ := squierL3 s₂ * S * squierL3Inv s₁
    gaussMatDag T₁₂ * squierH3Inv s₂ * T₁₂ = squierH3Inv s₁ :=
  moving_prime_metric_transport (squierL3 s₁) (squierL3Inv s₁) (squierL3 s₂) (squierL3Inv s₂)
    (squierD3Inv (2 * s₁.re)) (squierD3Inv (2 * s₂.re)) S (squierL3Inv_mul s₂) hS

/-- Forward contragredient metric transport `T₁₂ * H₁ * T₁₂† = H₂`. -/
theorem moving_prime_metric_transport_forward
    (L₁ L₁Inv L₂ D₁ D₂ S : Matrix (Fin 3) (Fin 3) GaussRat)
    (hL₁ : L₁Inv * L₁ = 1) (hS : S * D₁ * gaussMatDag S = D₂) :
    let H₁ := L₁ * D₁ * gaussMatDag L₁; let H₂ := L₂ * D₂ * gaussMatDag L₂; let T₁₂ := L₂ * S * L₁Inv
    T₁₂ * H₁ * gaussMatDag T₁₂ = H₂ := by
  intro H₁ H₂ T₁₂
  have hdagL₁ : gaussMatDag L₁ * gaussMatDag L₁Inv = 1 := by rw [← gaussMatDag_mul, hL₁, gaussMatDag_one]
  dsimp only [T₁₂, H₁, H₂]; rw [gaussMatDag_mul, gaussMatDag_mul]
  calc (L₂ * S * L₁Inv) * (L₁ * D₁ * gaussMatDag L₁) * (gaussMatDag L₁Inv * (gaussMatDag S * gaussMatDag L₂))
      = L₂ * (S * (L₁Inv * L₁) * D₁ * (gaussMatDag L₁ * gaussMatDag L₁Inv) * gaussMatDag S) *
          gaussMatDag L₂ := by simp only [Matrix.mul_assoc]
    _ = L₂ * D₂ * gaussMatDag L₂ := by rw [hL₁, Matrix.mul_one, hdagL₁, Matrix.mul_one, hS]

theorem diagonal_intertwiner_metric_eq (D₁Inv D₂Inv σ : Fin 3 → GaussRat)
    (hσ : ∀ i : Fin 3, gaussRatConj (σ i) * D₂Inv i * σ i = D₁Inv i) :
    gaussMatDag (Matrix.diagonal σ) * Matrix.diagonal D₂Inv * Matrix.diagonal σ = Matrix.diagonal D₁Inv := by
  rw [gaussMatDag_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact hσ i

/-- Explicit `GaussRat` transport witnesses on `4 + i`: self-transport and non-trivial scaling. -/
theorem squier_transport_gaussRat_witnesses :
    let s17 := squierSplitS ⟨4, 1⟩
    let σ : Fin 3 → GaussRat := ![s17, ⟨2, 0⟩, squierSplitS ⟨5, 2⟩]
    let d₂ : Fin 3 → GaussRat :=
      ![⟨(2 * s17.re)⁻¹, 0⟩, ⟨(1 / 4 : ℚ) * ((2 * s17.re) / ((2 * s17.re) ^ 2 - 1)), 0⟩,
        ⟨((2 * s17.re) ^ 2 - 1) / ((2 * s17.re) * ((2 * s17.re) ^ 2 - 2)), 0⟩]
    let T_self := squierL3 s17 * (1 : Matrix (Fin 3) (Fin 3) GaussRat) * squierL3Inv s17
    let T_scaled := squierL3 (squierSplitS ⟨5, 2⟩) * Matrix.diagonal σ * squierL3Inv s17
    (T_self = 1 ∧ gaussMatDag T_self * squierH3Inv s17 * T_self = squierH3Inv s17) ∧
    (gaussMatDag T_scaled * (gaussMatDag (squierL3Inv (squierSplitS ⟨5, 2⟩)) * Matrix.diagonal d₂ *
      squierL3Inv (squierSplitS ⟨5, 2⟩)) * T_scaled = squierH3Inv s17) := by
  intro s17 σ d₂ T_self T_scaled
  have hself_eq : T_self = 1 := by dsimp only [T_self]; rw [Matrix.mul_one, squierL3_mul_inv]
  have hs17_ns := (squierSplitS_cone_and_17_witness.1 ⟨4, 1⟩ (by norm_num) (by norm_num)).1
  have hs52_ns := (squierSplitS_cone_and_17_witness.1 ⟨5, 2⟩ (by norm_num) (by norm_num)).1
  have hσ_eq : ∀ i : Fin 3, gaussRatConj (σ i) * d₂ i * σ i =
      (![⟨(2 * s17.re)⁻¹, 0⟩, ⟨(2 * s17.re) / ((2 * s17.re) ^ 2 - 1), 0⟩,
        ⟨((2 * s17.re) ^ 2 - 1) / ((2 * s17.re) * ((2 * s17.re) ^ 2 - 2)), 0⟩] : Fin 3 → GaussRat) i := by
    refine forall_fin3 ?_ ?_ ?_
    · dsimp [σ, d₂]; rw [show gaussRatConj s17 * ⟨(2 * s17.re)⁻¹, 0⟩ * s17 =
        (s17 * gaussRatConj s17) * ⟨(2 * s17.re)⁻¹, 0⟩ by ring, gaussRat_unit_mul_conj hs17_ns, one_mul]
    · dsimp [σ, d₂]; ext
      · simp [gaussRatConj]; ring
      · simp [gaussRatConj]
    · dsimp [σ, d₂]; rw [show gaussRatConj (squierSplitS ⟨5, 2⟩) *
        ⟨((2 * s17.re) ^ 2 - 1) / ((2 * s17.re) * ((2 * s17.re) ^ 2 - 2)), 0⟩ * squierSplitS ⟨5, 2⟩ =
        (squierSplitS ⟨5, 2⟩ * gaussRatConj (squierSplitS ⟨5, 2⟩)) *
          ⟨((2 * s17.re) ^ 2 - 1) / ((2 * s17.re) * ((2 * s17.re) ^ 2 - 2)), 0⟩ by ring,
        gaussRat_unit_mul_conj hs52_ns, one_mul]
  have hS : gaussMatDag (Matrix.diagonal σ) * Matrix.diagonal d₂ * Matrix.diagonal σ =
      squierD3Inv (2 * s17.re) := by simpa [squierD3Inv] using diagonal_intertwiner_metric_eq _ d₂ σ hσ_eq
  exact ⟨⟨hself_eq, by rw [hself_eq, gaussMatDag_one, Matrix.one_mul, Matrix.mul_one]⟩,
    moving_prime_metric_transport (squierL3 s17) (squierL3Inv s17) (squierL3 (squierSplitS ⟨5, 2⟩))
      (squierL3Inv (squierSplitS ⟨5, 2⟩)) (squierD3Inv (2 * s17.re)) (Matrix.diagonal d₂)
      (Matrix.diagonal σ) (squierL3Inv_mul _) hS⟩

/-- Recursive transported moving-prime word `W_k = T_{k-1} M_{k-1} ⋯ T_0 M_0`. -/
def movingPrimeWord (M_seq T_seq : ℕ → Matrix (Fin 3) (Fin 3) GaussRat) :
    ℕ → Matrix (Fin 3) (Fin 3) GaussRat
  | 0 => 1
  | k + 1 => T_seq k * M_seq k * movingPrimeWord M_seq T_seq k

/-- **Closed Moving-Prime Word Metric Preservation & Determinant Law:** -/
theorem movingPrimeWord_preserves_metric
    (M_seq T_seq H_inv : ℕ → Matrix (Fin 3) (Fin 3) GaussRat) (N : ℕ)
    (hM : ∀ k < N, gaussMatDag (M_seq k) * H_inv k * M_seq k = H_inv k)
    (hT : ∀ k < N, gaussMatDag (T_seq k) * H_inv (k + 1) * T_seq k = H_inv k) :
    gaussMatDag (movingPrimeWord M_seq T_seq N) * H_inv N * movingPrimeWord M_seq T_seq N = H_inv 0 := by
  induction N with
  | zero => simp [movingPrimeWord, gaussMatDag_one]
  | succ k ih =>
    have ihk := ih (fun r hr => hM r (Nat.lt_succ_of_lt hr)) (fun r hr => hT r (Nat.lt_succ_of_lt hr))
    change gaussMatDag (T_seq k * M_seq k * movingPrimeWord M_seq T_seq k) * H_inv (k + 1) *
        (T_seq k * M_seq k * movingPrimeWord M_seq T_seq k) = H_inv 0
    rw [gaussMatDag_mul, gaussMatDag_mul]
    calc (gaussMatDag (movingPrimeWord M_seq T_seq k) * (gaussMatDag (M_seq k) * gaussMatDag (T_seq k))) *
          H_inv (k + 1) * (T_seq k * M_seq k * movingPrimeWord M_seq T_seq k)
        = gaussMatDag (movingPrimeWord M_seq T_seq k) *
            (gaussMatDag (M_seq k) * (gaussMatDag (T_seq k) * H_inv (k + 1) * T_seq k) * M_seq k) *
            movingPrimeWord M_seq T_seq k := by simp only [Matrix.mul_assoc]
      _ = H_inv 0 := by rw [hT k (Nat.lt_succ_self k), hM k (Nat.lt_succ_self k), ihk]

theorem movingPrimeWord_det (M_seq T_seq : ℕ → Matrix (Fin 3) (Fin 3) GaussRat)
    (j_seq : ℕ → Fin 3) (t_seq : ℕ → GaussRat) (N : ℕ)
    (hM : ∀ k < N, M_seq k = burauMat 3 (j_seq k) (t_seq k)) :
    (movingPrimeWord M_seq T_seq N).det =
      (∏ k ∈ Finset.range N, (T_seq k).det) * (-1 : GaussRat) ^ N * (∏ k ∈ Finset.range N, t_seq k) := by
  induction N with
  | zero => simp [movingPrimeWord]
  | succ k ih =>
    have ihk := ih (fun r hr => hM r (Nat.lt_succ_of_lt hr))
    change (T_seq k * M_seq k * movingPrimeWord M_seq T_seq k).det = _
    rw [Matrix.det_mul, Matrix.det_mul, hM k (Nat.lt_succ_self k), burauMat_det, ihk,
      Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]; ring

-- ============================================================================
-- SECTION 3: FIXED-SEED DECOUPLED BLOCKS `W_R ⊕ W_S ⊕ W_C` (`R6-GUARD-S2`)
-- ============================================================================

/-- Block-diagonal three-channel operator `W_R ⊕ W_S ⊕ W_C` on `Fin 3 ⊕ (Fin 3 ⊕ Fin 3)`. -/
def decoupledChannelMatrix {R : Type*} [Zero R] (W_R W_S W_C : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) R :=
  Matrix.fromBlocks W_R 0 0 (Matrix.fromBlocks W_S 0 0 W_C)

/-- Conjugate transpose on decoupled `Fin 3 ⊕ (Fin 3 ⊕ Fin 3)` `GaussRat` matrices. -/
def decoupledChannelDag (W : Matrix (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) GaussRat) :
    Matrix (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ (Fin 3 ⊕ Fin 3)) GaussRat :=
  Matrix.of fun i j => gaussRatConj (W j i)

theorem decoupledChannelMatrix_one {R : Type*} [Zero R] [One R] :
    decoupledChannelMatrix (1 : Matrix (Fin 3) (Fin 3) R) 1 1 = 1 := by simp [decoupledChannelMatrix]

theorem decoupledChannelMatrix_mul {R : Type*} [Semiring R]
    (A_R A_S A_C B_R B_S B_C : Matrix (Fin 3) (Fin 3) R) :
    decoupledChannelMatrix A_R A_S A_C * decoupledChannelMatrix B_R B_S B_C =
      decoupledChannelMatrix (A_R * B_R) (A_S * B_S) (A_C * B_C) := by
  simp [decoupledChannelMatrix, Matrix.fromBlocks_multiply]

theorem decoupledChannelMatrix_trace {R : Type*} [AddCommMonoid R]
    (W_R W_S W_C : Matrix (Fin 3) (Fin 3) R) :
    Matrix.trace (decoupledChannelMatrix W_R W_S W_C) =
      Matrix.trace W_R + Matrix.trace W_S + Matrix.trace W_C := by
  simp [decoupledChannelMatrix, Matrix.trace_fromBlocks, add_assoc]

theorem decoupledChannelMatrix_det {R : Type*} [CommRing R]
    (W_R W_S W_C : Matrix (Fin 3) (Fin 3) R) :
    (decoupledChannelMatrix W_R W_S W_C).det = W_R.det * W_S.det * W_C.det := by
  simp [decoupledChannelMatrix, mul_assoc]

theorem decoupledChannelDag_eq (W_R W_S W_C : Matrix (Fin 3) (Fin 3) GaussRat) :
    decoupledChannelDag (decoupledChannelMatrix W_R W_S W_C) =
      decoupledChannelMatrix (gaussMatDag W_R) (gaussMatDag W_S) (gaussMatDag W_C) := by
  apply Matrix.ext; intro i j; rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [decoupledChannelDag, decoupledChannelMatrix, gaussMatDag]

theorem decoupledChannelMatrix_unitary (W_R W_S W_C H_R H_S H_C : Matrix (Fin 3) (Fin 3) GaussRat)
    (hR : W_R * H_R * gaussMatDag W_R = H_R) (hS : W_S * H_S * gaussMatDag W_S = H_S)
    (hC : W_C * H_C * gaussMatDag W_C = H_C) :
    decoupledChannelMatrix W_R W_S W_C * decoupledChannelMatrix H_R H_S H_C *
      decoupledChannelDag (decoupledChannelMatrix W_R W_S W_C) = decoupledChannelMatrix H_R H_S H_C := by
  rw [decoupledChannelDag_eq, decoupledChannelMatrix_mul, decoupledChannelMatrix_mul, hR, hS, hC]

/-- **`R6-GUARD-S2` (Fixed-Seed Channel Factorization Decouples `det`, `Tr`, and Blocks):** -/
theorem r6_guard_s2_decoupled_channels {R : Type*} [CommRing R]
    (W_R W_R' W_S W_C : Matrix (Fin 3) (Fin 3) R) :
    (decoupledChannelMatrix W_R W_S W_C).toBlocks₁₂ = 0 ∧
    (decoupledChannelMatrix W_R W_S W_C).toBlocks₂₁ = 0 ∧
    (decoupledChannelMatrix W_R W_S W_C).toBlocks₂₂.toBlocks₁₂ = 0 ∧
    (decoupledChannelMatrix W_R W_S W_C).toBlocks₂₂.toBlocks₂₁ = 0 ∧
    Matrix.trace (decoupledChannelMatrix W_R W_S W_C) =
      Matrix.trace W_R + Matrix.trace W_S + Matrix.trace W_C ∧
    (decoupledChannelMatrix W_R W_S W_C).det = W_R.det * W_S.det * W_C.det ∧
    (decoupledChannelMatrix W_R' W_S W_C).toBlocks₂₂ =
      (decoupledChannelMatrix W_R W_S W_C).toBlocks₂₂ :=
  ⟨rfl, rfl, rfl, rfl, decoupledChannelMatrix_trace W_R W_S W_C,
    decoupledChannelMatrix_det W_R W_S W_C, rfl⟩

-- ============================================================================
-- SECTION 4: ORDER-`(e + 1)` COMPLEX NEWTON ANNIHILATION & MASTER SUMMARY
-- ============================================================================

/-- Complex Newton twisted forward difference `(Δ_ω f)(j) = f(j + 1) - ω * f(j)`. -/
def twistedDiff {R : Type*} [CommRing R] (ω : R) (f : ℕ → R) (j : ℕ) : R := f (j + 1) - ω * f j

theorem twistedDiff_zero {R : Type*} [CommRing R] (ω : R) :
    twistedDiff ω (0 : ℕ → R) = 0 := by funext j; simp [twistedDiff]
theorem twistedDiff_add {R : Type*} [CommRing R] (ω : R) (f g : ℕ → R) :
    twistedDiff ω (f + g) = twistedDiff ω f + twistedDiff ω g := by funext j; simp [twistedDiff]; ring
theorem twistedDiff_sub {R : Type*} [CommRing R] (ω : R) (f g : ℕ → R) :
    twistedDiff ω (f - g) = twistedDiff ω f - twistedDiff ω g := by funext j; simp [twistedDiff]; ring
theorem twistedDiff_const_mul {R : Type*} [CommRing R] (ω c : R) (f : ℕ → R) :
    twistedDiff ω (fun j => c * f j) = fun j => c * twistedDiff ω f j := by funext j; simp [twistedDiff]; ring

theorem twistedDiff_iterate_zero {R : Type*} [CommRing R] (ω : R) (n : ℕ) :
    (twistedDiff ω)^[n] (0 : ℕ → R) = 0 := by
  induction n with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', ih, twistedDiff_zero]

theorem twistedDiff_iterate_const_mul {R : Type*} [CommRing R] (ω c : R) (n : ℕ) (f : ℕ → R) :
    (twistedDiff ω)^[n] (fun j => c * f j) = fun j => c * (twistedDiff ω)^[n] f j := by
  induction n generalizing f with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, twistedDiff_const_mul, ih]

theorem twistedDiff_iterate_finset_sum {R : Type*} [CommRing R] {ι : Type*}
    (ω : R) (n : ℕ) (s : Finset ι) (F : ι → ℕ → R) :
    (twistedDiff ω)^[n] (fun j => ∑ i ∈ s, F i j) = fun j => ∑ i ∈ s, (twistedDiff ω)^[n] (F i) j := by
  induction n generalizing F with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    have hstep : twistedDiff ω (fun j => ∑ i ∈ s, F i j) = fun j => ∑ i ∈ s, twistedDiff ω (F i) j := by
      funext j; simp [twistedDiff, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hstep, ih]

private lemma twistedDiff_pow_zero {R : Type*} [CommRing R] (ω : R) :
    twistedDiff ω (fun (j : ℕ) => ω ^ j * (((j : ℕ) : R) ^ 0)) = 0 := by
  funext (j : ℕ); simp [twistedDiff, pow_succ]; ring

private lemma twistedDiff_pow_succ {R : Type*} [CommRing R] (ω : R) (k : ℕ) :
    twistedDiff ω (fun (j : ℕ) => ω ^ j * (((j : ℕ) : R) ^ (k + 1))) =
      fun (j : ℕ) => ∑ i ∈ Finset.range (k + 1), (ω * (Nat.choose (k + 1) i : R)) * (ω ^ j * ((j : ℕ) : R) ^ i) := by
  funext (j : ℕ)
  have hsplit : ((j : R) + 1) ^ (k + 1) - (j : R) ^ (k + 1) =
      ∑ i ∈ Finset.range (k + 1), (Nat.choose (k + 1) i : R) * (j : R) ^ i := by
    rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]
  calc ω ^ (j + 1) * ((j + 1 : ℕ) : R) ^ (k + 1) - ω * (ω ^ j * (j : R) ^ (k + 1))
      = ω ^ (j + 1) * (((j : R) + 1) ^ (k + 1) - (j : R) ^ (k + 1)) := by push_cast; rw [pow_succ]; ring
    _ = ω * ω ^ j * ∑ i ∈ Finset.range (k + 1), (Nat.choose (k + 1) i : R) * (j : R) ^ i := by
          rw [hsplit, pow_succ']
    _ = ∑ i ∈ Finset.range (k + 1), (ω * (Nat.choose (k + 1) i : R)) * (ω ^ j * (j : R) ^ i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring

theorem twistedDiff_iterate_monomial_eq_zero {R : Type*} [CommRing R] (ω : R) :
    ∀ e k : ℕ, k ≤ e → (twistedDiff ω)^[e + 1] (fun (j : ℕ) => ω ^ j * ((j : ℕ) : R) ^ k) = 0
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0; simpa using twistedDiff_pow_zero ω
  | e + 1, 0, _ => by rw [Function.iterate_succ_apply, twistedDiff_pow_zero, twistedDiff_iterate_zero]
  | e + 1, k + 1, hk => by
    rw [Function.iterate_succ_apply, twistedDiff_pow_succ, twistedDiff_iterate_finset_sum]
    funext j; refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ e :=
      Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (Nat.succ_le_succ_iff.mp hk)
    rw [twistedDiff_iterate_const_mul, twistedDiff_iterate_monomial_eq_zero ω e i hi_le]; simp

private lemma polynomial_eval_eq_sum_range_of_natDegree_le {R : Type*} [CommRing R]
    (P : Polynomial R) {e : ℕ} (he : P.natDegree ≤ e) (x : R) :
    P.eval x = ∑ k ∈ Finset.range (e + 1), P.coeff k * x ^ k := by
  have hsub : P.support ⊆ Finset.range (e + 1) := fun k hk => by
    have hk_deg : (k : WithBot ℕ) ≤ P.degree :=
      Polynomial.le_degree_of_ne_zero (Polynomial.mem_support_iff.mp hk)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (WithBot.coe_le_coe.mp
      (hk_deg.trans (Polynomial.degree_le_of_natDegree_le he))))
  rw [Polynomial.eval, Polynomial.eval₂_eq_sum]
  simpa only [RingHom.id_apply] using
    Polynomial.sum_eq_of_subset (fun k a => a * x ^ k) (fun _ => zero_mul _) hsub

/-- Exact polynomial difference-shift identity under `twistedDiff ω`. -/
theorem twistedDiff_poly_shift {R : Type*} [CommRing R] (ω : R) (P : Polynomial R) (j : ℕ) :
    twistedDiff ω (fun m => ω ^ m * P.eval (m : R)) j =
      ω ^ j * (Polynomial.C ω * (P.comp (Polynomial.X + 1) - P)).eval (j : R) := by
  unfold twistedDiff
  rw [Polynomial.eval_C_mul, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]; push_cast; rw [pow_succ]; ring

/-- **Order-`(e + 1)` Complex Newton Annihilation Theorem:** -/
theorem twistedDiff_iterate_poly_eq_zero {R : Type*} [CommRing R] (ω : R) (e : ℕ)
    (P : Polynomial R) (hdeg : P.natDegree ≤ e) :
    (twistedDiff ω)^[e + 1] (fun (j : ℕ) => ω ^ j * P.eval ((j : ℕ) : R)) = 0 := by
  have hfun : (fun (j : ℕ) => ω ^ j * P.eval ((j : ℕ) : R)) =
      fun (j : ℕ) => ∑ k ∈ Finset.range (e + 1), P.coeff k * (ω ^ j * ((j : ℕ) : R) ^ k) := by
    funext (j : ℕ); rw [polynomial_eval_eq_sum_range_of_natDegree_le P hdeg (j : R), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfun, twistedDiff_iterate_finset_sum]; funext j; refine Finset.sum_eq_zero fun k hk => ?_
  rw [twistedDiff_iterate_const_mul,
    twistedDiff_iterate_monomial_eq_zero ω e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; simp

theorem complexNewton_gaussRat_annihilation (e : ℕ) (P : Polynomial GaussRat) (hdeg : P.natDegree ≤ e) :
    (twistedDiff gaussRatI)^[e + 1] (fun j => gaussRatI ^ j * P.eval (j : GaussRat)) = 0 :=
  twistedDiff_iterate_poly_eq_zero gaussRatI e P hdeg

theorem complexNewton_eisenRat_annihilation (e : ℕ) (P : Polynomial EisenRat) (hdeg : P.natDegree ≤ e) :
    (twistedDiff eisenRatOmega)^[e + 1] (fun j => eisenRatOmega ^ j * P.eval (j : EisenRat)) = 0 :=
  twistedDiff_iterate_poly_eq_zero eisenRatOmega e P hdeg

/-- **Master Summary Theorem for `SquierLDLMetricTransportAndNewtonBridge`:** -/
theorem squier_ldl_metric_transport_and_newton_summary :
    ((Matrix.trace wBadMovingSeed - 1) -
      wBadMovingSeed.det * gaussRatConj (Matrix.trace wBadMovingSeed - 1) =
        ⟨123552 / 243049, -40920 / 243049⟩ ∧
      squierDefect (squierSplitS ⟨4, 1⟩) wBadMovingSeed ≠ 0) ∧
    (∀ {s : GaussRat}, gaussRatNormSq s = 1 → 2 * s.re ≠ 0 → (2 * s.re) ^ 2 - 1 ≠ 0 →
      squierH3 s = squierL3 s * squierD3 (2 * s.re) * gaussMatDag (squierL3 s) ∧
      ∀ j : Fin 3, shearedBurau s j * squierD3 (2 * s.re) * gaussMatDag (shearedBurau s j) =
        squierD3 (2 * s.re)) ∧
    (∀ (s₁ s₂ : GaussRat) (S : Matrix (Fin 3) (Fin 3) GaussRat),
      gaussMatDag S * squierD3Inv (2 * s₂.re) * S = squierD3Inv (2 * s₁.re) →
      let T₁₂ := squierL3 s₂ * S * squierL3Inv s₁
      gaussMatDag T₁₂ * squierH3Inv s₂ * T₁₂ = squierH3Inv s₁) ∧
    (∀ (M_seq T_seq H_inv : ℕ → Matrix (Fin 3) (Fin 3) GaussRat) (N : ℕ),
      (∀ k < N, gaussMatDag (M_seq k) * H_inv k * M_seq k = H_inv k) →
      (∀ k < N, gaussMatDag (T_seq k) * H_inv (k + 1) * T_seq k = H_inv k) →
      gaussMatDag (movingPrimeWord M_seq T_seq N) * H_inv N * movingPrimeWord M_seq T_seq N = H_inv 0) ∧
    (∀ W_R W_S W_C : Matrix (Fin 3) (Fin 3) GaussRat,
      Matrix.trace (decoupledChannelMatrix W_R W_S W_C) =
        Matrix.trace W_R + Matrix.trace W_S + Matrix.trace W_C ∧
      (decoupledChannelMatrix W_R W_S W_C).det = W_R.det * W_S.det * W_C.det) ∧
    ((∀ (e : ℕ) (P : Polynomial GaussRat), P.natDegree ≤ e →
        (twistedDiff gaussRatI)^[e + 1] (fun j => gaussRatI ^ j * P.eval (j : GaussRat)) = 0) ∧
     (∀ (e : ℕ) (P : Polynomial EisenRat), P.natDegree ≤ e →
        (twistedDiff eisenRatOmega)^[e + 1] (fun j => eisenRatOmega ^ j * P.eval (j : EisenRat)) = 0)) :=
  ⟨⟨r6_guard_s3_moving_seed_defect.1, r6_guard_s3_moving_seed_defect.2.2⟩,
   fun hs ha0 ha1 => ⟨squierH3_eq_LDL hs ha0 ha1, sheared_unitarity hs ha0 ha1⟩,
   fun s₁ s₂ S hS => squierH3Inv_moving_prime_transport s₁ s₂ S hS,
   fun M_seq T_seq H_inv N hM hT => movingPrimeWord_preserves_metric M_seq T_seq H_inv N hM hT,
   fun W_R W_S W_C => ⟨decoupledChannelMatrix_trace W_R W_S W_C, decoupledChannelMatrix_det W_R W_S W_C⟩,
   ⟨complexNewton_gaussRat_annihilation, complexNewton_eisenRat_annihilation⟩⟩

end ExactFlickerTheorem.RiemannHypothesis.Research.SquierLDLMetricTransportAndNewtonBridge
