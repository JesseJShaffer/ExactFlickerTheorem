module

public import RiemannHypothesis.Research.SquierPsi1BurauLocalEulerFactorBridge
public import Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.IntegralB4SquierConeAndLKBRelationBridge

open ExactFlickerTheorem.RiemannHypothesis.Research.SquierPsi1BurauLocalEulerFactorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryFiveUPDualProcessionBridge
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OperationalWaveSumCommRingAndWalkBridge (sHat)
open Matrix
open scoped LaurentPolynomial

@[expose] public section

/-! # Integral `B_4` Squier Unitary Cone, `ZMod 5` vs. `ℤ[T;T⁻¹]` Collapse Guard & `LKB_4` Relations
Pure-discrete algebraic bridge (`LAW-4`, `0` `ℝ`/`ℂ` imports):
1. `B_3`/`B_4` Squier `H_2`/`H_3` unitarity over `[CommRing R]` with involution `bar` + `ℤ[T;T⁻¹]`
   specialization, `GaussRat` `(4, 1)` vs. `(2, 1)` (`det H_3 = -84/125 < 0`), & `M2` `sHat` bridge;
2. `R11-GUARD-BR1`: `ZMod 5` order-6/12 collapse vs. `LaurentPolynomial ℤ` non-collapse;
3. `R11-POS-BR2`: Universal `6 × 6` `LKB_4` inverses & Artin braid / far-commutation relations. -/

private lemma forall_fin1 {P : Fin 1 → Prop} (h0 : P 0) : ∀ i : Fin 1, P i := Fin.forall_iff_succ.mpr ⟨h0, fun i => i.elim0⟩
private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := Fin.forall_iff_succ.mpr ⟨h0, forall_fin1 h1⟩
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, forall_fin2 h1 h2⟩
private lemma forall_fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i : Fin 6, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, Fin.forall_iff_succ.mpr ⟨h1, Fin.forall_iff_succ.mpr ⟨h2, forall_fin3 h3 h4 h5⟩⟩⟩
private lemma one_fin3 {R : Type*} [CommRing R] : (1 : Matrix (Fin 3) (Fin 3) R) = !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by
  apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;> simp
private lemma one_fin6 {R : Type*} [CommRing R] : (1 : Matrix (Fin 6) (Fin 6) R) =
    !![1,0,0,0,0,0; 0,1,0,0,0,0; 0,0,1,0,0,0; 0,0,0,1,0,0; 0,0,0,0,1,0; 0,0,0,0,0,1] := by
  apply Matrix.ext; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

-- SECTION 1: RING-WITH-INVOLUTION SQUIER UNITARITY & `GaussRat`/`M2` CONE BRIDGE
def matDagR {R : Type*} [NonAssocSemiring R] (bar : R →+* R) {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin n) (Fin m) R := Matrix.of fun i j => bar (A j i)

def squierH2R {R : Type*} [CommRing R] (bar : R →+* R) (s : R) : Matrix (Fin 2) (Fin 2) R :=
  let a := s + bar s; !![a, -bar s; -s, a]

def squierH3R {R : Type*} [CommRing R] (bar : R →+* R) (s : R) : Matrix (Fin 3) (Fin 3) R :=
  let a := s + bar s; !![a, -bar s, 0; -s, a, -bar s; 0, -s, a]

theorem squierH2R_hermitian {R : Type*} [CommRing R] (bar : R →+* R)
    (hbar : ∀ x, bar (bar x) = x) (s : R) : matDagR bar (squierH2R bar s) = squierH2R bar s := by
  apply Matrix.ext; refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
    simp [matDagR, squierH2R, hbar, add_comm]

theorem squierH3R_hermitian {R : Type*} [CommRing R] (bar : R →+* R)
    (hbar : ∀ x, bar (bar x) = x) (s : R) : matDagR bar (squierH3R bar s) = squierH3R bar s := by
  apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    simp [matDagR, squierH3R, hbar, add_comm]

private lemma smul_squierH2R {R : Type*} [CommRing R] (bar : R →+* R) {s s_inv : R}
    (hs : s * s_inv = 1) (hbar_s : bar s = s_inv) :
    s • squierH2R bar s = !![s ^ 2 + 1, -1; -s ^ 2, s ^ 2 + 1] := by
  apply Matrix.ext; refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
    simp [Matrix.smul_apply, squierH2R, hbar_s, mul_add, hs]
  all_goals ring

private lemma smul_squierH3R {R : Type*} [CommRing R] (bar : R →+* R) {s s_inv : R}
    (hs : s * s_inv = 1) (hbar_s : bar s = s_inv) :
    s • squierH3R bar s = !![s ^ 2 + 1, -1, 0; -s ^ 2, s ^ 2 + 1, -1; 0, -s ^ 2, s ^ 2 + 1] := by
  apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    simp [Matrix.smul_apply, squierH3R, hbar_s, mul_add, hs]
  all_goals ring

private lemma cancel_s3_matrix {R : Type*} [CommRing R] {m n : ℕ} {s s_inv : R}
    (hs : s * s_inv = 1) {A B : Matrix (Fin m) (Fin n) R} (h : (s ^ 3) • A = (s ^ 3) • B) :
    A = B := by
  have hinv : s_inv ^ 3 * s ^ 3 = 1 := by
    calc s_inv ^ 3 * s ^ 3 = (s * s_inv) ^ 3 := by ring
      _ = 1 := by rw [hs, one_pow]
  calc A = (1 : R) • A := (one_smul R A).symm
    _ = (s_inv ^ 3 * s ^ 3) • A := by rw [hinv]
    _ = s_inv ^ 3 • ((s ^ 3) • A) := mul_smul _ _ _
    _ = s_inv ^ 3 • ((s ^ 3) • B) := by rw [h]
    _ = (s_inv ^ 3 * s ^ 3) • B := (mul_smul _ _ _).symm
    _ = (1 : R) • B := by rw [hinv]
    _ = B := one_smul R B

private lemma scale_s3_prod {R : Type*} [CommRing R] {d : ℕ} (s : R)
    (M H D : Matrix (Fin d) (Fin d) R) : (s ^ 3) • (M * H * D) = M * (s • H) * (s ^ 2 • D) := by
  calc (s ^ 3) • (M * H * D) = (s ^ 2 * s) • (M * H * D) := by rw [show s ^ 3 = s ^ 2 * s by ring]
    _ = s ^ 2 • (s • (M * H * D)) := mul_smul _ _ _
    _ = s ^ 2 • (M * (s • H) * D) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = M * (s • H) * (s ^ 2 • D) := by rw [← Matrix.mul_smul]

theorem squierH2R_burau_unitary {R : Type*} [CommRing R] (bar : R →+* R)
    {s s_inv : R} (hs : s * s_inv = 1) (hbar_s : bar s = s_inv) (j : Fin 2) :
    burauMat 2 j (s ^ 2) * squierH2R bar s * matDagR bar (burauMat 2 j (s ^ 2)) =
      squierH2R bar s := by
  apply cancel_s3_matrix hs
  rw [scale_s3_prod, smul_squierH2R bar hs hbar_s,
    show s ^ 3 • squierH2R bar s = s ^ 2 • (s • squierH2R bar s) by
      rw [← mul_smul, show s ^ 2 * s = s ^ 3 by ring], smul_squierH2R bar hs hbar_s]
  have hs2 : s ^ 2 * s_inv ^ 2 = 1 := by rw [← mul_pow, hs, one_pow]
  have heq := burauMat_two_eq (s ^ 2)
  revert j; refine forall_fin2 ?_ ?_
  · have hD : s ^ 2 • matDagR bar (burauMat 2 0 (s ^ 2)) = !![-1, 1; 0, s ^ 2] := by
      rw [heq.1]; apply Matrix.ext; refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
        simp [Matrix.smul_apply, matDagR, hbar_s, hs2]
    rw [hD, heq.1]; apply Matrix.ext; refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]; all_goals ring
  · have hD : s ^ 2 • matDagR bar (burauMat 2 1 (s ^ 2)) = !![s ^ 2, 0; s ^ 2, -1] := by
      rw [heq.2]; apply Matrix.ext; refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
        simp [Matrix.smul_apply, matDagR, hbar_s, hs2]
    rw [hD, heq.2]; apply Matrix.ext; refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]; all_goals ring

theorem squierH3R_burau_unitary {R : Type*} [CommRing R] (bar : R →+* R)
    {s s_inv : R} (hs : s * s_inv = 1) (hbar_s : bar s = s_inv) (j : Fin 3) :
    burauMat 3 j (s ^ 2) * squierH3R bar s * matDagR bar (burauMat 3 j (s ^ 2)) =
      squierH3R bar s := by
  apply cancel_s3_matrix hs
  rw [scale_s3_prod, smul_squierH3R bar hs hbar_s,
    show s ^ 3 • squierH3R bar s = s ^ 2 • (s • squierH3R bar s) by
      rw [← mul_smul, show s ^ 2 * s = s ^ 3 by ring], smul_squierH3R bar hs hbar_s]
  have hs2 : s ^ 2 * s_inv ^ 2 = 1 := by rw [← mul_pow, hs, one_pow]
  have heq := burauMat_three_eq (s ^ 2)
  revert j; refine forall_fin3 ?_ ?_ ?_
  · have hD : s ^ 2 • matDagR bar (burauMat 3 0 (s ^ 2)) = !![-1, 1, 0; 0, s ^ 2, 0; 0, 0, s ^ 2] := by
      rw [heq.1]; apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
        simp [Matrix.smul_apply, matDagR, hbar_s, hs2]
    rw [hD, heq.1]; apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply]; all_goals ring
  · have hD : s ^ 2 • matDagR bar (burauMat 3 1 (s ^ 2)) = !![s ^ 2, 0, 0; s ^ 2, -1, 1; 0, 0, s ^ 2] := by
      rw [heq.2.1]; apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
        simp [Matrix.smul_apply, matDagR, hbar_s, hs2]
    rw [hD, heq.2.1]; apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply]; all_goals ring
  · have hD : s ^ 2 • matDagR bar (burauMat 3 2 (s ^ 2)) = !![s ^ 2, 0, 0; 0, s ^ 2, 0; 0, s ^ 2, -1] := by
      rw [heq.2.2]; apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
        simp [Matrix.smul_apply, matDagR, hbar_s, hs2]
    rw [hD, heq.2.2]; apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply]; all_goals ring

theorem squierH2R_H3R_laurent_unitary :
    let barL : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] := (LaurentPolynomial.invert (R := ℤ)).toRingHom
    let s : ℤ[T;T⁻¹] := LaurentPolynomial.T 1
    (∀ x, barL (barL x) = x) ∧
    (∀ j : Fin 2, burauMat 2 j (s ^ 2) * squierH2R barL s * matDagR barL (burauMat 2 j (s ^ 2)) =
      squierH2R barL s) ∧
    (∀ j : Fin 3, burauMat 3 j (s ^ 2) * squierH3R barL s * matDagR barL (burauMat 3 j (s ^ 2)) =
      squierH3R barL s) := by
  intro barL s
  have hs : s * LaurentPolynomial.T (-1) = 1 := by
    dsimp [s]; rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  exact ⟨LaurentPolynomial.involutive_invert,
    squierH2R_burau_unitary barL hs (LaurentPolynomial.invert_T 1),
    squierH3R_burau_unitary barL hs (LaurentPolynomial.invert_T 1)⟩

theorem squierCone_gaussRat_separation_and_sHat_bridge :
    (0 < (squierH2 (squierSplitS ⟨4, 1⟩)).det.re ∧ 0 < (squierH3 (squierSplitS ⟨4, 1⟩)).det.re) ∧
    ((squierH3 (squierSplitS ⟨2, 1⟩)).det = ⟨-84 / 125, 0⟩ ∧
     (squierH3 (squierSplitS ⟨2, 1⟩)).det.re < 0 ∧ 0 < (squierH2 (squierSplitS ⟨2, 1⟩)).det.re) ∧
    (∀ a b : ℤ, a ^ 2 < b ^ 2 →
      (0 < (squierH3 (squierSplitS ⟨b, a⟩)).det.re ↔
        4 * (sHat a b - (a + b)) ^ 2 > (sHat (b - a) (b + a) - 2 * b) ^ 2)) ∧
    (4 * (sHat (1 : ℤ) 4 - ((1 : ℤ) + 4)) ^ 2 > (sHat ((4 : ℤ) - 1) ((4 : ℤ) + 1) - 2 * 4) ^ 2 ∧
     4 * (sHat (1 : ℤ) 2 - ((1 : ℤ) + 2)) ^ 2 < (sHat ((2 : ℤ) - 1) ((2 : ℤ) + 1) - 2 * 2) ^ 2) := by
  have hw := squierCone_witnesses_4_1_and_2_1
  have h21_s : squierSplitS ⟨2, 1⟩ = ⟨3 / 5, 4 / 5⟩ := by
    unfold squierSplitS gaussRatOfInt gaussRatScaleQ gaussNormSq; rw [pow_two]; ext <;> simp <;> norm_num
  have h21_ns : gaussRatNormSq (squierSplitS ⟨2, 1⟩) = 1 := by rw [h21_s]; unfold gaussRatNormSq; norm_num
  have h21_det : (squierH3 (squierSplitS ⟨2, 1⟩)).det = ⟨-84 / 125, 0⟩ := by
    rw [squierH3_det h21_ns, h21_s]; ext <;> simp; norm_num
  refine ⟨⟨hw.1.2.1, hw.1.2.2⟩, ⟨h21_det, hw.2.2.2, hw.2.2.1⟩, fun a b hab => ?_, ?_⟩
  · have hd : (⟨b, a⟩ : GaussInt) ≠ 0 := fun h => by
      have hre : b = 0 := congrArg GaussInt.re h; have him : a = 0 := congrArg GaussInt.im h
      rw [hre, him] at hab; exact lt_irrefl 0 hab
    have hns_pos : ∀ z : GaussInt, z ≠ 0 → 0 < gaussNormSq z := fun z hz => by
      refine lt_of_le_of_ne (by unfold gaussNormSq; nlinarith) fun h0 => hz ?_
      unfold gaussNormSq at h0
      have hre0 : z.re = 0 := by nlinarith
      have him0 : z.im = 0 := by nlinarith
      ext <;> simp [hre0, him0]
    have hcone := (squierCone_equiv hd).1
    have hsHat := (squier_cone_sHat_gauss_bridge a b).2.2.2.2.1
    have ha_lt : ((⟨b, a⟩ : GaussInt).im : ℚ) ^ 2 < ((⟨b, a⟩ : GaussInt).re : ℚ) ^ 2 := by exact_mod_cast hab
    constructor
    · intro h3
      have hN : (0 : ℚ) < (gaussNormSq ⟨b, a⟩ : ℚ) := by exact_mod_cast hns_pos ⟨b, a⟩ hd
      have hsre : (squierSplitS ⟨b, a⟩).re = (gaussNormSq ⟨b, a⟩ : ℚ)⁻¹ * ((b : ℚ) ^ 2 - (a : ℚ) ^ 2) := by
        unfold squierSplitS gaussRatOfInt gaussRatScaleQ; rw [pow_two]; simp; ring
      have hd_re : (0 : ℚ) < (squierSplitS ⟨b, a⟩).re := by rw [hsre]; exact mul_pos (inv_pos.mpr hN) (sub_pos.mpr ha_lt)
      have ha_pos : 0 < (squierSplitS ⟨b, a⟩ + gaussRatConj (squierSplitS ⟨b, a⟩)).re := by rw [gaussRat_add_conj]; linarith
      have hns_s : gaussRatNormSq (squierSplitS ⟨b, a⟩) = 1 := by
        have hnorm := (gaussAngularRecip_normSq_and_unit_invariant 1).1 (gaussRatOfInt ⟨b, a⟩)
          (by rw [gaussRatOfInt_normSq]; exact_mod_cast (hns_pos ⟨b, a⟩ hd).ne')
        have hsq : squierSplitS ⟨b, a⟩ ^ 2 = gaussAngularRecip 1 (gaussRatOfInt ⟨b, a⟩) := by
          unfold squierSplitS gaussAngularRecip
          rw [mul_pow, ← pow_mul, show 2 * 2 = 4 * 1 by rfl, pow_two (gaussRatScaleQ _ 1),
            gaussRatScaleQ_mul_scale, one_mul, ← pow_two, gaussRatOfInt_normSq, show 2 * 1 = 2 by rfl]
          congr 1; ext <;> simp [gaussRatScaleQ]
        have h1 : gaussRatNormSq (squierSplitS ⟨b, a⟩) * gaussRatNormSq (squierSplitS ⟨b, a⟩) = 1 := by
          rw [← gaussRatNormSq_mul, ← pow_two, hsq]; exact hnorm
        nlinarith [show 0 ≤ gaussRatNormSq (squierSplitS ⟨b, a⟩) by
          unfold gaussRatNormSq; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)]
      have him2 : (squierSplitS ⟨b, a⟩).re ^ 2 - (squierSplitS ⟨b, a⟩).im ^ 2 > 0 := by
        have h3re : (squierH3 (squierSplitS ⟨b, a⟩)).det.re =
            4 * (squierSplitS ⟨b, a⟩).re * ((squierSplitS ⟨b, a⟩).re ^ 2 - (squierSplitS ⟨b, a⟩).im ^ 2) := by
          rw [squierH3_det hns_s]
        rw [h3re] at h3; nlinarith
      have hns_q : (squierSplitS ⟨b, a⟩).re ^ 2 + (squierSplitS ⟨b, a⟩).im ^ 2 = 1 := by rw [sq, sq]; exact hns_s
      have h2re : (squierH2 (squierSplitS ⟨b, a⟩)).det.re = 4 * (squierSplitS ⟨b, a⟩).re ^ 2 - 1 := by
        rw [squierH2_det hns_s]
      have hq_q : 6 * (b : ℚ) ^ 2 * (a : ℚ) ^ 2 < (b : ℚ) ^ 4 + (a : ℚ) ^ 4 :=
        (hcone.mp ⟨ha_pos, by rw [h2re]; linarith, h3⟩).2
      have hq_z : 6 * b ^ 2 * a ^ 2 < b ^ 4 + a ^ 4 := by exact_mod_cast hq_q
      exact hsHat.mpr (by linarith)
    · intro hs_gt
      have hq_z : 6 * a ^ 2 * b ^ 2 < b ^ 4 + a ^ 4 := hsHat.mp hs_gt
      have hq_q : 6 * (a : ℚ) ^ 2 * (b : ℚ) ^ 2 < (b : ℚ) ^ 4 + (a : ℚ) ^ 4 := by exact_mod_cast hq_z
      exact (hcone.mpr ⟨ha_lt, by linarith⟩).2.2
  · have h14 := (squier_cone_sHat_gauss_bridge 1 4).2.2.2.1
    have h12 := (squier_cone_sHat_gauss_bridge 1 2).2.2.2.1
    norm_num at h14 h12 ⊢; exact ⟨by linarith, by linarith⟩

-- SECTION 2: `R11-GUARD-BR1` — `ZMod 5` COLLAPSE VS. `ℤ[T;T⁻¹]` NON-COLLAPSE
theorem burau3_s1_s2_pow6_eq {R : Type*} [CommRing R] (t : R) :
    (burauMat 3 0 t * burauMat 3 1 t) ^ 6 =
      !![t ^ 6, 0, 0; 0, t ^ 6, 0; (t ^ 2 - t ^ 3) * (t ^ 3 + 1), (t - t ^ 3) * (t ^ 3 + 1), 1] := by
  have heq := burauMat_three_eq t
  have hM : burauMat 3 0 t * burauMat 3 1 t = !![-t, -t, 0; t, 0, 0; 0, t, 1] := by
    rw [heq.1, heq.2.1]; apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hM2 : (burauMat 3 0 t * burauMat 3 1 t) ^ 2 = !![0, t ^ 2, 0; -t ^ 2, -t ^ 2, 0; t ^ 2, t, 1] := by
    rw [pow_two, hM]; apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]; all_goals ring
  have hM3 : (burauMat 3 0 t * burauMat 3 1 t) ^ 3 =
      !![t ^ 3, 0, 0; 0, t ^ 3, 0; t ^ 2 - t ^ 3, t - t ^ 3, 1] := by
    rw [pow_succ, hM2, hM]; apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]; all_goals ring
  rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, pow_two, hM3]; apply Matrix.ext
  refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]; all_goals ring

theorem burau3_s1_s2_pow12_eq {R : Type*} [CommRing R] (t : R) :
    (burauMat 3 0 t * burauMat 3 1 t) ^ 12 =
      !![t ^ 12, 0, 0; 0, t ^ 12, 0;
         (t ^ 2 - t ^ 3) * (t ^ 3 + 1) * (t ^ 6 + 1), (t - t ^ 3) * (t ^ 3 + 1) * (t ^ 6 + 1), 1] := by
  rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, pow_two, burau3_s1_s2_pow6_eq]; apply Matrix.ext
  refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three]; all_goals ring

private lemma zmod5_nz_pow12 {t : ZMod 5} (ht : t ≠ 0) :
    t ^ 12 = 1 ∧ (t ^ 2 - t ^ 3) * (t ^ 3 + 1) * (t ^ 6 + 1) = 0 ∧
    (t - t ^ 3) * (t ^ 3 + 1) * (t ^ 6 + 1) = 0 := by
  have hcast : t = ((t.val : ℕ) : ZMod 5) := (ZMod.natCast_zmod_val t).symm
  have hlt : t.val < 5 := ZMod.val_lt t
  rw [hcast] at ht ⊢
  rcases hval : t.val with _ | _ | _ | _ | _ | v
  · rw [hval, Nat.cast_zero] at ht; exact absurd rfl ht
  · rw [Nat.cast_one]; exact ⟨by norm_num, by ring, by ring⟩
  · have h6 : ((2 : ℕ) : ZMod 5) ^ 6 + 1 = 0 := by
      calc ((2 : ℕ) : ZMod 5) ^ 6 + 1 = ((13 * 5 : ℕ) : ZMod 5) := by norm_cast
        _ = 13 * ((5 : ℕ) : ZMod 5) := by push_cast; rfl
        _ = 0 := by rw [ZMod.natCast_self, mul_zero]
    have h6eq : ((2 : ℕ) : ZMod 5) ^ 6 = -1 := eq_neg_of_add_eq_zero_left h6
    exact ⟨by rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, h6eq]; norm_num,
      by rw [h6, mul_zero], by rw [h6, mul_zero]⟩
  · have h6 : ((3 : ℕ) : ZMod 5) ^ 6 + 1 = 0 := by
      calc ((3 : ℕ) : ZMod 5) ^ 6 + 1 = ((146 * 5 : ℕ) : ZMod 5) := by norm_cast
        _ = 146 * ((5 : ℕ) : ZMod 5) := by push_cast; rfl
        _ = 0 := by rw [ZMod.natCast_self, mul_zero]
    have h6eq : ((3 : ℕ) : ZMod 5) ^ 6 = -1 := eq_neg_of_add_eq_zero_left h6
    exact ⟨by rw [show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, h6eq]; norm_num,
      by rw [h6, mul_zero], by rw [h6, mul_zero]⟩
  · have h4 : ((4 : ℕ) : ZMod 5) = -1 :=
      eq_neg_of_add_eq_zero_left (by calc ((4 : ℕ) : ZMod 5) + 1 = ((5 : ℕ) : ZMod 5) := by norm_cast
        _ = 0 := ZMod.natCast_self 5)
    rw [h4]; exact ⟨by norm_num, by ring, by ring⟩
  · rw [hval] at hlt; exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 5 v))

theorem burau3_zmod5_collapse_vs_laurent_noncollapse :
    (burauMat 3 0 (-1 : ZMod 5) * burauMat 3 1 (-1 : ZMod 5)) ^ 6 = 1 ∧
    (∀ t₀ : (ZMod 5)ˣ, (burauMat 3 0 (t₀ : ZMod 5) * burauMat 3 1 (t₀ : ZMod 5)) ^ 12 = 1) ∧
    ((burauMat 3 0 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) * burauMat 3 1 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹])) ^ 6 ≠ 1 ∧
     (burauMat 3 0 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) * burauMat 3 1 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹])) ^ 12 ≠ 1) := by
  refine ⟨?_, fun t₀ => ?_, ?_⟩
  · rw [burau3_s1_s2_pow6_eq (-1 : ZMod 5)]
    rw [show (-1 : ZMod 5) ^ 6 = 1 by norm_num, show (-1 : ZMod 5) ^ 3 + 1 = 0 by norm_num,
      mul_zero, mul_zero, ← one_fin3]
  · have ht0 : (t₀ : ZMod 5) ≠ 0 := fun h => by
      have hmul : (t₀ : ZMod 5) * ((t₀⁻¹ : (ZMod 5)ˣ) : ZMod 5) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [h, zero_mul] at hmul
      have hv := congrArg ZMod.val hmul
      rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast] at hv; norm_num at hv
    obtain ⟨h12, hf1, hf2⟩ := zmod5_nz_pow12 ht0
    rw [burau3_s1_s2_pow12_eq (t₀ : ZMod 5), h12, hf1, hf2, ← one_fin3]
  · refine ⟨fun h6 => ?_, fun h12 => ?_⟩
    · have hc := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹] => (A 0 0).coeff 6) h6
      rw [burau3_s1_s2_pow6_eq] at hc
      change ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ^ 6).coeff 6 =
        ((1 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) 0 0).coeff 6 at hc
      have hl : ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ^ 6).coeff 6 = 1 := by
        simp [LaurentPolynomial.T_pow, LaurentPolynomial.T_apply]
      have hr : ((1 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) 0 0).coeff 6 = 0 := by
        rw [Matrix.one_apply_eq, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]; norm_num
      rw [hl, hr] at hc; exact one_ne_zero hc
    · have hc := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹] => (A 0 0).coeff 12) h12
      rw [burau3_s1_s2_pow12_eq] at hc
      change ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ^ 12).coeff 12 =
        ((1 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) 0 0).coeff 12 at hc
      have hl : ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ^ 12).coeff 12 = 1 := by
        simp [LaurentPolynomial.T_pow, LaurentPolynomial.T_apply]
      have hr : ((1 : Matrix (Fin 3) (Fin 3) ℤ[T;T⁻¹]) 0 0).coeff 12 = 0 := by
        rw [Matrix.one_apply_eq, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]; norm_num
      rw [hl, hr] at hc; exact one_ne_zero hc

-- SECTION 3: `R11-POS-BR2` — UNIVERSAL `6 × 6` `LKB_4` GENERATORS, INVERSES & BRAID LAWS
def lkb4Gen {R : Type*} [CommRing R] (k : Fin 3) (q t : R) : Matrix (Fin 6) (Fin 6) R :=
  ![!![q ^ 2 * t, q * t * (q - 1), q * t * (q - 1), 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0;
       0, q, 0, 1 - q, 0, 0; 0, 0, q, 0, 1 - q, 0; 0, 0, 0, 0, 0, 1],
    !![1 - q, 1, 0, 0, 0, 0; q, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0;
       0, q ^ 2 * t * (q - 1), q * t * (q - 1) ^ 2, q ^ 2 * t, q * t * (q - 1), 0;
       0, 0, 0, 0, 0, 1; 0, 0, 0, 0, q, 1 - q],
    !![1, 0, 0, 0, 0, 0; 0, 1 - q, 1, 0, 0, 0; 0, q, 0, 0, 0, 0;
       0, 0, 0, 1 - q, 1, 0; 0, 0, 0, q, 0, 0;
       0, 0, q ^ 3 * t * (q - 1), 0, q ^ 2 * t * (q - 1), q ^ 2 * t]] k

def lkb4Inv {R : Type*} [CommRing R] (k : Fin 3) (q q_inv _t t_inv : R) :
    Matrix (Fin 6) (Fin 6) R :=
  ![!![q_inv ^ 2 * t_inv, -(q_inv ^ 2 * (q - 1) ^ 2), -(q_inv ^ 2 * (q - 1) ^ 2),
         -(q_inv ^ 2 * (q - 1)), -(q_inv ^ 2 * (q - 1)), 0;
       0, 1 - q_inv, 0, q_inv, 0, 0; 0, 0, 1 - q_inv, 0, q_inv, 0;
       0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1],
    !![0, q_inv, 0, 0, 0, 0; 1, 1 - q_inv, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0;
       1 - q, -(q_inv * (q - 1) ^ 2), -(q_inv * (q - 1) ^ 2),
         q_inv ^ 2 * t_inv, -(q_inv ^ 2 * (q - 1) ^ 2), -(q_inv ^ 2 * (q - 1));
       0, 0, 0, 0, 1 - q_inv, q_inv; 0, 0, 0, 0, 1, 0],
    !![1, 0, 0, 0, 0, 0; 0, 0, q_inv, 0, 0, 0; 0, 1, 1 - q_inv, 0, 0, 0;
       0, 0, 0, 0, q_inv, 0; 0, 0, 0, 1, 1 - q_inv, 0;
       0, -(q * (q - 1)), -((q - 1) ^ 2), -(q - 1), -(q_inv * (q - 1) ^ 2), q_inv ^ 2 * t_inv]] k

private def lkb4InvScaled {R : Type*} [CommRing R] (k : Fin 3) (q t : R) :
    Matrix (Fin 6) (Fin 6) R :=
  ![!![1, -(t * (q - 1) ^ 2), -(t * (q - 1) ^ 2), -(t * (q - 1)), -(t * (q - 1)), 0;
       0, q * (q - 1) * t, 0, q * t, 0, 0; 0, 0, q * (q - 1) * t, 0, q * t, 0;
       0, q ^ 2 * t, 0, 0, 0, 0; 0, 0, q ^ 2 * t, 0, 0, 0; 0, 0, 0, 0, 0, q ^ 2 * t],
    !![0, q * t, 0, 0, 0, 0; q ^ 2 * t, q * (q - 1) * t, 0, 0, 0, 0; 0, 0, q ^ 2 * t, 0, 0, 0;
       q ^ 2 * t * (1 - q), -(q * t * (q - 1) ^ 2), -(q * t * (q - 1) ^ 2),
         1, -(t * (q - 1) ^ 2), -(t * (q - 1));
       0, 0, 0, 0, q * (q - 1) * t, q * t; 0, 0, 0, 0, q ^ 2 * t, 0],
    !![q ^ 2 * t, 0, 0, 0, 0, 0; 0, 0, q * t, 0, 0, 0; 0, q ^ 2 * t, q * (q - 1) * t, 0, 0, 0;
       0, 0, 0, 0, q * t, 0; 0, 0, 0, q ^ 2 * t, q * (q - 1) * t, 0;
       0, -(q ^ 3 * t * (q - 1)), -(q ^ 2 * t * (q - 1) ^ 2), -(q ^ 2 * t * (q - 1)),
         -(q * t * (q - 1) ^ 2), 1]] k

private lemma smul_lkb4Inv {R : Type*} [CommRing R] {q q_inv t t_inv : R}
    (hq : q * q_inv = 1) (ht : t * t_inv = 1) (k : Fin 3) :
    (q ^ 2 * t) • lkb4Inv k q q_inv t t_inv = lkb4InvScaled k q t := by
  have hq2 : q ^ 2 * q_inv ^ 2 = 1 := by rw [← mul_pow, hq, one_pow]
  have hqt1 : (q ^ 2 * t) * (q_inv ^ 2 * t_inv) = 1 := by rw [show (q ^ 2 * t) * (q_inv ^ 2 * t_inv) = (q ^ 2 * q_inv ^ 2) * (t * t_inv) by ring, hq2, ht, mul_one]
  have hqt2 : q ^ 2 * t * q_inv = q * t := by rw [show q ^ 2 * t * q_inv = (q * q_inv) * q * t by ring, hq, one_mul]
  have hqt3 : q ^ 2 * t * q_inv ^ 2 = t := by rw [show q ^ 2 * t * q_inv ^ 2 = (q ^ 2 * q_inv ^ 2) * t by ring, hq2, one_mul]
  have hqt4 : q ^ 3 * t * q_inv ^ 2 = q * t := by rw [show q ^ 3 * t * q_inv ^ 2 = (q ^ 2 * q_inv ^ 2) * q * t by ring, hq2, one_mul]
  have hqt5 : q ^ 4 * t * q_inv ^ 2 = q ^ 2 * t := by rw [show q ^ 4 * t * q_inv ^ 2 = (q ^ 2 * q_inv ^ 2) * q ^ 2 * t by ring, hq2, one_mul]
  have hqt6 : q ^ 3 * t * q_inv = q ^ 2 * t := by rw [show q ^ 3 * t * q_inv = (q * q_inv) * q ^ 2 * t by ring, hq, one_mul]
  have hqt7 : q ^ 4 * t * q_inv = q ^ 3 * t := by rw [show q ^ 4 * t * q_inv = (q * q_inv) * q ^ 3 * t by ring, hq, one_mul]
  fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, lkb4Inv, lkb4InvScaled, hqt1])
  all_goals ring_nf
  all_goals simp only [hqt2, hqt3, hqt4, hqt5, hqt6, hqt7]
  all_goals ring

theorem lkb4_inverse_laws {R : Type*} [CommRing R] {q q_inv t t_inv : R}
    (hq : q * q_inv = 1) (ht : t * t_inv = 1) (k : Fin 3) :
    lkb4Gen k q t * lkb4Inv k q q_inv t t_inv = 1 ∧ lkb4Inv k q q_inv t t_inv * lkb4Gen k q t = 1 := by
  have hinv : (q_inv ^ 2 * t_inv) * (q ^ 2 * t) = 1 := by
    rw [show (q_inv ^ 2 * t_inv) * (q ^ 2 * t) = (q * q_inv) ^ 2 * (t * t_inv) by ring, hq, ht]; norm_num
  have cancel_q2t : ∀ A : Matrix (Fin 6) (Fin 6) R,
      (q ^ 2 * t) • A = (q ^ 2 * t) • (1 : Matrix (Fin 6) (Fin 6) R) → A = 1 := fun A hA => by
    calc A = (1 : R) • A := (one_smul R A).symm
      _ = ((q_inv ^ 2 * t_inv) * (q ^ 2 * t)) • A := by rw [hinv]
      _ = (q_inv ^ 2 * t_inv) • ((q ^ 2 * t) • A) := mul_smul _ _ _
      _ = (q_inv ^ 2 * t_inv) • ((q ^ 2 * t) • (1 : Matrix (Fin 6) (Fin 6) R)) := by rw [hA]
      _ = ((q_inv ^ 2 * t_inv) * (q ^ 2 * t)) • (1 : Matrix (Fin 6) (Fin 6) R) := (mul_smul _ _ _).symm
      _ = (1 : R) • (1 : Matrix (Fin 6) (Fin 6) R) := by rw [hinv]
      _ = 1 := one_smul R _
  constructor
  · apply cancel_q2t; rw [← Matrix.mul_smul, smul_lkb4Inv hq ht k, one_fin6]
    fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, Matrix.smul_apply, lkb4Gen, lkb4InvScaled]); all_goals ring
  · apply cancel_q2t; rw [← Matrix.smul_mul, smul_lkb4Inv hq ht k, one_fin6]
    fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, Matrix.smul_apply, lkb4Gen, lkb4InvScaled]); all_goals ring

private lemma lkb4_01 {R : Type*} [CommRing R] (q t : R) :
    lkb4Gen 0 q t * lkb4Gen 1 q t =
      !![0, q^2 * t, -q * t + q^2 * t, 0, 0, 0;
         0, -q^2 * t + q^3 * t, q * t - 2 * q^2 * t + q^3 * t, q^2 * t, -q * t + q^2 * t, 0;
         0, 0, 0, 0, 0, 1;
         q^2, -q^2 * t + 2 * q^3 * t - q^4 * t, q * t - 3 * q^2 * t + 3 * q^3 * t - q^4 * t, q^2 * t - q^3 * t, -q * t + 2 * q^2 * t - q^3 * t, 0;
         0, 0, q, 0, 0, 1 - q; 0, 0, 0, 0, q, 1 - q] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, lkb4Gen]; all_goals ring

private lemma lkb4_10 {R : Type*} [CommRing R] (q t : R) :
    lkb4Gen 1 q t * lkb4Gen 0 q t =
      !![q^2 * t - q^3 * t, -q * t + 2 * q^2 * t - q^3 * t, -q * t + 2 * q^2 * t - q^3 * t, 1, 0, 0;
         q^3 * t, -q^2 * t + q^3 * t, -q^2 * t + q^3 * t, 0, 0, 0; 0, 0, 0, 0, 1, 0;
         0, q^3 * t, -q^2 * t + q^3 * t, 0, 0, 0; 0, 0, 0, 0, 0, 1;
         0, 0, q^2, 0, q - q^2, 1 - q] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, lkb4Gen]; all_goals ring

private lemma lkb4_12 {R : Type*} [CommRing R] (q t : R) :
    lkb4Gen 1 q t * lkb4Gen 2 q t =
      !![1 - q, 1 - q, 1, 0, 0, 0; q, 0, 0, 0, 0, 0; 0, q, 0, 0, 0, 0;
         0, 0, -q^2 * t + q^3 * t, 0, q^2 * t, 0;
         0, 0, -q^3 * t + q^4 * t, 0, -q^2 * t + q^3 * t, q^2 * t;
         0, 0, -q^3 * t + 2 * q^4 * t - q^5 * t, q^2, -q^2 * t + 2 * q^3 * t - q^4 * t, q^2 * t - q^3 * t] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, lkb4Gen]; all_goals ring

private lemma lkb4_21 {R : Type*} [CommRing R] (q t : R) :
    lkb4Gen 2 q t * lkb4Gen 1 q t =
      !![1 - q, 1, 0, 0, 0, 0; q - q^2, 0, 1, 0, 0, 0; q^2, 0, 0, 0, 0, 0;
         0, -q^2 * t + 2 * q^3 * t - q^4 * t, q * t - 3 * q^2 * t + 3 * q^3 * t - q^4 * t, q^2 * t - q^3 * t, -q * t + 2 * q^2 * t - q^3 * t, 1;
         0, -q^3 * t + q^4 * t, q^2 * t - 2 * q^3 * t + q^4 * t, q^3 * t, -q^2 * t + q^3 * t, 0;
         0, 0, -q^3 * t + q^4 * t, 0, q^3 * t, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, lkb4Gen]; all_goals ring

private lemma lkb4_b01 {R : Type*} [CommRing R] (q t : R) :
    lkb4Gen 0 q t * lkb4Gen 1 q t * lkb4Gen 0 q t = lkb4Gen 1 q t * lkb4Gen 0 q t * lkb4Gen 1 q t := by
  rw [lkb4_01, lkb4_10]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, lkb4Gen]; all_goals ring

private lemma lkb4_b12 {R : Type*} [CommRing R] (q t : R) :
    lkb4Gen 1 q t * lkb4Gen 2 q t * lkb4Gen 1 q t = lkb4Gen 2 q t * lkb4Gen 1 q t * lkb4Gen 2 q t := by
  rw [lkb4_12, lkb4_21]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_six, lkb4Gen]; all_goals ring

private lemma lkb4_b02 {R : Type*} [CommRing R] (q t : R) :
    lkb4Gen 0 q t * lkb4Gen 2 q t = lkb4Gen 2 q t * lkb4Gen 0 q t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, lkb4Gen]; all_goals ring

theorem lkb4_braid_relations {R : Type*} [CommRing R] (q t : R) :
    (lkb4Gen 0 q t * lkb4Gen 1 q t * lkb4Gen 0 q t = lkb4Gen 1 q t * lkb4Gen 0 q t * lkb4Gen 1 q t) ∧
    (lkb4Gen 1 q t * lkb4Gen 2 q t * lkb4Gen 1 q t = lkb4Gen 2 q t * lkb4Gen 1 q t * lkb4Gen 2 q t) ∧
    (lkb4Gen 0 q t * lkb4Gen 2 q t = lkb4Gen 2 q t * lkb4Gen 0 q t) :=
  ⟨lkb4_b01 q t, lkb4_b12 q t, lkb4_b02 q t⟩

-- SECTION 4: SUMMARY THEOREM (`L4a`)
theorem integral_b4_squier_cone_and_lkb4_summary :
    (∀ {R : Type*} [CommRing R] (bar : R →+* R) {s s_inv : R}, s * s_inv = 1 → bar s = s_inv →
      (∀ j : Fin 2, burauMat 2 j (s ^ 2) * squierH2R bar s * matDagR bar (burauMat 2 j (s ^ 2)) = squierH2R bar s) ∧
      (∀ j : Fin 3, burauMat 3 j (s ^ 2) * squierH3R bar s * matDagR bar (burauMat 3 j (s ^ 2)) = squierH3R bar s)) ∧
    ((0 < (squierH3 (squierSplitS ⟨4, 1⟩)).det.re ∧
      (squierH3 (squierSplitS ⟨2, 1⟩)).det = ⟨-84 / 125, 0⟩ ∧
      (squierH3 (squierSplitS ⟨2, 1⟩)).det.re < 0) ∧
     (∀ a b : ℤ, a ^ 2 < b ^ 2 →
      (0 < (squierH3 (squierSplitS ⟨b, a⟩)).det.re ↔
        4 * (sHat a b - (a + b)) ^ 2 > (sHat (b - a) (b + a) - 2 * b) ^ 2))) ∧
    ((burauMat 3 0 (-1 : ZMod 5) * burauMat 3 1 (-1 : ZMod 5)) ^ 6 = 1 ∧
     (∀ t₀ : (ZMod 5)ˣ, (burauMat 3 0 (t₀ : ZMod 5) * burauMat 3 1 (t₀ : ZMod 5)) ^ 12 = 1) ∧
     (burauMat 3 0 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) * burauMat 3 1 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹])) ^ 6 ≠ 1 ∧
     (burauMat 3 0 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) * burauMat 3 1 (LaurentPolynomial.T 1 : ℤ[T;T⁻¹])) ^ 12 ≠ 1) ∧
    (∀ {R : Type*} [CommRing R] {q q_inv t t_inv : R}, q * q_inv = 1 → t * t_inv = 1 →
      (∀ k : Fin 3, lkb4Gen k q t * lkb4Inv k q q_inv t t_inv = 1 ∧ lkb4Inv k q q_inv t t_inv * lkb4Gen k q t = 1) ∧
      lkb4Gen 0 q t * lkb4Gen 1 q t * lkb4Gen 0 q t = lkb4Gen 1 q t * lkb4Gen 0 q t * lkb4Gen 1 q t ∧
      lkb4Gen 1 q t * lkb4Gen 2 q t * lkb4Gen 1 q t = lkb4Gen 2 q t * lkb4Gen 1 q t * lkb4Gen 2 q t ∧
      lkb4Gen 0 q t * lkb4Gen 2 q t = lkb4Gen 2 q t * lkb4Gen 0 q t) :=
  ⟨fun {_} _ bar {_ _} hs hbar_s =>
     ⟨squierH2R_burau_unitary bar hs hbar_s, squierH3R_burau_unitary bar hs hbar_s⟩,
   ⟨⟨squierCone_gaussRat_separation_and_sHat_bridge.1.2,
     squierCone_gaussRat_separation_and_sHat_bridge.2.1.1,
     squierCone_gaussRat_separation_and_sHat_bridge.2.1.2.1⟩,
    squierCone_gaussRat_separation_and_sHat_bridge.2.2.1⟩,
   ⟨burau3_zmod5_collapse_vs_laurent_noncollapse.1,
    burau3_zmod5_collapse_vs_laurent_noncollapse.2.1,
    burau3_zmod5_collapse_vs_laurent_noncollapse.2.2.1,
    burau3_zmod5_collapse_vs_laurent_noncollapse.2.2.2⟩,
   fun {_} _ {_ _ _ _} hq ht =>
     ⟨lkb4_inverse_laws hq ht,
      (lkb4_braid_relations _ _).1,
      (lkb4_braid_relations _ _).2.1,
      (lkb4_braid_relations _ _).2.2⟩⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.IntegralB4SquierConeAndLKBRelationBridge
