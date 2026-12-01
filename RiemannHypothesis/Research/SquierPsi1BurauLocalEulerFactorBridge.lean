module

public import RiemannHypothesis.Research.ImaginaryFiveUPDualProcessionBridge
public import FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.RiemannHypothesis.Research.SquierPsi1BurauLocalEulerFactorBridge

open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryFiveUPDualProcessionBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
open Matrix

/-! # Squier `ψ₁` Unitary Cone, Arbitrary-`d` Burau Local Euler Factors & Symplectic Switches

Pure-discrete algebraic bridge (`LAW-4`, `0` `ℝ`/`ℂ` imports):
1. Arbitrary-dimension reduced Burau matrix `burauMat d j t`, agreement with `burauStep`,
   `burau4Left`/`burau4Right`, exact all-`d` local Euler factor
   `det (I + X • burauMat d j t) = (1 + X)^(d - 1) * (1 - X * C t)`, and exact depth-`m` trace law;
2. Conjugate split-prime Hecke identity (`p = 17, k = 1` and general `p ≡ 1 (mod 4)`),
   inert `1 - X^2` factor, and ramified `1 - (-1)^k X` factor at `1 + i`;
3. Pure-`GaussInt`/`GaussRat` Squier Hermitian forms `squierH2`, `squierH3`, unit-circle cone
   equivalence (`u^4 + v^4 > 6 u^2 v^2` for `d = 3`, `u^2 > 3 v^2` for `d = 2`) with `4+i`/`2+i`
   witnesses, exact `M_j(s^2) * H * M_j(s^2)^† = H` unitarity, and 4-strand Yang–Baxter;
4. Formal `R6-GUARD-S1` (`det J_3 = 0` at `t = -1`) together with `Sp(2, ℤ)` and `Sp(4, ℤ)` switches. -/

private lemma forall_fin1 {P : Fin 1 → Prop} (h0 : P 0) : ∀ i : Fin 1, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, fun i => i.elim0⟩
private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, forall_fin1 h1⟩
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, forall_fin2 h1 h2⟩
private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, forall_fin3 h1 h2 h3⟩

-- ============================================================================
-- SECTION 1: ARBITRARY-`d` BURAU MATRIX, ALL-`d` EULER FACTOR & TRACE IDENTITY
-- ============================================================================

/-- Arbitrary-dimension `d × d` reduced Burau generator `M_j(t)` over any commutative ring `R`. -/
def burauMat {R : Type*} [CommRing R] (d : ℕ) (j : Fin d) (t : R) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.of fun r c =>
    if c = j then
      if r = j then -t
      else if r.val + 1 = j.val then 1
      else if r.val = j.val + 1 then t
      else 0
    else if r = c then 1 else 0

theorem burauMat_two_eq {R : Type*} [CommRing R] (t : R) :
    burauMat 2 0 t = !![-t, 0; t, 1] ∧ burauMat 2 1 t = !![1, 1; 0, -t] := by
  constructor
  · apply Matrix.ext
    refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      (simp only [burauMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)
  · apply Matrix.ext
    refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      (simp only [burauMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)

theorem burauMat_three_eq {R : Type*} [CommRing R] (t : R) :
    burauMat 3 0 t = !![-t, 0, 0; t, 1, 0; 0, 0, 1] ∧
    burauMat 3 1 t = !![1, 1, 0; 0, -t, 0; 0, t, 1] ∧
    burauMat 3 2 t = !![1, 0, 0; 0, 1, 1; 0, 0, -t] := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      (simp only [burauMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)
  · apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      (simp only [burauMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)
  · apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      (simp only [burauMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)

theorem burauMat_four_eq {R : Type*} [CommRing R] (t : R) :
    burauMat 4 0 t = !![-t, 0, 0, 0; t, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] ∧
    burauMat 4 1 t = !![1, 1, 0, 0; 0, -t, 0, 0; 0, t, 1, 0; 0, 0, 0, 1] ∧
    burauMat 4 2 t = !![1, 0, 0, 0; 0, 1, 1, 0; 0, 0, -t, 0; 0, 0, t, 1] ∧
    burauMat 4 3 t = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, -t] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Matrix.ext; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      (simp only [burauMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)
  · apply Matrix.ext; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      (simp only [burauMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)
  · apply Matrix.ext; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      (simp only [burauMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)
  · apply Matrix.ext; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      (simp only [burauMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Fin.ext_iff, Fin.val_zero, Fin.val_one]; norm_num)

/-- Exact compatibility between `burauMat 3 1 t` and `SignedFTDMGaussBurauBridge.burauStep`. -/
theorem burauMat_three_mid_mulVec {R : Type*} [CommRing R] (t d1 d2 d3 : R) :
    burauMat 3 1 t *ᵥ ![d1, d2, d3] =
      ![(burauStep t (d1, d2, d3)).1, (burauStep t (d1, d2, d3)).2.1,
        (burauStep t (d1, d2, d3)).2.2] := by
  rw [(burauMat_three_eq t).2.1]
  funext i; revert i; refine forall_fin3 ?_ ?_ ?_ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, burauStep]

/-- Exact compatibility between `burauMat 4` (`j = 1, 2`) and `burau4Left` / `burau4Right`. -/
theorem burauMat_four_mulVec_compat {R : Type*} [CommRing R] (t d1 d2 d3 d4 : R) :
    (burauMat 4 1 t *ᵥ ![d1, d2, d3, d4] =
      ![(burau4Left t (d1, d2, d3, d4)).1, (burau4Left t (d1, d2, d3, d4)).2.1,
        (burau4Left t (d1, d2, d3, d4)).2.2.1, (burau4Left t (d1, d2, d3, d4)).2.2.2]) ∧
    (burauMat 4 2 t *ᵥ ![d1, d2, d3, d4] =
      ![(burau4Right t (d1, d2, d3, d4)).1, (burau4Right t (d1, d2, d3, d4)).2.1,
        (burau4Right t (d1, d2, d3, d4)).2.2.1, (burau4Right t (d1, d2, d3, d4)).2.2.2]) := by
  constructor
  · rw [(burauMat_four_eq t).2.1]
    funext i; revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, burau4Left]
  · rw [(burauMat_four_eq t).2.2.1]
    funext i; revert i; refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, burau4Right]

private lemma det_eq_prod_diag_of_col_diag {S : Type*} [CommRing S] {d : ℕ}
    (j : Fin d) (A : Matrix (Fin d) (Fin d) S)
    (hcol : ∀ r c : Fin d, c ≠ j → r ≠ c → A r c = 0) : A.det = ∏ c : Fin d, A c c := by
  rw [Matrix.det_apply']
  refine (Finset.sum_eq_single 1 ?_ ?_).trans ?_
  · intro σ _ hσ1
    have hne : ∃ c : Fin d, c ≠ j ∧ σ c ≠ c := by
      by_contra hnone; apply hσ1; refine Equiv.ext fun c => ?_
      have hall : ∀ x : Fin d, x ≠ j → σ x = x := fun x hxj => by
        by_contra hσx; exact hnone ⟨x, hxj, hσx⟩
      by_cases hcj : c = j
      · subst hcj; by_contra hσc; exact hσc (σ.injective (hall (σ c) hσc))
      · exact hall c hcj
    obtain ⟨c, hcj, hσc⟩ := hne
    have hprod : ∏ i : Fin d, A (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) (hcol (σ c) c hcj hσc)
    rw [hprod, mul_zero]
  · intro h1; exact absurd (Finset.mem_univ (1 : Equiv.Perm (Fin d))) h1
  · simp

/-- Exact determinant `det (burauMat d j t) = -t` for every `d ≥ 1` and `j : Fin d`. -/
theorem burauMat_det {R : Type*} [CommRing R] {d : ℕ} (j : Fin d) (t : R) :
    (burauMat d j t).det = -t := by
  have hcol : ∀ r c : Fin d, c ≠ j → r ≠ c → burauMat d j t r c = 0 :=
    fun r c hcj hrc => by simp [burauMat, hcj, hrc]
  rw [det_eq_prod_diag_of_col_diag j _ hcol,
    ← Finset.mul_prod_erase Finset.univ (fun c => burauMat d j t c c) (Finset.mem_univ j)]
  have hj : burauMat d j t j j = -t := by simp [burauMat]
  have hrest : ∏ c ∈ Finset.univ.erase j, burauMat d j t c c = 1 :=
    Finset.prod_eq_one fun c hc => by simp [burauMat, (Finset.mem_erase.mp hc).1]
  rw [hj, hrest, mul_one]

/-- Local Burau–Hecke characteristic matrix `I + X • M_j(t)` over `Polynomial R`. -/
noncomputable def burauLocalCharMatrix {R : Type*} [CommRing R] (d : ℕ) (j : Fin d) (t : R) :
    Matrix (Fin d) (Fin d) (Polynomial R) :=
  (1 : Matrix (Fin d) (Fin d) (Polynomial R)) +
    (Polynomial.X : Polynomial R) • (burauMat d j t).map Polynomial.C

/-- **Exact All-`d` Local Burau–Hecke Euler Factor Identity:**
    `det (I + X • M_j(t)) = (1 + X)^(d - 1) * (1 - X * C t)` for all `d ≥ 1` and `j : Fin d`. -/
theorem burauLocalCharMatrix_det {R : Type*} [CommRing R] {d : ℕ} (j : Fin d) (t : R) :
    (burauLocalCharMatrix d j t).det =
      (1 + Polynomial.X) ^ (d - 1) * (1 - Polynomial.X * Polynomial.C t) := by
  have hcol : ∀ r c : Fin d, c ≠ j → r ≠ c → burauLocalCharMatrix d j t r c = 0 :=
    fun r c hcj hrc => by simp [burauLocalCharMatrix, burauMat, hcj, hrc]
  rw [det_eq_prod_diag_of_col_diag j _ hcol,
    ← Finset.mul_prod_erase Finset.univ (fun c => burauLocalCharMatrix d j t c c) (Finset.mem_univ j)]
  have hj : burauLocalCharMatrix d j t j j = 1 - Polynomial.X * Polynomial.C t := by
    simp [burauLocalCharMatrix, burauMat]; ring
  have hrest :
      ∏ c ∈ Finset.univ.erase j, burauLocalCharMatrix d j t c c = (1 + Polynomial.X) ^ (d - 1) := by
    have heq : ∏ c ∈ Finset.univ.erase j, burauLocalCharMatrix d j t c c =
        ∏ _c ∈ Finset.univ.erase j, (1 + Polynomial.X) :=
      Finset.prod_congr rfl fun c hc => by
        simp [burauLocalCharMatrix, burauMat, (Finset.mem_erase.mp hc).1]
    rw [heq, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  rw [hj, hrest, mul_comm]

/-- Exact column-and-diagonal invariant for all powers `burauMat d j t ^ m`. -/
theorem burauMat_pow_entry {R : Type*} [CommRing R] {d : ℕ} (j : Fin d) (t : R) (m : ℕ) :
    (∀ r c : Fin d, c ≠ j → (burauMat d j t ^ m) r c = if r = c then 1 else 0) ∧
      (burauMat d j t ^ m) j j = (-t) ^ m := by
  induction m with
  | zero => refine ⟨fun r c _ => by simp [Matrix.one_apply], by simp⟩
  | succ k ih =>
    rw [pow_succ']
    refine ⟨fun r c hcj => ?_, ?_⟩
    · rw [Matrix.mul_apply]
      have hsum : ∑ l : Fin d, burauMat d j t r l * (burauMat d j t ^ k) l c =
          burauMat d j t r c * (burauMat d j t ^ k) c c :=
        Finset.sum_eq_single c
          (fun l _ hlc => by simp [ih.1 l c hcj, hlc])
          (fun hc => absurd (Finset.mem_univ c) hc)
      have hcc : (burauMat d j t ^ k) c c = 1 := by simpa using ih.1 c c hcj
      rw [hsum, hcc, mul_one]; simp [burauMat, hcj]
    · rw [Matrix.mul_apply]
      have hsum : ∑ l : Fin d, burauMat d j t j l * (burauMat d j t ^ k) l j =
          burauMat d j t j j * (burauMat d j t ^ k) j j :=
        Finset.sum_eq_single j
          (fun l _ hlj => by rw [show burauMat d j t j l = 0 by simp [burauMat, hlj, hlj.symm], zero_mul])
          (fun hj => absurd (Finset.mem_univ j) hj)
      have hjj : burauMat d j t j j = -t := by simp [burauMat]
      rw [hsum, ih.2, hjj, ← pow_succ']

/-- Exact trace `tr (M_j(t)^m) = (d - 1) + (-t)^m` for all `d ≥ 1`, `j : Fin d`, `m : ℕ`. -/
theorem burauMat_pow_trace {R : Type*} [CommRing R] {d : ℕ} (j : Fin d) (t : R) (m : ℕ) :
    Matrix.trace (burauMat d j t ^ m) = ((d - 1 : ℕ) : R) + (-t) ^ m := by
  unfold Matrix.trace; simp only [Matrix.diag_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun c => (burauMat d j t ^ m) c c) (Finset.mem_univ j)]
  have hpow := burauMat_pow_entry j t m
  have hrest : ∑ c ∈ Finset.univ.erase j, (burauMat d j t ^ m) c c = ((d - 1 : ℕ) : R) := by
    have heq : ∑ c ∈ Finset.univ.erase j, (burauMat d j t ^ m) c c =
        ∑ _c ∈ Finset.univ.erase j, (1 : R) :=
      Finset.sum_congr rfl fun c hc => by
        simpa using hpow.1 c c (Finset.mem_erase.mp hc).1
    rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  rw [hpow.2, hrest, add_comm]

/-- **Exact Depth-`m` Single-Letter Trace Identity (`(-1)^m (tr(M_j(t)^m) - (d - 1)) = t^m`).** -/
theorem burauMat_normalized_trace {R : Type*} [CommRing R] {d : ℕ} (j : Fin d) (t : R) (m : ℕ) :
    (-1 : R) ^ m * (Matrix.trace (burauMat d j t ^ m) - ((d - 1 : ℕ) : R)) = t ^ m := by
  rw [burauMat_pow_trace, add_sub_cancel_left, ← mul_pow, neg_one_mul, neg_neg]

-- ============================================================================
-- SECTION 2: CONJUGATE SPLIT HECKE, INERT `1 - X^2` & RAMIFIED `1 - (-1)^k X`
-- ============================================================================

@[simp] theorem gaussRatConj_zero : gaussRatConj 0 = 0 := by ext <;> simp [gaussRatConj]
@[simp] theorem gaussRatConj_one : gaussRatConj 1 = 1 := by ext <;> simp [gaussRatConj]
@[simp] theorem gaussRatConj_neg (a : GaussRat) : gaussRatConj (-a) = -gaussRatConj a := by
  ext <;> simp [gaussRatConj]
@[simp] theorem gaussRatConj_add (a b : GaussRat) :
    gaussRatConj (a + b) = gaussRatConj a + gaussRatConj b := by
  ext
  · simp [gaussRatConj]
  · simp [gaussRatConj]; ring
@[simp] theorem gaussRatConj_conj (a : GaussRat) : gaussRatConj (gaussRatConj a) = a := by
  ext <;> simp [gaussRatConj]
@[simp] theorem gaussRatConj_pow (a : GaussRat) (k : ℕ) :
    gaussRatConj (a ^ k) = gaussRatConj a ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, gaussRatConj_mul, ih, pow_succ]

theorem gaussRat_mul_conj (z : GaussRat) : z * gaussRatConj z = ⟨gaussRatNormSq z, 0⟩ := by
  ext; · simp [gaussRatConj, gaussRatNormSq]
  · simp [gaussRatConj]; ring

theorem gaussRat_add_conj (z : GaussRat) : z + gaussRatConj z = ⟨2 * z.re, 0⟩ := by
  ext; · simp [gaussRatConj]; ring
  · simp [gaussRatConj]

theorem gaussRat_unit_mul_conj {z : GaussRat} (hz : gaussRatNormSq z = 1) :
    z * gaussRatConj z = 1 := by rw [gaussRat_mul_conj, hz]; rfl

/-- Product of conjugate local Burau–Hecke determinants over `Polynomial GaussRat`. -/
noncomputable def burauEulerPair (d : ℕ) (j : Fin d) (t : GaussRat) : Polynomial GaussRat :=
  (burauLocalCharMatrix d j t).det * (burauLocalCharMatrix d j (gaussRatConj t)).det

theorem burauEulerPair_eq {d : ℕ} (j : Fin d) (t : GaussRat) :
    burauEulerPair d j t =
      (1 + Polynomial.X) ^ (2 * (d - 1)) *
        (1 - Polynomial.C (t + gaussRatConj t) * Polynomial.X +
          Polynomial.C (t * gaussRatConj t) * Polynomial.X ^ 2) := by
  unfold burauEulerPair
  rw [burauLocalCharMatrix_det, burauLocalCharMatrix_det, Polynomial.C_add, Polynomial.C_mul]
  have hpow : (1 + (Polynomial.X : Polynomial GaussRat)) ^ (d - 1) * (1 + Polynomial.X) ^ (d - 1) =
      (1 + Polynomial.X) ^ (2 * (d - 1)) := by
    rw [← pow_add, show (d - 1) + (d - 1) = 2 * (d - 1) by ring]
  calc
    (1 + Polynomial.X) ^ (d - 1) * (1 - Polynomial.X * Polynomial.C t) *
        ((1 + Polynomial.X) ^ (d - 1) * (1 - Polynomial.X * Polynomial.C (gaussRatConj t)))
      = ((1 + Polynomial.X) ^ (d - 1) * (1 + Polynomial.X) ^ (d - 1)) *
          ((1 - Polynomial.X * Polynomial.C t) * (1 - Polynomial.X * Polynomial.C (gaussRatConj t))) := by ring
    _ = _ := by rw [hpow]; ring

/-- **Split Prime `p = 17, k = 1` Conjugate Burau–Hecke Euler Factor & Trace Sum.** -/
theorem p17_k1_split_euler_factor (j : Fin 3) :
    let t17 := squierSplitS ⟨4, 1⟩ ^ 2
    t17 = ⟨161 / 289, 240 / 289⟩ ∧ t17 + gaussRatConj t17 = ⟨322 / 289, 0⟩ ∧
    t17 * gaussRatConj t17 = 1 ∧
    burauEulerPair 3 j t17 =
      (1 + Polynomial.X) ^ 4 * (1 - Polynomial.C ⟨322 / 289, 0⟩ * Polynomial.X + Polynomial.X ^ 2) ∧
    -(Matrix.trace (burauMat 3 j t17) - 2) -
      (Matrix.trace (burauMat 3 j (gaussRatConj t17)) - 2) = ⟨322 / 289, 0⟩ := by
  intro t17
  have ht : t17 = ⟨161 / 289, 240 / 289⟩ := squierSplitS_cone_and_17_witness.2.2.1
  have hadd : t17 + gaussRatConj t17 = ⟨322 / 289, 0⟩ := by
    rw [ht, gaussRat_add_conj]
    ext
    · simp; norm_num
    · simp
  have hmul : t17 * gaussRatConj t17 = 1 := by
    rw [ht, gaussRat_mul_conj]; ext; · simp [gaussRatNormSq]; norm_num
    · simp
  have hpair : burauEulerPair 3 j t17 =
      (1 + Polynomial.X) ^ 4 * (1 - Polynomial.C ⟨322 / 289, 0⟩ * Polynomial.X + Polynomial.X ^ 2) := by
    rw [burauEulerPair_eq, hadd, hmul, Polynomial.C_1, one_mul]
  have htr : -(Matrix.trace (burauMat 3 j t17) - 2) -
      (Matrix.trace (burauMat 3 j (gaussRatConj t17)) - 2) = ⟨322 / 289, 0⟩ := by
    have h1 := burauMat_normalized_trace j t17 1
    have h2 := burauMat_normalized_trace j (gaussRatConj t17) 1
    simp only [pow_one] at h1 h2
    rw [show ((3 - 1 : ℕ) : GaussRat) = 2 by norm_num] at h1 h2
    rw [show -(Matrix.trace (burauMat 3 j t17) - 2) -
        (Matrix.trace (burauMat 3 j (gaussRatConj t17)) - 2) =
        (-1 : GaussRat) * (Matrix.trace (burauMat 3 j t17) - 2) +
        (-1 : GaussRat) * (Matrix.trace (burauMat 3 j (gaussRatConj t17)) - 2) by ring, h1, h2, hadd]
  exact ⟨ht, hadd, hmul, hpair, htr⟩

/-- **General Split Prime (`p ≡ 1 (mod 4)`) Conjugate Burau–Hecke Euler Factor.** -/
theorem split_prime_burau_euler_factor {p : ℕ} (hp : Nat.Prime p) (hp1 : p % 4 = 1) :
    ∃ d : GaussInt, isGaussPrimaryPrime d ∧ 0 < d.im ∧ d.im < d.re ∧ gaussNormSq d = (p : ℤ) ∧
      let t := squierSplitS d ^ 2
      gaussRatNormSq t = 1 ∧ t * gaussRatConj t = 1 ∧
      ∀ j : Fin 3, burauEulerPair 3 j t =
        (1 + Polynomial.X) ^ 4 * (1 - Polynomial.C ⟨2 * t.re, 0⟩ * Polynomial.X + Polynomial.X ^ 2) := by
  obtain ⟨d, hd, him, hlt, hns, _, hns_s, _⟩ := (gauss_prime_trichotomy hp).2.1 hp1
  refine ⟨d, hd, him, hlt, hns, ?_⟩; dsimp only
  have hns_t : gaussRatNormSq (squierSplitS d ^ 2) = 1 := by
    rw [pow_two, gaussRatNormSq_mul, hns_s, mul_one]
  have hmul := gaussRat_unit_mul_conj hns_t
  refine ⟨hns_t, hmul, fun j => ?_⟩
  rw [burauEulerPair_eq, gaussRat_add_conj, hmul, Polynomial.C_1, one_mul]

/-- **Inert Local Burau Euler Factor (`1 - X^2` at `d = 2` and `(1 + X)^4 (1 - X^2)` at `d = 3`).** -/
theorem inert_burau_euler_factor (j2 : Fin 2) (j3 : Fin 3) :
    (burauLocalCharMatrix 2 j2 (1 : GaussRat)).det = 1 - Polynomial.X ^ 2 ∧
    (burauLocalCharMatrix 3 j3 (1 : GaussRat)).det *
      (burauLocalCharMatrix 3 j3 (-1 : GaussRat)).det = (1 + Polynomial.X) ^ 4 * (1 - Polynomial.X ^ 2) := by
  constructor
  · rw [burauLocalCharMatrix_det, Polynomial.C_1, mul_one]; norm_num; ring
  · rw [burauLocalCharMatrix_det, burauLocalCharMatrix_det, Polynomial.C_neg, Polynomial.C_1]
    norm_num; ring

/-- Ramified prime `p = 2` Grössencharakter `ψ_k(1 + i) = ((1 + i)^4 / 2^2)^k = (-1)^k`. -/
def psiRamified2 (k : ℕ) : GaussRat := gaussAngularRecipInt k ⟨1, 1⟩

private lemma gaussRatScaleQ_pow (q : ℚ) (k : ℕ) :
    (gaussRatScaleQ q (1 : GaussRat)) ^ k = gaussRatScaleQ (q ^ k) 1 := by
  induction k with
  | zero => ext <;> simp [gaussRatScaleQ]
  | succ m ih => rw [pow_succ, ih, gaussRatScaleQ_mul_scale, one_mul, pow_succ]

theorem psiRamified2_eq (k : ℕ) : psiRamified2 k = ⟨(-1 : ℚ) ^ k, 0⟩ := by
  unfold psiRamified2 gaussAngularRecipInt gaussAngularRecip
  have h4 : gaussRatOfInt ⟨1, 1⟩ ^ 4 = gaussRatScaleQ (-4) 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_two, pow_two]
    ext
    · simp [gaussRatOfInt, gaussRatScaleQ]; norm_num
    · simp [gaussRatOfInt, gaussRatScaleQ]
  have hns : gaussRatNormSq (gaussRatOfInt ⟨1, 1⟩) = 2 := by
    simp [gaussRatOfInt, gaussRatNormSq]; norm_num
  rw [pow_mul, h4, gaussRatScaleQ_pow, hns, pow_mul, show (2 : ℚ) ^ 2 = 4 by norm_num,
    gaussRatScaleQ_mul_scale, one_mul,
    show (-4 : ℚ) ^ k * ((4 : ℚ) ^ k)⁻¹ = (-1 : ℚ) ^ k by
      rw [show (-4 : ℚ) = (-1 : ℚ) * 4 by norm_num, mul_pow, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero k (by norm_num)), mul_one]]
  ext <;> simp [gaussRatScaleQ]

/-- **Ramified Local Burau Euler Factor (`1 - (-1)^k X`):** -/
theorem ramified_burau_euler_factor {d : ℕ} (j : Fin d) (k : ℕ) :
    (burauLocalCharMatrix d j (psiRamified2 k)).det =
      (1 + Polynomial.X) ^ (d - 1) * (1 - Polynomial.X * Polynomial.C ⟨(-1 : ℚ) ^ k, 0⟩) := by
  rw [psiRamified2_eq, burauLocalCharMatrix_det]

-- ============================================================================
-- SECTION 3: SQUIER HERMITIAN FORMS `H_2, H_3`, CONE EQUIVALENCE & UNITARITY
-- ============================================================================

/-- Conjugate transpose `A†` on `GaussRat` matrices. -/
def gaussMatDag {m n : ℕ} (A : Matrix (Fin m) (Fin n) GaussRat) :
    Matrix (Fin n) (Fin m) GaussRat :=
  Matrix.of fun i j => gaussRatConj (A j i)

/-- Squier 2-strand Hermitian form `H_2(s) = [[a, -s̄], [-s, a]]` (`a = s + s̄`). -/
def squierH2 (s : GaussRat) : Matrix (Fin 2) (Fin 2) GaussRat :=
  let a := s + gaussRatConj s
  !![a, -gaussRatConj s; -s, a]

/-- Squier 3-strand Hermitian form `H_3(s) = [[a, -s̄, 0], [-s, a, -s̄], [0, -s, a]]`. -/
def squierH3 (s : GaussRat) : Matrix (Fin 3) (Fin 3) GaussRat :=
  let a := s + gaussRatConj s
  !![a, -gaussRatConj s, 0; -s, a, -gaussRatConj s; 0, -s, a]

theorem squierH2_hermitian (s : GaussRat) : gaussMatDag (squierH2 s) = squierH2 s := by
  apply Matrix.ext; refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
    simp [gaussMatDag, squierH2, add_comm]

theorem squierH3_hermitian (s : GaussRat) : gaussMatDag (squierH3 s) = squierH3 s := by
  apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
    simp [gaussMatDag, squierH3, add_comm]

theorem squierH2_det {s : GaussRat} (hs : gaussRatNormSq s = 1) :
    (squierH2 s).det = ⟨4 * s.re ^ 2 - 1, 0⟩ := by
  rw [Matrix.det_fin_two]; simp only [squierH2, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc
    (s + gaussRatConj s) * (s + gaussRatConj s) - (-gaussRatConj s) * (-s)
      = (s + gaussRatConj s) * (s + gaussRatConj s) - s * gaussRatConj s := by ring
    _ = ⟨2 * s.re, 0⟩ * ⟨2 * s.re, 0⟩ - 1 := by rw [gaussRat_add_conj, gaussRat_unit_mul_conj hs]
    _ = ⟨4 * s.re ^ 2 - 1, 0⟩ := by
      ext
      · simp; ring
      · simp

theorem squierH3_det {s : GaussRat} (hs : gaussRatNormSq s = 1) :
    (squierH3 s).det = ⟨4 * s.re * (s.re ^ 2 - s.im ^ 2), 0⟩ := by
  have hdet : (squierH3 s).det = (s + gaussRatConj s) *
      ((s + gaussRatConj s) * (s + gaussRatConj s) - (s * gaussRatConj s + s * gaussRatConj s)) := by
    rw [Matrix.det_fin_three]; simp [squierH3]; ring
  rw [hdet, gaussRat_add_conj, gaussRat_unit_mul_conj hs]
  have hns : s.re ^ 2 + s.im ^ 2 = 1 := by rw [sq, sq]; exact hs
  ext
  · simp
    calc (2 * s.re) * ((2 * s.re) * (2 * s.re) - (1 + 1))
        = 4 * s.re * (2 * s.re ^ 2 - (s.re ^ 2 + s.im ^ 2)) := by rw [hns]; ring
      _ = 4 * s.re * (s.re ^ 2 - s.im ^ 2) := by ring
  · simp

/-- **Exact Squier Unit-Circle Cone Equivalence (`d = 3` and `d = 2`):** -/
theorem squierCone_equiv {d : GaussInt} (hd : d ≠ 0) :
    let s := squierSplitS d
    (0 < (s + gaussRatConj s).re ∧ 0 < (squierH2 s).det.re ∧ 0 < (squierH3 s).det.re ↔
      (d.im : ℚ) ^ 2 < (d.re : ℚ) ^ 2 ∧
        6 * (d.re : ℚ) ^ 2 * (d.im : ℚ) ^ 2 < (d.re : ℚ) ^ 4 + (d.im : ℚ) ^ 4) ∧
    (0 < (s + gaussRatConj s).re ∧ 0 < (squierH2 s).det.re ↔
      3 * (d.im : ℚ) ^ 2 < (d.re : ℚ) ^ 2) := by
  intro s
  have hN_pos : (0 : ℚ) < (gaussNormSq d : ℚ) := by exact_mod_cast (gaussNormSq_pos_iff d).mpr hd
  have hns_s : gaussRatNormSq s = 1 := by
    have hnorm := (gaussAngularRecip_normSq_and_unit_invariant 1).1 (gaussRatOfInt d)
      (by rw [gaussRatOfInt_normSq]; exact hN_pos.ne')
    have hsq_ang : s ^ 2 = gaussAngularRecip 1 (gaussRatOfInt d) := by
      change squierSplitS d ^ 2 = _; unfold squierSplitS gaussAngularRecip
      rw [mul_pow, ← pow_mul, show 2 * 2 = 4 * 1 by rfl, pow_two (gaussRatScaleQ _ 1),
        gaussRatScaleQ_mul_scale, one_mul, ← pow_two, gaussRatOfInt_normSq, show 2 * 1 = 2 by rfl]
      congr 1; ext <;> simp [gaussRatScaleQ]
    have h1 : gaussRatNormSq s * gaussRatNormSq s = 1 := by
      rw [← gaussRatNormSq_mul, ← pow_two, hsq_ang]; exact hnorm
    nlinarith [show 0 ≤ gaussRatNormSq s by
      unfold gaussRatNormSq; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)]
  set N : ℚ := (gaussNormSq d : ℚ); set u : ℚ := (d.re : ℚ); set v : ℚ := (d.im : ℚ)
  have hN_eq : N = u ^ 2 + v ^ 2 := by dsimp [N, u, v, gaussNormSq]; push_cast; ring
  have hs_re : s.re = N⁻¹ * (u ^ 2 - v ^ 2) := by
    dsimp [s]; unfold squierSplitS; rw [pow_two]; simp [gaussRatScaleQ, gaussRatOfInt, u, v, N]; ring
  have hs_im : s.im = N⁻¹ * (2 * u * v) := by
    dsimp [s]; unfold squierSplitS; rw [pow_two]; simp [gaussRatScaleQ, gaussRatOfInt, u, v, N]; ring
  have hs2_re : s.re ^ 2 - s.im ^ 2 = (N⁻¹) ^ 2 * (u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4) := by
    rw [hs_re, hs_im]; ring
  have ha_eq : (s + gaussRatConj s).re = 2 * s.re := by rw [gaussRat_add_conj]
  have h2_eq : (squierH2 s).det.re = 4 * s.re ^ 2 - 1 := by rw [squierH2_det hns_s]
  have h3_eq : (squierH3 s).det.re = 4 * s.re * (s.re ^ 2 - s.im ^ 2) := by rw [squierH3_det hns_s]
  have hinv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
  have hinv2_pos : 0 < (N⁻¹) ^ 2 := sq_pos_of_pos hinv_pos
  have hsre_iff : 0 < s.re ↔ v ^ 2 < u ^ 2 := by
    rw [hs_re, mul_pos_iff_of_pos_left hinv_pos]; constructor <;> intro h <;> linarith
  have hs2_iff : 0 < s.re ^ 2 - s.im ^ 2 ↔ 6 * u ^ 2 * v ^ 2 < u ^ 4 + v ^ 4 := by
    rw [hs2_re, mul_pos_iff_of_pos_left hinv2_pos]; constructor <;> intro h <;> linarith
  constructor
  · constructor
    · rintro ⟨ha_p, _, h3_p⟩
      have hsr : 0 < s.re := by linarith [ha_eq]
      exact ⟨hsre_iff.mp hsr, hs2_iff.mp (by rw [h3_eq] at h3_p; nlinarith)⟩
    · rintro ⟨huv, hq⟩
      have hsr : 0 < s.re := hsre_iff.mpr huv
      have hs2 : 0 < s.re ^ 2 - s.im ^ 2 := hs2_iff.mpr hq
      have hns_q : s.re ^ 2 + s.im ^ 2 = 1 := by rw [sq, sq]; exact hns_s
      refine ⟨by rw [ha_eq]; linarith, by rw [h2_eq]; linarith [hs2, hns_q],
        by rw [h3_eq]; exact mul_pos (by linarith) hs2⟩
  · have h2_diff : 4 * s.re ^ 2 - 1 = (N⁻¹) ^ 2 * (u ^ 2 - 3 * v ^ 2) * (3 * u ^ 2 - v ^ 2) := by
      have hN2 : N ^ 2 * (N⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hN_pos.ne', one_pow]
      rw [hs_re]
      calc 4 * (N⁻¹ * (u ^ 2 - v ^ 2)) ^ 2 - 1
          = (N⁻¹) ^ 2 * (4 * (u ^ 2 - v ^ 2) ^ 2) - N ^ 2 * (N⁻¹) ^ 2 := by rw [hN2]; ring
        _ = (N⁻¹) ^ 2 * (4 * (u ^ 2 - v ^ 2) ^ 2 - N ^ 2) := by ring
        _ = (N⁻¹) ^ 2 * (u ^ 2 - 3 * v ^ 2) * (3 * u ^ 2 - v ^ 2) := by rw [hN_eq]; ring
    constructor
    · rintro ⟨ha_p, h2_p⟩
      have huv : v ^ 2 < u ^ 2 := hsre_iff.mp (by linarith [ha_eq])
      have h3u : 0 < 3 * u ^ 2 - v ^ 2 := by nlinarith [huv, sq_nonneg u, sq_nonneg v]
      rw [h2_eq, h2_diff] at h2_p
      have hprod : 0 < (N⁻¹) ^ 2 * (u ^ 2 - 3 * v ^ 2) := by nlinarith
      rw [mul_pos_iff_of_pos_left hinv2_pos] at hprod; linarith
    · intro h3v
      have hsr : 0 < s.re := hsre_iff.mpr (by nlinarith [sq_nonneg v])
      have h3u : 0 < 3 * u ^ 2 - v ^ 2 := by nlinarith [sq_nonneg v]
      exact ⟨by rw [ha_eq]; linarith,
        by rw [h2_eq, h2_diff]; exact mul_pos (mul_pos hinv2_pos (by linarith)) h3u⟩

/-- **Exact `4+i` vs `2+i` Cone Separation Witnesses:** -/
theorem squierCone_witnesses_4_1_and_2_1 :
    (0 < (squierSplitS ⟨4, 1⟩ + gaussRatConj (squierSplitS ⟨4, 1⟩)).re ∧
     0 < (squierH2 (squierSplitS ⟨4, 1⟩)).det.re ∧
     0 < (squierH3 (squierSplitS ⟨4, 1⟩)).det.re) ∧
    (0 < (squierSplitS ⟨2, 1⟩ + gaussRatConj (squierSplitS ⟨2, 1⟩)).re ∧
     0 < (squierH2 (squierSplitS ⟨2, 1⟩)).det.re ∧
     (squierH3 (squierSplitS ⟨2, 1⟩)).det.re < 0) := by
  have h41_ne : (⟨4, 1⟩ : GaussInt) ≠ 0 := fun h => by have := congrArg GaussInt.re h; simp at this
  have h21_ne : (⟨2, 1⟩ : GaussInt) ≠ 0 := fun h => by have := congrArg GaussInt.re h; simp at this
  have h21_s : squierSplitS ⟨2, 1⟩ = ⟨3 / 5, 4 / 5⟩ := by
    unfold squierSplitS gaussRatOfInt gaussRatScaleQ gaussNormSq; rw [pow_two]; ext <;> simp <;> norm_num
  have h21_ns : gaussRatNormSq (squierSplitS ⟨2, 1⟩) = 1 := by rw [h21_s]; unfold gaussRatNormSq; norm_num
  have hc21_2 := (squierCone_equiv h21_ne).2.mpr (by norm_num)
  exact ⟨(squierCone_equiv h41_ne).1.mpr ⟨by norm_num, by norm_num⟩,
    ⟨hc21_2.1, hc21_2.2, by rw [squierH3_det h21_ns, h21_s]; norm_num⟩⟩

private lemma squier_unit_powers {s : GaussRat} (hs : gaussRatNormSq s = 1) :
    s * gaussRatConj s = 1 ∧ s ^ 2 * gaussRatConj s ^ 2 = 1 ∧
    s ^ 2 * gaussRatConj s = s ∧ s * gaussRatConj s ^ 2 = gaussRatConj s ∧
    s ^ 3 * gaussRatConj s ^ 2 = s ∧ s ^ 2 * gaussRatConj s ^ 3 = gaussRatConj s := by
  have h11 : s * gaussRatConj s = 1 := gaussRat_unit_mul_conj hs
  have h22 : s ^ 2 * gaussRatConj s ^ 2 = 1 := by rw [← mul_pow, h11, one_pow]
  exact ⟨h11, h22, by rw [pow_two, mul_assoc, h11, mul_one],
    by rw [pow_two, ← mul_assoc, h11, one_mul], by rw [pow_succ', mul_assoc, h22, mul_one],
    by rw [pow_succ (gaussRatConj s) 2, ← mul_assoc, h22, one_mul]⟩

/-- **Exact `d = 2` Squier Unitarity (`M_j(s^2) * H_2(s) * M_j(s^2)† = H_2(s)`):** -/
theorem squierH2_burau_unitary {s : GaussRat} (hs : gaussRatNormSq s = 1) (j : Fin 2) :
    burauMat 2 j (s ^ 2) * squierH2 s * gaussMatDag (burauMat 2 j (s ^ 2)) = squierH2 s := by
  obtain ⟨_, _, h21, h12, h32, h23⟩ := squier_unit_powers hs
  have he1 : s ^ 2 * (s + gaussRatConj s) * gaussRatConj s ^ 2 = s + gaussRatConj s := by
    rw [show s ^ 2 * (s + gaussRatConj s) * gaussRatConj s ^ 2 =
      s ^ 3 * gaussRatConj s ^ 2 + s ^ 2 * gaussRatConj s ^ 3 by ring, h32, h23]
  have he2 : -(s ^ 2 * (s + gaussRatConj s) * gaussRatConj s ^ 2) + s ^ 2 * gaussRatConj s = -gaussRatConj s := by
    rw [he1, h21]; ring
  have he3 : (s ^ 2 * (s + gaussRatConj s) + -s) * gaussRatConj s ^ 2 = s := by
    rw [show (s ^ 2 * (s + gaussRatConj s) + -s) * gaussRatConj s ^ 2 =
      s ^ 2 * (s + gaussRatConj s) * gaussRatConj s ^ 2 - s * gaussRatConj s ^ 2 by ring, he1, h12]; ring
  have he4 : (s ^ 2 * (s + gaussRatConj s) + -s) * gaussRatConj s ^ 2 +
      (-(s ^ 2 * gaussRatConj s) + (s + gaussRatConj s)) = s + gaussRatConj s := by
    rw [he3, h21]; ring
  have he6 : s ^ 2 * s + -(s ^ 2 * (s + gaussRatConj s)) = -s := by
    rw [show s ^ 2 * s + -(s ^ 2 * (s + gaussRatConj s)) = -(s ^ 2 * gaussRatConj s) by ring, h21]
  revert j; refine forall_fin2 ?_ ?_
  · rw [(burauMat_two_eq (s ^ 2)).1]; apply Matrix.ext
    refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, gaussMatDag, squierH2]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  · rw [(burauMat_two_eq (s ^ 2)).2]; apply Matrix.ext
    refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, gaussMatDag, squierH2]
    · ring
    · exact h12
    · exact he6
    · exact he1

/-- **Exact `d = 3` Squier Unitarity (`M_j(s^2) * H_3(s) * M_j(s^2)† = H_3(s)`):** -/
theorem squierH3_burau_unitary {s : GaussRat} (hs : gaussRatNormSq s = 1) (j : Fin 3) :
    burauMat 3 j (s ^ 2) * squierH3 s * gaussMatDag (burauMat 3 j (s ^ 2)) = squierH3 s := by
  obtain ⟨_, _, h21, h12, h32, h23⟩ := squier_unit_powers hs
  have he1 : s ^ 2 * (s + gaussRatConj s) * gaussRatConj s ^ 2 = s + gaussRatConj s := by
    rw [show s ^ 2 * (s + gaussRatConj s) * gaussRatConj s ^ 2 =
      s ^ 3 * gaussRatConj s ^ 2 + s ^ 2 * gaussRatConj s ^ 3 by ring, h32, h23]
  have he2 : -(s ^ 2 * (s + gaussRatConj s) * gaussRatConj s ^ 2) + s ^ 2 * gaussRatConj s = -gaussRatConj s := by
    rw [he1, h21]; ring
  have he3 : (s ^ 2 * (s + gaussRatConj s) + -s) * gaussRatConj s ^ 2 = s := by
    rw [show (s ^ 2 * (s + gaussRatConj s) + -s) * gaussRatConj s ^ 2 =
      s ^ 2 * (s + gaussRatConj s) * gaussRatConj s ^ 2 - s * gaussRatConj s ^ 2 by ring, he1, h12]; ring
  have he4 : (s ^ 2 * (s + gaussRatConj s) + -s) * gaussRatConj s ^ 2 +
      (-(s ^ 2 * gaussRatConj s) + (s + gaussRatConj s)) = s + gaussRatConj s := by
    rw [he3, h21]; ring
  have he5 : s * gaussRatConj s ^ 2 + -gaussRatConj s = 0 := by rw [h12, add_neg_cancel]
  have he6 : s ^ 2 * s + -(s ^ 2 * (s + gaussRatConj s)) = -s := by
    rw [show s ^ 2 * s + -(s ^ 2 * (s + gaussRatConj s)) = -(s ^ 2 * gaussRatConj s) by ring, h21]
  have he7 : -(s ^ 2 * s) + (s ^ 2 * (s + gaussRatConj s) + -s) = 0 := by
    rw [show -(s ^ 2 * s) + (s ^ 2 * (s + gaussRatConj s) + -s) = s ^ 2 * gaussRatConj s - s by ring, h21, sub_self]
  revert j; refine forall_fin3 ?_ ?_ ?_
  · rw [(burauMat_three_eq (s ^ 2)).1]; apply Matrix.ext
    refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, gaussMatDag, squierH3]
    · exact he1
    · exact he2
    · exact he3
    · exact he4
  · rw [(burauMat_three_eq (s ^ 2)).2.1]; apply Matrix.ext
    refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, gaussMatDag, squierH3]
    · ring
    · exact h12
    · exact he5
    · exact he6
    · exact he1
    · exact he2
    · exact he7
    · exact he3
    · exact he4
  · rw [(burauMat_three_eq (s ^ 2)).2.2]; apply Matrix.ext
    refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, gaussMatDag, squierH3]
    · ring
    · exact h12
    · exact he6
    · exact he1

/-- **4-Strand Burau Matrix Yang–Baxter Braid & Far-Commutation Laws (`d = 4`):** -/
theorem burauMat_four_yang_baxter {R : Type*} [CommRing R] (t : R) :
    (burauMat 4 0 t * burauMat 4 1 t * burauMat 4 0 t =
      burauMat 4 1 t * burauMat 4 0 t * burauMat 4 1 t) ∧
    (burauMat 4 1 t * burauMat 4 2 t * burauMat 4 1 t =
      burauMat 4 2 t * burauMat 4 1 t * burauMat 4 2 t) ∧
    (burauMat 4 0 t * burauMat 4 2 t = burauMat 4 2 t * burauMat 4 0 t) := by
  have heq := burauMat_four_eq t
  refine ⟨?_, ?_, ?_⟩ <;> [rw [heq.1, heq.2.1]; rw [heq.2.1, heq.2.2.1]; rw [heq.1, heq.2.2.1]] <;>
    (apply Matrix.ext; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four])

-- ============================================================================
-- SECTION 4: `R6-GUARD-S1` (`det J_3 = 0`) & `Sp(2, ℤ)` / `Sp(4, ℤ)` SWITCHES
-- ============================================================================

/-- Non-degenerate `2 × 2` symplectic skew form `J_2 ∈ Sp(2, ℤ)` (`det = 1`). -/
def symplecticJ2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- Degenerate `3 × 3` skew form `J_3` at `d = 3, t = -1` (`det J_3 = 0`, kernel `[1, 0, 1]`). -/
def symplecticJ3 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, 1; 0, -1, 0]

/-- Non-degenerate `4 × 4` skew-tridiagonal symplectic form `J_4 ∈ Sp(4, ℤ)` (`det = 1`). -/
def symplecticJ4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 0, 0; -1, 0, 1, 0; 0, -1, 0, 1; 0, 0, -1, 0]

/-- **`R6-GUARD-S1` (Degenerate `d = 3, t = -1` Symplectic Form):** -/
theorem r6_guard_s1_symplecticJ3_degenerate :
    symplecticJ3.det = 0 ∧ symplecticJ3 *ᵥ ![1, 0, 1] = 0 ∧ symplecticJ3ᵀ = -symplecticJ3 ∧
    ∀ j : Fin 3, burauMat 3 j (-1 : ℤ) * symplecticJ3 * (burauMat 3 j (-1 : ℤ))ᵀ = symplecticJ3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_three]; simp [symplecticJ3]
  · funext i; revert i; refine forall_fin3 ?_ ?_ ?_ <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, symplecticJ3]
  · apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
      simp [symplecticJ3]
  · intro j; have heq := burauMat_three_eq (-1 : ℤ)
    revert j; refine forall_fin3 ?_ ?_ ?_ <;> [rw [heq.1]; rw [heq.2.1]; rw [heq.2.2]] <;>
      (apply Matrix.ext; refine forall_fin3 ?_ ?_ ?_ <;> refine forall_fin3 ?_ ?_ ?_ <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, symplecticJ3])

theorem symplecticJ2_det : symplecticJ2.det = 1 := by
  rw [Matrix.det_fin_two]; simp [symplecticJ2]

/-- **`Sp(2, ℤ)` Symplectic Switch (`d = 2, t = -1`):** -/
theorem burauMat_two_sp2 (j : Fin 2) :
    burauMat 2 j (-1 : ℤ) * symplecticJ2 * (burauMat 2 j (-1 : ℤ))ᵀ = symplecticJ2 := by
  have heq := burauMat_two_eq (-1 : ℤ)
  revert j; refine forall_fin2 ?_ ?_ <;> [rw [heq.1]; rw [heq.2]] <;>
    (apply Matrix.ext; refine forall_fin2 ?_ ?_ <;> refine forall_fin2 ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, symplecticJ2])

theorem symplecticJ4_det : symplecticJ4.det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h00 : symplecticJ4 0 0 = 0 := rfl
  have h01 : symplecticJ4 0 1 = 1 := rfl
  have h02 : symplecticJ4 0 2 = 0 := rfl
  have h03 : symplecticJ4 0 3 = 0 := rfl
  have hsub1 : (symplecticJ4.submatrix Fin.succ (1 : Fin 4).succAbove).det = -1 := by
    rw [Matrix.det_fin_three]
    have h0 : (1 : Fin 4).succAbove 0 = 0 := rfl
    have h1 : (1 : Fin 4).succAbove 1 = 2 := Fin.one_succAbove_one
    have h2 : (1 : Fin 4).succAbove 2 = 3 := by
      change (Fin.succ (0 : Fin 3)).succAbove (Fin.succ 1) = _; rw [Fin.succ_succAbove_succ]; rfl
    simp [Matrix.submatrix_apply, h0, h1, h2, symplecticJ4]
  rw [h00, h01, h02, h03, hsub1]
  simp only [Fin.coe_ofNat_eq_mod, mul_zero, zero_mul, zero_add, add_zero]
  norm_num

/-- **`Sp(4, ℤ)` Symplectic Switch (`d = 4, t = -1`):** -/
theorem burauMat_four_sp4 (j : Fin 4) :
    burauMat 4 j (-1 : ℤ) * symplecticJ4 * (burauMat 4 j (-1 : ℤ))ᵀ = symplecticJ4 := by
  have heq := burauMat_four_eq (-1 : ℤ)
  revert j; refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    [rw [heq.1]; rw [heq.2.1]; rw [heq.2.2.1]; rw [heq.2.2.2]] <;>
    (apply Matrix.ext; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, symplecticJ4])

/-- **Master Summary Theorem for `SquierPsi1BurauLocalEulerFactorBridge`:** -/
theorem squier_psi1_burau_local_euler_summary :
    (∀ {d : ℕ} (j : Fin d) (t : GaussRat),
      (burauLocalCharMatrix d j t).det = (1 + Polynomial.X) ^ (d - 1) * (1 - Polynomial.X * Polynomial.C t)) ∧
    (∀ {d : ℕ} (j : Fin d) (t : GaussRat) (m : ℕ),
      (-1 : GaussRat) ^ m * (Matrix.trace (burauMat d j t ^ m) - ((d - 1 : ℕ) : GaussRat)) = t ^ m) ∧
    (∀ j : Fin 3, burauEulerPair 3 j (squierSplitS ⟨4, 1⟩ ^ 2) =
      (1 + Polynomial.X) ^ 4 * (1 - Polynomial.C ⟨322 / 289, 0⟩ * Polynomial.X + Polynomial.X ^ 2)) ∧
    (∀ (j2 : Fin 2) (j3 : Fin 3),
      (burauLocalCharMatrix 2 j2 (1 : GaussRat)).det = 1 - Polynomial.X ^ 2 ∧
      (burauLocalCharMatrix 3 j3 (1 : GaussRat)).det *
        (burauLocalCharMatrix 3 j3 (-1 : GaussRat)).det = (1 + Polynomial.X) ^ 4 * (1 - Polynomial.X ^ 2)) ∧
    (∀ {d : ℕ} (j : Fin d) (k : ℕ), (burauLocalCharMatrix d j (psiRamified2 k)).det =
      (1 + Polynomial.X) ^ (d - 1) * (1 - Polynomial.X * Polynomial.C ⟨(-1 : ℚ) ^ k, 0⟩)) ∧
    (∀ {s : GaussRat}, gaussRatNormSq s = 1 →
      (∀ j : Fin 2, burauMat 2 j (s ^ 2) * squierH2 s * gaussMatDag (burauMat 2 j (s ^ 2)) = squierH2 s) ∧
      (∀ j : Fin 3, burauMat 3 j (s ^ 2) * squierH3 s * gaussMatDag (burauMat 3 j (s ^ 2)) = squierH3 s)) ∧
    (symplecticJ3.det = 0 ∧ symplecticJ2.det = 1 ∧ symplecticJ4.det = 1 ∧
      (∀ j : Fin 2, burauMat 2 j (-1 : ℤ) * symplecticJ2 * (burauMat 2 j (-1 : ℤ))ᵀ = symplecticJ2) ∧
      (∀ j : Fin 4, burauMat 4 j (-1 : ℤ) * symplecticJ4 * (burauMat 4 j (-1 : ℤ))ᵀ = symplecticJ4)) :=
  ⟨fun j t => burauLocalCharMatrix_det j t, fun j t m => burauMat_normalized_trace j t m,
   fun j => (p17_k1_split_euler_factor j).2.2.2.1, fun j2 j3 => inert_burau_euler_factor j2 j3,
   fun j k => ramified_burau_euler_factor j k,
   fun hs => ⟨squierH2_burau_unitary hs, squierH3_burau_unitary hs⟩,
   ⟨r6_guard_s1_symplecticJ3_degenerate.1, symplecticJ2_det, symplecticJ4_det,
    burauMat_two_sp2, burauMat_four_sp4⟩⟩

end ExactFlickerTheorem.RiemannHypothesis.Research.SquierPsi1BurauLocalEulerFactorBridge
