module
public import Operations.OMC.OMC5iBER_Definition
public import Goldbach.Research.PairedContinuation.FAPAPositionalHadamardAndRankLinearBridge
public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option autoImplicit false
/-! # `44-M1d` — Pillar 36 OMC Reconciliation View, Pure-`ℤ[X]` Modular Capacity, & Fiber Acyclicity Bridge
Pure-discrete (`ℕ`/`ℤ`/`ℚ`, zero continuous/analytic imports, zero forbidden tokens):
1. Read-only `OMCReconciliationView` over `#067`, LPF additive procession & interval partition (`CR-01`),
   partial resolution register `Δ_C := c - A` (`CR-02`), residual prime exit (`CR-03`), resolution vs.
   non-saturation closure (`CR-04`), & pure `ℤ × ℤ` Gaussian–Cayley view (`CR-05`).
2. Pure-`ℤ[X]` modular projections wired to `40-M1a` (`maskCoeff`), constructive `cyclotomicInt`
   factorization & totient capacity (`PF-14`), monic `ℤ[X]` descent, and `PF-13` Bézout control.
3. Physical-edge multigraph `ModularFiberMultigraph` (`PF-03`), leaf-peeling zero-kernel theorem, positive
   `ℕ` cycle-rank balance (`N = 24, W = 6, Q = {3, 7}`), parallel-edge controls, & `CR-GUARD-01`/`02`. -/
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCReconciliationViewAndModularFiberAcyclicityBridge
open scoped BigOperators
open Polynomial (X C)
open ExactFlickerTheorem.Operations.OMC.OMC5iBER_Definition
  (OMCComplementFiberEntry mkOMCComplementFiberEntry omcPrimeComplementFiber OMC5iBERCandidate omc5iBER_sum_eq_two_mul_M)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FAPAPositionalHadamardAndRankLinearBridge
  (Address maskCoeff mask_inter mask_disjoint_add)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (HeadRough)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
  (strip_below_anchor_leaves_one_or_prime)
public section

/-! ## Section 1: Non-Invasive Read-Only `OMCReconciliationView` (`CR-01`–`CR-05`) -/
/-- Lightweight read-only view wrapping `#067` `OMCComplementFiberEntry` (zero edits to `#067`). -/
structure OMCReconciliationView where
  entry : OMCComplementFiberEntry
  c : ℕ
  anchor : ℕ
  residual : ℕ
  deltaC : ℕ
instance : DecidableEq OMCReconciliationView := fun a b =>
  decidable_of_iff (a.entry = b.entry ∧ a.c = b.c ∧ a.anchor = b.anchor ∧ a.residual = b.residual ∧ a.deltaC = b.deltaC)
    (by cases a; cases b; simp)
def mkOMCReconciliationView (c q anchor : ℕ) : OMCReconciliationView :=
  { entry := mkOMCComplementFiberEntry c q, c := c, anchor := anchor, residual := c / anchor, deltaC := c - anchor }
def omcPrimeFiberReconciliationView (E p anchor : ℕ) : Finset OMCReconciliationView :=
  ((Finset.Icc 2 (E - p)).filter Nat.Prime).image (fun q => mkOMCReconciliationView (E - p) q anchor)
end
@[expose] public section
theorem omcPrimeFiberReconciliationView_entries (E p anchor : ℕ) :
    (omcPrimeFiberReconciliationView E p anchor).image OMCReconciliationView.entry = omcPrimeComplementFiber E p := by
  unfold omcPrimeFiberReconciliationView omcPrimeComplementFiber; rw [Finset.image_image]; rfl
end
public section
/-- Canonical LPF-ordered multiplicative procession `A_0 = 1`, `A_{j+1} = A_j * q_j ^ e_j` (`CR-01`). -/
def lpfProcessionAnchor (q e : ℕ → ℕ) (k : ℕ) : ℕ := Nat.rec 1 (fun j acc => acc * q j ^ e j) k
end
@[expose] public section
theorem lpfProcessionAnchor_step_sub (q e : ℕ → ℕ) (hq : ∀ j, 1 ≤ q j) (j : ℕ) :
    lpfProcessionAnchor q e j ≤ lpfProcessionAnchor q e (j + 1) ∧
    lpfProcessionAnchor q e (j + 1) - lpfProcessionAnchor q e j = lpfProcessionAnchor q e j * (q j ^ e j - 1) := by
  have hpow : 1 ≤ q j ^ e j := Nat.one_le_pow (e j) (q j) (lt_of_lt_of_le (Nat.succ_pos 0) (hq j))
  refine ⟨le_trans (le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hpow), Nat.sub_eq_of_eq_add ?_⟩
  calc lpfProcessionAnchor q e j * q j ^ e j = lpfProcessionAnchor q e j * ((q j ^ e j - 1) + 1) := by rw [Nat.sub_add_cancel hpow]
    _ = lpfProcessionAnchor q e j * (q j ^ e j - 1) + lpfProcessionAnchor q e j := by ring
private theorem mono_of_step {f : ℕ → ℕ} (hmono : ∀ j, f j ≤ f (j + 1)) : ∀ {a b : ℕ}, a ≤ b → f a ≤ f b := by
  intro a b hab; induction hab with | refl => exact le_rfl | step _ ih => exact le_trans ih (hmono _)
theorem additive_procession_telescope (f : ℕ → ℕ) (hf0 : f 0 = 1) (hmono : ∀ j, f j ≤ f (j + 1)) (k : ℕ) :
    1 + ∑ j ∈ Finset.range k, (f (j + 1) - f j) = f k := by
  induction k with | zero => simp [hf0] | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih, add_comm, Nat.sub_add_cancel (hmono k)]
theorem additive_procession_interval_partition (f : ℕ → ℕ) (hf0 : f 0 = 1) (hmono : ∀ j, f j ≤ f (j + 1)) (k : ℕ) :
    Finset.Icc 1 (f k) = ({1} : Finset ℕ) ∪ (Finset.range k).biUnion (fun j => Finset.Ioc (f j) (f (j + 1))) ∧
    Disjoint ({1} : Finset ℕ) ((Finset.range k).biUnion (fun j => Finset.Ioc (f j) (f (j + 1)))) ∧
    Set.PairwiseDisjoint (↑(Finset.range k) : Set ℕ) (fun j => Finset.Ioc (f j) (f (j + 1))) ∧
    (Finset.Icc 1 (f k)).card = 1 + ∑ j ∈ Finset.range k, (f (j + 1) - f j) ∧ (Finset.Icc 1 (f k)).card = f k := by
  have hpart : ∀ n : ℕ, Finset.Icc 1 (f n) = ({1} : Finset ℕ) ∪ (Finset.range n).biUnion (fun j => Finset.Ioc (f j) (f (j + 1))) := by
    intro n; induction n with
    | zero =>
      rw [hf0, Finset.range_zero, Finset.biUnion_empty, Finset.union_empty]; ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨le_of_eq h.symm, le_of_eq h⟩⟩
    | succ n ih =>
      have h1 : 1 ≤ f n := hf0 ▸ mono_of_step hmono (Nat.zero_le n)
      have hIcc : Finset.Icc 1 (f (n + 1)) = Finset.Icc 1 (f n) ∪ Finset.Ioc (f n) (f (n + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        exact ⟨fun ⟨h1x, hx⟩ => (le_or_gt x (f n)).elim (fun h => Or.inl ⟨h1x, h⟩) (fun h => Or.inr ⟨h, hx⟩),
          fun h => h.elim (fun ⟨h1x, hle⟩ => ⟨h1x, le_trans hle (hmono n)⟩) (fun ⟨hgt, hx⟩ => ⟨le_trans h1 (Nat.le_of_lt hgt), hx⟩)⟩
      rw [hIcc, ih, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm (Finset.Ioc _ _), Finset.union_assoc]
  have hdisj1 : Disjoint ({1} : Finset ℕ) ((Finset.range k).biUnion (fun j => Finset.Ioc (f j) (f (j + 1)))) :=
    Finset.disjoint_singleton_left.mpr fun hm => by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hm; exact Nat.not_lt_of_ge (hf0 ▸ mono_of_step hmono (Nat.zero_le j)) (Finset.mem_Ioc.mp hj).1
  have hpair : Set.PairwiseDisjoint (↑(Finset.range k) : Set ℕ) (fun j => Finset.Ioc (f j) (f (j + 1))) :=
    fun i _ j _ hij => Finset.disjoint_left.mpr fun x hxi hxj => (lt_or_gt_of_ne hij).elim
      (fun hlt => Nat.not_lt_of_ge (le_trans (Finset.mem_Ioc.mp hxi).2 (mono_of_step hmono (Nat.succ_le_of_lt hlt))) (Finset.mem_Ioc.mp hxj).1)
      (fun hgt => Nat.not_lt_of_ge (le_trans (Finset.mem_Ioc.mp hxj).2 (mono_of_step hmono (Nat.succ_le_of_lt hgt))) (Finset.mem_Ioc.mp hxi).1)
  have hcard : (Finset.Icc 1 (f k)).card = 1 + ∑ j ∈ Finset.range k, (f (j + 1) - f j) := by
    rw [hpart k, Finset.card_union_of_disjoint hdisj1, Finset.card_singleton, Finset.card_biUnion hpair]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun j _ => Nat.card_Ioc (f j) (f (j + 1)))
  exact ⟨hpart k, hdisj1, hpair, hcard, hcard.trans (additive_procession_telescope f hf0 hmono k)⟩
/-- Partial resolution register `Δ_C := c - A` (`CR-02`), residual prime exit (`CR-03`), closure (`CR-04`), & Cayley (`CR-05`). -/
theorem partial_resolution_register {c A R_c : ℕ} (hfac : c = A * R_c) (hR : 1 ≤ R_c) :
    c - A = A * (R_c - 1) ∧ (1 ≤ A → (R_c = 1 ↔ c - A = 0)) ∧ (1 ≤ A → (c - A = 0 ↔ A = c)) := by
  have hsub : c - A = A * (R_c - 1) := Nat.sub_eq_of_eq_add (calc c = A * R_c := hfac
    _ = A * ((R_c - 1) + 1) := by rw [Nat.sub_add_cancel hR]
    _ = A * (R_c - 1) + A := by ring)
  have hAc : A ≤ c := hfac ▸ le_trans (le_of_eq (Nat.mul_one A).symm) (Nat.mul_le_mul_left A hR)
  refine ⟨hsub, fun hA => ⟨fun h1 => by rw [hsub, h1, Nat.sub_self, Nat.mul_zero], fun h0 => ?_⟩,
    fun _ => ⟨fun h0 => le_antisymm hAc (Nat.le_of_sub_eq_zero h0), fun hEq => by rw [hEq, Nat.sub_self]⟩⟩
  rw [hsub] at h0; exact (Nat.mul_eq_zero.mp h0).elim (fun h => False.elim (Nat.ne_of_gt hA h)) (fun h => le_antisymm (Nat.le_of_sub_eq_zero h) hR)
theorem mkOMCReconciliationView_partial_resolution {c q A R_c : ℕ} (hA : 1 ≤ A) (hfac : c = A * R_c) (hR : 1 ≤ R_c) :
    let v := mkOMCReconciliationView c q A
    v.residual = R_c ∧ v.deltaC = A * (R_c - 1) ∧ (v.residual = 1 ↔ v.deltaC = 0) ∧ (v.deltaC = 0 ↔ v.anchor = v.c) := by
  dsimp only [mkOMCReconciliationView]
  have hres : c / A = R_c := by rw [hfac, Nat.mul_div_cancel_left R_c hA]
  obtain ⟨hsub, h1, h2⟩ := partial_resolution_register hfac hR; exact ⟨hres, hsub, hres.symm ▸ h1 hA, h2 hA⟩
/-- Certifies primality of the *residual* `R_c` (`c = A * R_c`), NOT of `c` itself when `A > 1`. -/
theorem recursive_prefix_sufficiency_residual_prime {q0 R_c : ℕ} (hR : 1 < R_c) (hsq : R_c < q0 * q0)
    (hrough : HeadRough q0 R_c) : R_c.Prime :=
  (strip_below_anchor_leaves_one_or_prime (A := q0) (x := R_c) (m := R_c) (Nat.le_of_lt hR) le_rfl hsq hrough).resolve_left (Nat.ne_of_gt hR)
theorem residual_prime_not_composite_c_control : (6 : ℕ) = 2 * 3 ∧ Nat.Prime 3 ∧ ¬ Nat.Prime 6 :=
  ⟨by norm_num, Nat.prime_three, fun h6 => by rcases h6.eq_one_or_self_of_dvd 2 (by norm_num) with h | h <;> norm_num at h⟩
theorem resolution_closure_of_unresolved_empty {α : Type} [DecidableEq α] {S U : Finset α} (hU : U.card = 0) :
    U = ∅ ∧ ∀ x ∈ S, x ∈ S \ U :=
  let hE : U = ∅ := Finset.card_eq_zero.mp hU; ⟨hE, fun x hx => by rw [hE, Finset.sdiff_empty]; exact hx⟩
theorem non_saturation_closure {ι α : Type} [DecidableEq ι] [DecidableEq α] (S : Finset α) (Q : Finset ι) (B : ι → Finset α)
    (hsub : ∀ q ∈ Q, B q ⊆ S) (hlt : (∑ q ∈ Q, (B q).card) < S.card) : 1 ≤ (S \ Q.biUnion B).card := by
  have hle : (Q.biUnion B).card ≤ ∑ q ∈ Q, (B q).card := Finset.card_biUnion_le
  have hadd := Finset.card_sdiff_add_card_eq_card (Finset.biUnion_subset.mpr hsub); linarith
theorem omc5iBER_gaussian_cayley_reconciliation {M : ℕ} (hM : 4 ≤ M) (cand : OMC5iBERCandidate M) :
    cand.xLo + cand.xHi = 2 * M ∧ (cand.xLo : ℤ) * (cand.xHi : ℤ) = (M : ℤ) ^ 2 - (cand.r : ℤ) ^ 2 ∧
    ((M : ℤ) ^ 2 - (cand.r : ℤ) ^ 2) ^ 2 + (2 * (M : ℤ) * (cand.r : ℤ)) ^ 2 = ((M : ℤ) ^ 2 + (cand.r : ℤ) ^ 2) ^ 2 := by
  have hLo : (cand.xLo : ℤ) = (M : ℤ) - (cand.r : ℤ) := by unfold OMC5iBERCandidate.xLo; exact Nat.cast_sub (le_trans cand.hr_le (Nat.sub_le M 3))
  have hHi : (cand.xHi : ℤ) = (M : ℤ) + (cand.r : ℤ) := by unfold OMC5iBERCandidate.xHi; exact Nat.cast_add M cand.r
  exact ⟨(omc5iBER_sum_eq_two_mul_M hM cand).1, by rw [hLo, hHi]; ring, by ring⟩

end
public section
/-! ## Section 2: Pure-`ℤ[X]` Modular Projections & Constructive `cyclotomicInt` Capacity (`PF-13`, `PF-14`) -/
def modProjCoeff (d : ℕ → ℤ) (N q a : ℕ) : ℤ := ∑ j ∈ (Finset.range N).filter (fun j => j % q = a), d j
noncomputable def posPoly (d : ℕ → ℤ) (N : ℕ) : Polynomial ℤ := ∑ j ∈ Finset.range N, C (d j) * X ^ j
def waveSliceMask (S : Finset Address) (t r : ℕ) : ℤ := maskCoeff S (t, r)
end
@[expose] public section
theorem waveSliceMask_inter (S T : Finset Address) (t r : ℕ) :
    waveSliceMask (S ∩ T) t r = waveSliceMask S t r * waveSliceMask T t r := mask_inter S T (t, r)
theorem posPoly_waveSliceMask_disjoint_add {S T : Finset Address} (hd : Disjoint S T) (t N : ℕ) :
    posPoly (waveSliceMask (S ∪ T) t) N = posPoly (waveSliceMask S t) N + posPoly (waveSliceMask T t) N := by
  unfold posPoly waveSliceMask; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [mask_disjoint_add hd (t, j), map_add, add_mul]
private theorem posPoly_coeff (d : ℕ → ℤ) (N k : ℕ) : (posPoly d N).coeff k = if k < N then d k else 0 := by
  rw [posPoly, Polynomial.finsetSum_coeff, Finset.sum_congr rfl fun j _ => Polynomial.coeff_C_mul_X_pow (d j) j k]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single k (fun _ _ hbk => by simp [hbk.symm]) (fun h => False.elim (h (Finset.mem_range.mpr hk)))]; simp [hk]
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj => by simp [Nat.ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_not_lt hk))]
private theorem posPoly_natDegree_lt (d : ℕ → ℤ) {N : ℕ} (hN : 0 < N) : (posPoly d N).natDegree < N :=
  lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (Finset.range N) (fun j => C (d j) * X ^ j) fun j hj =>
    (Polynomial.natDegree_C_mul_X_pow_le (d j) j).trans (by have := Nat.sub_add_cancel hN; have := Finset.mem_range.mp hj; linarith))
    (Nat.sub_lt hN (Nat.succ_pos 0))
private theorem posPoly_eq_zero_iff (d : ℕ → ℤ) (N : ℕ) : posPoly d N = 0 ↔ ∀ j < N, d j = 0 := by
  refine ⟨fun h j hj => ?_, fun h => AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)⟩
  · have hc := congrArg (fun p : Polynomial ℤ => p.coeff j) h; rw [posPoly_coeff, Polynomial.coeff_zero] at hc; simp only [hj, ↓reduceIte] at hc; exact hc
  · rw [posPoly_coeff, Polynomial.coeff_zero]; by_cases hk : k < N
    · simp only [hk, ↓reduceIte]; exact h k hk
    · simp only [hk, ↓reduceIte]
private theorem X_pow_sub_one_dvd_X_pow_mul_sub_one {R : Type*} [CommRing R] (a k : ℕ) :
    (X ^ a - 1 : Polynomial R) ∣ X ^ (a * k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, show (X : Polynomial R) ^ (a * k) * X ^ a - 1 = (X ^ (a * k) - 1) * X ^ a + (X ^ a - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)
theorem modProj_zero_iff_dvd_X_pow_sub_one (d : ℕ → ℤ) (N q : ℕ) (hq : 0 < q) :
    (X ^ q - 1 : Polynomial ℤ) ∣ posPoly d N ↔ ∀ a < q, modProjCoeff d N q a = 0 := by
  set G : Polynomial ℤ := X ^ q - 1; set R : Polynomial ℤ := posPoly (modProjCoeff d N q) q
  have hG : G.Monic := Polynomial.monic_X_pow_sub_one (Nat.ne_of_gt hq)
  have hmp : R = ∑ j ∈ Finset.range N, C (d j) * X ^ (j % q) := by
    dsimp only [R, posPoly, modProjCoeff]
    calc ∑ a ∈ Finset.range q, C (∑ j ∈ (Finset.range N).filter (fun j => j % q = a), d j) * X ^ a
        = ∑ a ∈ Finset.range q, ∑ j ∈ (Finset.range N).filter (fun j => j % q = a), (C (d j) * X ^ a) :=
          Finset.sum_congr rfl fun _ _ => by rw [map_sum, Finset.sum_mul]
      _ = ∑ a ∈ Finset.range q, ∑ j ∈ (Finset.range N).filter (fun j => j % q = a), (C (d j) * X ^ (j % q)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ j ∈ Finset.range N, C (d j) * X ^ (j % q) := Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hq)) _
  have hdiff : G ∣ posPoly d N - R := by
    rw [hmp, posPoly, ← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun j _ => ?_
    rw [show C (d j) * X ^ j - C (d j) * X ^ (j % q) = C (d j) * ((X ^ (q * (j / q)) - 1) * X ^ (j % q)) by
      rw [sub_mul, one_mul, ← pow_add, Nat.div_add_mod]; ring]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (X_pow_sub_one_dvd_X_pow_mul_sub_one q (j / q)) _) _
  have hmod : R %ₘ G = R := by
    by_cases hR0 : R = 0
    · rw [hR0]; exact (Polynomial.modByMonic_eq_zero_iff_dvd hG).mpr (dvd_zero G)
    · refine (Polynomial.modByMonic_eq_self_iff hG).mpr ?_
      rw [show G = X ^ q - C (1 : ℤ) by simp [G], Polynomial.degree_X_pow_sub_C hq (1 : ℤ)]
      exact (Polynomial.natDegree_lt_iff_degree_lt hR0).mp (posPoly_natDegree_lt (modProjCoeff d N q) hq)
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hG, (Polynomial.modByMonic_eq_of_dvd_sub hG hdiff).trans hmod]
  exact posPoly_eq_zero_iff (modProjCoeff d N q) q
end
public section
/-- Pure-discrete constructive `cyclotomicInt n` over `ℤ[X]` via `Polynomial.divByMonic` (zero `ℂ`). -/
noncomputable def cyclotomicInt : ℕ → Polynomial ℤ :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    if n = 0 then 1 else (X ^ n - 1 : Polynomial ℤ) /ₘ (∏ d ∈ n.properDivisors.attach, rec d.1 (Nat.mem_properDivisors.mp d.2).2)
end
@[expose] public section
private theorem cyclotomicInt_eq_divByMonic {n : ℕ} (hn : 1 ≤ n) :
    cyclotomicInt n = (X ^ n - 1 : Polynomial ℤ) /ₘ (∏ d ∈ n.properDivisors, cyclotomicInt d) := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn; conv_lhs => rw [cyclotomicInt, WellFounded.fix_eq]
  simp only [hne, ↓reduceIte]; exact congrArg ((X ^ n - 1 : Polynomial ℤ) /ₘ ·) (Finset.prod_attach n.properDivisors cyclotomicInt)
private theorem map_X_pow_sub_one_rat (m : ℕ) : (X ^ m - 1 : Polynomial ℤ).map (Int.castRingHom ℚ) = (X ^ m - 1 : Polynomial ℚ) := by
  change Polynomial.mapRingHom (Int.castRingHom ℚ) (X ^ m - 1) = _; rw [map_sub, map_pow, map_one, Polynomial.coe_mapRingHom, Polynomial.map_X]
private theorem map_prod_rat {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    (∏ i ∈ s, f i).map (Int.castRingHom ℚ) = ∏ i ∈ s, (f i).map (Int.castRingHom ℚ) := by
  change Polynomial.mapRingHom (Int.castRingHom ℚ) (∏ i ∈ s, f i) = _; rw [map_prod]; rfl
private theorem int_dvd_of_monic_map_rat_dvd {P D : Polynomial ℤ} (hP : P.Monic)
    (hdvd : P.map (Int.castRingHom ℚ) ∣ D.map (Int.castRingHom ℚ)) : P ∣ D := by
  have h0 : (D %ₘ P).map (Int.castRingHom ℚ) = 0 := by
    rw [Polynomial.map_modByMonic (Int.castRingHom ℚ) hP]; exact (Polynomial.modByMonic_eq_zero_iff_dvd (hP.map (Int.castRingHom ℚ))).mpr hdvd
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hP).mp
    (Polynomial.map_injective (Int.castRingHom ℚ) (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) (by rw [h0, Polynomial.map_zero]))
private theorem X_pow_sub_one_separable_rat (m : ℕ) (hm : 1 ≤ m) :
    IsCoprime (X ^ m - 1 : Polynomial ℚ) (Polynomial.derivative (X ^ m - 1 : Polynomial ℚ)) := by
  rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero]; refine ⟨-1, C ((m : ℚ)⁻¹) * X, ?_⟩
  have hC : C ((m : ℚ)⁻¹) * C (m : ℚ) = (1 : Polynomial ℚ) := by rw [← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)), map_one]
  have hX : (X : Polynomial ℚ) * X ^ (m - 1) = X ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
  calc (-1 : Polynomial ℚ) * (X ^ m - 1) + C ((m : ℚ)⁻¹) * X * (C (m : ℚ) * X ^ (m - 1))
      = (-1 : Polynomial ℚ) * (X ^ m - 1) + (C ((m : ℚ)⁻¹) * C (m : ℚ)) * ((X : Polynomial ℚ) * X ^ (m - 1)) := by ring
    _ = 1 := by rw [hC, hX]; ring
private theorem dvd_X_pow_sub_one_gcd (a b : ℕ) (h : Polynomial ℚ) (ha : h ∣ X ^ a - 1) (hb : h ∣ X ^ b - 1) :
    h ∣ X ^ Nat.gcd a b - 1 := by
  have step : ∀ {u v : ℕ}, u ≤ v → h ∣ X ^ u - 1 → h ∣ X ^ v - 1 → h ∣ X ^ (v - u) - 1 := fun {u v} huv hu hv => by
    have hpow : (X : Polynomial ℚ) ^ (v - u) * X ^ u = X ^ v := by rw [← pow_add, Nat.sub_add_cancel huv]
    rw [show (X ^ (v - u) - 1 : Polynomial ℚ) = (X ^ v - 1) - X ^ (v - u) * (X ^ u - 1) by rw [← hpow]; ring]
    exact dvd_sub hv (dvd_mul_of_dvd_right hu _)
  suffices H : ∀ s a b : ℕ, a + b = s → h ∣ X ^ a - 1 → h ∣ X ^ b - 1 → h ∣ X ^ Nat.gcd a b - 1 from H (a + b) a b rfl ha hb
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs ha hb; rcases Nat.eq_zero_or_pos a with rfl | _
    · simpa using hb
    · rcases Nat.eq_zero_or_pos b with rfl | _
      · simpa using ha
      · rcases le_total a b with hab | hba
        · rw [← Nat.gcd_sub_self_right hab]; exact ih (a + (b - a)) (by have := Nat.sub_add_cancel hab; linarith) a (b - a) rfl ha (step hab ha hb)
        · rw [← Nat.gcd_sub_self_left hba]; exact ih ((a - b) + b) (by have := Nat.sub_add_cancel hba; linarith) (a - b) b rfl (step hba hb ha) hb
private theorem not_sq_dvd_X_pow_sub_one_rat (m : ℕ) (hm : 1 ≤ m) (h : Polynomial ℚ) (hdvd : h * h ∣ X ^ m - 1) : IsUnit h := by
  obtain ⟨k, hk⟩ := hdvd; obtain ⟨u, v, huv⟩ := X_pow_sub_one_separable_rat m hm
  have h1 : h ∣ X ^ m - 1 := ⟨h * k, by rw [hk, mul_assoc]⟩
  have h2 : h ∣ Polynomial.derivative (X ^ m - 1 : Polynomial ℚ) :=
    ⟨Polynomial.derivative h * k + Polynomial.derivative (h * k), by rw [hk, mul_assoc, Polynomial.derivative_mul]; ring⟩
  exact isUnit_of_dvd_one (by rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 v))
private theorem finset_prod_dvd_of_pairwise_coprime {ι R : Type*} [DecidableEq ι] [CommRing R] (s : Finset ι) (f : ι → R) (g : R)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j)) (hdvd : ∀ i ∈ s, f i ∣ g) : (∏ i ∈ s, f i) ∣ g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (IsCoprime.prod_right fun i hi => hpair a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))).mul_dvd
      (hdvd a (Finset.mem_insert_self a s)) (ih (fun i hi j hj => hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) (fun i hi => hdvd i (Finset.mem_insert_of_mem hi)))
private theorem cyclotomicInt_rat_isCoprime_of_lt {N : ℕ}
    (ih : ∀ m < N, 1 ≤ m → (cyclotomicInt m).Monic ∧ ∏ d ∈ m.divisors, cyclotomicInt d = X ^ m - 1)
    {d₁ d₂ : ℕ} (hd1N : d₁ < N) (hd2N : d₂ < N) (hd1 : 1 ≤ d₁) (hd2 : 1 ≤ d₂) (hne : d₁ ≠ d₂) :
    IsCoprime ((cyclotomicInt d₁).map (Int.castRingHom ℚ)) ((cyclotomicInt d₂).map (Int.castRingHom ℚ)) := by
  have aux : ∀ a b : ℕ, a < N → b < N → 1 ≤ a → 1 ≤ b → Nat.gcd a b < a →
      IsCoprime ((cyclotomicInt a).map (Int.castRingHom ℚ)) ((cyclotomicInt b).map (Int.castRingHom ℚ)) := by
    intro a b haN hbN ha hb hg_lt; set g := Nat.gcd a b; have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left b (lt_of_lt_of_le (Nat.succ_pos 0) ha)
    refine EuclideanDomain.isCoprime_of_dvd (fun ⟨h0, _⟩ => ((ih a haN ha).1.map (Int.castRingHom ℚ)).ne_zero h0) fun z hz _ hza hzb => ?_
    have hdX : ∀ m (hmN : m < N) (hm : 1 ≤ m), cyclotomicInt m ∣ X ^ m - 1 := fun m hmN hm => by
      rw [← (ih m hmN hm).2]; exact Finset.dvd_prod_of_mem cyclotomicInt (Nat.mem_divisors_self m (Nat.ne_of_gt hm))
    have hz_Xg : z ∣ (X ^ g - 1 : Polynomial ℚ) := dvd_X_pow_sub_one_gcd a b z
      (dvd_trans hza (by rw [← map_X_pow_sub_one_rat a]; exact Polynomial.map_dvd (Int.castRingHom ℚ) (hdX a haN ha)))
      (dvd_trans hzb (by rw [← map_X_pow_sub_one_rat b]; exact Polynomial.map_dvd (Int.castRingHom ℚ) (hdX b hbN hb)))
    have hsub : g.divisors ⊆ a.divisors.erase a := fun d hd => by
      obtain ⟨hdg, _⟩ := Nat.mem_divisors.mp hd
      exact Finset.mem_erase.mpr ⟨Nat.ne_of_lt (lt_of_le_of_lt (Nat.le_of_dvd hg_pos hdg) hg_lt), Nat.mem_divisors.mpr ⟨dvd_trans hdg (Nat.gcd_dvd_left a b), Nat.ne_of_gt ha⟩⟩
    have hprod_dvd : cyclotomicInt a * (X ^ g - 1 : Polynomial ℤ) ∣ X ^ a - 1 := by
      rw [← (ih g (lt_trans hg_lt haN) hg_pos).2, ← (ih a haN ha).2, ← Finset.mul_prod_erase a.divisors cyclotomicInt (Nat.mem_divisors_self a (Nat.ne_of_gt ha))]
      exact mul_dvd_mul_left (cyclotomicInt a) (Finset.prod_dvd_prod_of_subset g.divisors (a.divisors.erase a) cyclotomicInt hsub)
    have hprod_rat : (cyclotomicInt a).map (Int.castRingHom ℚ) * (X ^ g - 1 : Polynomial ℚ) ∣ (X ^ a - 1 : Polynomial ℚ) := by
      rw [← map_X_pow_sub_one_rat g, ← map_X_pow_sub_one_rat a, ← Polynomial.map_mul (Int.castRingHom ℚ)]; exact Polynomial.map_dvd (Int.castRingHom ℚ) hprod_dvd
    exact hz (not_sq_dvd_X_pow_sub_one_rat a ha z (dvd_trans (mul_dvd_mul hza hz_Xg) hprod_rat))
  rcases lt_or_eq_of_le (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left d₁ d₂)) with hlt | heq
  · exact aux d₁ d₂ hd1N hd2N hd1 hd2 hlt
  · exact (aux d₂ d₁ hd2N hd1N hd2 hd1 (by rw [Nat.gcd_comm, heq]; exact lt_of_le_of_ne (Nat.le_of_dvd hd2 (heq ▸ Nat.gcd_dvd_right d₁ d₂)) hne)).symm
private theorem cyclotomicInt_monic_and_prod_eq :
    ∀ n : ℕ, 1 ≤ n → (cyclotomicInt n).Monic ∧ ∏ d ∈ n.divisors, cyclotomicInt d = X ^ n - 1 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; set P : Polynomial ℤ := ∏ d ∈ n.properDivisors, cyclotomicInt d
    have hinfo : ∀ d ∈ n.properDivisors, 1 ≤ d ∧ d < n := fun d hd => by
      obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.mp hd; exact ⟨Nat.pos_of_ne_zero fun h0 => Nat.ne_of_gt hn (zero_dvd_iff.mp (h0 ▸ hdn)), hlt⟩
    have hP_mon : P.Monic := Polynomial.monic_prod_of_monic n.properDivisors cyclotomicInt fun d hd => (ih d (hinfo d hd).2 (hinfo d hd).1).1
    have hP_rat : P.map (Int.castRingHom ℚ) ∣ (X ^ n - 1 : Polynomial ℤ).map (Int.castRingHom ℚ) := by
      rw [map_prod_rat, map_X_pow_sub_one_rat]
      refine finset_prod_dvd_of_pairwise_coprime n.properDivisors (fun d => (cyclotomicInt d).map (Int.castRingHom ℚ)) (X ^ n - 1)
        (fun d₁ hd₁ d₂ hd₂ hne => cyclotomicInt_rat_isCoprime_of_lt ih (hinfo d₁ hd₁).2 (hinfo d₂ hd₂).2 (hinfo d₁ hd₁).1 (hinfo d₂ hd₂).1 hne) fun d hd => ?_
      obtain ⟨hd_pos, hd_lt⟩ := hinfo d hd; obtain ⟨k, hk⟩ := (Nat.mem_properDivisors.mp hd).1
      have hΦ : cyclotomicInt d ∣ X ^ d - 1 := by rw [← (ih d hd_lt hd_pos).2]; exact Finset.dvd_prod_of_mem cyclotomicInt (Nat.mem_divisors_self d (Nat.ne_of_gt hd_pos))
      rw [← map_X_pow_sub_one_rat n]; exact Polynomial.map_dvd (Int.castRingHom ℚ) (dvd_trans hΦ (hk ▸ X_pow_sub_one_dvd_X_pow_mul_sub_one d k))
    have hmul : P * cyclotomicInt n = X ^ n - 1 := by
      rw [cyclotomicInt_eq_divByMonic hn]; have hdiv := Polynomial.modByMonic_add_div (X ^ n - 1 : Polynomial ℤ) P
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hP_mon).mpr (int_dvd_of_monic_map_rat_dvd hP_mon hP_rat), zero_add] at hdiv; exact hdiv
    have hnot : n ∉ n.properDivisors := fun h => Nat.lt_irrefl n (Nat.mem_properDivisors.mp h).2
    exact ⟨hP_mon.of_mul_monic_left (hmul.symm ▸ Polynomial.monic_X_pow_sub_one (Nat.ne_of_gt hn)), by
      rw [← Nat.insert_self_properDivisors (Nat.ne_of_gt hn), Finset.prod_insert hnot, mul_comm]; exact hmul⟩
theorem cyclotomicInt_monic (n : ℕ) : (cyclotomicInt n).Monic :=
  (Nat.eq_zero_or_pos n).elim (fun h0 => by rw [h0, cyclotomicInt, WellFounded.fix_eq]; simp [Polynomial.monic_one])
    fun hn => (cyclotomicInt_monic_and_prod_eq n hn).1
theorem prod_cyclotomicInt_eq (n : ℕ) (hn : 1 ≤ n) : ∏ d ∈ n.divisors, cyclotomicInt d = X ^ n - 1 := (cyclotomicInt_monic_and_prod_eq n hn).2
theorem cyclotomicInt_natDegree (n : ℕ) (hn : 1 ≤ n) : (cyclotomicInt n).natDegree = Nat.totient n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdeg : (∏ d ∈ n.divisors, cyclotomicInt d).natDegree = n := by
      rw [prod_cyclotomicInt_eq n hn, show (X ^ n - 1 : Polynomial ℤ) = X ^ n - C (1 : ℤ) by rw [map_one]]; exact Polynomial.natDegree_X_pow_sub_C (1 : ℤ)
    rw [Polynomial.natDegree_prod_of_monic n.divisors cyclotomicInt fun d _ => cyclotomicInt_monic d] at hdeg
    have hnot : n ∉ n.properDivisors := fun h => Nat.lt_irrefl n (Nat.mem_properDivisors.mp h).2
    have htot : ∑ d ∈ n.divisors, Nat.totient d = n := Nat.sum_totient n
    rw [← Nat.insert_self_properDivisors (Nat.ne_of_gt hn), Finset.sum_insert hnot] at hdeg htot
    have hsub : ∑ d ∈ n.properDivisors, (cyclotomicInt d).natDegree = ∑ d ∈ n.properDivisors, Nat.totient d :=
      Finset.sum_congr rfl fun d hd => by
        obtain ⟨hdn, hlt⟩ := Nat.mem_properDivisors.mp hd; exact ih d hlt (Nat.pos_of_ne_zero fun h0 => Nat.ne_of_gt hn (zero_dvd_iff.mp (h0 ▸ hdn)))
    linarith
private theorem cyclotomicInt_rat_isCoprime {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (h2 : 1 ≤ d₂) (hne : d₁ ≠ d₂) :
    IsCoprime ((cyclotomicInt d₁).map (Int.castRingHom ℚ)) ((cyclotomicInt d₂).map (Int.castRingHom ℚ)) :=
  cyclotomicInt_rat_isCoprime_of_lt (N := max d₁ d₂ + 1) (fun m _ hm => cyclotomicInt_monic_and_prod_eq m hm)
    (Nat.lt_succ_of_le (le_max_left d₁ d₂)) (Nat.lt_succ_of_le (le_max_right d₁ d₂)) h1 h2 hne
end
public section
/-- Combined divisor carrier `D(Q)` and monic LCM polynomial `H_Q = ∏_{d ∈ D(Q)} Φ_d` (`PF-14`). -/
def D_divisors (Q : Finset ℕ) : Finset ℕ := Q.biUnion (fun q => q.divisors.filter (0 < ·))
noncomputable def H_poly (Q : Finset ℕ) : Polynomial ℤ := ∏ d ∈ D_divisors Q, cyclotomicInt d
end
@[expose] public section
theorem H_poly_monic (Q : Finset ℕ) : (H_poly Q).Monic := Polynomial.monic_prod_of_monic (D_divisors Q) cyclotomicInt fun d _ => cyclotomicInt_monic d
theorem H_poly_natDegree (Q : Finset ℕ) : (H_poly Q).natDegree = ∑ d ∈ D_divisors Q, Nat.totient d := by
  rw [H_poly, Polynomial.natDegree_prod_of_monic (D_divisors Q) cyclotomicInt fun d _ => cyclotomicInt_monic d]
  exact Finset.sum_congr rfl fun d hd => by obtain ⟨_, _, hfd⟩ := Finset.mem_biUnion.mp hd; exact cyclotomicInt_natDegree d (Finset.mem_filter.mp hfd).2
theorem H_poly_dvd_of_all_modProj_zero {Q : Finset ℕ} {D : Polynomial ℤ} (hQ : ∀ q ∈ Q, 0 < q) (hdvd : ∀ q ∈ Q, (X ^ q - 1 : Polynomial ℤ) ∣ D) : H_poly Q ∣ D := by
  refine int_dvd_of_monic_map_rat_dvd (H_poly_monic Q) ?_; rw [H_poly, map_prod_rat]
  refine finset_prod_dvd_of_pairwise_coprime (D_divisors Q) (fun d => (cyclotomicInt d).map (Int.castRingHom ℚ)) (D.map (Int.castRingHom ℚ)) ?_ ?_
  · intro d₁ hd₁ d₂ hd₂ hne; obtain ⟨_, _, hf₁⟩ := Finset.mem_biUnion.mp hd₁; obtain ⟨_, _, hf₂⟩ := Finset.mem_biUnion.mp hd₂
    exact cyclotomicInt_rat_isCoprime (Finset.mem_filter.mp hf₁).2 (Finset.mem_filter.mp hf₂).2 hne
  · intro d hd; obtain ⟨q, hqQ, hfd⟩ := Finset.mem_biUnion.mp hd
    have hΦ : cyclotomicInt d ∣ X ^ q - 1 := by rw [← prod_cyclotomicInt_eq q (hQ q hqQ)]; exact Finset.dvd_prod_of_mem cyclotomicInt (Finset.mem_filter.mp hfd).1
    exact Polynomial.map_dvd (Int.castRingHom ℚ) (dvd_trans hΦ (hdvd q hqQ))
private theorem poly_eq_zero_of_H_poly_dvd_of_lt_natDegree {Q : Finset ℕ} {D : Polynomial ℤ} {N : ℕ}
    (hdvd : H_poly Q ∣ D) (hdeg : D.natDegree < N) (hcap : N ≤ (H_poly Q).natDegree) : D = 0 := by
  by_contra hne; have hle := Polynomial.natDegree_le_of_dvd hdvd hne; linarith
theorem posPoly_eq_zero_of_all_modProj_zero {d : ℕ → ℤ} {N : ℕ} {Q : Finset ℕ} (hN : 0 < N) (hQ : ∀ q ∈ Q, 0 < q)
    (hproj : ∀ q ∈ Q, ∀ a < q, modProjCoeff d N q a = 0) (hcap : N ≤ ∑ r ∈ D_divisors Q, Nat.totient r) : posPoly d N = 0 ∧ ∀ j < N, d j = 0 := by
  have hzero : posPoly d N = 0 := poly_eq_zero_of_H_poly_dvd_of_lt_natDegree
    (H_poly_dvd_of_all_modProj_zero hQ fun q hq => (modProj_zero_iff_dvd_X_pow_sub_one d N q (hQ q hq)).mpr (hproj q hq))
    (posPoly_natDegree_lt d hN) (by rw [H_poly_natDegree]; exact hcap)
  exact ⟨hzero, (posPoly_eq_zero_iff d N).mp hzero⟩
theorem not_exists_int_bezout_X_sub_one_X_add_one : ¬ ∃ A B : Polynomial ℤ, A * (X - 1) + B * (X + 1) = 1 := by
  rintro ⟨A, B, h⟩; have he := congrArg (Polynomial.eval (1 : ℤ)) h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self, mul_zero, zero_add] at he
  rcases le_or_gt (B.eval 1) 0 with h0 | h1 <;> linarith

end
public section
/-! ## Section 3: Physical-Edge Multigraph Acyclicity (`PF-03`), Positive Balance & `CR-GUARD-01`/`02` -/
/-- Address-labelled physical-edge bipartite multigraph `G_{p,q}(S)`: each `j ∈ S` is a distinct labelled edge
    `(j, (false, j % p), (true, j % q))`, preserving parallel edges without collapsing them. -/
def ModularFiberMultigraph (p q : ℕ) (S : Finset ℕ) : Finset (ℕ × (Bool × ℕ) × (Bool × ℕ)) :=
  S.image (fun j => (j, (false, j % p), (true, j % q)))
inductive IsPeelableFiberMultigraph (p q : ℕ) : Finset ℕ → Prop
  | empty : IsPeelableFiberMultigraph p q ∅
  | peel {S : Finset ℕ} {j : ℕ} (hj : j ∈ S)
      (hleaf : (S.filter (fun x => x % p = j % p)).card = 1 ∨ (S.filter (fun x => x % q = j % q)).card = 1)
      (hrest : IsPeelableFiberMultigraph p q (S.erase j)) : IsPeelableFiberMultigraph p q S
end
@[expose] public section
theorem card_modularFiberMultigraph_eq (p q : ℕ) (S : Finset ℕ) : (ModularFiberMultigraph p q S).card = S.card :=
  Finset.card_image_of_injective S fun _ _ h => congrArg Prod.fst h
theorem peelable_multigraph_forces_zero {p q : ℕ} {S : Finset ℕ} {d : ℕ → ℤ} (hpeel : IsPeelableFiberMultigraph p q S)
    (hp : ∀ a : ℕ, ∑ j ∈ S.filter (fun x => x % p = a), d j = 0) (hq : ∀ b : ℕ, ∑ j ∈ S.filter (fun x => x % q = b), d j = 0) :
    ∀ j ∈ S, d j = 0 := by
  induction hpeel with
  | empty => intro j hj; exact False.elim (Finset.notMem_empty j hj)
  | @peel S j hj hleaf _ ih =>
    have leaf0 : ∀ {m : ℕ}, (S.filter (fun x => x % m = j % m)).card = 1 → (∀ r : ℕ, ∑ x ∈ S.filter (fun y => y % m = r), d x = 0) → d j = 0 := by
      intro m hc hs; obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hc; have hjF : j ∈ S.filter (fun x => x % m = j % m) := Finset.mem_filter.mpr ⟨hj, rfl⟩
      rw [hy] at hjF; have h0 := hs (j % m); rw [hy, (Finset.mem_singleton.mp hjF).symm, Finset.sum_singleton] at h0; exact h0
    have hdj : d j = 0 := hleaf.elim (fun hl => leaf0 hl hp) (fun hr => leaf0 hr hq)
    have erase0 : ∀ {m : ℕ}, (∀ r : ℕ, ∑ x ∈ S.filter (fun y => y % m = r), d x = 0) → ∀ r : ℕ, ∑ x ∈ (S.erase j).filter (fun y => y % m = r), d x = 0 := by
      intro m hs r
      have hf : (S.erase j).filter (fun y => y % m = r) = (S.filter (fun y => y % m = r)).erase j := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨hne, hx⟩, hm⟩ => ⟨hne, hx, hm⟩, fun ⟨hne, hx, hm⟩ => ⟨⟨hne, hx⟩, hm⟩⟩
      rw [hf]; by_cases hmem : j ∈ S.filter (fun y => y % m = r)
      · have hadd := Finset.sum_erase_add (S.filter (fun y => y % m = r)) d hmem; rw [hdj, add_zero, hs r] at hadd; exact hadd
      · rw [Finset.erase_eq_of_notMem hmem, hs r]
    intro x hx; by_cases hxj : x = j
    · rw [hxj]; exact hdj
    · exact ih (erase0 hp) (erase0 hq) x (Finset.mem_erase.mpr ⟨hxj, hx⟩)
theorem modularFiberMultigraph_peelable_forces_zero {p q : ℕ} {S : Finset ℕ} {d : ℕ → ℤ}
    (hpeel : IsPeelableFiberMultigraph p q S)
    (hL : ∀ a : ℕ, ∑ j ∈ S.filter (fun x => x % p = a), d j = 0)
    (hR : ∀ b : ℕ, ∑ j ∈ S.filter (fun x => x % q = b), d j = 0) :
    (ModularFiberMultigraph p q S).card = S.card ∧ ∀ j ∈ S, d j = 0 :=
  ⟨card_modularFiberMultigraph_eq p q S, peelable_multigraph_forces_zero hpeel hL hR⟩
end
public section
def PositiveCycleRankBalance (e v κ R : ℕ) : Prop := e + κ = v + R
def N24W6TreeWitnessProp : Prop :=
  let S : Finset ℕ := {1, 5, 7, 11, 13, 17, 19, 23}
  S.card = 8 ∧ (S.image (· % 3)).card = 2 ∧ (S.image (· % 7)).card = 7 ∧
  PositiveCycleRankBalance 8 9 1 0 ∧ ((8 : ℕ) - 9) + 1 = 1 ∧ IsPeelableFiberMultigraph 3 7 S
def ParallelEdgeControlsMod3Mod7Prop : Prop :=
  (let d : ℕ → ℤ := fun x => if x = 1 then 1 else if x = 22 then -1 else 0
   d 1 = 1 ∧ d 1 ≠ 0 ∧ (∀ a : ℕ, ∑ j ∈ ({1, 22} : Finset ℕ).filter (fun x => x % 3 = a), d j = 0) ∧
   (∀ b : ℕ, ∑ j ∈ ({1, 22} : Finset ℕ).filter (fun x => x % 7 = b), d j = 0) ∧ ¬ IsPeelableFiberMultigraph 3 7 ({1, 22} : Finset ℕ)) ∧
  (Nat.Coprime 5 6 ∧ Nat.Coprime 47 6 ∧ 5 % 2 = 1 ∧ 47 % 2 = 1 ∧
   let d : ℕ → ℤ := fun x => if x = 5 then 1 else if x = 47 then -1 else 0
   d 5 = 1 ∧ d 5 ≠ 0 ∧ (∀ a : ℕ, ∑ j ∈ ({5, 47} : Finset ℕ).filter (fun x => x % 3 = a), d j = 0) ∧
   (∀ b : ℕ, ∑ j ∈ ({5, 47} : Finset ℕ).filter (fun x => x % 7 = b), d j = 0) ∧ ¬ IsPeelableFiberMultigraph 3 7 ({5, 47} : Finset ℕ))
def CRGuard01CoeffCancellationProp : Prop :=
  D_divisors ({2, 3, 5} : Finset ℕ) = ({1, 2, 3, 5} : Finset ℕ) ∧ (H_poly ({2, 3, 5} : Finset ℕ)).natDegree = 8 ∧
  (H_poly ({2, 3, 5} : Finset ℕ)).coeff 7 = 2 ∧
  let M : Polynomial ℤ := (X - 1) * H_poly ({2, 3, 5} : Finset ℕ)
  H_poly ({2, 3, 5} : Finset ℕ) ∣ M ∧ M ≠ 0 ∧ ∀ k : ℕ, M.coeff k ∈ ({-1, 0, 1} : Finset ℤ)
def CRGuard02SubdomainRedundancyProp : Prop :=
  let S : Finset ℕ := {1, 31}
  (∀ x ∈ S, Nat.Coprime x 6 ∧ x % 2 = 1 ∧ x % 3 ≠ 0) ∧ (1 : ℕ) % 5 = 31 % 5 ∧ (S.image (· % 5)).card = 1 ∧
  (S.image (· % 5)).card - 1 = 0 ∧ Nat.totient 5 = 4 ∧
  (let d : ℕ → ℤ := fun x => if x = 1 then 1 else if x = 31 then -1 else 0
   d 1 = 1 ∧ d 1 ≠ 0 ∧ (∀ a : ℕ, ∑ j ∈ S.filter (fun x => x % 5 = a), d j = 0) ∧ ¬ IsPeelableFiberMultigraph 5 5 S)
end
@[expose] public section
theorem positiveCycleRankBalance_zero_iff (e v κ R : ℕ) (h : PositiveCycleRankBalance e v κ R) : R = 0 ↔ e + κ = v :=
  ⟨fun hR => by unfold PositiveCycleRankBalance at h; rw [h, hR, Nat.add_zero], fun _ => by unfold PositiveCycleRankBalance at h; linarith⟩
private theorem peel_insert_side {p q j : ℕ} {T : Finset ℕ} (hnot : j ∉ T)
    (hside : (∀ x ∈ T, x % p ≠ j % p) ∨ (∀ x ∈ T, x % q ≠ j % q)) (hrest : IsPeelableFiberMultigraph p q T) :
    IsPeelableFiberMultigraph p q (insert j T) :=
  let mk (m : ℕ) (hno : ∀ x ∈ T, x % m ≠ j % m) : ((insert j T).filter (fun x => x % m = j % m)).card = 1 := by
    have hf : (insert j T).filter (fun x => x % m = j % m) = {j} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hm⟩ => hx.elim id (fun hxT => False.elim (hno x hxT hm)), fun hx => ⟨Or.inl hx, by rw [hx]⟩⟩
    rw [hf, Finset.card_singleton]
  IsPeelableFiberMultigraph.peel (Finset.mem_insert_self j T) (hside.elim (fun h => Or.inl (mk p h)) (fun h => Or.inr (mk q h)))
    (by rw [Finset.erase_insert hnot]; exact hrest)
/-- Concrete `N = 24, W = 6, Q = {3, 7}` tree witness (`8 + 1 = 9 + 0` vs. truncated `ℕ` `(8 - 9) + 1 = 1`). -/
theorem n24_w6_tree_witness_and_positive_balance : N24W6TreeWitnessProp := by
  unfold N24W6TreeWitnessProp; dsimp only; set S : Finset ℕ := {1, 5, 7, 11, 13, 17, 19, 23}
  have hcardS : S.card = 8 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by norm_num)]
  have him3 : S.image (· % 3) = {1, 2} := by
    ext r; simp only [S, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨x, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> norm_num,
      fun h => h.elim (fun e => ⟨1, by simp, by rw [e]⟩) (fun e => ⟨5, by simp, by rw [e]⟩)⟩
  have him7 : S.image (· % 7) = {0, 1, 2, 3, 4, 5, 6} := by
    ext r; simp only [S, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨by rintro ⟨x, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> norm_num, fun hr => ?_⟩
    let w : ℕ → ℕ := fun k => if k = 0 then 7 else if k = 1 then 1 else if k = 2 then 23 else if k = 3 then 17 else if k = 4 then 11 else if k = 5 then 5 else 13
    exact ⟨w r, by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [w],
      by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [w]⟩
  have hc3 : (S.image (· % 3)).card = 2 := by rw [him3, Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
  have hc7 : (S.image (· % 7)).card = 7 := by
    rw [him7, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), Finset.card_pair (by norm_num)]
  have hS_ord : S = insert 1 (insert 7 (insert 11 (insert 13 (insert 17 (insert 19 (insert 5 {23})))))) := by
    ext x; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  have hpeel : IsPeelableFiberMultigraph 3 7 S := by
    rw [hS_ord]
    refine peel_insert_side (by simp) (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)) ?_
    refine peel_insert_side (by simp) (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num)) ?_
    refine peel_insert_side (by simp) (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl | rfl | rfl | rfl) <;> norm_num)) ?_
    refine peel_insert_side (by simp) (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl | rfl | rfl) <;> norm_num)) ?_
    refine peel_insert_side (by simp) (Or.inr (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl | rfl) <;> norm_num)) ?_
    refine peel_insert_side (by simp) (Or.inl (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl) <;> norm_num)) ?_
    refine peel_insert_side (by simp) (Or.inr (by simp only [Finset.mem_singleton]; rintro x rfl; norm_num)) ?_
    exact peel_insert_side (Finset.notMem_empty 23) (Or.inl fun _ h => False.elim (Finset.notMem_empty _ h)) IsPeelableFiberMultigraph.empty
  exact ⟨hcardS, hc3, hc7, rfl, by norm_num, hpeel⟩
private theorem parallel_edge_pair_kernel_and_not_peelable {p q u v : ℕ} (hne : u ≠ v) (hmp : u % p = v % p) (hmq : u % q = v % q) :
    let d : ℕ → ℤ := fun x => if x = u then 1 else if x = v then -1 else 0
    d u = 1 ∧ d v = -1 ∧ d u ≠ 0 ∧ (∀ a : ℕ, ∑ j ∈ ({u, v} : Finset ℕ).filter (fun x => x % p = a), d j = 0) ∧
    (∀ b : ℕ, ∑ j ∈ ({u, v} : Finset ℕ).filter (fun x => x % q = b), d j = 0) ∧ ¬ IsPeelableFiberMultigraph p q ({u, v} : Finset ℕ) := by
  dsimp only; set d : ℕ → ℤ := fun x => if x = u then 1 else if x = v then -1 else 0
  have hdu : d u = 1 := by simp [d]
  have hdv : d v = -1 := by simp [d, hne.symm]
  have hsum : ∀ {m : ℕ}, u % m = v % m → ∀ r : ℕ, ∑ j ∈ ({u, v} : Finset ℕ).filter (fun x => x % m = r), d j = 0 := by
    intro m hm r; by_cases hr : u % m = r
    · have hf : ({u, v} : Finset ℕ).filter (fun x => x % m = r) = {u, v} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun hx => ⟨hx, hx.elim (fun h => by rw [h, hr]) (fun h => by rw [h, ← hm, hr])⟩⟩
      simp [hf, Finset.sum_pair hne, hdu, hdv]
    · have hf : ({u, v} : Finset ℕ).filter (fun x => x % m = r) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        exact fun ⟨hx, hxr⟩ => hx.elim (fun h => hr (h ▸ hxr)) (fun h => hr (hm.trans (h ▸ hxr)))
      rw [hf, Finset.sum_empty]
  refine ⟨hdu, hdv, by simp, hsum hmp, hsum hmq, fun hpeel => ?_⟩
  have h0 := peelable_multigraph_forces_zero hpeel (hsum hmp) (hsum hmq) u (Finset.mem_insert_self u {v}); rw [hdu] at h0; norm_num at h0
/-- Both `p = 3, q = 7` parallel-edge negative controls: `{1, 22}` and 6-rough odd `{5, 47}`. -/
theorem parallel_edge_controls_mod3_mod7 : ParallelEdgeControlsMod3Mod7Prop := by
  unfold ParallelEdgeControlsMod3Mod7Prop
  obtain ⟨h1u, _, h1ne, h1p, h1q, h1np⟩ := parallel_edge_pair_kernel_and_not_peelable (p := 3) (q := 7) (u := 1) (v := 22) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h5u, _, h5ne, h5p, h5q, h5np⟩ := parallel_edge_pair_kernel_and_not_peelable (p := 3) (q := 7) (u := 5) (v := 47) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨h1u, h1ne, h1p, h1q, h1np⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num, h5u, h5ne, h5p, h5q, h5np⟩⟩
/-- **`CR-GUARD-01` (Coefficient Cancellation):** `H_poly {2, 3, 5}` has `coeff 7 = 2`, yet nonzero `(X - 1) * H_poly {2, 3, 5}` has all coeffs in `{-1, 0, 1}`. -/
theorem cr_guard_01_coeff_cancellation : CRGuard01CoeffCancellationProp := by
  unfold CRGuard01CoeffCancellationProp; dsimp only
  have hD235 : D_divisors ({2, 3, 5} : Finset ℕ) = ({1, 2, 3, 5} : Finset ℕ) := by
    unfold D_divisors; ext d; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hd => ?_⟩
    · rintro ⟨q, rfl | rfl | rfl, hdv, _⟩
      · rw [Nat.prime_two.divisors, Finset.mem_insert, Finset.mem_singleton] at hdv; rcases hdv with rfl | rfl <;> simp
      · rw [Nat.prime_three.divisors, Finset.mem_insert, Finset.mem_singleton] at hdv; rcases hdv with rfl | rfl <;> simp
      · rw [Nat.prime_five.divisors, Finset.mem_insert, Finset.mem_singleton] at hdv; rcases hdv with rfl | rfl <;> simp
    · let qOf : ℕ → ℕ := fun x => if x = 3 then 3 else if x = 5 then 5 else 2
      exact ⟨qOf d, by rcases hd with rfl | rfl | rfl | rfl <;> simp [qOf],
        Nat.mem_divisors.mpr ⟨by rcases hd with rfl | rfl | rfl | rfl <;> norm_num [qOf],
          by rcases hd with rfl | rfl | rfl | rfl <;> norm_num [qOf]⟩, by rcases hd with rfl | rfl | rfl | rfl <;> norm_num⟩
  have hdeg8 : (H_poly ({2, 3, 5} : Finset ℕ)).natDegree = 8 := by
    rw [H_poly_natDegree, hD235, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by norm_num : (3 : ℕ) ≠ 5),
      Nat.totient_one, Nat.totient_prime Nat.prime_two, Nat.totient_prime Nat.prime_three, Nat.totient_prime Nat.prime_five]; norm_num
  have hPhi1 : cyclotomicInt 1 = X - 1 := by
    have h := prod_cyclotomicInt_eq 1 le_rfl; rw [Nat.divisors_one, Finset.prod_singleton, pow_one] at h; exact h
  have hPhi_p : ∀ {p : ℕ} (hp : p.Prime) (g : Polynomial ℤ), (X - 1) * g = X ^ p - 1 → cyclotomicInt p = g := fun {p} hp g hg => by
    have hX1 : (X - 1 : Polynomial ℤ) ≠ 0 := by have hm : (X ^ 1 - 1 : Polynomial ℤ).Monic := Polynomial.monic_X_pow_sub_one (by norm_num); rw [pow_one] at hm; exact hm.ne_zero
    have h := prod_cyclotomicInt_eq p hp.one_le; rw [hp.divisors, Finset.prod_pair (Nat.ne_of_lt hp.one_lt), hPhi1] at h
    exact mul_left_cancel₀ hX1 (h.trans hg.symm)
  have hH_eq : H_poly ({2, 3, 5} : Finset ℕ) = X ^ 8 + C 2 * X ^ 7 + C 2 * X ^ 6 + X ^ 5 - X ^ 3 - C 2 * X ^ 2 - C 2 * X - 1 := by
    rw [H_poly, hD235, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_pair (by norm_num : (3 : ℕ) ≠ 5), hPhi1,
      hPhi_p Nat.prime_two (X + 1) (by ring), hPhi_p Nat.prime_three (X ^ 2 + X + 1) (by ring),
      hPhi_p Nat.prime_five (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) (by ring)]; simp only [Polynomial.C_ofNat]; ring
  have hc7 : (H_poly ({2, 3, 5} : Finset ℕ)).coeff 7 = 2 := by
    rw [hH_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_X_pow, Polynomial.coeff_one]; norm_num
  have hM_eq : (X - 1) * H_poly ({2, 3, 5} : Finset ℕ) = X ^ 9 + X ^ 8 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 := by rw [hH_eq]; simp only [Polynomial.C_ofNat]; ring
  have hM_ne : (X - 1) * H_poly ({2, 3, 5} : Finset ℕ) ≠ 0 := fun h0 => by
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0; rw [hM_eq] at hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_zero] at hc; norm_num at hc
  refine ⟨hD235, hdeg8, hc7, dvd_mul_left _ _, hM_ne, fun k => ?_⟩
  rw [hM_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, Finset.mem_insert, Finset.mem_singleton]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => norm_num
  | n + 10 => simp only [show n + 10 ≠ 9 by linarith, show n + 10 ≠ 8 by linarith, show n + 10 ≠ 6 by linarith, show n + 10 ≠ 5 by linarith,
      show n + 10 ≠ 4 by linarith, show n + 10 ≠ 3 by linarith, show (1 : ℕ) ≠ n + 10 by linarith, show n + 10 ≠ 0 by linarith, ↓reduceIte]; norm_num
/-- **`CR-GUARD-02` (Subdomain Redundancy):** 6-rough `S = {1, 31}` has `1 % 5 = 31 % 5` (`Δ_eff = 0` despite `Nat.totient 5 = 4`),
    keeping Local-Support Acyclicity `G[H_x]` distinct from Modular Fiber Acyclicity `G_{p,q}(S)`. -/
theorem cr_guard_02_subdomain_redundancy : CRGuard02SubdomainRedundancyProp := by
  unfold CRGuard02SubdomainRedundancyProp; dsimp only
  have hrough : ∀ x ∈ ({1, 31} : Finset ℕ), Nat.Coprime x 6 ∧ x % 2 = 1 ∧ x % 3 ≠ 0 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> norm_num
  have him : ({1, 31} : Finset ℕ).image (· % 5) = {1} := by
    ext r; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩ <;> norm_num, by rintro rfl; exact ⟨1, Or.inl rfl, by norm_num⟩⟩
  have hc1 : (({1, 31} : Finset ℕ).image (· % 5)).card = 1 := by rw [him, Finset.card_singleton]
  obtain ⟨hdu, _, hne, h5p, _, hnp⟩ := parallel_edge_pair_kernel_and_not_peelable (p := 5) (q := 5) (u := 1) (v := 31) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hrough, by norm_num, hc1, by rw [hc1], by rw [Nat.totient_prime Nat.prime_five], ⟨hdu, hne, h5p, hnp⟩⟩

end
public section
/-! ## Section 4: Master Pure-Discrete `44-M1d` Bundle -/
def OMCReconciliationAndModularFiberBundle : Prop :=
  (∀ E p anchor : ℕ, (omcPrimeFiberReconciliationView E p anchor).image OMCReconciliationView.entry = omcPrimeComplementFiber E p) ∧
  (∀ (f : ℕ → ℕ), f 0 = 1 → (∀ j, f j ≤ f (j + 1)) → ∀ k : ℕ, 1 + ∑ j ∈ Finset.range k, (f (j + 1) - f j) = f k ∧ (Finset.Icc 1 (f k)).card = f k) ∧
  (∀ c q A R_c : ℕ, 1 ≤ A → c = A * R_c → 1 ≤ R_c → let v := mkOMCReconciliationView c q A; v.residual = R_c ∧ v.deltaC = A * (R_c - 1) ∧ (v.residual = 1 ↔ v.deltaC = 0) ∧ (v.deltaC = 0 ↔ v.anchor = v.c)) ∧
  (∀ q0 R_c : ℕ, 1 < R_c → R_c < q0 * q0 → HeadRough q0 R_c → R_c.Prime) ∧ ((6 : ℕ) = 2 * 3 ∧ Nat.Prime 3 ∧ ¬ Nat.Prime 6) ∧
  (∀ (M : ℕ), 4 ≤ M → ∀ cand : OMC5iBERCandidate M, cand.xLo + cand.xHi = 2 * M ∧ (cand.xLo : ℤ) * (cand.xHi : ℤ) = (M : ℤ) ^ 2 - (cand.r : ℤ) ^ 2 ∧ ((M : ℤ) ^ 2 - (cand.r : ℤ) ^ 2) ^ 2 + (2 * (M : ℤ) * (cand.r : ℤ)) ^ 2 = ((M : ℤ) ^ 2 + (cand.r : ℤ) ^ 2) ^ 2) ∧
  (∀ (d : ℕ → ℤ) (N q : ℕ), 0 < q → ((X ^ q - 1 : Polynomial ℤ) ∣ posPoly d N ↔ ∀ a < q, modProjCoeff d N q a = 0)) ∧
  (∀ n : ℕ, (cyclotomicInt n).Monic) ∧ (∀ n : ℕ, 1 ≤ n → ∏ d ∈ n.divisors, cyclotomicInt d = X ^ n - 1) ∧
  (∀ n : ℕ, 1 ≤ n → (cyclotomicInt n).natDegree = Nat.totient n) ∧
  (∀ Q : Finset ℕ, (H_poly Q).Monic ∧ (H_poly Q).natDegree = ∑ d ∈ D_divisors Q, Nat.totient d) ∧
  (∀ (d : ℕ → ℤ) (N : ℕ) (Q : Finset ℕ), 0 < N → (∀ q ∈ Q, 0 < q) → (∀ q ∈ Q, ∀ a < q, modProjCoeff d N q a = 0) → N ≤ ∑ r ∈ D_divisors Q, Nat.totient r → posPoly d N = 0 ∧ ∀ j < N, d j = 0) ∧
  (¬ ∃ A B : Polynomial ℤ, A * (X - 1) + B * (X + 1) = 1) ∧
  (∀ (p q : ℕ) (S : Finset ℕ) (d : ℕ → ℤ), IsPeelableFiberMultigraph p q S → (∀ a : ℕ, ∑ j ∈ S.filter (fun x => x % p = a), d j = 0) → (∀ b : ℕ, ∑ j ∈ S.filter (fun x => x % q = b), d j = 0) → (ModularFiberMultigraph p q S).card = S.card ∧ ∀ j ∈ S, d j = 0) ∧
  (∀ e v κ R : ℕ, PositiveCycleRankBalance e v κ R → (R = 0 ↔ e + κ = v)) ∧
  N24W6TreeWitnessProp ∧ ParallelEdgeControlsMod3Mod7Prop ∧ CRGuard01CoeffCancellationProp ∧ CRGuard02SubdomainRedundancyProp
end
@[expose] public section
theorem omcReconciliationAndModularFiberBundle_holds : OMCReconciliationAndModularFiberBundle :=
  ⟨omcPrimeFiberReconciliationView_entries,
   fun f hf0 hmono k => ⟨additive_procession_telescope f hf0 hmono k, (additive_procession_interval_partition f hf0 hmono k).2.2.2.2⟩,
   fun _ _ _ _ hA hfac hR => mkOMCReconciliationView_partial_resolution hA hfac hR,
   fun _ _ hR hsq hrough => recursive_prefix_sufficiency_residual_prime hR hsq hrough,
   residual_prime_not_composite_c_control, fun _ hM cand => omc5iBER_gaussian_cayley_reconciliation hM cand,
   modProj_zero_iff_dvd_X_pow_sub_one, cyclotomicInt_monic, prod_cyclotomicInt_eq, cyclotomicInt_natDegree,
   fun Q => ⟨H_poly_monic Q, H_poly_natDegree Q⟩, fun _ _ _ hN hQ hproj hcap => posPoly_eq_zero_of_all_modProj_zero hN hQ hproj hcap,
   not_exists_int_bezout_X_sub_one_X_add_one, fun _ _ _ _ hpeel hp hq => modularFiberMultigraph_peelable_forces_zero hpeel hp hq,
   positiveCycleRankBalance_zero_iff, n24_w6_tree_witness_and_positive_balance, parallel_edge_controls_mod3_mod7,
   cr_guard_01_coeff_cancellation, cr_guard_02_subdomain_redundancy⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCReconciliationViewAndModularFiberAcyclicityBridge
