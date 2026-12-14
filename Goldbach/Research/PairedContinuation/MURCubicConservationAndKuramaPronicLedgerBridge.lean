module

public import Goldbach.Research.PairedContinuation.VarFlogAbsorberDepth5AndPronicSemiprimeBridge
public import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MURCubicConservationAndKuramaPronicLedgerBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (headClearPred shellIoc cofactorClearSet)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.VarFlogAbsorberDepth5AndPronicSemiprimeBridge
  (difference_of_pronics_even_parity_lock oppermann_pronic_halfShell_mur_split)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
  (actualProperSources repeatedTriprimePred facePairMoment fourth_root_face_sum_qsq
    fourth_root_per_quotient_face_sum_qsq shell_square_source_count)

/-!
# `27-M2c` — MUR Cubic Conservation, Ternary/Mixed Geode `24/16` & Kurama Pronic Two-Half Joint Ledger
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` & `LAW-5`, `Kurama Tails 5 & 8`):
(1) Pointwise, weighted, and unweighted MUR cubic face conservation (`E^3 |F| = C_L + C_U + 3 E H_F`) in `ℤ` and `ℕ`;
(2) Ternary (`24`) and mixed binary/ternary (`16`) Geode polynomial identities in `ℤ` and `ℕ`;
(3) Kurama pronic lower/midpoint/upper partition, even composite midpoint debit, joint two-half prime/composite
    ledger, MUR radius `ℚ`-weighted pricing + `27-M2a` square-source bound, and per-quotient fourth-root face weld.
-/

-- Section 1: Unweighted & Weighted MUR Cubic Face Conservation (`E^3 |F| = C_L + C_U + 3 E H_F`)

/-- **1. Pointwise MUR Cubic Face Identity (`ℤ` unconditional and `ℕ` for `r ≤ M`):** -/
theorem mur_cubic_face_point (Mz rz : ℤ) {M r : ℕ} (hr : r ≤ M) :
    (Mz - rz) ^ 3 + (Mz + rz) ^ 3 + 3 * (2 * Mz) * (Mz ^ 2 - rz ^ 2) = (2 * Mz) ^ 3 ∧
    (M - r) ^ 3 + (M + r) ^ 3 + 3 * (2 * M) * (M ^ 2 - r ^ 2) = (2 * M) ^ 3 := by
  refine ⟨by ring, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left, show (r + d) ^ 2 - r ^ 2 = d ^ 2 + 2 * r * d from Nat.sub_eq_of_eq_add (by ring)]; ring

/-- **2. Weighted MUR Cubic Face Conservation (`ℤ`):** `E ^ 3 * (∑ w) = C_L_w + C_U_w + 3 * E * H_F_w`. -/
theorem mur_cubic_face_weighted (F : Finset ℤ) (w : ℤ → ℤ) (M E : ℤ) (mid : E = 2 * M) :
    E ^ 3 * (∑ r ∈ F, w r) =
      (∑ r ∈ F, w r * (M - r) ^ 3) + (∑ r ∈ F, w r * (M + r) ^ 3) + 3 * E * (∑ r ∈ F, w r * (M ^ 2 - r ^ 2)) := by
  subst mid; simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **3. Unweighted MUR Cubic Face Conservation (`ℤ`):** `E ^ 3 * |F| = C_L + C_U + 3 * E * H_F`. -/
theorem mur_cubic_face_unweighted (F : Finset ℤ) (M E : ℤ) (mid : E = 2 * M) :
    E ^ 3 * (F.card : ℤ) =
      (∑ r ∈ F, (M - r) ^ 3) + (∑ r ∈ F, (M + r) ^ 3) + 3 * E * (∑ r ∈ F, (M ^ 2 - r ^ 2)) := by
  simpa using mur_cubic_face_weighted F (fun _ => 1) M E mid

/-- **4. Pure-`ℕ` Weighted & Unweighted MUR Cubic Face Conservation (`∀ r ∈ F, r ≤ M`):** -/
theorem mur_cubic_face_nat_conservation (F : Finset ℕ) (w : ℕ → ℕ) {M E : ℕ}
    (mid : E = 2 * M) (hF : ∀ r ∈ F, r ≤ M) :
    E ^ 3 * (∑ r ∈ F, w r) =
      (∑ r ∈ F, w r * (M - r) ^ 3) + (∑ r ∈ F, w r * (M + r) ^ 3) + 3 * E * (∑ r ∈ F, w r * (M ^ 2 - r ^ 2)) ∧
    E ^ 3 * F.card =
      (∑ r ∈ F, (M - r) ^ 3) + (∑ r ∈ F, (M + r) ^ 3) + 3 * E * (∑ r ∈ F, (M ^ 2 - r ^ 2)) := by
  subst mid
  have hmain (g : ℕ → ℕ) : (2 * M) ^ 3 * (∑ r ∈ F, g r) =
      (∑ r ∈ F, g r * (M - r) ^ 3) + (∑ r ∈ F, g r * (M + r) ^ 3) + 3 * (2 * M) * (∑ r ∈ F, g r * (M ^ 2 - r ^ 2)) := by
    simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r hr => by
      calc (2 * M) ^ 3 * g r = g r * (2 * M) ^ 3 := Nat.mul_comm _ _
        _ = g r * ((M - r) ^ 3 + (M + r) ^ 3 + 3 * (2 * M) * (M ^ 2 - r ^ 2)) := by rw [← (mur_cubic_face_point 0 0 (hF r hr)).2]
        _ = _ := by ring
  exact ⟨hmain w, by simpa using hmain (fun _ => 1)⟩

-- Section 2: Ternary & Mixed Geode `24 / 16` Polynomial Identities

/-- **5. Collapsed Ternary Geode Mixed `24` Coefficient Identity (`ℤ` and `ℕ`):** -/
theorem ternary_geode_mixed_coefficient (uz vz Az Bz : ℤ) (u v A B : ℕ) :
    12 * (uz * Az + vz * Bz) ^ 2 = 12 * uz ^ 2 * Az ^ 2 + 24 * uz * vz * Az * Bz + 12 * vz ^ 2 * Bz ^ 2 ∧
    12 * (u * A + v * B) ^ 2 = 12 * u ^ 2 * A ^ 2 + 24 * u * v * A * B + 12 * v ^ 2 * B ^ 2 := ⟨by ring, by ring⟩

/-- **6. Uncollapsed Binary/Ternary Mixed Geode `16` Factorization (`ℤ` and `ℕ`):** -/
theorem mixed_geode_coefficient_sixteen (uz vz : ℤ) (u v : ℕ) :
    uz * (2 * (2 * uz ^ 2 + 5 * uz * vz + 3 * vz ^ 2) + (uz + vz) ^ 2) +
      vz * (3 * (2 * uz ^ 2 + 5 * uz * vz + 3 * vz ^ 2) + 3 * (uz + vz) ^ 2) =
        (uz + vz) * (5 * uz ^ 2 + 16 * uz * vz + 12 * vz ^ 2) ∧
    u * (2 * (2 * u ^ 2 + 5 * u * v + 3 * v ^ 2) + (u + v) ^ 2) +
      v * (3 * (2 * u ^ 2 + 5 * u * v + 3 * v ^ 2) + 3 * (u + v) ^ 2) =
        (u + v) * (5 * u ^ 2 + 16 * u * v + 12 * v ^ 2) := ⟨by ring, by ring⟩

-- Section 3: Kurama Pronic Lower/Midpoint/Upper Joint Two-Half Ledger

/-- Pronic midpoint `P_N = N * (N + 1)` and disjoint open-interval halves of `(N ^ 2, (N + 1) ^ 2)`. -/
def pronicMid (N : ℕ) : ℕ := N * (N + 1)
def pronicFullShell (N : ℕ) : Finset ℕ := Finset.Ioo (N ^ 2) ((N + 1) ^ 2)
def pronicLowerHalf (N : ℕ) : Finset ℕ := Finset.Ioo (N ^ 2) (pronicMid N)
def pronicUpperHalf (N : ℕ) : Finset ℕ := Finset.Ioo (pronicMid N) ((N + 1) ^ 2)

private theorem sum_tri {β : Type*} [AddCommMonoid β] {S A B C : Finset ℕ}
    (hu : S = A ∪ B ∪ C) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (f : ℕ → β) :
    ∑ x ∈ S, f x = (∑ x ∈ A, f x) + (∑ x ∈ B, f x) + (∑ x ∈ C, f x) := by
  rw [hu, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩), Finset.sum_union hAB]
private theorem card_tri {S A B C : Finset ℕ}
    (hu : S = A ∪ B ∪ C) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    S.card = A.card + B.card + C.card := by simpa using sum_tri hu hAB hAC hBC (fun _ => (1 : ℕ))
private theorem filter_tri {S A B C : Finset ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hu : S = A ∪ B ∪ C) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    S.filter P = A.filter P ∪ B.filter P ∪ C.filter P ∧
    Disjoint (A.filter P) (B.filter P) ∧ Disjoint (A.filter P) (C.filter P) ∧ Disjoint (B.filter P) (C.filter P) :=
  ⟨by rw [hu, Finset.filter_union, Finset.filter_union],
    Finset.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1,
    Finset.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp hAC (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1,
    Finset.disjoint_left.mpr fun _ hx hy => Finset.disjoint_left.mp hBC (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1⟩
private theorem pronicFullShell_eq_shellIoc (N : ℕ) : pronicFullShell N = shellIoc N := by
  ext x; simp only [pronicFullShell, shellIoc, Finset.mem_Ioo, Finset.mem_Ioc, sq]
  exact and_congr_right fun _ => ⟨Nat.le_sub_one_of_lt, fun h => by linarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ (N + 1) * (N + 1))]⟩

/-- **7. Kurama Pronic Open-Interval Partition & Even Composite Midpoint (`26-M2b` Weld):** -/
theorem kurama_pronic_open_partition_and_midpoint {N : ℕ} (hN : 1 ≤ N) :
    pronicFullShell N = shellIoc N ∧ pronicFullShell N = pronicLowerHalf N ∪ {pronicMid N} ∪ pronicUpperHalf N ∧
    Disjoint (pronicLowerHalf N) {pronicMid N} ∧ Disjoint (pronicLowerHalf N) (pronicUpperHalf N) ∧
    Disjoint {pronicMid N} (pronicUpperHalf N) ∧ (pronicLowerHalf N).card = N - 1 ∧
    (pronicUpperHalf N).card = N ∧ (pronicLowerHalf N).card + 1 + (pronicUpperHalf N).card = 2 * N ∧
    (pronicFullShell N).card = 2 * N ∧ 2 ∣ pronicMid N ∧ (2 ≤ N → ¬ (pronicMid N).Prime) := by
  have hsplit := oppermann_pronic_halfShell_mur_split hN (le_refl 1)
  have hlock := difference_of_pronics_even_parity_lock (N := N) (d := 0) (Nat.zero_le N)
  exact ⟨pronicFullShell_eq_shellIoc N, hsplit.1.1, hsplit.1.2.1, hsplit.1.2.2.1, hsplit.1.2.2.2,
    hsplit.2.1.1, hsplit.2.1.2.1, hsplit.2.1.2.2.1, hsplit.2.1.2.2.2, by simpa [pronicMid] using hlock.1,
    fun hN2 hp => hlock.2.1 (pronicMid N) hp (by unfold pronicMid; nlinarith) (by simp [pronicMid])⟩

/-- **8. Exact Joint Two-Half Prime/Composite Conservation (`N ≥ 2`, Unweighted & `ℕ`-Weighted):** -/
theorem kurama_pronic_joint_prime_composite_ledger {N : ℕ} (hN : 2 ≤ N) (w : ℕ → ℕ) :
    ((pronicFullShell N).filter Nat.Prime).card = ((pronicLowerHalf N).filter Nat.Prime).card + ((pronicUpperHalf N).filter Nat.Prime).card ∧
    ((pronicFullShell N).filter (fun x => ¬ x.Prime)).card =
      ((pronicLowerHalf N).filter (fun x => ¬ x.Prime)).card + 1 + ((pronicUpperHalf N).filter (fun x => ¬ x.Prime)).card ∧
    ((pronicLowerHalf N).filter Nat.Prime).card + ((pronicLowerHalf N).filter (fun x => ¬ x.Prime)).card = N - 1 ∧
    ((pronicUpperHalf N).filter Nat.Prime).card + ((pronicUpperHalf N).filter (fun x => ¬ x.Prime)).card = N ∧
    ((pronicFullShell N).filter Nat.Prime).card + ((pronicFullShell N).filter (fun x => ¬ x.Prime)).card = 2 * N ∧
    (∑ x ∈ (pronicFullShell N).filter Nat.Prime, w x) = (∑ x ∈ (pronicLowerHalf N).filter Nat.Prime, w x) + (∑ x ∈ (pronicUpperHalf N).filter Nat.Prime, w x) ∧
    (∑ x ∈ (pronicFullShell N).filter (fun x => ¬ x.Prime), w x) =
      (∑ x ∈ (pronicLowerHalf N).filter (fun x => ¬ x.Prime), w x) + w (pronicMid N) + (∑ x ∈ (pronicUpperHalf N).filter (fun x => ¬ x.Prime), w x) ∧
    (∑ x ∈ pronicFullShell N, w x) = (∑ x ∈ pronicLowerHalf N, w x) + w (pronicMid N) + (∑ x ∈ pronicUpperHalf N, w x) := by
  obtain ⟨_, hu, hdLM, hdLU, hdMU, hcardL, hcardU, _, hcardI, _, hcompImp⟩ := kurama_pronic_open_partition_and_midpoint (by linarith : 1 ≤ N)
  have hcomp : ¬ (pronicMid N).Prime := hcompImp hN
  obtain ⟨huP, hdLMP, hdLUP, hdMUP⟩ := filter_tri Nat.Prime hu hdLM hdLU hdMU
  obtain ⟨huC, hdLMC, hdLUC, hdMUC⟩ := filter_tri (fun x => ¬ x.Prime) hu hdLM hdLU hdMU
  have hMP : ({pronicMid N} : Finset ℕ).filter Nat.Prime = ∅ := by simp [hcomp]
  have hMC : ({pronicMid N} : Finset ℕ).filter (fun x => ¬ x.Prime) = {pronicMid N} := by simp [hcomp]
  exact ⟨by rw [card_tri huP hdLMP hdLUP hdMUP, hMP]; simp, by rw [card_tri huC hdLMC hdLUC hdMUC, hMC]; simp,
    by rw [Finset.card_filter_add_card_filter_not, hcardL], by rw [Finset.card_filter_add_card_filter_not, hcardU],
    by rw [Finset.card_filter_add_card_filter_not, hcardI], by rw [sum_tri huP hdLMP hdLUP hdMUP w, hMP]; simp,
    by rw [sum_tri huC hdLMC hdLUC hdMUC w, hMC]; simp, by rw [sum_tri hu hdLM hdLU hdMU w]; simp⟩

/-- **9. Joint Two-Half MUR Radius `ℚ`-Weighted Pricing & `27-M2a` Clipped Square-Source Bound:** -/
theorem kurama_pronic_mur_radius_and_square_bank_pricing {N p : ℕ} (hN : 1 ≤ N) (hp : 0 < p)
    (R : Finset ℕ) (hR : ∀ r ∈ R, 1 ≤ r ∧ r ^ 2 < 2 * N + 1) (w : ℕ → ℚ) (hw : ∀ r ∈ R, 0 ≤ w r) :
    let R_low := R.filter (fun r => N + 1 < r ^ 2); let R_mid := R.filter (fun r => r ^ 2 = N + 1); let R_up := R.filter (fun r => r ^ 2 < N + 1)
    (∑ r ∈ R, w r) = (∑ r ∈ R_low, w r) + (∑ r ∈ R_mid, w r) + (∑ r ∈ R_up, w r) ∧
    (∑ r ∈ R_low, w r) + (∑ r ∈ R_up, w r) ≤ (∑ r ∈ R, w r) ∧ R_mid.card ≤ 1 ∧
    (∀ r ∈ R_up, (N + 1) ^ 2 - r ^ 2 ∈ pronicUpperHalf N) ∧ (∀ r ∈ R_mid, (N + 1) ^ 2 - r ^ 2 = pronicMid N) ∧
    (∀ r ∈ R_low, (N + 1) ^ 2 - r ^ 2 ∈ pronicLowerHalf N) ∧
    ((pronicLowerHalf N).filter (fun m => p * p ∣ m)).card + ((pronicUpperHalf N).filter (fun m => p * p ∣ m)).card ≤ 2 * N / (p * p) + 1 := by
  dsimp only; set R_low := R.filter (fun r => N + 1 < r ^ 2); set R_mid := R.filter (fun r => r ^ 2 = N + 1); set R_up := R.filter (fun r => r ^ 2 < N + 1)
  have huR : R = R_low ∪ R_mid ∪ R_up := by
    ext r; simp only [R_low, R_mid, R_up, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hr => (lt_trichotomy (r ^ 2) (N + 1)).elim (fun h => Or.inr ⟨hr, h⟩)
      fun h => h.elim (fun e => Or.inl (Or.inr ⟨hr, e⟩)) (fun g => Or.inl (Or.inl ⟨hr, g⟩)),
      fun h => h.elim (fun h1 => h1.elim (·.1) (·.1)) (·.1)⟩
  have hdLM : Disjoint R_low R_mid := Finset.disjoint_left.mpr fun _ h1 h2 => ne_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdLU : Disjoint R_low R_up := Finset.disjoint_left.mpr fun _ h1 h2 => not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdMU : Disjoint R_mid R_up := Finset.disjoint_left.mpr fun _ h1 h2 => ne_of_lt (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsum := sum_tri huR hdLM hdLU hdMU w
  have hmid_nn : 0 ≤ ∑ r ∈ R_mid, w r := Finset.sum_nonneg fun r hr => hw r (Finset.mem_filter.mp hr).1
  have hmid_card : R_mid.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    have hae := (Finset.mem_filter.mp ha).2; have hbe := (Finset.mem_filter.mp hb).2
    rcases lt_trichotomy a b with _ | heq | _ <;> first | exact heq | nlinarith
  obtain ⟨hEqIoc, hu, hdLM0, hdLU0, hdMU0, _, _, _, _, _, _⟩ := kurama_pronic_open_partition_and_midpoint hN
  obtain ⟨huSq, hdLMSq, hdLUSq, hdMUSq⟩ := filter_tri (fun m => p * p ∣ m) hu hdLM0 hdLU0 hdMU0
  have hsqCard := card_tri huSq hdLMSq hdLUSq hdMUSq; have hsqBound := hEqIoc ▸ shell_square_source_count N p hp
  exact ⟨hsum, by linarith, hmid_card,
    fun r hr => (oppermann_pronic_halfShell_mur_split hN (hR r (Finset.mem_filter.mp hr).1).1).2.2.2.1.mpr (Finset.mem_filter.mp hr).2,
    fun r hr => (oppermann_pronic_halfShell_mur_split hN (hR r (Finset.mem_filter.mp hr).1).1).2.2.2.2.1.mpr (Finset.mem_filter.mp hr).2,
    fun r hr => (oppermann_pronic_halfShell_mur_split hN (hR r (Finset.mem_filter.mp hr).1).1).2.2.2.2.2.2.1.mpr
      ⟨(Finset.mem_filter.mp hr).2, (hR r (Finset.mem_filter.mp hr).1).2⟩, by linarith⟩

/-- **10. Per-Quotient Fourth-Root Face Joint Two-Half Ledger (`26-M2b` × `27-M2a` Weld):** -/
theorem kurama_pronic_per_quotient_fourth_root_face_ledger {N j z u : ℕ}
    (hN : 1 ≤ N) (hj1 : 1 ≤ j) (hjN : j ≤ N * N) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False) (window : (N * N + 2 * N) / j < u ^ 4) :
    let C := cofactorClearSet N z j; let C_low := C.filter (fun q => q * j ∈ pronicLowerHalf N)
    let C_mid := C.filter (fun q => q * j = pronicMid N); let C_up := C.filter (fun q => q * j ∈ pronicUpperHalf N)
    (C = C_low ∪ C_mid ∪ C_up ∧ C_mid.card ≤ 1 ∧ C.card = C_low.card + C_mid.card + C_up.card ∧
      (C.filter Nat.Prime).card = (C_low.filter Nat.Prime).card + (C_mid.filter Nat.Prime).card + (C_up.filter Nat.Prime).card ∧
      (C_low.filter Nat.Prime).card + (C_up.filter Nat.Prime).card ≤ (C.filter Nat.Prime).card) ∧
    (3 * (C_low.filter Nat.Prime).card + 3 * (∑ q ∈ C_low, (actualProperSources q).card) =
      3 * C_low.card + 2 * (∑ q ∈ C_low, facePairMoment (actualProperSources q).card) + (C_low.filter repeatedTriprimePred).card) ∧
    (3 * (C_up.filter Nat.Prime).card + 3 * (∑ q ∈ C_up, (actualProperSources q).card) =
      3 * C_up.card + 2 * (∑ q ∈ C_up, facePairMoment (actualProperSources q).card) + (C_up.filter repeatedTriprimePred).card) ∧
    (3 * ((C_low.filter Nat.Prime).card + (C_up.filter Nat.Prime).card) + 3 * (∑ q ∈ C_low ∪ C_up, (actualProperSources q).card) =
      3 * (C_low.card + C_up.card) + 2 * (∑ q ∈ C_low ∪ C_up, facePairMoment (actualProperSources q).card) + ((C_low ∪ C_up).filter repeatedTriprimePred).card) ∧
    (3 * (C.filter Nat.Prime).card + 3 * (∑ q ∈ C, (actualProperSources q).card) =
      3 * (C_low.card + C_mid.card + C_up.card) + 2 * (∑ q ∈ C, facePairMoment (actualProperSources q).card) + (C.filter repeatedTriprimePred).card) := by
  dsimp only; set C := cofactorClearSet N z j; set C_low := C.filter (fun q => q * j ∈ pronicLowerHalf N)
  set C_mid := C.filter (fun q => q * j = pronicMid N); set C_up := C.filter (fun q => q * j ∈ pronicUpperHalf N)
  obtain ⟨hEqIoc, hu0, hdLM0, hdLU0, hdMU0, _, _, _, _, _, _⟩ := kurama_pronic_open_partition_and_midpoint hN
  have huC : C = C_low ∪ C_mid ∪ C_up := by
    ext q; simp only [C_low, C_mid, C_up, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hq => ?_, fun h => h.elim (fun h1 => h1.elim (·.1) (·.1)) (·.1)⟩
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
    have hm : q * j ∈ pronicFullShell N := hEqIoc.symm ▸ Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hj1).mp hlo, (Nat.le_div_iff_mul_le hj1).mp hhi⟩
    rw [hu0] at hm; simp only [Finset.mem_union, Finset.mem_singleton] at hm
    exact hm.elim (fun h => h.elim (fun hL => Or.inl (Or.inl ⟨hq, hL⟩)) (fun hM => Or.inl (Or.inr ⟨hq, hM⟩))) (fun hU => Or.inr ⟨hq, hU⟩)
  have hdLM : Disjoint C_low C_mid := Finset.disjoint_left.mpr fun _ h1 h2 => Finset.disjoint_left.mp hdLM0 (Finset.mem_filter.mp h1).2 (Finset.mem_singleton.mpr (Finset.mem_filter.mp h2).2)
  have hdLU : Disjoint C_low C_up := Finset.disjoint_left.mpr fun _ h1 h2 => Finset.disjoint_left.mp hdLU0 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdMU : Disjoint C_mid C_up := Finset.disjoint_left.mpr fun _ h1 h2 => Finset.disjoint_left.mp hdMU0 (Finset.mem_singleton.mpr (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
  have hmid_le : C_mid.card ≤ 1 := Finset.card_le_one.mpr fun _ ha _ hb => Nat.eq_of_mul_eq_mul_right hj1 ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hcardC := card_tri huC hdLM hdLU hdMU
  obtain ⟨huP, hdLMP, hdLUP, hdMUP⟩ := filter_tri Nat.Prime huC hdLM hdLU hdMU
  have hcardP := card_tri huP hdLMP hdLUP hdMUP
  have hface (S : Finset ℕ) (hS : S ⊆ C) := fourth_root_face_sum_qsq S ((N * N + 2 * N) / j) z u window zu next fun q hq => by
    obtain ⟨hIoc, hclr⟩ := Finset.mem_filter.mp (hS hq); obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
    exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.div_pos hjN hj1) hlo),
      by simpa only [show (N + 1) * (N + 1) - 1 = N * N + 2 * N from Nat.sub_eq_of_eq_add (by ring)] using hhi, hclr⟩
  have hface_two := hface (C_low ∪ C_up) (Finset.union_subset (Finset.filter_subset _ C) (Finset.filter_subset _ C))
  rw [Finset.filter_union, Finset.card_union_of_disjoint hdLUP, Finset.card_union_of_disjoint hdLU] at hface_two
  have hface_full := fourth_root_per_quotient_face_sum_qsq N j z u hj1 hjN zu next window
  dsimp only at hface_full; rw [hcardC] at hface_full
  exact ⟨⟨huC, hmid_le, hcardC, hcardP, by linarith⟩, hface C_low (Finset.filter_subset _ C),
    hface C_up (Finset.filter_subset _ C), hface_two, hface_full⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MURCubicConservationAndKuramaPronicLedgerBridge
