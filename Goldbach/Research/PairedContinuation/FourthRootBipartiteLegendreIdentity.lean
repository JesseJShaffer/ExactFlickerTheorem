import LegendreClosure.LegendreSingleSquareShellCapstone
import Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity

open scoped BigOperators
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
  (LegendreConjectureTarget SingleSquareShell)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
  (isRough)

attribute [local instance 10] Classical.propDecidable

/-!
# Fourth-Root Bipartite Legendre Identity, 2D Triangle-Free Simplicial Bounds,
  Zero-Persistence Edge Turnover, Period-`p` Quadratic Sawtooth & 3D Cubic Shells

`LAW-5`-clean (`< 900` lines, pure discrete `ℕ`/`ℤ`, zero forbidden tokens or overrides)
formalization of the unconditional `NSC-6`–`NSC-9` & `NSC-12` discoveries:
1. **2D Bipartite Simplicial Lower Bound & Exactness Criterion** (upgrading `F0196` to `A × B`);
2. **Exact Zero-Slack Fourth-Root Bipartite Legendre Identity (`∀ S ≥ 1`)** (`0` slack, `0` `S_3`);
3. **Unit-Weight Bipartite Edges (`S ≥ 64`) & `100%` Zero-Persistence Edge Turnover (`S ≥ 4103`)**;
4. **Exact Pure-`ℤ` Period-`p` Quadratic Sawtooth Law & Zero-Mean Prime Cycle**;
5. **3D Cubic-Shell `(C^3, (C+1)^3)` Exact Near-Diagonal Semiprime Identity (`0` 3-Factor Slack)**;
6. **Reflected Square-Shell Goldbach Exact Bipartite Bridge (`#128`)**.
-/

-- ============================================================================
-- Section 1: 2D Bipartite Simplicial Bounds & Double-Counting Helpers
-- ============================================================================

/-- Finite set of divisors of `n` belonging to a prime bank `P`. -/
def divSet (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  P.filter (fun p => p ∣ n)

/-- Single-owner hit fiber `{n ∈ T : p ∣ n}`. -/
def ownerFiber (T : Finset ℕ) (p : ℕ) : Finset ℕ :=
  T.filter (fun n => p ∣ n)

/-- Pairwise shared-owner hit fiber `{n ∈ T : p ∣ n ∧ q ∣ n}`. -/
def pairFiber (T : Finset ℕ) (p q : ℕ) : Finset ℕ :=
  T.filter (fun n => p ∣ n ∧ q ∣ n)

/-- Prime bank `(lo, hi] ∩ ℙ`. -/
noncomputable def primeBand (lo hi : ℕ) : Finset ℕ :=
  (Finset.Ioc lo hi).filter Nat.Prime

private theorem divSet_union_card {A B : Finset ℕ} (hdisj : Disjoint A B) (n : ℕ) :
    (divSet (A ∪ B) n).card = (divSet A n).card + (divSet B n).card := by
  unfold divSet
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ A) (Finset.filter_subset _ B) hdisj

private theorem primeBand_disjoint_and_union {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    Disjoint (primeBand lo mid) (primeBand mid hi) ∧
    primeBand lo mid ∪ primeBand mid hi = primeBand lo hi := by
  refine ⟨?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun p hpA hpB => ?_
    have ha := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpA).1).2
    have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpB).1).1
    lia
  · ext p
    simp only [primeBand, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro (⟨⟨ha, hb⟩, hpr⟩ | ⟨⟨ha, hb⟩, hpr⟩)
      · exact ⟨⟨ha, le_trans hb h2⟩, hpr⟩
      · exact ⟨⟨lt_of_le_of_lt h1 ha, hb⟩, hpr⟩
    · rintro ⟨⟨ha, hb⟩, hpr⟩
      rcases le_or_gt p mid with hle | hgt
      · exact Or.inl ⟨⟨ha, hle⟩, hpr⟩
      · exact Or.inr ⟨⟨hgt, hb⟩, hpr⟩

/-- **Pointwise 2D Bipartite Simplicial Lower Bound (with exact slack criterion):**
    For any `a, b : ℕ` with `a + b ≤ 3`, the pointwise slack is nonnegative and vanishes iff
    neither `(2 ≤ a ∧ b = 0)` nor `(a = 0 ∧ 2 ≤ b)` occurs. -/
theorem pointwise_bipartite_lower_and_exact_iff {a b : ℕ} (hsum : a + b ≤ 3) :
    (1 : ℤ) - ((a + b : ℕ) : ℤ) + (a : ℤ) * (b : ℤ) ≤
      (if a + b = 0 then (1 : ℤ) else 0) ∧
    ((1 : ℤ) - ((a + b : ℕ) : ℤ) + (a : ℤ) * (b : ℤ) =
        (if a + b = 0 then (1 : ℤ) else 0) ↔
      ¬ (2 ≤ a ∧ b = 0) ∧ ¬ (a = 0 ∧ 2 ≤ b)) := by
  have ha : a ≤ 3 := by lia
  have hb : b ≤ 3 := by lia
  interval_cases a <;> interval_cases b <;> simp_all

/-- Exact double-counting of single-owner fibers across a bank `P`. -/
theorem sum_ownerFiber_card_eq_sum_divSet (T P : Finset ℕ) :
    ∑ p ∈ P, (ownerFiber T p).card = ∑ n ∈ T, (divSet P n).card := by
  simp only [ownerFiber, divSet, Finset.card_filter]
  exact Finset.sum_comm

/-- Exact double-counting of bipartite edge fibers across `A × B`. -/
theorem sum_pairFiber_card_eq_sum_mul_divSet (T A B : Finset ℕ) :
    ∑ p ∈ A, ∑ q ∈ B, (pairFiber T p q).card =
      ∑ n ∈ T, (divSet A n).card * (divSet B n).card := by
  have hpoint : ∀ n ∈ T,
      (divSet A n).card * (divSet B n).card =
        ∑ p ∈ A, ∑ q ∈ B, (if p ∣ n ∧ q ∣ n then 1 else 0) := by
    intro n _
    simp only [divSet, Finset.card_filter]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hp : p ∣ n <;> by_cases hq : q ∣ n <;> simp [hp, hq]
  calc ∑ p ∈ A, ∑ q ∈ B, (pairFiber T p q).card
      = ∑ p ∈ A, ∑ q ∈ B, ∑ n ∈ T, (if p ∣ n ∧ q ∣ n then 1 else 0) := by
        simp only [pairFiber, Finset.card_filter]
    _ = ∑ p ∈ A, ∑ n ∈ T, ∑ q ∈ B, (if p ∣ n ∧ q ∣ n then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ n ∈ T, ∑ p ∈ A, ∑ q ∈ B, (if p ∣ n ∧ q ∣ n then 1 else 0) := Finset.sum_comm
    _ = ∑ n ∈ T, (divSet A n).card * (divSet B n).card :=
        Finset.sum_congr rfl fun n hn => (hpoint n hn).symm

private theorem bipartite_expr_eq_pointwise_sum (T A B : Finset ℕ) :
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((ownerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((pairFiber T p q).card : ℤ)) =
      ∑ n ∈ T, ((1 : ℤ) - ((divSet (A ∪ B) n).card : ℤ) +
        ((divSet A n).card : ℤ) * ((divSet B n).card : ℤ)) := by
  have h1 : (∑ p ∈ A ∪ B, ((ownerFiber T p).card : ℤ)) =
      ∑ n ∈ T, ((divSet (A ∪ B) n).card : ℤ) := by
    exact_mod_cast sum_ownerFiber_card_eq_sum_divSet T (A ∪ B)
  have h2 : (∑ p ∈ A, ∑ q ∈ B, ((pairFiber T p q).card : ℤ)) =
      ∑ n ∈ T, ((divSet A n).card : ℤ) * ((divSet B n).card : ℤ) := by
    exact_mod_cast sum_pairFiber_card_eq_sum_mul_divSet T A B
  have hT : (T.card : ℤ) = ∑ _n ∈ T, (1 : ℤ) := by simp
  rw [hT, h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

private theorem prime_card_eq_zero_divSet_sum {T P : Finset ℕ}
    (hprime : ∀ n ∈ T, Nat.Prime n ↔ (divSet P n).card = 0) :
    ((T.filter Nat.Prime).card : ℤ) =
      ∑ n ∈ T, (if (divSet P n).card = 0 then (1 : ℤ) else 0) := by
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hp : Nat.Prime n
  · simp [hp, (hprime n hn).mp hp]
  · have hne : (divSet P n).card ≠ 0 := fun h0 => hp ((hprime n hn).mpr h0)
    simp [hp, hne]

/-- **General 2D Bipartite Simplicial Lower Bound on Any Depth-3 Carrier `T`:** -/
theorem carrier_bipartite_prime_lower_bound {T A B : Finset ℕ}
    (hdisj : Disjoint A B)
    (hdepth : ∀ n ∈ T, (divSet (A ∪ B) n).card ≤ 3)
    (hprime : ∀ n ∈ T, Nat.Prime n ↔ (divSet (A ∪ B) n).card = 0) :
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((ownerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((pairFiber T p q).card : ℤ)) ≤
      ((T.filter Nat.Prime).card : ℤ) := by
  rw [bipartite_expr_eq_pointwise_sum, prime_card_eq_zero_divSet_sum hprime]
  refine Finset.sum_le_sum fun n hn => ?_
  have hd := divSet_union_card hdisj n
  have hle : (divSet A n).card + (divSet B n).card ≤ 3 := hd ▸ hdepth n hn
  simpa [hd] using (pointwise_bipartite_lower_and_exact_iff hle).1

/-- **General Zero-Slack Bipartite Exactness Theorem:** -/
theorem carrier_bipartite_prime_eq_of_split {T A B : Finset ℕ}
    (hdisj : Disjoint A B)
    (hdepth : ∀ n ∈ T, (divSet (A ∪ B) n).card ≤ 3)
    (hprime : ∀ n ∈ T, Nat.Prime n ↔ (divSet (A ∪ B) n).card = 0)
    (hnoA : ∀ n ∈ T, ¬ (2 ≤ (divSet A n).card ∧ (divSet B n).card = 0))
    (hnoB : ∀ n ∈ T, ¬ ((divSet A n).card = 0 ∧ 2 ≤ (divSet B n).card)) :
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((ownerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((pairFiber T p q).card : ℤ)) =
      ((T.filter Nat.Prime).card : ℤ) := by
  rw [bipartite_expr_eq_pointwise_sum, prime_card_eq_zero_divSet_sum hprime]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hd := divSet_union_card hdisj n
  have hle : (divSet A n).card + (divSet B n).card ≤ 3 := hd ▸ hdepth n hn
  simpa [hd] using (pointwise_bipartite_lower_and_exact_iff hle).2.mpr ⟨hnoA n hn, hnoB n hn⟩

-- ============================================================================
-- Section 2: Exact Zero-Slack Fourth-Root Bipartite Legendre Identity (∀ S ≥ 1)
-- ============================================================================

/-- Fourth-root rough carrier `T_{⌊√S⌋}` on the open Legendre shell `(S^2, (S+1)^2)`. -/
noncomputable def legendreFourthRootCarrier (S : ℕ) : Finset ℕ :=
  (Finset.Icc (S ^ 2 + 1) ((S + 1) ^ 2 - 1)).filter (fun n => isRough (Nat.sqrt S) n)

private theorem prod_primes_dvd_of_forall_dvd {s : Finset ℕ} {n : ℕ}
    (hpr : ∀ p ∈ s, Nat.Prime p) (hdvd : ∀ p ∈ s, p ∣ n) :
    (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hpr_a : Nat.Prime a := hpr a (Finset.mem_insert_self a t)
    have hpr_t : ∀ p ∈ t, Nat.Prime p := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hpr_a (hpr_t p hp)).mpr (fun heq => ha (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih hpr_t (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private theorem card_prime_divisors_le_three_of_lt_pow4 {s : Finset ℕ} {z n : ℕ}
    (hn_pos : 0 < n) (hn_lt : n < (z + 1) ^ 4)
    (hpr : ∀ p ∈ s, Nat.Prime p ∧ z < p) (hdvd : ∀ p ∈ s, p ∣ n) :
    s.card ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ s.card := by lia
  have hprod_le : (∏ p ∈ s, p) ≤ n :=
    Nat.le_of_dvd hn_pos (prod_primes_dvd_of_forall_dvd (fun p hp => (hpr p hp).1) hdvd)
  have hpow_le : (z + 1) ^ s.card ≤ ∏ p ∈ s, p := by
    calc (z + 1) ^ s.card = ∏ _p ∈ s, (z + 1) := by simp
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun p hp => (hpr p hp).2)
  have hpow4 : (z + 1) ^ 4 ≤ (z + 1) ^ s.card := Nat.pow_le_pow_right (Nat.succ_pos z) hge4
  lia

/-- For any `S ≥ 1` and cube-root split `c` (`c^3 ≤ (S+1)^2 - 1 < (c+1)^3`), `Nat.sqrt S ≤ c ≤ S`. -/
theorem legendre_sqrt_le_cbrt_le_self {S c : ℕ} (hS : 1 ≤ S)
    (hc1 : c ^ 3 ≤ (S + 1) ^ 2 - 1) (hc2 : (S + 1) ^ 2 - 1 < (c + 1) ^ 3) :
    Nat.sqrt S ≤ c ∧ c ≤ S := by
  have hB : (S + 1) ^ 2 - 1 = S ^ 2 + 2 * S := by
    have : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
    lia
  rw [hB] at hc1 hc2
  refine ⟨?_, ?_⟩
  · by_contra hgt
    have h1 : (c + 1) ^ 3 ≤ (Nat.sqrt S) ^ 3 := Nat.pow_le_pow_left (by lia) 3
    have hsq : (Nat.sqrt S) ^ 2 ≤ S := by simpa [sq] using Nat.sqrt_le S
    have h2 : (Nat.sqrt S) ^ 3 ≤ S ^ 2 := by
      calc (Nat.sqrt S) ^ 3 = (Nat.sqrt S) ^ 2 * Nat.sqrt S := by ring
      _ ≤ S * S := Nat.mul_le_mul hsq (Nat.sqrt_le_self S)
      _ = S ^ 2 := by ring
    lia
  · by_contra hgt
    have h1 : (S + 1) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left (by lia) 3
    nlinarith

/-- For `S ≥ 18` and `(S+1)^2 - 1 < (c+1)^3`, `2 * S ≤ c^2` (forcing `(c - 1) * c^2 ≤ S^2`). -/
theorem legendre_two_mul_le_cbrt_sq {S c : ℕ} (hS : 18 ≤ S)
    (hc2 : (S + 1) ^ 2 - 1 < (c + 1) ^ 3) :
    2 * S ≤ c ^ 2 := by
  have hB : (S + 1) ^ 2 - 1 = S ^ 2 + 2 * S := by
    have : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
    lia
  rw [hB] at hc2
  have hc7 : 7 ≤ c := by
    by_contra hlt
    have hpow : (c + 1) ^ 3 ≤ 7 ^ 3 := Nat.pow_le_pow_left (by lia) 3
    nlinarith
  have hcube : 343 * (c + 1) ^ 3 ≤ 512 * c ^ 3 := by
    have h3 : (7 * (c + 1)) ^ 3 ≤ (8 * c) ^ 3 := Nat.pow_le_pow_left (by lia) 3
    linarith [show (7 * (c + 1)) ^ 3 = 343 * (c + 1) ^ 3 by ring,
              show (8 * c) ^ 3 = 512 * c ^ 3 by ring]
  have hS2 : 343 * S ^ 2 < 512 * c ^ 3 := by nlinarith
  have hS4 : (343 * S ^ 2) ^ 2 < (512 * c ^ 3) ^ 2 := Nat.pow_lt_pow_left hS2 (by norm_num)
  by_contra hlt
  have hc6 : c ^ 6 < 8 * S ^ 3 := by
    have h3 := Nat.pow_lt_pow_left (by lia : c ^ 2 < 2 * S) (show 3 ≠ 0 by norm_num)
    linarith [show (c ^ 2) ^ 3 = c ^ 6 by ring, show (2 * S) ^ 3 = 8 * S ^ 3 by ring]
  have hbound : 117649 * S ^ 4 < 2097152 * S ^ 3 := by
    nlinarith [show (343 * S ^ 2) ^ 2 = 117649 * S ^ 4 by ring,
               show (512 * c ^ 3) ^ 2 = 262144 * c ^ 6 by ring]
  have hS3_pos : 0 < S ^ 3 := by positivity
  nlinarith

private theorem legendre_small_mid_band_card_le_one {S c : ℕ} (_hS1 : 1 ≤ S) (hS17 : S ≤ 17)
    (hc1 : c ^ 3 ≤ (S + 1) ^ 2 - 1) :
    (primeBand (Nat.sqrt S) c).card ≤ 1 := by
  have hB : (S + 1) ^ 2 - 1 = S ^ 2 + 2 * S := by
    have : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
    lia
  rw [hB] at hc1
  have hc6 : c ≤ 6 := by
    by_contra hgt
    have h3 : 7 ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left (by lia) 3
    nlinarith
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨ha_ioc, ha_pr⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb_ioc, hb_pr⟩ := Finset.mem_filter.mp hb
  obtain ⟨ha_gt, ha_le⟩ := Finset.mem_Ioc.mp ha_ioc
  obtain ⟨hb_gt, hb_le⟩ := Finset.mem_Ioc.mp hb_ioc
  have ha6 : a ≤ 6 := le_trans ha_le hc6
  have hb6 : b ≤ 6 := le_trans hb_le hc6
  have h235 : ∀ x : ℕ, x ≤ 6 → x.Prime → x = 2 ∨ x = 3 ∨ x = 5 := fun x hx hxp => by
    interval_cases x
    · exact absurd hxp (by norm_num)
    · exact absurd hxp (by norm_num)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hxp (by norm_num)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hxp (by norm_num)
  have ha_c := h235 a ha6 ha_pr
  have hb_c := h235 b hb6 hb_pr
  rcases le_or_gt S 3 with hle3 | hgt3
  · have hc2 : c ≤ 2 := by
      by_contra hgt
      have h3 : 3 ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left (by lia) 3
      nlinarith
    rcases ha_c with rfl | rfl | rfl <;> rcases hb_c with rfl | rfl | rfl <;> lia
  · rcases le_or_gt S 10 with hle10 | hgt10
    · have hsq2 : 2 ≤ Nat.sqrt S := Nat.le_sqrt.mpr (by nlinarith)
      have hc4 : c ≤ 4 := by
        by_contra hgt
        have h3 : 5 ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left (by lia) 3
        nlinarith
      rcases ha_c with rfl | rfl | rfl <;> rcases hb_c with rfl | rfl | rfl <;> lia
    · have hsq3 : 3 ≤ Nat.sqrt S := Nat.le_sqrt.mpr (by nlinarith)
      rcases ha_c with rfl | rfl | rfl <;> rcases hb_c with rfl | rfl | rfl <;> lia

/-- **Core Zero-Slack Subset Theorem (`∀ S ≥ 1`):**
    On ANY subset `T ⊆ legendreFourthRootCarrier S` with cube-root split `c`, the bipartite split
    `A_mid = (⌊√S⌋, c] ∩ ℙ` and `B_hi = (c, S] ∩ ℙ` recovers `(T.filter Nat.Prime).card` with ZERO slack! -/
theorem legendre_fourthRoot_subset_bipartite_exact {S c : ℕ} {T : Finset ℕ}
    (hS : 1 ≤ S) (hc1 : c ^ 3 ≤ (S + 1) ^ 2 - 1) (hc2 : (S + 1) ^ 2 - 1 < (c + 1) ^ 3)
    (hTsub : T ⊆ legendreFourthRootCarrier S) :
    let A := primeBand (Nat.sqrt S) c
    let B := primeBand c S
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((ownerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((pairFiber T p q).card : ℤ)) =
      ((T.filter Nat.Prime).card : ℤ) := by
  intro A B
  set z := Nat.sqrt S
  set Bmax := (S + 1) ^ 2 - 1
  have hBmax_eq : Bmax = S ^ 2 + 2 * S := by
    have : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
    lia
  have hzcS := legendre_sqrt_le_cbrt_le_self hS hc1 hc2
  obtain ⟨hdisj, hunion⟩ := primeBand_disjoint_and_union hzcS.1 hzcS.2
  have hlt_sq : S < (z + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt S
  have hB_lt_pow4 : Bmax < (z + 1) ^ 4 := by
    have h2 : (S + 1) ^ 2 ≤ ((z + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hlt_sq 2
    have h3 : ((z + 1) ^ 2) ^ 2 = (z + 1) ^ 4 := by ring
    lia
  have hmemT : ∀ n ∈ T, S ^ 2 + 1 ≤ n ∧ n ≤ Bmax ∧ isRough z n := by
    intro n hn
    have h1 : n ∈ (Finset.Icc (S ^ 2 + 1) Bmax).filter (fun m => isRough z m) := hTsub hn
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp h1
    exact ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, hr⟩
  refine carrier_bipartite_prime_eq_of_split hdisj ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn_lo, hn_hi, _⟩ := hmemT n hn
    rw [hunion]
    exact card_prime_divisors_le_three_of_lt_pow4 (by lia) (lt_of_le_of_lt hn_hi hB_lt_pow4)
      (fun p hp => by
        have h := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        exact ⟨h.2, (Finset.mem_Ioc.mp h.1).1⟩)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  · intro n hn
    obtain ⟨hn_lo, hn_hi, hrough⟩ := hmemT n hn
    have hn_ge2 : 2 ≤ n := by nlinarith
    rw [hunion]
    constructor
    · intro hpr
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
      have h1 := Finset.mem_filter.mp hp
      have h2 := Finset.mem_filter.mp h1.1
      have hp_le_S : p ≤ S := (Finset.mem_Ioc.mp h2.1).2
      have hpeq : p = n := (Nat.prime_dvd_prime_iff_eq h2.2 hpr).mp h1.2
      nlinarith
    · intro hcard0
      by_contra hnp
      set q := n.minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by lia)
      have hq_dvd : q ∣ n := Nat.minFac_dvd n
      have hq_sq : q ^ 2 ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by lia) hnp
      have hq_le_S : q ≤ S := by
        by_contra hgt
        have : (S + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by lia) 2
        lia
      have hq_gt_z : z < q := by
        by_contra hle; exact hrough q hq_pr (Nat.le_of_not_gt hle) hq_dvd
      have hq_mem : q ∈ divSet (primeBand z S) n :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt_z, hq_le_S⟩, hq_pr⟩, hq_dvd⟩
      have : 0 < (divSet (primeBand z S) n).card := Finset.card_pos.mpr ⟨q, hq_mem⟩
      lia
  · -- No pure-A multi-divisor composite (a ≥ 2, b = 0)
    intro n hn ⟨ha2, hb0⟩
    obtain ⟨hn_lo, hn_hi, hrough⟩ := hmemT n hn
    rcases le_or_gt S 17 with hle17 | hge18
    · have hA1 := legendre_small_mid_band_card_le_one hS hle17 hc1
      have hsub : (divSet A n).card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ A)
      lia
    · have h2S : 2 * S ≤ c ^ 2 := legendre_two_mul_le_cbrt_sq hge18 hc2
      obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by lia : 1 < (divSet A n).card)
      wlog hlt : p₁ < p₂ generalizing p₁ p₂
      · exact this p₂ hp₂ p₁ hp₁ hne.symm (lt_of_le_of_ne (Nat.le_of_not_gt hlt) hne.symm)
      obtain ⟨hp₁A, hp₁_dvd⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hp₂A, hp₂_dvd⟩ := Finset.mem_filter.mp hp₂
      obtain ⟨hp₁_ioc, hp₁_pr⟩ := Finset.mem_filter.mp hp₁A
      obtain ⟨hp₂_ioc, hp₂_pr⟩ := Finset.mem_filter.mp hp₂A
      obtain ⟨hp₁_gt, hp₁_le⟩ := Finset.mem_Ioc.mp hp₁_ioc
      obtain ⟨hp₂_gt, hp₂_le⟩ := Finset.mem_Ioc.mp hp₂_ioc
      obtain ⟨k, hk⟩ := ((Nat.coprime_primes hp₁_pr hp₂_pr).mpr (ne_of_lt hlt)).mul_dvd_of_dvd_of_dvd hp₁_dvd hp₂_dvd
      have hp₁p₂_le : p₁ * p₂ ≤ S ^ 2 := by
        calc p₁ * p₂ ≤ c * c := Nat.mul_le_mul hp₁_le hp₂_le
        _ ≤ S * S := Nat.mul_le_mul hzcS.2 hzcS.2
        _ = S ^ 2 := by ring
      have hk_ge2 : 2 ≤ k := by by_contra hlt2; nlinarith
      have hp₁p₂_ge : S + 1 ≤ p₁ * p₂ := by
        calc S + 1 ≤ (z + 1) ^ 2 := hlt_sq
        _ = (z + 1) * (z + 1) := by ring
        _ ≤ p₁ * p₂ := Nat.mul_le_mul hp₁_gt hp₂_gt
      have hk_prime : Nat.Prime k := by
        by_contra hknp
        set r := k.minFac
        have hr_pr : r.Prime := Nat.minFac_prime (by lia)
        have hr_dvd_n : r ∣ n := dvd_trans (Nat.minFac_dvd k) ⟨p₁ * p₂, by rw [hk, mul_comm]⟩
        have hr_gt_z : z < r := by
          by_contra hle; exact hrough r hr_pr (Nat.le_of_not_gt hle) hr_dvd_n
        have hr_sq : r ^ 2 ≤ k := by simpa [sq] using Nat.minFac_sq_le_self (by lia) hknp
        have hk_ge : S + 1 ≤ k :=
          le_trans hlt_sq (le_trans (Nat.pow_le_pow_left hr_gt_z 2) hr_sq)
        have : (S + 1) ^ 2 ≤ n := by
          calc (S + 1) ^ 2 = (S + 1) * (S + 1) := by ring
          _ ≤ (p₁ * p₂) * k := Nat.mul_le_mul hp₁p₂_ge hk_ge
          _ = n := hk.symm
        lia
      have hk_le_S : k ≤ S := by
        by_contra hgtS
        have : (S + 1) ^ 2 ≤ n := by
          calc (S + 1) ^ 2 = (S + 1) * (S + 1) := by ring
          _ ≤ (p₁ * p₂) * k := Nat.mul_le_mul hp₁p₂_ge (by lia)
          _ = n := hk.symm
        lia
      have hk_le_c : k ≤ c := by
        by_contra hgtc
        have hk_memB : k ∈ divSet B n :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by lia, hk_le_S⟩, hk_prime⟩,
            ⟨p₁ * p₂, by rw [hk, mul_comm]⟩⟩
        have : 0 < (divSet B n).card := Finset.card_pos.mpr ⟨k, hk_memB⟩
        lia
      have hc1_pos : 1 ≤ c := by nlinarith
      have h1 : n ≤ (c - 1) * c * c := by
        rw [hk]; exact Nat.mul_le_mul (Nat.mul_le_mul (by lia : p₁ ≤ c - 1) hp₂_le) hk_le_c
      have h2 : (c - 1) * c * c + c ^ 2 = c ^ 3 := by
        have : c = (c - 1) + 1 := (Nat.sub_add_cancel hc1_pos).symm
        nlinarith
      lia
  · -- No pure-B multi-divisor composite (a = 0, b ≥ 2)
    intro n hn ⟨ha0, hb2⟩
    obtain ⟨hn_lo, hn_hi, hrough⟩ := hmemT n hn
    obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by lia : 1 < (divSet B n).card)
    obtain ⟨hq₁B, hq₁_dvd⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂B, hq₂_dvd⟩ := Finset.mem_filter.mp hq₂
    obtain ⟨hq₁_ioc, hq₁_pr⟩ := Finset.mem_filter.mp hq₁B
    obtain ⟨hq₂_ioc, hq₂_pr⟩ := Finset.mem_filter.mp hq₂B
    obtain ⟨hq₁_gt, hq₁_le⟩ := Finset.mem_Ioc.mp hq₁_ioc
    obtain ⟨hq₂_gt, hq₂_le⟩ := Finset.mem_Ioc.mp hq₂_ioc
    obtain ⟨k, hk⟩ := ((Nat.coprime_primes hq₁_pr hq₂_pr).mpr hne).mul_dvd_of_dvd_of_dvd hq₁_dvd hq₂_dvd
    have hq₁q₂_le : q₁ * q₂ ≤ S ^ 2 := by
      calc q₁ * q₂ ≤ S * S := Nat.mul_le_mul hq₁_le hq₂_le
      _ = S ^ 2 := by ring
    have hk_ge2 : 2 ≤ k := by by_contra hlt2; nlinarith
    set r := k.minFac
    have hr_pr : r.Prime := Nat.minFac_prime (by lia)
    have hr_dvd_k : r ∣ k := Nat.minFac_dvd k
    have hr_dvd_n : r ∣ n := dvd_trans hr_dvd_k ⟨q₁ * q₂, by rw [hk, mul_comm]⟩
    have hr_gt_z : z < r := by
      by_contra hle; exact hrough r hr_pr (Nat.le_of_not_gt hle) hr_dvd_n
    have hr_gt_c : c < r := by
      by_contra hlec
      have hr_memA : r ∈ divSet A n :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hr_gt_z, Nat.le_of_not_gt hlec⟩, hr_pr⟩,
          hr_dvd_n⟩
      have : 0 < (divSet A n).card := Finset.card_pos.mpr ⟨r, hr_memA⟩
      lia
    have hn_ge : (c + 1) ^ 3 ≤ n := by
      calc (c + 1) ^ 3 = (c + 1) * (c + 1) * (c + 1) := by ring
      _ ≤ q₁ * q₂ * r := Nat.mul_le_mul (Nat.mul_le_mul hq₁_gt hq₂_gt) hr_gt_c
      _ ≤ q₁ * q₂ * k := Nat.mul_le_mul_left (q₁ * q₂) (Nat.le_of_dvd (by lia) hr_dvd_k)
      _ = n := hk.symm
    lia

/-- **EXACT ZERO-SLACK FOURTH-ROOT BIPARTITE LEGENDRE IDENTITY (`∀ S ≥ 1`):** -/
theorem legendre_fourthRoot_bipartite_exact_identity {S c : ℕ}
    (hS : 1 ≤ S) (hc1 : c ^ 3 ≤ (S + 1) ^ 2 - 1) (hc2 : (S + 1) ^ 2 - 1 < (c + 1) ^ 3) :
    let T := legendreFourthRootCarrier S
    let A := primeBand (Nat.sqrt S) c
    let B := primeBand c S
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((ownerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((pairFiber T p q).card : ℤ)) =
      (((Finset.Icc (S ^ 2 + 1) ((S + 1) ^ 2 - 1)).filter Nat.Prime).card : ℤ) := by
  intro T A B
  have heq := legendre_fourthRoot_subset_bipartite_exact hS hc1 hc2 (Finset.Subset.refl T)
  suffices hfilt : T.filter Nat.Prime = (Finset.Icc (S ^ 2 + 1) ((S + 1) ^ 2 - 1)).filter Nat.Prime by
    rw [← hfilt]; exact heq
  ext n
  simp only [T, legendreFourthRootCarrier, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hi, _⟩, hpr⟩; exact ⟨hi, hpr⟩
  · rintro ⟨hi, hpr⟩
    refine ⟨⟨hi, fun p hp hple hdvd => ?_⟩, hpr⟩
    have hpeq : p = n := (Nat.prime_dvd_prime_iff_eq hp hpr).mp hdvd
    have hns : Nat.sqrt S ≤ S := Nat.sqrt_le_self S
    nlinarith

-- ============================================================================
-- Section 3: Unit-Weight Edges (`S ≥ 64`) & 100% Zero-Persistence Edge Turnover
-- ============================================================================

/-- Any bipartite pair `(p, q) ∈ A_mid × B_hi` satisfies `S^7 < (p * q)^6` (`p * q > S^{7/6}`). -/
theorem legendre_bipartite_pair_pow6_gt_S7 {S c p q : ℕ}
    (hc2 : (S + 1) ^ 2 - 1 < (c + 1) ^ 3)
    (hp : Nat.sqrt S < p) (hq : c < q) :
    S ^ 7 < (p * q) ^ 6 := by
  have hB : (S + 1) ^ 2 - 1 = S ^ 2 + 2 * S := by
    have : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
    lia
  have hp2 : S < p ^ 2 :=
    lt_of_lt_of_le (by simpa [sq] using Nat.lt_succ_sqrt S) (Nat.pow_le_pow_left hp 2)
  have hq3 : S ^ 2 < q ^ 3 :=
    lt_of_lt_of_le (by lia : S ^ 2 < (c + 1) ^ 3) (Nat.pow_le_pow_left hq 3)
  have h1 : S ^ 3 < p ^ 6 := by
    have := Nat.pow_lt_pow_left hp2 (show 3 ≠ 0 by norm_num)
    linarith [show (p ^ 2) ^ 3 = p ^ 6 by ring]
  have h2 : S ^ 4 < q ^ 6 := by
    have := Nat.pow_lt_pow_left hq3 (show 2 ≠ 0 by norm_num)
    linarith [show (S ^ 2) ^ 2 = S ^ 4 by ring, show (q ^ 3) ^ 2 = q ^ 6 by ring]
  have hmul : S ^ 3 * S ^ 4 < p ^ 6 * q ^ 6 := Nat.mul_lt_mul'' h1 h2
  linarith [show S ^ 3 * S ^ 4 = S ^ 7 by ring, show p ^ 6 * q ^ 6 = (p * q) ^ 6 by ring]

/-- **Unit-Weight Bipartite Edge Theorem (`S ≥ 64`):** `|S_{pq}(T)| ≤ 1` identically. -/
theorem legendre_bipartite_edge_card_le_one {S c p q : ℕ} {T : Finset ℕ}
    (hS : 64 ≤ S) (hc2 : (S + 1) ^ 2 - 1 < (c + 1) ^ 3)
    (hp_pr : p.Prime) (hq_pr : q.Prime) (hp_gt : Nat.sqrt S < p) (hp_le : p ≤ c) (hq_gt : c < q)
    (hTsub : T ⊆ Finset.Icc (S ^ 2 + 1) ((S + 1) ^ 2 - 1)) :
    (pairFiber T p q).card ≤ 1 := by
  have h7 := legendre_bipartite_pair_pow6_gt_S7 hc2 hp_gt hq_gt
  have h2S_lt : 2 * S < p * q := by
    by_contra hle
    have h1 : (p * q) ^ 6 ≤ (2 * S) ^ 6 := Nat.pow_le_pow_left (Nat.le_of_not_gt hle) 6
    have h2 : (2 * S) ^ 6 = 64 * S ^ 6 := by ring
    have h3 : 64 * S ^ 6 ≤ S ^ 7 := by
      have := Nat.mul_le_mul_right (S ^ 6) hS
      linarith [show S * S ^ 6 = S ^ 7 by ring]
    lia
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr (by lia)
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨haT, hpa, hqa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbT, hpb, hqb⟩ := Finset.mem_filter.mp hb
  obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Icc.mp (hTsub haT)
  obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Icc.mp (hTsub hbT)
  have hda : p * q ∣ a := hcop.mul_dvd_of_dvd_of_dvd hpa hqa
  have hdb : p * q ∣ b := hcop.mul_dvd_of_dvd_of_dvd hpb hqb
  have hB : (S + 1) ^ 2 - 1 = S ^ 2 + 2 * S := by
    have : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
    lia
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hle : p * q ≤ b - a := Nat.le_of_dvd (by lia) (Nat.dvd_sub hdb hda)
    lia
  · have hle : p * q ≤ a - b := Nat.le_of_dvd (by lia) (Nat.dvd_sub hda hdb)
    lia

/-- **100% Zero-Persistence Consecutive-Shell Bipartite Edge Turnover (`NSC-8`):** -/
theorem legendre_bipartite_edge_zero_persistence {S p q a b : ℕ}
    (hp_pr : p.Prime) (hq_pr : q.Prime) (hne : p ≠ q)
    (hgt : 4 * S + 4 < p * q)
    (ha_lo : S ^ 2 < a) (ha_hi : a < (S + 1) ^ 2)
    (hb_lo : (S + 1) ^ 2 < b) (hb_hi : b < (S + 2) ^ 2)
    (hpa : p ∣ a) (hqa : q ∣ a) (hpb : p ∣ b) (hqb : q ∣ b) :
    False := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hne
  have hda : p * q ∣ a := hcop.mul_dvd_of_dvd_of_dvd hpa hqa
  have hdb : p * q ∣ b := hcop.mul_dvd_of_dvd_of_dvd hpb hqb
  have hab : a < b := lt_trans ha_hi hb_lo
  have hle : p * q ≤ b - a := Nat.le_of_dvd (by lia) (Nat.dvd_sub hdb hda)
  have hdiff : b - a < 4 * S + 4 := by
    have : (S + 2) ^ 2 = S ^ 2 + 4 * S + 4 := by ring
    lia
  lia

/-- Unconditional threshold `S ≥ 4103` guarantees `4 * S + 4 < p * q` for EVERY `(p, q) ∈ A_mid × B_hi`. -/
theorem legendre_bipartite_four_S_add_four_lt_pq {S c p q : ℕ}
    (hS : 4103 ≤ S) (hc2 : (S + 1) ^ 2 - 1 < (c + 1) ^ 3)
    (hp : Nat.sqrt S < p) (hq : c < q) :
    4 * S + 4 < p * q := by
  have h7 := legendre_bipartite_pair_pow6_gt_S7 hc2 hp hq
  by_contra hle
  have h1 : (p * q) ^ 6 ≤ (4 * S + 4) ^ 6 := Nat.pow_le_pow_left (Nat.le_of_not_gt hle) 6
  have hexp : (4 * S + 4) ^ 6 =
      4096 * S ^ 6 + 24576 * S ^ 5 + 61440 * S ^ 4 + 81920 * S ^ 3 +
        61440 * S ^ 2 + 24576 * S + 4096 := by ring
  have hS5 : 24576 * S ^ 5 ≤ 6 * S ^ 6 := by nlinarith [pow_nonneg (Nat.zero_le S) 5]
  have htail : 61440 * S ^ 4 + 81920 * S ^ 3 + 61440 * S ^ 2 + 24576 * S + 4096 ≤ S ^ 6 := by
    have ha : 61440 * S ^ 4 ≤ 16 * S ^ 5 := by nlinarith [pow_nonneg (Nat.zero_le S) 4]
    have hb : 81920 * S ^ 3 ≤ 20 * S ^ 4 := by nlinarith [pow_nonneg (Nat.zero_le S) 3]
    have hc : 61440 * S ^ 2 ≤ 16 * S ^ 3 := by nlinarith [pow_nonneg (Nat.zero_le S) 2]
    have hd : 24576 * S + 4096 ≤ 7 * S ^ 2 := by nlinarith
    have he : 16 * S ^ 5 + 20 * S ^ 4 + 16 * S ^ 3 + 7 * S ^ 2 ≤ S ^ 6 := by
      nlinarith [pow_nonneg (Nat.zero_le S) 2, pow_nonneg (Nat.zero_le S) 3,
                 pow_nonneg (Nat.zero_le S) 4, pow_nonneg (Nat.zero_le S) 5]
    lia
  have htop : 4103 * S ^ 6 ≤ S ^ 7 := by
    have := Nat.mul_le_mul_right (S ^ 6) hS
    linarith [show S * S ^ 6 = S ^ 7 by ring]
  lia

-- ============================================================================
-- Section 4: Exact Pure-`ℤ` Period-`p` Quadratic Sawtooth Law (`NSC-9`)
-- ============================================================================

/-- **Exact Pure-`ℤ` Period-`p` Quadratic Sawtooth Identity:**
    `p * A_p(S) = 2 * S + (S^2 % p) - (((S+1)^2 - 1) % p)` identically. -/
theorem legendre_quadratic_sawtooth_identity (p S : ℕ) :
    (p : ℤ) * ((((S + 1) ^ 2 - 1) / p : ℕ) - (S ^ 2 / p : ℕ)) =
      (2 * S : ℤ) + ((S ^ 2 % p : ℕ) : ℤ) - ((((S + 1) ^ 2 - 1) % p : ℕ) : ℤ) := by
  have h1 : p * (S ^ 2 / p) + S ^ 2 % p = S ^ 2 := Nat.div_add_mod (S ^ 2) p
  have h2 : p * (((S + 1) ^ 2 - 1) / p) + ((S + 1) ^ 2 - 1) % p = S ^ 2 + 2 * S := by
    have hB : (S + 1) ^ 2 - 1 = S ^ 2 + 2 * S := by
      have : (S + 1) ^ 2 = S ^ 2 + 2 * S + 1 := by ring
      lia
    exact hB ▸ Nat.div_add_mod ((S + 1) ^ 2 - 1) p
  have hz1 : (p : ℤ) * ((S ^ 2 / p : ℕ) : ℤ) + ((S ^ 2 % p : ℕ) : ℤ) = (S ^ 2 : ℕ) := by
    exact_mod_cast h1
  have hz2 : (p : ℤ) * ((((S + 1) ^ 2 - 1) / p : ℕ) : ℤ) + ((((S + 1) ^ 2 - 1) % p : ℕ) : ℤ) =
      (S ^ 2 : ℕ) + (2 * S : ℤ) := by
    have : (p : ℤ) * ((((S + 1) ^ 2 - 1) / p : ℕ) : ℤ) + ((((S + 1) ^ 2 - 1) % p : ℕ) : ℤ) =
        ((S ^ 2 + 2 * S : ℕ) : ℤ) := by exact_mod_cast h2
    rw [this, Nat.cast_add, Nat.cast_mul]; norm_num
  linarith

/-- **Zero-Mean Period-`p` Quadratic Sawtooth Cycle Theorem (for every prime `p`):** -/
theorem legendre_quadratic_sawtooth_cycle_sum_zero {p : ℕ} (hp : p.Prime) :
    ∑ S ∈ Finset.range p,
      (((S ^ 2 % p : ℕ) : ℤ) - ((((S + 1) ^ 2 - 1) % p : ℕ) : ℤ)) = 0 := by
  have hp_pos : 0 < p := hp.pos
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hmodp : p ^ 2 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by norm_num))
  have hshift : ∑ S ∈ Finset.range p, (((S + 1) ^ 2 % p : ℕ) : ℤ) =
      ∑ S ∈ Finset.range p, ((S ^ 2 % p : ℕ) : ℤ) := by
    have hsplit1 := Finset.sum_range_succ (fun S => (((S + 1) ^ 2 % p : ℕ) : ℤ)) (p - 1)
    have hsplit2 := Finset.sum_range_succ' (fun S => ((S ^ 2 % p : ℕ) : ℤ)) (p - 1)
    rw [hp1] at hsplit1 hsplit2
    rw [hsplit1, hsplit2]
    simp [hmodp]
  have hterm : ∑ S ∈ Finset.range p, ((((S + 1) ^ 2 - 1) % p : ℕ) : ℤ) =
      ∑ S ∈ Finset.range p, (((S + 1) ^ 2 % p : ℕ) : ℤ) := by
    have hL := Finset.sum_range_succ (fun S => ((((S + 1) ^ 2 - 1) % p : ℕ) : ℤ)) (p - 1)
    have hR := Finset.sum_range_succ (fun S => (((S + 1) ^ 2 % p : ℕ) : ℤ)) (p - 1)
    rw [hp1] at hL hR
    rw [hL, hR]
    have hlast_L : (p ^ 2 - 1) % p = p - 1 := by
      have hrew : p ^ 2 - 1 = p * (p - 1) + (p - 1) := by
        have hmul : p * (p - 1) + p = p * p := by
          calc p * (p - 1) + p = p * ((p - 1) + 1) := by ring
          _ = p * p := by rw [hp1]
        have : p ^ 2 = p * p := sq p
        lia
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hp_pos Nat.zero_lt_one)]
    have hbody : ∑ S ∈ Finset.range (p - 1), ((((S + 1) ^ 2 - 1) % p : ℕ) : ℤ) =
        ∑ S ∈ Finset.range (p - 1), ((((S + 1) ^ 2 % p : ℕ) : ℤ) - 1) := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSlt : S < p - 1 := Finset.mem_range.mp hS
      have hndvd : ¬ p ∣ (S + 1) ^ 2 := fun hd => by
        have := Nat.le_of_dvd (Nat.succ_pos S) (hp.dvd_of_dvd_pow hd); lia
      have hmod_pos : 1 ≤ (S + 1) ^ 2 % p := by
        cases h : (S + 1) ^ 2 % p with
        | zero => exact False.elim (hndvd (Nat.dvd_of_mod_eq_zero h))
        | succ r => exact Nat.succ_le_succ (Nat.zero_le r)
      have hdiv := Nat.div_add_mod ((S + 1) ^ 2) p
      have hrew : (S + 1) ^ 2 - 1 = p * ((S + 1) ^ 2 / p) + ((S + 1) ^ 2 % p - 1) := by lia
      have hltp : (S + 1) ^ 2 % p - 1 < p := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hp_pos)
      rw [show ((S + 1) ^ 2 - 1) % p = (S + 1) ^ 2 % p - 1 by
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hltp]]
      exact Nat.cast_sub hmod_pos
    rw [hbody, hlast_L, hmodp, Finset.sum_sub_distrib]
    simp
  rw [Finset.sum_sub_distrib, hterm, hshift, sub_self]

-- ============================================================================
-- Section 5: 3D Cubic-Shell `(C^3, (C+1)^3)` Exact Near-Diagonal Identity (`NSC-12`)
-- ============================================================================

/-- Fourth-root rough carrier on the 3D cubic shell `(C^3, (C+1)^3)`. -/
noncomputable def cubicShellRoughCarrier (C z : ℕ) : Finset ℕ :=
  (Finset.Icc (C ^ 3 + 1) ((C + 1) ^ 3 - 1)).filter (fun n => isRough z n)

/-- **3D Cubic-Shell Exact Near-Diagonal Semiprime Identity (`NSC-12`, `0` 3-Factor Slack, `C ≥ 2`):** -/
theorem cubic_shell_fourthRoot_bipartite_exact_identity {C z : ℕ}
    (hC : 2 ≤ C) (hz_le : z ≤ C) (hz4 : (C + 1) ^ 3 - 1 < (z + 1) ^ 4) :
    let Bmax := (C + 1) ^ 3 - 1
    let T := cubicShellRoughCarrier C z
    let A := primeBand z C
    let B := primeBand C (Nat.sqrt Bmax)
    ((T.filter Nat.Prime).card : ℤ) =
      (T.card : ℤ) - (∑ p ∈ A ∪ B, ((ownerFiber T p).card : ℤ)) +
        (∑ p ∈ A, ∑ q ∈ B, ((pairFiber T p q).card : ℤ)) +
        ((T.filter (fun n => (divSet A n).card = 0 ∧ (divSet B n).card = 2)).card : ℤ) := by
  intro Bmax T A B
  have hBmax_eq : Bmax = C ^ 3 + 3 * C ^ 2 + 3 * C := by
    have : (C + 1) ^ 3 = C ^ 3 + 3 * C ^ 2 + 3 * C + 1 := by ring
    dsimp [Bmax]; lia
  have hC_le_sq : C ≤ Nat.sqrt Bmax := Nat.le_sqrt.mpr (by nlinarith)
  obtain ⟨hdisj, hunion⟩ := primeBand_disjoint_and_union hz_le hC_le_sq
  have hmemT : ∀ n ∈ T, C ^ 3 + 1 ≤ n ∧ n ≤ Bmax ∧ isRough z n := by
    intro n hn
    have h1 : n ∈ (Finset.Icc (C ^ 3 + 1) Bmax).filter (fun m => isRough z m) := hn
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp h1
    exact ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, hr⟩
  have hprime : ∀ n ∈ T, Nat.Prime n ↔ (divSet (A ∪ B) n).card = 0 := by
    intro n hn
    obtain ⟨hn_lo, hn_hi, hrough⟩ := hmemT n hn
    have hn_ge2 : 2 ≤ n := by nlinarith
    rw [hunion]
    constructor
    · intro hpr
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
      have hf1 := Finset.mem_filter.mp hp
      have hf2 := Finset.mem_filter.mp hf1.1
      have hsq : p * p ≤ Bmax := Nat.le_sqrt.mp (Finset.mem_Ioc.mp hf2.1).2
      have hpeq : p = n := (Nat.prime_dvd_prime_iff_eq hf2.2 hpr).mp hf1.2
      have : n * n ≤ Bmax := hpeq ▸ hsq
      have hn2 : (C ^ 3 + 1) * (C ^ 3 + 1) ≤ n * n := Nat.mul_le_mul hn_lo hn_lo
      have hC2 : C ^ 2 ≤ C ^ 3 := by nlinarith
      have hC6 : C ^ 3 + 3 * C ^ 2 + 3 * C < (C ^ 3 + 1) * (C ^ 3 + 1) := by nlinarith
      lia
    · intro hcard0
      by_contra hnp
      set q := n.minFac
      have hq_pr : q.Prime := Nat.minFac_prime (by lia)
      have hq_dvd : q ∣ n := Nat.minFac_dvd n
      have hq_le : q ≤ Nat.sqrt Bmax :=
        Nat.le_sqrt.mpr (le_trans (by simpa [sq] using Nat.minFac_sq_le_self (by lia) hnp) hn_hi)
      have hq_gt : z < q := by
        by_contra hle; exact hrough q hq_pr (Nat.le_of_not_gt hle) hq_dvd
      have hmem : q ∈ divSet (primeBand z (Nat.sqrt Bmax)) n :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩, hq_pr⟩, hq_dvd⟩
      have : 0 < (divSet (primeBand z (Nat.sqrt Bmax)) n).card := Finset.card_pos.mpr ⟨q, hmem⟩
      lia
  rw [bipartite_expr_eq_pointwise_sum, prime_card_eq_zero_divSet_sum hprime]
  have hcardDiag : ((T.filter (fun n => (divSet A n).card = 0 ∧ (divSet B n).card = 2)).card : ℤ) =
      ∑ n ∈ T, (if (divSet A n).card = 0 ∧ (divSet B n).card = 2 then (1 : ℤ) else 0) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [hcardDiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hn_lo, hn_hi, hrough⟩ := hmemT n hn
  have hdepth : (divSet (A ∪ B) n).card ≤ 3 := by
    rw [hunion]
    exact card_prime_divisors_le_three_of_lt_pow4 (by lia) (lt_of_le_of_lt hn_hi hz4)
      (fun p hp => by
        have h := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        exact ⟨h.2, (Finset.mem_Ioc.mp h.1).1⟩)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hd := divSet_union_card hdisj n
  have hab_le3 : (divSet A n).card + (divSet B n).card ≤ 3 := hd ▸ hdepth
  have hno_B3 : ¬ ((divSet B n).card = 3) := by
    intro hb3
    have hle_n : (∏ q ∈ divSet B n, q) ≤ n := Nat.le_of_dvd (by lia)
      (prod_primes_dvd_of_forall_dvd
        (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)
        (fun q hq => (Finset.mem_filter.mp hq).2))
    have hpow : (C + 1) ^ 3 ≤ ∏ q ∈ divSet B n, q := by
      calc (C + 1) ^ 3 = ∏ _q ∈ divSet B n, (C + 1) := by simp [hb3]
      _ ≤ ∏ q ∈ divSet B n, q := Finset.prod_le_prod fun q hq =>
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
    lia
  have hno_pureA : ¬ (2 ≤ (divSet A n).card ∧ (divSet B n).card = 0) := by
    rintro ⟨ha2, hb0⟩
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by lia : 1 < (divSet A n).card)
    obtain ⟨hp₁A, hp₁_dvd⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂A, hp₂_dvd⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hp₁_ioc, hp₁_pr⟩ := Finset.mem_filter.mp hp₁A
    obtain ⟨hp₂_ioc, hp₂_pr⟩ := Finset.mem_filter.mp hp₂A
    obtain ⟨hp₁_gt, hp₁_le⟩ := Finset.mem_Ioc.mp hp₁_ioc
    obtain ⟨hp₂_gt, hp₂_le⟩ := Finset.mem_Ioc.mp hp₂_ioc
    obtain ⟨k, hk⟩ := ((Nat.coprime_primes hp₁_pr hp₂_pr).mpr hne).mul_dvd_of_dvd_of_dvd hp₁_dvd hp₂_dvd
    have hp₁p₂_le : p₁ * p₂ ≤ C ^ 2 := by
      calc p₁ * p₂ ≤ C * C := Nat.mul_le_mul hp₁_le hp₂_le
      _ = C ^ 2 := by ring
    have hk_gt_C : C < k := by
      by_contra hlek
      have : n ≤ C ^ 3 := by
        rw [hk]; calc p₁ * p₂ * k ≤ C ^ 2 * C := Nat.mul_le_mul hp₁p₂_le (Nat.le_of_not_gt hlek)
        _ = C ^ 3 := by ring
      lia
    have hsq_lt : Nat.sqrt Bmax < p₁ * p₂ := by
      have hpz : (z + 1) ^ 2 ≤ p₁ * p₂ := by
        calc (z + 1) ^ 2 = (z + 1) * (z + 1) := by ring
        _ ≤ p₁ * p₂ := Nat.mul_le_mul hp₁_gt hp₂_gt
      have h1 : Bmax < (p₁ * p₂) ^ 2 := by
        have hpow := Nat.pow_le_pow_left hpz 2
        have : ((z + 1) ^ 2) ^ 2 = (z + 1) ^ 4 := by ring
        lia
      by_contra hle
      have h2 : (p₁ * p₂) ^ 2 ≤ Bmax := by simpa [sq] using Nat.le_sqrt.mp (Nat.le_of_not_gt hle)
      lia
    have hk_le_sq : k ≤ Nat.sqrt Bmax := by
      by_contra hgt
      have h1 : (Nat.sqrt Bmax + 1) ^ 2 ≤ n := by
        rw [hk]
        calc (Nat.sqrt Bmax + 1) ^ 2 = (Nat.sqrt Bmax + 1) * (Nat.sqrt Bmax + 1) := by ring
        _ ≤ (p₁ * p₂) * k := Nat.mul_le_mul hsq_lt (by lia)
      have h2 : Bmax < (Nat.sqrt Bmax + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt Bmax
      lia
    have hk_prime : Nat.Prime k := by
      by_contra hknp
      set r := k.minFac
      have hr_pr : r.Prime := Nat.minFac_prime (by lia)
      have hr_dvd_n : r ∣ n := dvd_trans (Nat.minFac_dvd k) ⟨p₁ * p₂, by rw [hk, mul_comm]⟩
      have hr_gt_z : z < r := by
        by_contra hle; exact hrough r hr_pr (Nat.le_of_not_gt hle) hr_dvd_n
      have hr_sq : r ^ 2 ≤ k := by simpa [sq] using Nat.minFac_sq_le_self (by lia) hknp
      have : (z + 1) ^ 4 ≤ n := by
        rw [hk]
        calc (z + 1) ^ 4 = ((z + 1) * (z + 1)) * (z + 1) ^ 2 := by ring
        _ ≤ (p₁ * p₂) * r ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hp₁_gt hp₂_gt) (Nat.pow_le_pow_left hr_gt_z 2)
        _ ≤ (p₁ * p₂) * k := Nat.mul_le_mul_left _ hr_sq
      lia
    have hk_memB : k ∈ divSet B n :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk_gt_C, hk_le_sq⟩, hk_prime⟩,
        ⟨p₁ * p₂, by rw [hk, mul_comm]⟩⟩
    have : 0 < (divSet B n).card := Finset.card_pos.mpr ⟨k, hk_memB⟩
    lia
  set a := (divSet A n).card
  set b := (divSet B n).card
  have ha3 : a ≤ 3 := by lia
  have hb3 : b ≤ 3 := by lia
  rw [hd]
  interval_cases a <;> interval_cases b <;> simp_all

-- ============================================================================
-- Section 6: Reflected Square-Shell Goldbach Exact Bipartite Bridge (`#128`)
-- ============================================================================

/-- **Reflected Square-Shell Goldbach Exact Bipartite Witness Theorem:** -/
theorem hasGoldbachPair_of_reflected_fourthRoot_bipartite_margin {E S c : ℕ}
    (hS : 1 ≤ S) (hc1 : c ^ 3 ≤ (S + 1) ^ 2 - 1) (hc2 : (S + 1) ^ 2 - 1 < (c + 1) ^ 3)
    (hmargin :
      let T_E := (legendreFourthRootCarrier S).filter (fun n => n < E ∧ Nat.Prime (E - n))
      let A := primeBand (Nat.sqrt S) c
      let B := primeBand c S
      (∑ p ∈ A ∪ B, ((ownerFiber T_E p).card : ℤ)) <
        (T_E.card : ℤ) + (∑ p ∈ A, ∑ q ∈ B, ((pairFiber T_E p q).card : ℤ))) :
    HasGoldbachPair E := by
  set T_E := (legendreFourthRootCarrier S).filter (fun n => n < E ∧ Nat.Prime (E - n))
  have hsub : T_E ⊆ legendreFourthRootCarrier S :=
    Finset.filter_subset (fun n => n < E ∧ Nat.Prime (E - n)) (legendreFourthRootCarrier S)
  have heq := legendre_fourthRoot_subset_bipartite_exact hS hc1 hc2 hsub
  have hpos : (0 : ℤ) < ((T_E.filter Nat.Prime).card : ℤ) := by linarith
  have hcard_pos : 0 < (T_E.filter Nat.Prime).card := by exact_mod_cast hpos
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hcard_pos
  obtain ⟨huT, hu_pr⟩ := Finset.mem_filter.mp hu
  obtain ⟨_, hu_lt, hcomp_pr⟩ := Finset.mem_filter.mp huT
  have hsum : (E - u) + u = E := Nat.sub_add_cancel (le_of_lt hu_lt)
  rcases le_or_gt (E - u) u with hle | hgt
  · refine ⟨E - u, hcomp_pr.two_le, ?_, hcomp_pr, ?_⟩
    · lia
    · have : E - (E - u) = u := by lia
      rw [this]; exact hu_pr
  · exact ⟨u, hu_pr.two_le, by lia, hu_pr, hcomp_pr⟩

#print axioms pointwise_bipartite_lower_and_exact_iff
#print axioms carrier_bipartite_prime_lower_bound
#print axioms carrier_bipartite_prime_eq_of_split
#print axioms legendre_fourthRoot_subset_bipartite_exact
#print axioms legendre_fourthRoot_bipartite_exact_identity
#print axioms legendre_bipartite_edge_card_le_one
#print axioms legendre_bipartite_edge_zero_persistence
#print axioms legendre_bipartite_four_S_add_four_lt_pq
#print axioms legendre_quadratic_sawtooth_identity
#print axioms legendre_quadratic_sawtooth_cycle_sum_zero
#print axioms cubic_shell_fourthRoot_bipartite_exact_identity
#print axioms hasGoldbachPair_of_reflected_fourthRoot_bipartite_margin

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
