module

public import LegendreClosure.LegendreSingleSquareShellCapstone
public import Goldbach.Research.PairedContinuation.Batch24LegendreTriprimeCeilingAndZeroLossRigidity
public import Goldbach.Research.PairedContinuation.Batch20BucketReserveW10AntiShieldAndLegendreH1
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3

open scoped BigOperators
open ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone
  (LegendreConjectureTarget LegendreThreeBandMarginAbove
   legendre_conjecture_of_threeBandMargin legendre_finite_prefix_verified)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch20BucketReserveW10AntiShieldAndLegendreH1
  (legendre_h1_secondMoment_interval_supportIdentity_and_gateG6_transfer)

@[expose] public section

/-!
# Fourth-Root Shadow Floor (`m = -2`), `G2.40` Regime-3 Pair-Cofactor Primality & `G2.53` `κ_+` Decoupling

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: `module` line 1, `public import` only,
zero continuous/analytic imports):
1. Self-contained fourth-root carrier `fourthRootCarrier S`, Square-Cutoff `k(n) ≤ 3`, prime
   characterization `divCount = 0 ↔ Nat.Prime`, exact double-counting for `shadowS1` &
   `shadowEPairs`, and the pure-`ℤ` `m = -2` triple-annihilating quadratic shadow floor.
2. All-`S` `G2.40` Regime-3 pair-cofactor primality theorem on `fourthRootCarrier S`.
3. Pure-`ℚ` `G2.53` active-support `κ_+` decoupling (`LEG-GUARD-03/04` immune) specialized to
   Regime-3 pair cofactors, plus `#128` Gate `G6` transfer to `LegendreConjectureTarget`.
-/

-- ============================================================================
-- SECTION 1: FOURTH-ROOT CARRIER, `k(n) ≤ 3` & DOUBLE-COUNTING
-- ============================================================================

/-- `z`-roughness predicate: no prime `p ≤ z` divides `n`. -/
def isRoughZ (z n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ≤ z → ¬ (p ∣ n)

instance instDecidableIsRoughZ (z n : ℕ) : Decidable (isRoughZ z n) :=
  decidable_of_iff (∀ p : ℕ, Nat.Prime p → p ≤ z → ¬ (p ∣ n)) Iff.rfl

/-- Fourth-root rough carrier `T_{z4}` on `(S^2, (S + 1)^2)`. -/
def fourthRootCarrier (S : ℕ) : Finset ℕ :=
  (Finset.Icc (S * S + 1) ((S + 1) * (S + 1) - 1)).filter (fun n => isRoughZ (Nat.sqrt S) n)

/-- Square-cutoff active prime band `(⌊√S⌋, S] ∩ ℙ`. -/
def sqCutoffPrimeBand (S : ℕ) : Finset ℕ := (Finset.Ioc (Nat.sqrt S) S).filter Nat.Prime

/-- Divisor subset of a prime bank `P` dividing `n`. -/
def divSetSq (P : Finset ℕ) (n : ℕ) : Finset ℕ := P.filter (fun p => p ∣ n)

/-- Number of distinct prime divisors of `n` inside bank `P`. -/
def divCount (P : Finset ℕ) (n : ℕ) : ℕ := (divSetSq P n).card

/-- First shadow sum `S_1(T, P) = ∑_{p ∈ P} |{n ∈ T : p ∣ n}|`. -/
def shadowS1 (T P : Finset ℕ) : ℕ := ∑ p ∈ P, (T.filter (fun n => p ∣ n)).card

/-- Second pair-intersection shadow sum `E_pairs(T, P) = ∑_{p < q ∈ P} |{n ∈ T : p ∣ n ∧ q ∣ n}|`. -/
def shadowEPairs (T P : Finset ℕ) : ℕ :=
  ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), (T.filter (fun n => p ∣ n ∧ q ∣ n)).card

private theorem prod_primes_dvd_of_forall_dvd {s : Finset ℕ} {n : ℕ}
    (hpr : ∀ p ∈ s, Nat.Prime p) (hdvd : ∀ p ∈ s, p ∣ n) : (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hpr_a := hpr a (Finset.mem_insert_self a t)
    have hpr_t : ∀ p ∈ t, Nat.Prime p := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes hpr_a (hpr_t p hp)).mpr (fun heq => ha (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a t))
      (ih hpr_t (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private theorem pow_card_le_prod {s : Finset ℕ} {b : ℕ} (hb : ∀ p ∈ s, b ≤ p) :
    b ^ s.card ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
    exact Nat.mul_le_mul (hb a (Finset.mem_insert_self a t))
      (ih fun p hp => hb p (Finset.mem_insert_of_mem hp))

/-- **Square-Cutoff Depth Bound `k(n) ≤ 3`:** for `S ≥ 1` and `n ∈ fourthRootCarrier S`,
    at most `3` primes in `(⌊√S⌋, S]` divide `n`. -/
theorem divCount_sqCutoffPrimeBand_le_three {S n : ℕ} (hS : 1 ≤ S)
    (hn : n ∈ fourthRootCarrier S) : divCount (sqCutoffPrimeBand S) n ≤ 3 := by
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
  have hn_pos : 0 < n := by nlinarith
  have hsub : (S + 1) * (S + 1) - 1 + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  have hn_lt_S1 : n < (S + 1) * (S + 1) := by linarith
  have hS1_le : S + 1 ≤ (Nat.sqrt S + 1) * (Nat.sqrt S + 1) := Nat.lt_succ_sqrt S
  have hn_lt_pow4 : n < (Nat.sqrt S + 1) ^ 4 := by
    have hmul := Nat.mul_le_mul hS1_le hS1_le
    have hpow : ((Nat.sqrt S + 1) * (Nat.sqrt S + 1)) *
        ((Nat.sqrt S + 1) * (Nat.sqrt S + 1)) = (Nat.sqrt S + 1) ^ 4 := by ring
    linarith
  by_contra hgt
  have hge4 : 4 ≤ (divSetSq (sqCutoffPrimeBand S) n).card := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  have hprod_le : ∏ p ∈ divSetSq (sqCutoffPrimeBand S) n, p ≤ n :=
    Nat.le_of_dvd hn_pos (prod_primes_dvd_of_forall_dvd
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
      (fun p hp => (Finset.mem_filter.mp hp).2))
  have hpow_le := pow_card_le_prod (s := divSetSq (sqCutoffPrimeBand S) n) (b := Nat.sqrt S + 1)
    fun p hp => Nat.succ_le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have hpow4 : (Nat.sqrt S + 1) ^ 4 ≤ (Nat.sqrt S + 1) ^ (divSetSq (sqCutoffPrimeBand S) n).card :=
    Nat.pow_le_pow_right (Nat.succ_pos (Nat.sqrt S)) hge4
  linarith

/-- **Prime Characterization on `fourthRootCarrier S` (`S ≥ 1`):**
    `divCount (sqCutoffPrimeBand S) n = 0 ↔ Nat.Prime n`. -/
theorem divCount_sqCutoffPrimeBand_eq_zero_iff_prime {S n : ℕ} (hS : 1 ≤ S)
    (hn : n ∈ fourthRootCarrier S) : divCount (sqCutoffPrimeBand S) n = 0 ↔ Nat.Prime n := by
  obtain ⟨hn_Icc, hn_rough⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_Icc
  have hn2 : 2 ≤ n := by nlinarith
  have hsub : (S + 1) * (S + 1) - 1 + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  have hn_lt : n < (S + 1) * (S + 1) := by linarith
  constructor
  · intro hzero
    have hempty : divSetSq (sqCutoffPrimeBand S) n = ∅ := Finset.card_eq_zero.mp hzero
    by_contra hcomp
    have hsq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hcomp
    have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_gt : Nat.sqrt S < n.minFac :=
      Nat.lt_of_not_ge fun hle => hn_rough n.minFac hm_pr hle hm_dvd
    have hm_le : n.minFac ≤ S := by
      by_contra hgt
      have hge : S + 1 ≤ n.minFac := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hmul : (S + 1) * (S + 1) ≤ n.minFac * n.minFac := Nat.mul_le_mul hge hge
      linarith
    have hmem : n.minFac ∈ divSetSq (sqCutoffPrimeBand S) n :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_gt, hm_le⟩, hm_pr⟩, hm_dvd⟩
    rw [hempty] at hmem; exact Finset.notMem_empty n.minFac hmem
  · intro hpr
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
    obtain ⟨hp_band, hpdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_ioc, hp_pr⟩ := Finset.mem_filter.mp hp_band
    have hpeq : p = n := (Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp hpdvd
    have hS_le_S2 : S ≤ S * S := by nlinarith
    linarith [(Finset.mem_Ioc.mp hp_ioc).2]

/-- **Exact First-Shadow Double-Counting:** `shadowS1 T P = ∑ n ∈ T, divCount P n`. -/
theorem shadowS1_eq_sum_divCount (T P : Finset ℕ) : shadowS1 T P = ∑ n ∈ T, divCount P n := by
  simp only [shadowS1, divCount, divSetSq, Finset.card_filter]; exact Finset.sum_comm

private theorem two_mul_sum_lt_card_eq (D : Finset ℕ) :
    2 * (∑ p ∈ D, (D.filter (fun q => p < q)).card) = D.card * (D.card - 1) := by
  have hswap : ∑ p ∈ D, (D.filter (fun q => p < q)).card =
      ∑ p ∈ D, (D.filter (fun q => q < p)).card := by
    calc ∑ p ∈ D, (D.filter (fun q => p < q)).card
        = ∑ p ∈ D, ∑ q ∈ D, (if p < q then 1 else 0) :=
          Finset.sum_congr rfl fun p _ => Finset.card_filter _ _
      _ = ∑ q ∈ D, ∑ p ∈ D, (if p < q then 1 else 0) := Finset.sum_comm
      _ = ∑ q ∈ D, (D.filter (fun p => p < q)).card :=
          Finset.sum_congr rfl fun q _ => (Finset.card_filter _ _).symm
  have hpt : ∀ p ∈ D,
      (D.filter (fun q => p < q)).card + (D.filter (fun q => q < p)).card = D.card - 1 := by
    intro p hp
    have hdisj : Disjoint (D.filter (fun q => p < q)) (D.filter (fun q => q < p)) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    have hunion : D.filter (fun q => p < q) ∪ D.filter (fun q => q < p) = D.erase p := by
      ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro (⟨hqD, hpq⟩ | ⟨hqD, hqp⟩)
        · exact ⟨ne_of_gt hpq, hqD⟩
        · exact ⟨ne_of_lt hqp, hqD⟩
      · rintro ⟨hne, hqD⟩
        rcases lt_trichotomy p q with hpq | heq | hqp
        · exact Or.inl ⟨hqD, hpq⟩
        · exact absurd heq.symm hne
        · exact Or.inr ⟨hqD, hqp⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hp]
  have h2mul : ∀ x : ℕ, 2 * x = x + x := fun x => by ring
  calc 2 * (∑ p ∈ D, (D.filter (fun q => p < q)).card)
      = (∑ p ∈ D, (D.filter (fun q => p < q)).card) +
        (∑ p ∈ D, (D.filter (fun q => q < p)).card) := by rw [h2mul, ← hswap]
    _ = ∑ p ∈ D, ((D.filter (fun q => p < q)).card + (D.filter (fun q => q < p)).card) :=
        Finset.sum_add_distrib.symm
    _ = ∑ _p ∈ D, (D.card - 1) := Finset.sum_congr rfl hpt
    _ = D.card * (D.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- **Exact Pair-Shadow Double-Counting:**
    `shadowEPairs T P = ∑ n ∈ T, (divCount P n * (divCount P n - 1)) / 2`. -/
theorem shadowEPairs_eq_sum_choose2 (T P : Finset ℕ) :
    shadowEPairs T P = ∑ n ∈ T, (divCount P n * (divCount P n - 1)) / 2 := by
  have hswap1 : shadowEPairs T P =
      ∑ n ∈ T, ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), (if p ∣ n ∧ q ∣ n then 1 else 0) := by
    unfold shadowEPairs
    calc ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), (T.filter (fun n => p ∣ n ∧ q ∣ n)).card
        = ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), ∑ n ∈ T, (if p ∣ n ∧ q ∣ n then 1 else 0) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.card_filter _ _
      _ = ∑ p ∈ P, ∑ n ∈ T, ∑ q ∈ P.filter (fun q => p < q), (if p ∣ n ∧ q ∣ n then 1 else 0) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ n ∈ T, ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), (if p ∣ n ∧ q ∣ n then 1 else 0) :=
          Finset.sum_comm
  rw [hswap1]; refine Finset.sum_congr rfl fun n _ => ?_
  set D := divSetSq P n
  have hinner : ∑ p ∈ P, ∑ q ∈ P.filter (fun q => p < q), (if p ∣ n ∧ q ∣ n then 1 else 0) =
      ∑ p ∈ D, (D.filter (fun q => p < q)).card := by
    have h1 : ∀ p : ℕ, ∑ q ∈ P.filter (fun q => p < q), (if p ∣ n ∧ q ∣ n then 1 else 0) =
        if p ∣ n then (D.filter (fun q => p < q)).card else 0 := fun p => by
      by_cases hpn : p ∣ n
      · simp only [hpn, ite_true]
        have hfilt : D.filter (fun q => p < q) = (P.filter (fun q => p < q)).filter (fun q => q ∣ n) := by
          ext q; simp only [D, divSetSq, Finset.mem_filter]
          exact ⟨fun ⟨⟨hqP, hqn⟩, hpq⟩ => ⟨⟨hqP, hpq⟩, hqn⟩, fun ⟨⟨hqP, hpq⟩, hqn⟩ => ⟨⟨hqP, hqn⟩, hpq⟩⟩
        rw [hfilt, Finset.card_filter]
        refine Finset.sum_congr rfl fun q _ => ?_; by_cases hqn : q ∣ n <;> simp [hqn]
      · simp only [hpn, ite_false]; exact Finset.sum_eq_zero fun q _ => by simp
    rw [Finset.sum_congr rfl fun p _ => h1 p, ← Finset.sum_filter]; rfl
  rw [hinner]
  calc ∑ p ∈ D, (D.filter (fun q => p < q)).card
      = (2 * ∑ p ∈ D, (D.filter (fun q => p < q)).card) / 2 := (Nat.mul_div_cancel_left _ (by norm_num)).symm
    _ = (divCount P n * (divCount P n - 1)) / 2 := by rw [two_mul_sum_lt_card_eq D]; rfl

-- ============================================================================
-- SECTION 2: `m = -2` QUADRATIC SHADOW FLOOR & `G2.40` REGIME-3 COFACTORS
-- ============================================================================

private theorem pointwise_quadratic_floor_le_of_le_three {k : ℕ} (hk : k ≤ 3) :
    3 * (1 - (k : ℤ)) + 2 * (((k * (k - 1)) / 2 : ℕ) : ℤ) ≤ (if k = 0 then (3 : ℤ) else 0) := by
  rcases k with _ | _ | _ | _ | k' <;> [norm_num; norm_num; norm_num; norm_num; (exfalso; linarith)]

/-- **Exact Pure-`ℤ` `m = -2` Triple-Annihilating Quadratic Shadow Floor:**
    For ANY subset `T ⊆ fourthRootCarrier S` (`S ≥ 1`),
    `3 * (|T| - S_1(T)) + 2 * E_pairs(T) ≤ 3 * |T ∩ ℙ|` (annihilating `k = 3` triples identically). -/
theorem quadratic_shadow_floor_le_three_mul_primes {S : ℕ} (hS : 1 ≤ S)
    {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S) :
    3 * ((T.card : ℤ) - (shadowS1 T (sqCutoffPrimeBand S) : ℤ)) +
        2 * (shadowEPairs T (sqCutoffPrimeBand S) : ℤ) ≤ 3 * ((T.filter Nat.Prime).card : ℤ) := by
  set P := sqCutoffPrimeBand S
  have hS1 : (shadowS1 T P : ℤ) = ∑ n ∈ T, (divCount P n : ℤ) := by
    rw [shadowS1_eq_sum_divCount, Nat.cast_sum]
  have hE : (shadowEPairs T P : ℤ) = ∑ n ∈ T, (((divCount P n * (divCount P n - 1)) / 2 : ℕ) : ℤ) := by
    rw [shadowEPairs_eq_sum_choose2, Nat.cast_sum]
  have hTcard : (T.card : ℤ) = ∑ _n ∈ T, (1 : ℤ) := by simp
  have hLHS : 3 * ((T.card : ℤ) - (shadowS1 T P : ℤ)) + 2 * (shadowEPairs T P : ℤ) =
      ∑ n ∈ T, (3 * (1 - (divCount P n : ℤ)) +
        2 * (((divCount P n * (divCount P n - 1)) / 2 : ℕ) : ℤ)) := by
    rw [hTcard, hS1, hE, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hRHS : 3 * ((T.filter Nat.Prime).card : ℤ) =
      ∑ n ∈ T, (if divCount P n = 0 then (3 : ℤ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hiff := divCount_sqCutoffPrimeBand_eq_zero_iff_prime hS (hT hn)
    by_cases hpr : Nat.Prime n
    · have h0 : divCount P n = 0 := hiff.mpr hpr
      simp only [hpr, h0, ite_true]; norm_num
    · have hne : divCount P n ≠ 0 := fun h0 => hpr (hiff.mp h0)
      simp only [hpr, hne, ite_false]; norm_num
  rw [hLHS, hRHS]
  exact Finset.sum_le_sum fun n hn =>
    pointwise_quadratic_floor_le_of_le_three (divCount_sqCutoffPrimeBand_le_three hS (hT hn))

/-- Positive `m = -2` quadratic shadow floor certifies a prime inside `T ⊆ fourthRootCarrier S`. -/
theorem exists_prime_of_pos_quadratic_shadow_floor {S : ℕ} (hS : 1 ≤ S)
    {T : Finset ℕ} (hT : T ⊆ fourthRootCarrier S)
    (hpos : 0 < 3 * ((T.card : ℤ) - (shadowS1 T (sqCutoffPrimeBand S) : ℤ)) +
        2 * (shadowEPairs T (sqCutoffPrimeBand S) : ℤ)) : ∃ p ∈ T, Nat.Prime p := by
  have hle := quadratic_shadow_floor_le_three_mul_primes hS hT
  have hcard_pos : 0 < (T.filter Nat.Prime).card := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, mul_zero] at hle; linarith
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard_pos
  exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩

/-- **All-`S` `G2.40` Regime-3 Pair-Cofactor Primality Theorem:**
    For all `S ≥ 1`, `n ∈ fourthRootCarrier S`, and distinct primes `p < q` in
    `sqCutoffPrimeBand S` dividing `n`, `k_cof := n / (p * q)` satisfies `p * q * k_cof = n` and
    either `k_cof = 1` (`n = p * q`) OR `Nat.sqrt S < k_cof ∧ k_cof ≤ S ∧ k_cof < (Nat.sqrt S + 1)^2 ∧ Nat.Prime k_cof`. -/
theorem regime3_pair_cofactor_primality {S n p q : ℕ} (hS : 1 ≤ S) (hn : n ∈ fourthRootCarrier S)
    (hp : p ∈ sqCutoffPrimeBand S) (hq : q ∈ sqCutoffPrimeBand S)
    (hpq : p < q) (hpn : p ∣ n) (hqn : q ∣ n) :
    let k_cof := n / (p * q)
    p * q * k_cof = n ∧ ((k_cof = 1 ∧ n = p * q) ∨
      (Nat.sqrt S < k_cof ∧ k_cof ≤ S ∧ k_cof < (Nat.sqrt S + 1) ^ 2 ∧ Nat.Prime k_cof)) := by
  dsimp only; set k_cof := n / (p * q)
  obtain ⟨hn_Icc, hn_rough⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Icc.mp hn_Icc
  obtain ⟨hp_ioc, hp_pr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq_ioc, hq_pr⟩ := Finset.mem_filter.mp hq
  have hp_gt : Nat.sqrt S < p := (Finset.mem_Ioc.mp hp_ioc).1
  have hq_gt : Nat.sqrt S < q := (Finset.mem_Ioc.mp hq_ioc).1
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr (ne_of_lt hpq)
  have hmul : p * q * k_cof = n := Nat.mul_div_cancel' (hcop.mul_dvd_of_dvd_of_dvd hpn hqn)
  have hn_pos : 0 < n := by nlinarith
  have hk_pos : 1 ≤ k_cof := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; linarith
  have hsub : (S + 1) * (S + 1) - 1 + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
  have hn_lt : n < (S + 1) * (S + 1) := by linarith
  have hsqrt_lt : S < (Nat.sqrt S + 1) * (Nat.sqrt S + 1) := Nat.lt_succ_sqrt S
  have hpq_gt_S : S + 1 ≤ p * q := by
    have h1 := Nat.mul_le_mul hp_gt hq_gt; linarith
  have hk_le_S : k_cof ≤ S := by
    by_contra hgt
    have hmul_lb := Nat.mul_le_mul hpq_gt_S (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
    linarith
  have hk_lt_sq : k_cof < (Nat.sqrt S + 1) ^ 2 := by
    have hsq : (Nat.sqrt S + 1) ^ 2 = (Nat.sqrt S + 1) * (Nat.sqrt S + 1) := by ring
    linarith
  refine ⟨hmul, ?_⟩
  rcases eq_or_lt_of_le hk_pos with h1 | hk2
  · exact Or.inl ⟨h1.symm, by rw [← hmul, ← h1, mul_one]⟩
  · right
    have hk_rough : isRoughZ (Nat.sqrt S) k_cof := fun r hr hrz hrd =>
      hn_rough r hr hrz (dvd_trans hrd ⟨p * q, by rw [mul_comm, hmul]⟩)
    have hmf_pr : Nat.Prime k_cof.minFac := Nat.minFac_prime (by linarith)
    have hmf_gt : Nat.sqrt S < k_cof.minFac :=
      Nat.lt_of_not_ge fun hle => hk_rough k_cof.minFac hmf_pr hle (Nat.minFac_dvd k_cof)
    have hk_gt : Nat.sqrt S < k_cof := lt_of_lt_of_le hmf_gt (Nat.minFac_le (by linarith))
    have hk_pr : Nat.Prime k_cof := by
      by_contra hcomp
      have hsq : k_cof.minFac * k_cof.minFac ≤ k_cof := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hcomp
      have hmf_ge : Nat.sqrt S + 1 ≤ k_cof.minFac := hmf_gt
      have hpow_le : (Nat.sqrt S + 1) ^ 2 ≤ k_cof.minFac * k_cof.minFac := by
        rw [sq]; exact Nat.mul_le_mul hmf_ge hmf_ge
      linarith
    exact ⟨hk_gt, hk_le_S, hk_lt_sq, hk_pr⟩

-- ============================================================================
-- SECTION 3: `G2.53` `κ_+` DECOUPLING, `#128` GATE `G6` & MASTER SUMMARY
-- ============================================================================

/-- Regime-3 pair-cofactor multiplicity of `k` inside subset `T` over `sqCutoffPrimeBand S`. -/
def regime3CofactorMult (T : Finset ℕ) (S k : ℕ) : ℕ :=
  ∑ p ∈ sqCutoffPrimeBand S, ∑ q ∈ (sqCutoffPrimeBand S).filter (fun q => p < q),
    if p * q * k ∈ T then 1 else 0

/-- **`G2.53` Pure-`ℚ` Active-Support `κ_+` Decoupling (`LEG-GUARD-03/04` Immune):**
    Stripping zero-weight slots `C_pos = C.filter (0 < m)` preserves `Q` and `L_C` identically,
    yields `κ_g = (|C| / |C_pos|) * κ_+`, and certifies `1 ≤ κ_+` (`= 1` under uniform active weight). -/
theorem active_support_kappa_decoupling_pure_rat (C : Finset ℕ) (m : ℕ → ℕ) (hQ : 0 < ∑ k ∈ C, m k) :
    let C_pos := C.filter (fun k => 0 < m k); let Q := ∑ k ∈ C, m k; let L_C := ∑ k ∈ C, (m k) ^ 2
    Q = (∑ k ∈ C_pos, m k) ∧ L_C = (∑ k ∈ C_pos, (m k) ^ 2) ∧ 0 < C_pos.card ∧
    ((C.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 =
      ((C.card : ℚ) / (C_pos.card : ℚ)) * (((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2) ∧
    1 ≤ ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 ∧
    ((∀ k ∈ C_pos, m k = 1) → ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 = 1 ∧
      ((C.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 = (C.card : ℚ) / (C_pos.card : ℚ)) := by
  intro C_pos Q L_C
  have hQ_eq : Q = ∑ k ∈ C_pos, m k := by
    dsimp only [Q, C_pos]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by
      by_cases hk : 0 < m k <;> [simp [hk]; simp [Nat.eq_zero_of_not_pos hk]]
  have hL_eq : L_C = ∑ k ∈ C_pos, (m k) ^ 2 := by
    dsimp only [L_C, C_pos]; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by
      by_cases hk : 0 < m k <;> [simp [hk]; simp [Nat.eq_zero_of_not_pos hk]]
  have hCpos_pos : 0 < C_pos.card := Finset.card_pos.mpr (by
    by_contra hEmp; have hQ0 : Q = 0 := by rw [hQ_eq, Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty]
    exact Nat.ne_of_gt hQ hQ0)
  have hCpos_q : (0 : ℚ) < (C_pos.card : ℚ) := Nat.cast_pos.mpr hCpos_pos
  have hQ2_pos : (0 : ℚ) < (Q : ℚ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hQ)
  have hcs := legendre_h1_secondMoment_interval_supportIdentity_and_gateG6_transfer.2.2.1 C_pos m
  have hQ_cast : (∑ i ∈ C_pos, (m i : ℚ)) = (Q : ℚ) := by rw [← Nat.cast_sum, ← hQ_eq]
  have hL_cast : (∑ i ∈ C_pos, (m i : ℚ) ^ 2) = (L_C : ℚ) := by
    rw [hL_eq, Nat.cast_sum]; simp only [Nat.cast_pow]
  have hge_Q2 : (Q : ℚ) ^ 2 ≤ (C_pos.card : ℚ) * (L_C : ℚ) := by rw [hQ_cast, hL_cast] at hcs; exact hcs
  have hge_one : 1 ≤ ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 := (one_le_div hQ2_pos).mpr hge_Q2
  have hfact : ((C.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 =
      ((C.card : ℚ) / (C_pos.card : ℚ)) * (((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2) := by
    field_simp [hCpos_q.ne', hQ2_pos.ne']
  refine ⟨hQ_eq, hL_eq, hCpos_pos, hfact, hge_one, fun hunit => ?_⟩
  have hQ_c : Q = C_pos.card := by
    rw [hQ_eq]; calc ∑ k ∈ C_pos, m k = ∑ _k ∈ C_pos, 1 := Finset.sum_congr rfl fun k hk => hunit k hk
      _ = C_pos.card := by simp
  have hL_c : L_C = C_pos.card := by
    rw [hL_eq]; calc ∑ k ∈ C_pos, (m k) ^ 2 = ∑ _k ∈ C_pos, 1 :=
        Finset.sum_congr rfl fun k hk => by rw [hunit k hk]; norm_num
      _ = C_pos.card := by simp
  have hk1 : ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 = 1 := by
    rw [hQ_c, hL_c]; field_simp [hCpos_q.ne']
  exact ⟨hk1, by rw [hfact, hk1, mul_one]⟩

/-- **Regime-3 Active-Support `κ_+` Empty-Slot Invariance:**
    Specializes `active_support_kappa_decoupling_pure_rat` to `sqCutoffPrimeBand S` and `regime3CofactorMult T S`. -/
theorem regime3_cofactor_active_support_kappa_invariance
    (S : ℕ) (T : Finset ℕ) (hQ : 0 < ∑ k ∈ sqCutoffPrimeBand S, regime3CofactorMult T S k) :
    let C := sqCutoffPrimeBand S; let m := regime3CofactorMult T S
    let C_pos := C.filter (fun k => 0 < m k); let Q := ∑ k ∈ C, m k; let L_C := ∑ k ∈ C, (m k) ^ 2
    Q = (∑ k ∈ C_pos, m k) ∧ L_C = (∑ k ∈ C_pos, (m k) ^ 2) ∧ 0 < C_pos.card ∧
    ((C.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 =
      ((C.card : ℚ) / (C_pos.card : ℚ)) * (((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2) ∧
    1 ≤ ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 := by
  have h := active_support_kappa_decoupling_pure_rat (sqCutoffPrimeBand S) (regime3CofactorMult T S) hQ
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- **`#128` Gate `G6` Transfer From `m = -2` Quadratic Shadow Floor:**
    If for all `S ≥ 33` there exists `T ⊆ fourthRootCarrier S` with strictly positive
    `m = -2` quadratic shadow floor, then `LegendreConjectureTarget` holds (via
    `legendre_finite_prefix_verified` for `1 ≤ S ≤ 32`), alongside `#128` Three-Band compatibility. -/
theorem legendre_conjecture_of_pos_quadratic_shadow_floor
    (hFloor : ∀ S : ℕ, 33 ≤ S →
      ∃ T ⊆ fourthRootCarrier S,
        0 < 3 * ((T.card : ℤ) - (shadowS1 T (sqCutoffPrimeBand S) : ℤ)) +
          2 * (shadowEPairs T (sqCutoffPrimeBand S) : ℤ)) :
    LegendreConjectureTarget ∧
    (∀ {S₀ : ℕ}, S₀ ≤ 33 → LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget) := by
  refine ⟨fun S hS1 => ?_, fun {_} hS₀ hm => legendre_conjecture_of_threeBandMargin hS₀ hm⟩
  by_cases hle : S ≤ 32
  · exact legendre_finite_prefix_verified S hS1 hle
  · obtain ⟨T, hTsub, hpos⟩ := hFloor S (Nat.succ_le_of_lt (Nat.lt_of_not_ge hle))
    obtain ⟨p, hpT, hp_pr⟩ := exists_prime_of_pos_quadratic_shadow_floor hS1 hTsub hpos
    obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (hTsub hpT)).1
    have hsub : (S + 1) * (S + 1) - 1 + 1 = (S + 1) * (S + 1) := Nat.sub_add_cancel (by nlinarith)
    exact ⟨p, by linarith, by linarith, hp_pr⟩

/-- **Master Summary: Fourth-Root `m = -2` Quadratic Shadow Floor, `G2.40` Regime-3
    Pair-Cofactor Primality, `G2.53` Active-Support `κ_+` Decoupling & `#128` Gate `G6`:** -/
theorem legendre_fourthRoot_shadow_floor_and_regime3_summary :
    (∀ (S n : ℕ), 1 ≤ S → n ∈ fourthRootCarrier S →
      divCount (sqCutoffPrimeBand S) n ≤ 3 ∧ (divCount (sqCutoffPrimeBand S) n = 0 ↔ Nat.Prime n)) ∧
    (∀ (S : ℕ) (T : Finset ℕ), 1 ≤ S → T ⊆ fourthRootCarrier S →
      3 * ((T.card : ℤ) - (shadowS1 T (sqCutoffPrimeBand S) : ℤ)) +
          2 * (shadowEPairs T (sqCutoffPrimeBand S) : ℤ) ≤ 3 * ((T.filter Nat.Prime).card : ℤ) ∧
      (0 < 3 * ((T.card : ℤ) - (shadowS1 T (sqCutoffPrimeBand S) : ℤ)) +
          2 * (shadowEPairs T (sqCutoffPrimeBand S) : ℤ) → ∃ p ∈ T, Nat.Prime p)) ∧
    (∀ (S n p q : ℕ), 1 ≤ S → n ∈ fourthRootCarrier S →
      p ∈ sqCutoffPrimeBand S → q ∈ sqCutoffPrimeBand S → p < q → p ∣ n → q ∣ n →
      let k_cof := n / (p * q)
      p * q * k_cof = n ∧ ((k_cof = 1 ∧ n = p * q) ∨
        (Nat.sqrt S < k_cof ∧ k_cof ≤ S ∧ k_cof < (Nat.sqrt S + 1) ^ 2 ∧ Nat.Prime k_cof))) ∧
    (∀ (C : Finset ℕ) (m : ℕ → ℕ), 0 < ∑ k ∈ C, m k →
      let C_pos := C.filter (fun k => 0 < m k); let Q := ∑ k ∈ C, m k; let L_C := ∑ k ∈ C, (m k) ^ 2
      ((C.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2 =
        ((C.card : ℚ) / (C_pos.card : ℚ)) * (((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2) ∧
      1 ≤ ((C_pos.card : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2) ∧
    ((∀ S : ℕ, 33 ≤ S →
        ∃ T ⊆ fourthRootCarrier S,
          0 < 3 * ((T.card : ℤ) - (shadowS1 T (sqCutoffPrimeBand S) : ℤ)) +
            2 * (shadowEPairs T (sqCutoffPrimeBand S) : ℤ)) → LegendreConjectureTarget) ∧
    (∀ {S₀ : ℕ}, S₀ ≤ 33 → LegendreThreeBandMarginAbove S₀ → LegendreConjectureTarget) :=
  ⟨fun _ _ hS hn => ⟨divCount_sqCutoffPrimeBand_le_three hS hn, divCount_sqCutoffPrimeBand_eq_zero_iff_prime hS hn⟩,
    fun _ _ hS hT => ⟨quadratic_shadow_floor_le_three_mul_primes hS hT, exists_prime_of_pos_quadratic_shadow_floor hS hT⟩,
    fun _ _ _ _ hS hn hp hq hpq hpn hqn => regime3_pair_cofactor_primality hS hn hp hq hpq hpn hqn,
    fun C m hQ => by have h := active_support_kappa_decoupling_pure_rat C m hQ; exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩,
    fun hFloor => (legendre_conjecture_of_pos_quadratic_shadow_floor hFloor).1,
    fun {_} hS₀ hm => legendre_conjecture_of_threeBandMargin hS₀ hm⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreFourthRootShadowFloorAndRegime3
