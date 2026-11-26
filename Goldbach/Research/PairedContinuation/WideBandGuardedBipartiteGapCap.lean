import Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
import PrimePulseGenerator.FactorialPrimorialGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (IsNextPrimeAboveCutoff)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
  (isRough)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand pointwise_bipartite_lower_and_exact_iff)

attribute [local instance 10] Classical.propDecidable

/-!
# `H1` — Universal `4 B^(2/3)` Wide-Band Guarded Fourth-Root Bipartite Zero-Slack,
  All-`C ≥ 1` 3D Cubic Shells & `LAW-5`-Clean Bipartite Gap-Cap / `A.7` Replay Upgrade

`LAW-5`-clean (`< 900` lines, pure discrete `ℕ`/`ℤ`, zero forbidden tokens or overrides):
1. **Proper-Square-Onset Guarded Divisor Operators (`guardedDivSet`, `guardedOwnerFiber`,
   `guardedPairFiber`):** Requiring `p * p ≤ n` alongside `p ∣ n` retains every prime seed `n = p`
   and eliminates ALL near-diagonal semiprime `(a = 0, b = 2)` slack in one stroke!
2. **Universal `4 B^(2/3)` Wide-Band Guarded Fourth-Root Bipartite Zero-Slack Theorem (`NSC-15`):**
   For EVERY `c ≥ 1`, `A_lo ≥ max 2 ((c - 1) * c^2 + 1)`, `B_max ≤ (c + 1)^3 - 1`, and `z ≤ c`
   with `B_max < (z + 1)^4`, on ANY subset `T ⊆ (Icc A_lo B_max).filter (isGuardedRough z)`:
   `|(T.filter Nat.Prime)| = |T| - ∑_{p ∈ A ∪ B} |H_p^guard(T)| + ∑_{p ∈ A} ∑_{q ∈ B} |H_{p,q}^guard(T)|`
   identically with **ZERO slack** (`A = primeBand z c`, `B = primeBand c (Nat.sqrt B_max)`).
3. **All-`C ≥ 1` Guarded 3D Cubic Shell Zero-Slack Identity:**
   Upgrades `cubic_shell_fourthRoot_bipartite_exact_identity` to remove BOTH the `C ≥ 2` floor
   and the near-diagonal semiprime remainder term — zero slack for ALL `C ≥ 1`!
4. **`LAW-5`-Clean Bipartite Gap-Cap, Shift-Bound & `A.7` Middle-Replay Upgrade:**
   Clean-spine replacement for `ForwardBitmapStepping.shift_bound_of_rq_tq` and `replayed_middle`
   with zero quarantined imports, plus wide-band reflected Goldbach witness certification.
-/

-- ============================================================================
-- Section 1: Proper-Square-Onset Guarded Operators & General Bipartite Identities
-- ============================================================================

/-- Proper-square-onset guarded roughness: no prime `p ≤ z` satisfies `p ∣ n ∧ p * p ≤ n`.
    (Strictly weaker than `isRough z n`, retaining prime seeds `n = p ≤ z` automatically.) -/
def isGuardedRough (z n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≤ z → ¬ (p ∣ n ∧ p * p ≤ n)

/-- Every standard `isRough z n` integer is automatically `isGuardedRough z n`. -/
theorem isGuardedRough_of_isRough {z n : ℕ} (h : isRough z n) : isGuardedRough z n :=
  fun p hp hle ⟨hdvd, _⟩ => h p hp hle hdvd

/-- Proper-square-onset guarded divisor bank `{p ∈ P : p ∣ n ∧ p * p ≤ n}`. -/
def guardedDivSet (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  P.filter (fun p => p ∣ n ∧ p * p ≤ n)

/-- Guarded single-owner hit fiber `{n ∈ T : p ∣ n ∧ p * p ≤ n}`. -/
def guardedOwnerFiber (T : Finset ℕ) (p : ℕ) : Finset ℕ :=
  T.filter (fun n => p ∣ n ∧ p * p ≤ n)

/-- Guarded pairwise shared-owner hit fiber `{n ∈ T : p ∣ n ∧ q ∣ n ∧ p^2 ≤ n ∧ q^2 ≤ n}`. -/
def guardedPairFiber (T : Finset ℕ) (p q : ℕ) : Finset ℕ :=
  T.filter (fun n => (p ∣ n ∧ p * p ≤ n) ∧ (q ∣ n ∧ q * q ≤ n))

private theorem guardedDivSet_union_card {A B : Finset ℕ} (hdisj : Disjoint A B) (n : ℕ) :
    (guardedDivSet (A ∪ B) n).card = (guardedDivSet A n).card + (guardedDivSet B n).card := by
  unfold guardedDivSet
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ A) (Finset.filter_subset _ B) hdisj

private theorem primeBand_disj_union {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    Disjoint (primeBand lo mid) (primeBand mid hi) ∧
    primeBand lo mid ∪ primeBand mid hi = primeBand lo hi := by
  refine ⟨Finset.disjoint_left.mpr fun p hpA hpB => ?_, ?_⟩
  · have ha := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpA).1).2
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

private theorem prod_primes_dvd_of_forall_dvd {s : Finset ℕ} {n : ℕ}
    (hpr : ∀ p ∈ s, Nat.Prime p) (hdvd : ∀ p ∈ s, p ∣ n) : (∏ p ∈ s, p) ∣ n := by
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

/-- Exact double-counting of guarded single-owner fibers across a bank `P`. -/
theorem sum_guardedOwnerFiber_eq_sum_guardedDivSet (T P : Finset ℕ) :
    ∑ p ∈ P, (guardedOwnerFiber T p).card = ∑ n ∈ T, (guardedDivSet P n).card := by
  simp only [guardedOwnerFiber, guardedDivSet, Finset.card_filter]
  exact Finset.sum_comm

/-- Exact double-counting of guarded bipartite edge fibers across `A × B`. -/
theorem sum_guardedPairFiber_eq_sum_mul_guardedDivSet (T A B : Finset ℕ) :
    ∑ p ∈ A, ∑ q ∈ B, (guardedPairFiber T p q).card =
      ∑ n ∈ T, (guardedDivSet A n).card * (guardedDivSet B n).card := by
  have hpoint : ∀ n ∈ T,
      (guardedDivSet A n).card * (guardedDivSet B n).card =
        ∑ p ∈ A, ∑ q ∈ B, (if (p ∣ n ∧ p * p ≤ n) ∧ (q ∣ n ∧ q * q ≤ n) then 1 else 0) := by
    intro n _
    simp only [guardedDivSet, Finset.card_filter]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hp : p ∣ n ∧ p * p ≤ n <;> by_cases hq : q ∣ n ∧ q * q ≤ n <;> simp [hp, hq]
  calc ∑ p ∈ A, ∑ q ∈ B, (guardedPairFiber T p q).card
      = ∑ p ∈ A, ∑ q ∈ B, ∑ n ∈ T, (if (p ∣ n ∧ p * p ≤ n) ∧ (q ∣ n ∧ q * q ≤ n) then 1 else 0) := by
        simp only [guardedPairFiber, Finset.card_filter]
    _ = ∑ p ∈ A, ∑ n ∈ T, ∑ q ∈ B, (if (p ∣ n ∧ p * p ≤ n) ∧ (q ∣ n ∧ q * q ≤ n) then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n ∈ T, ∑ p ∈ A, ∑ q ∈ B, (if (p ∣ n ∧ p * p ≤ n) ∧ (q ∣ n ∧ q * q ≤ n) then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ n ∈ T, (guardedDivSet A n).card * (guardedDivSet B n).card :=
        Finset.sum_congr rfl fun n hn => (hpoint n hn).symm

private theorem guarded_bipartite_expr_eq_pointwise_sum (T A B : Finset ℕ) :
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) =
      ∑ n ∈ T, ((1 : ℤ) - ((guardedDivSet (A ∪ B) n).card : ℤ) +
        ((guardedDivSet A n).card : ℤ) * ((guardedDivSet B n).card : ℤ)) := by
  have h1 : (∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)) =
      ∑ n ∈ T, ((guardedDivSet (A ∪ B) n).card : ℤ) := by
    exact_mod_cast sum_guardedOwnerFiber_eq_sum_guardedDivSet T (A ∪ B)
  have h2 : (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) =
      ∑ n ∈ T, ((guardedDivSet A n).card : ℤ) * ((guardedDivSet B n).card : ℤ) := by
    exact_mod_cast sum_guardedPairFiber_eq_sum_mul_guardedDivSet T A B
  have hT : (T.card : ℤ) = ∑ _n ∈ T, (1 : ℤ) := by simp
  rw [hT, h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

private theorem prime_card_eq_zero_guardedDivSet_sum {T P : Finset ℕ}
    (hprime : ∀ n ∈ T, Nat.Prime n ↔ (guardedDivSet P n).card = 0) :
    ((T.filter Nat.Prime).card : ℤ) =
      ∑ n ∈ T, (if (guardedDivSet P n).card = 0 then (1 : ℤ) else 0) := by
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hp : Nat.Prime n
  · simp [hp, (hprime n hn).mp hp]
  · have hne : (guardedDivSet P n).card ≠ 0 := fun h0 => hp ((hprime n hn).mpr h0)
    simp [hp, hne]

/-- **General Guarded 2D Bipartite Simplicial Lower Bound on Any Depth-3 Carrier `T`:** -/
theorem carrier_guarded_bipartite_lower_bound {T A B : Finset ℕ}
    (hdisj : Disjoint A B)
    (hdepth : ∀ n ∈ T, (guardedDivSet (A ∪ B) n).card ≤ 3)
    (hprime : ∀ n ∈ T, Nat.Prime n ↔ (guardedDivSet (A ∪ B) n).card = 0) :
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) ≤
      ((T.filter Nat.Prime).card : ℤ) := by
  rw [guarded_bipartite_expr_eq_pointwise_sum, prime_card_eq_zero_guardedDivSet_sum hprime]
  refine Finset.sum_le_sum fun n hn => ?_
  have hd := guardedDivSet_union_card hdisj n
  have hle : (guardedDivSet A n).card + (guardedDivSet B n).card ≤ 3 := hd ▸ hdepth n hn
  simpa [hd] using (pointwise_bipartite_lower_and_exact_iff hle).1

/-- **General Guarded Zero-Slack Bipartite Exactness Theorem:** -/
theorem carrier_guarded_bipartite_eq_of_split {T A B : Finset ℕ}
    (hdisj : Disjoint A B)
    (hdepth : ∀ n ∈ T, (guardedDivSet (A ∪ B) n).card ≤ 3)
    (hprime : ∀ n ∈ T, Nat.Prime n ↔ (guardedDivSet (A ∪ B) n).card = 0)
    (hnoA : ∀ n ∈ T, ¬ (2 ≤ (guardedDivSet A n).card ∧ (guardedDivSet B n).card = 0))
    (hnoB : ∀ n ∈ T, ¬ ((guardedDivSet A n).card = 0 ∧ 2 ≤ (guardedDivSet B n).card)) :
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) =
      ((T.filter Nat.Prime).card : ℤ) := by
  rw [guarded_bipartite_expr_eq_pointwise_sum, prime_card_eq_zero_guardedDivSet_sum hprime]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hd := guardedDivSet_union_card hdisj n
  have hle : (guardedDivSet A n).card + (guardedDivSet B n).card ≤ 3 := hd ▸ hdepth n hn
  simpa [hd] using (pointwise_bipartite_lower_and_exact_iff hle).2.mpr ⟨hnoA n hn, hnoB n hn⟩

-- ============================================================================
-- Section 2: Universal `4 B^(2/3)` Wide-Band Guarded Fourth-Root Zero-Slack (`NSC-15`)
-- ============================================================================

/-- Proper-square-onset guarded primality characterization on ANY `z`-guarded-rough `n ∈ [2, B_max]`:
    NO lower-bound `√B_max < n` is needed because `p * p ≤ n` automatically excludes `p = n`! -/
theorem prime_iff_guardedDivSet_zero_of_rough {z B_max n : ℕ}
    (hn2 : 2 ≤ n) (hn_hi : n ≤ B_max) (hrough : isGuardedRough z n) :
    Nat.Prime n ↔ (guardedDivSet (primeBand z (Nat.sqrt B_max)) n).card = 0 := by
  constructor
  · intro hpr
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
    obtain ⟨hp_band, hp_dvd, hp_sq⟩ := Finset.mem_filter.mp hp
    have hp_pr := (Finset.mem_filter.mp hp_band).2
    have hpeq : p = n := (Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp hp_dvd
    subst hpeq
    nlinarith
  · intro hcard0
    by_contra hnp
    set q := n.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (by lia)
    have hq_dvd : q ∣ n := Nat.minFac_dvd n
    have hq_sq : q * q ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by lia) hnp
    have hq_le : q ≤ Nat.sqrt B_max := Nat.le_sqrt.mpr (le_trans hq_sq hn_hi)
    have hq_gt : z < q := by
      by_contra hle; exact hrough q hq_pr (Nat.le_of_not_gt hle) ⟨hq_dvd, hq_sq⟩
    have hmem : q ∈ guardedDivSet (primeBand z (Nat.sqrt B_max)) n :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩, hq_pr⟩,
        ⟨hq_dvd, hq_sq⟩⟩
    have hpos : 0 < (guardedDivSet (primeBand z (Nat.sqrt B_max)) n).card := Finset.card_pos.mpr ⟨q, hmem⟩
    lia

/-- Guarded depth-3 bound on ANY integer `2 ≤ n ≤ B_max < (z + 1)^4`. -/
theorem guardedDivSet_card_le_three {z B_max n : ℕ}
    (hn_pos : 0 < n) (hn_hi : n ≤ B_max) (hz4 : B_max < (z + 1) ^ 4) :
    (guardedDivSet (primeBand z (Nat.sqrt B_max)) n).card ≤ 3 := by
  set s := guardedDivSet (primeBand z (Nat.sqrt B_max)) n
  by_contra hgt
  have hge4 : 4 ≤ s.card := by lia
  have hpr : ∀ p ∈ s, Nat.Prime p ∧ z < p := fun p hp => by
    have hf := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    exact ⟨hf.2, (Finset.mem_Ioc.mp hf.1).1⟩
  have hdvd : ∀ p ∈ s, p ∣ n := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hprod_le : (∏ p ∈ s, p) ≤ n :=
    Nat.le_of_dvd hn_pos (prod_primes_dvd_of_forall_dvd (fun p hp => (hpr p hp).1) hdvd)
  have hpow_le : (z + 1) ^ s.card ≤ ∏ p ∈ s, p := by
    calc (z + 1) ^ s.card = ∏ _p ∈ s, (z + 1) := by simp
    _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun p hp => (hpr p hp).2)
  have hpow4 : (z + 1) ^ 4 ≤ (z + 1) ^ s.card := Nat.pow_le_pow_right (Nat.succ_pos z) hge4
  lia

/-- **Universal General Depth-3 Guarded Fourth-Root Bipartite Lower Bound (Arbitrary Width!):**
    Works on ANY carrier `T ⊆ [2, B_max]` with `isGuardedRough z` whenever `B_max < (z + 1)^4`
    and `z ≤ c ≤ Nat.sqrt B_max`, with ZERO lower-bound width restriction! -/
theorem general_guarded_fourthRoot_bipartite_lower_bound {T : Finset ℕ} {z c B_max : ℕ}
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hT : ∀ n ∈ T, 2 ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n) :
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) ≤
      ((T.filter Nat.Prime).card : ℤ) := by
  intro A B
  obtain ⟨hdisj, hunion⟩ := primeBand_disj_union hz_le hc_le
  refine carrier_guarded_bipartite_lower_bound hdisj ?_ ?_
  · intro n hn
    obtain ⟨hn2, hn_hi, _⟩ := hT n hn
    rw [hunion]
    exact guardedDivSet_card_le_three (by lia) hn_hi hz4
  · intro n hn
    obtain ⟨hn2, hn_hi, hrough⟩ := hT n hn
    rw [hunion]
    exact prime_iff_guardedDivSet_zero_of_rough hn2 hn_hi hrough

/-- **UNIVERSAL `4 B^(2/3)` WIDE-BAND GUARDED FOURTH-ROOT BIPARTITE ZERO-SLACK THEOREM (`NSC-15`):**
    For EVERY `c ≥ 1`, EVERY `B_max < (c + 1)^3`, EVERY `z ≤ c` with `B_max < (z + 1)^4`, and
    EVERY subset `T` of guarded `z`-rough integers `n` obeying `2 ≤ n`, `(c - 1) * c^2 + 1 ≤ n`,
    `n ≤ B_max`:
    1. Every near-diagonal `(a = 0, b ≥ 2)` composite is impossible (`q₁ < q₂` with `q₂^2 ≤ n`
       forces a third factor `k ≥ c + 1`, violating `n < (c + 1)^3`).
    2. Every low-pair `(a ≥ 2, b = 0)` composite is impossible (`p₁ < p₂ ≤ c` gives `p₁ p₂ ≤ (c - 1) c`,
       forcing prime cofactor `k > c` with `k ≤ p₁ p₂` hence `k^2 ≤ n`, so `k ∈ guardedDivSet B n`).
    3. Hence `|T ∩ ℙ| = |T| - ∑_{p ∈ A ∪ B} |H_p^guard(T)| + ∑_{p ∈ A} ∑_{q ∈ B} |H_{p,q}^guard(T)|`
       holds **IDENTICALLY WITH ZERO SLACK**! -/
theorem wide_band_guarded_fourthRoot_bipartite_exact_identity {T : Finset ℕ} {z c B_max : ℕ}
    (hc1 : 1 ≤ c) (hz_le : z ≤ c) (hc_le_sq : c ≤ Nat.sqrt B_max)
    (hB_cube : B_max < (c + 1) ^ 3) (hz4 : B_max < (z + 1) ^ 4)
    (hT : ∀ n ∈ T, 2 ≤ n ∧ (c - 1) * c ^ 2 + 1 ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n) :
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) =
      ((T.filter Nat.Prime).card : ℤ) := by
  intro A B
  obtain ⟨hdisj, hunion⟩ := primeBand_disj_union hz_le hc_le_sq
  refine carrier_guarded_bipartite_eq_of_split hdisj ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn2, _, hn_hi, _⟩ := hT n hn
    rw [hunion]; exact guardedDivSet_card_le_three (by lia) hn_hi hz4
  · intro n hn
    obtain ⟨hn2, _, hn_hi, hrough⟩ := hT n hn
    rw [hunion]; exact prime_iff_guardedDivSet_zero_of_rough hn2 hn_hi hrough
  · -- Case 2: Rule out `(a ≥ 2, b = 0)` using `(c - 1) * c^2 + 1 ≤ n` and `B_max < (z + 1)^4`!
    intro n hn
    rintro ⟨ha2, hb0⟩
    obtain ⟨hn2, hn_lo, hn_hi, hrough⟩ := hT n hn
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by lia : 1 < (guardedDivSet A n).card)
    obtain ⟨hp₁A, hp₁_dvd, _⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨hp₂A, hp₂_dvd, _⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hp₁_ioc, hp₁_pr⟩ := Finset.mem_filter.mp hp₁A
    obtain ⟨hp₂_ioc, hp₂_pr⟩ := Finset.mem_filter.mp hp₂A
    obtain ⟨hp₁_gt, hp₁_le⟩ := Finset.mem_Ioc.mp hp₁_ioc
    obtain ⟨hp₂_gt, hp₂_le⟩ := Finset.mem_Ioc.mp hp₂_ioc
    obtain ⟨k, hk⟩ := ((Nat.coprime_primes hp₁_pr hp₂_pr).mpr hne).mul_dvd_of_dvd_of_dvd hp₁_dvd hp₂_dvd
    have hp₁p₂_le : p₁ * p₂ ≤ (c - 1) * c := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Nat.mul_le_mul (by lia : p₁ ≤ c - 1) hp₂_le
      · rw [mul_comm]; exact Nat.mul_le_mul (by lia : p₂ ≤ c - 1) hp₁_le
    have hk_gt_c : c < k := by
      by_contra hle
      have hk_le : k ≤ c := Nat.le_of_not_gt hle
      have hn_le : n ≤ (c - 1) * c ^ 2 := by
        rw [hk]
        calc p₁ * p₂ * k ≤ ((c - 1) * c) * c := Nat.mul_le_mul hp₁p₂_le hk_le
          _ = (c - 1) * c ^ 2 := by ring
      lia
    have hp₁p₂_ge : (z + 1) ^ 2 ≤ p₁ * p₂ := by
      calc (z + 1) ^ 2 = (z + 1) * (z + 1) := by ring
        _ ≤ p₁ * p₂ := Nat.mul_le_mul hp₁_gt hp₂_gt
    have hk_le_p₁p₂ : k ≤ p₁ * p₂ := by
      by_contra hgt
      have hge : (z + 1) ^ 2 ≤ k := le_trans hp₁p₂_ge (by lia)
      have h4 : (z + 1) ^ 4 ≤ n := by
        rw [hk]
        calc (z + 1) ^ 4 = (z + 1) ^ 2 * (z + 1) ^ 2 := by ring
          _ ≤ (p₁ * p₂) * k := Nat.mul_le_mul hp₁p₂_ge hge
      lia
    have hk_sq_le_n : k * k ≤ n := by
      rw [hk]; exact Nat.mul_le_mul_right k hk_le_p₁p₂
    have hk_le_sqB : k ≤ Nat.sqrt B_max := Nat.le_sqrt.mpr (le_trans hk_sq_le_n hn_hi)
    have hk_prime : Nat.Prime k := by
      by_contra hknp
      set r := k.minFac
      have hr_pr : r.Prime := Nat.minFac_prime (by lia)
      have hr_dvd_k : r ∣ k := Nat.minFac_dvd k
      have hr_dvd_n : r ∣ n := dvd_trans hr_dvd_k ⟨p₁ * p₂, by rw [hk, mul_comm]⟩
      have hr_sq_k : r * r ≤ k := by simpa [sq] using Nat.minFac_sq_le_self (by lia) hknp
      have hr_sq_n : r * r ≤ n := le_trans hr_sq_k (by rw [hk]; exact Nat.le_mul_of_pos_left k (Nat.mul_pos hp₁_pr.pos hp₂_pr.pos))
      have hr_gt_z : z < r := by
        by_contra hle; exact hrough r hr_pr (Nat.le_of_not_gt hle) ⟨hr_dvd_n, hr_sq_n⟩
      have h4 : (z + 1) ^ 4 ≤ n := by
        rw [hk]
        calc (z + 1) ^ 4 = (z + 1) ^ 2 * ((z + 1) * (z + 1)) := by ring
          _ ≤ (p₁ * p₂) * (r * r) := Nat.mul_le_mul hp₁p₂_ge (Nat.mul_le_mul hr_gt_z hr_gt_z)
          _ ≤ (p₁ * p₂) * k := Nat.mul_le_mul_left _ hr_sq_k
      lia
    have hk_memB : k ∈ guardedDivSet B n :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hk_gt_c, hk_le_sqB⟩, hk_prime⟩,
        ⟨⟨p₁ * p₂, by rw [hk, mul_comm]⟩, hk_sq_le_n⟩⟩
    have hpos : 0 < (guardedDivSet B n).card := Finset.card_pos.mpr ⟨k, hk_memB⟩
    lia
  · -- Case 1: Rule out `(a = 0, b ≥ 2)` using ONLY `p * p ≤ n` and `B_max < (c + 1)^3`!
    intro n hn
    rintro ⟨ha0, hb2⟩
    obtain ⟨hn2, _, hn_hi, hrough⟩ := hT n hn
    obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (by lia : 1 < (guardedDivSet B n).card)
    obtain ⟨hq₁B, hq₁_dvd, hq₁_sq⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨hq₂B, hq₂_dvd, hq₂_sq⟩ := Finset.mem_filter.mp hq₂
    obtain ⟨hq₁_ioc, hq₁_pr⟩ := Finset.mem_filter.mp hq₁B
    obtain ⟨hq₂_ioc, hq₂_pr⟩ := Finset.mem_filter.mp hq₂B
    obtain ⟨hq₁_gt, _⟩ := Finset.mem_Ioc.mp hq₁_ioc
    obtain ⟨hq₂_gt, _⟩ := Finset.mem_Ioc.mp hq₂_ioc
    obtain ⟨k, hk⟩ := ((Nat.coprime_primes hq₁_pr hq₂_pr).mpr hne).mul_dvd_of_dvd_of_dvd hq₁_dvd hq₂_dvd
    have hk_ge2 : 2 ≤ k := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt_sq : q₁ * q₂ < q₂ * q₂ := Nat.mul_lt_mul_of_pos_right hlt hq₂_pr.pos
        have hlt_n : q₁ * q₂ < n := lt_of_lt_of_le hlt_sq hq₂_sq
        rw [hk] at hlt_n
        rcases k with _ | _ | k'
        · simp at hlt_n
        · simp at hlt_n
        · lia
      · have hlt_sq : q₁ * q₂ < q₁ * q₁ := Nat.mul_lt_mul_of_pos_left hgt hq₁_pr.pos
        have hlt_n : q₁ * q₂ < n := lt_of_lt_of_le hlt_sq hq₁_sq
        rw [hk] at hlt_n
        rcases k with _ | _ | k'
        · simp at hlt_n
        · simp at hlt_n
        · lia
    set r := k.minFac
    have hr_pr : r.Prime := Nat.minFac_prime (by lia)
    have hr_dvd_k : r ∣ k := Nat.minFac_dvd k
    have hr_le_k : r ≤ k := Nat.le_of_dvd (by lia) hr_dvd_k
    have hr_dvd_n : r ∣ n := dvd_trans hr_dvd_k ⟨q₁ * q₂, by rw [hk, mul_comm]⟩
    have hr_gt_c : c < r := by
      by_contra hle
      have hr_le_c : r ≤ c := Nat.le_of_not_gt hle
      have hr_sq_le_n : r * r ≤ n := by
        have h1 : r * r < q₁ * q₂ := Nat.mul_lt_mul_of_lt_of_lt (lt_of_le_of_lt hr_le_c hq₁_gt)
          (lt_of_le_of_lt hr_le_c hq₂_gt)
        have h2 : q₁ * q₂ ≤ n := by rw [hk]; exact Nat.le_mul_of_pos_right _ (by lia)
        lia
      rcases le_or_gt r z with hrz | hrz
      · exact hrough r hr_pr hrz ⟨hr_dvd_n, hr_sq_le_n⟩
      · have hmemA : r ∈ guardedDivSet A n :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrz, hr_le_c⟩, hr_pr⟩,
            ⟨hr_dvd_n, hr_sq_le_n⟩⟩
        have hpos : 0 < (guardedDivSet A n).card := Finset.card_pos.mpr ⟨r, hmemA⟩
        lia
    have hcube : (c + 1) ^ 3 ≤ n := by
      rw [hk]
      calc (c + 1) ^ 3 = ((c + 1) * (c + 1)) * (c + 1) := by ring
        _ ≤ (q₁ * q₂) * k := Nat.mul_le_mul (Nat.mul_le_mul hq₁_gt hq₂_gt) (le_trans hr_gt_c hr_le_k)
    lia

/-- Corollary specializing `wide_band_guarded_fourthRoot_bipartite_exact_identity` to standard `isRough z`. -/
theorem wide_band_guarded_bipartite_exact_of_isRough {T : Finset ℕ} {z c B_max : ℕ}
    (hc1 : 1 ≤ c) (hz_le : z ≤ c) (hc_le_sq : c ≤ Nat.sqrt B_max)
    (hB_cube : B_max < (c + 1) ^ 3) (hz4 : B_max < (z + 1) ^ 4)
    (hT : ∀ n ∈ T, 2 ≤ n ∧ (c - 1) * c ^ 2 + 1 ≤ n ∧ n ≤ B_max ∧ isRough z n) :
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) =
      ((T.filter Nat.Prime).card : ℤ) :=
  wide_band_guarded_fourthRoot_bipartite_exact_identity hc1 hz_le hc_le_sq hB_cube hz4
    (fun n hn => let ⟨h2, hlo, hhi, hr⟩ := hT n hn; ⟨h2, hlo, hhi, isGuardedRough_of_isRough hr⟩)

-- ============================================================================
-- Section 3: All-`C ≥ 1` Guarded 3D Cubic Shell Zero-Slack Identity
-- ============================================================================

/-- Guarded fourth-root rough carrier on the 3D cubic shell `(C^3, (C+1)^3)`. -/
noncomputable def guardedCubicShellCarrier (C z : ℕ) : Finset ℕ :=
  (Finset.Icc (C ^ 3 + 1) ((C + 1) ^ 3 - 1)).filter (fun n => isGuardedRough z n)

/-- **All-`C ≥ 1` Guarded 3D Cubic-Shell Exact Zero-Slack Theorem (`NSC-15`):**
    Removes BOTH the `2 ≤ C` restriction AND the near-diagonal semiprime remainder from
    `cubic_shell_fourthRoot_bipartite_exact_identity` — holds with **ZERO slack for ALL `C ≥ 1`**
    (including `C = 1`, `[2..7]`, where `2 ∈ B` has `2^2 = 4 > 2`)! -/
theorem cubic_shell_guarded_zero_slack_all_C {C z : ℕ}
    (hC : 1 ≤ C) (hz_le : z ≤ C) (hz4 : (C + 1) ^ 3 - 1 < (z + 1) ^ 4) :
    let B_max := (C + 1) ^ 3 - 1
    let T := guardedCubicShellCarrier C z
    let A := primeBand z C
    let B := primeBand C (Nat.sqrt B_max)
    (T.card : ℤ) - (∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)) +
      (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)) =
      ((T.filter Nat.Prime).card : ℤ) := by
  intro B_max T A B
  have hB_eq : B_max = C ^ 3 + 3 * C ^ 2 + 3 * C := by
    have : (C + 1) ^ 3 = C ^ 3 + 3 * C ^ 2 + 3 * C + 1 := by ring
    dsimp [B_max]; lia
  have hC_sq : C ≤ Nat.sqrt B_max := Nat.le_sqrt.mpr (by nlinarith)
  have hB_lt : B_max < (C + 1) ^ 3 := by dsimp [B_max]; nlinarith
  refine wide_band_guarded_fourthRoot_bipartite_exact_identity hC hz_le hC_sq hB_lt hz4 ?_
  intro n hn
  obtain ⟨hIcc, hr⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIcc
  have hge2 : 2 ≤ n := by nlinarith
  have hlo_band : (C - 1) * C ^ 2 + 1 ≤ n := by
    have hsub : (C - 1) * C ^ 2 ≤ C ^ 3 := by
      calc (C - 1) * C ^ 2 ≤ C * C ^ 2 := Nat.mul_le_mul_right (C ^ 2) (Nat.sub_le C 1)
        _ = C ^ 3 := by ring
    lia
  exact ⟨hge2, hlo_band, hhi, hr⟩

-- ============================================================================
-- Section 4: `LAW-5`-Clean Bipartite Gap-Cap, Shift-Bound & `A.7` Middle Replay
-- ============================================================================

/-- **`LAW-5`-Clean Guarded Bipartite Gap-Cap & Legal Shift Bound (Upgrades `shift_bound_of_rq_tq`):**
    If ANY subset `T ⊆ (P, P + 2 H]` of guarded `z`-rough integers (`P ≥ 2`, `P + 2 H < (z + 1)^4`,
    `z ≤ c ≤ ⌊√(P + 2 H)⌋`) has strictly positive guarded fourth-root bipartite balance
    `|T| + E_bip > Σ_own`, then `T` contains a prime — unconditionally forcing `Q ≤ P + 2 H`
    and bounding every legal forward-frame shift `s < H` (`LAW-5`-clean, `0` quarantined imports)! -/
theorem nextPrime_le_and_shift_lt_of_guarded_bipartite_margin {P Q H z c s : ℕ}
    (T : Finset ℕ) (hP : 2 ≤ P) (hQ : IsNextPrimeAboveCutoff P Q) (hstop : P + 3 + 2 * s ≤ Q + 1)
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt (P + 2 * H)) (hz4 : P + 2 * H < (z + 1) ^ 4)
    (hT : ∀ n ∈ T, P < n ∧ n ≤ P + 2 * H ∧ isGuardedRough z n)
    (hmargin :
      let A := primeBand z c
      let B := primeBand c (Nat.sqrt (P + 2 * H))
      (∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)) <
        (T.card : ℤ) + (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ))) :
    Q ≤ P + 2 * H ∧ s < H := by
  have hlb := general_guarded_fourthRoot_bipartite_lower_bound (T := T) (B_max := P + 2 * H)
    hz_le hc_le hz4 (fun n hn => let ⟨hlo, hhi, hr⟩ := hT n hn; ⟨by lia, hhi, hr⟩)
  have hposZ : (0 : ℤ) < ((T.filter Nat.Prime).card : ℤ) := by linarith
  have hpos : 0 < (T.filter Nat.Prime).card := by exact_mod_cast hposZ
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos
  obtain ⟨hnT, hn_pr⟩ := Finset.mem_filter.mp hn
  obtain ⟨hlo, hhi, _⟩ := hT n hnT
  have hQ_le_n : Q ≤ n := by
    by_contra hgt
    exact hQ.2.2 n hlo (lt_of_not_ge hgt) hn_pr
  have hQ_le : Q ≤ P + 2 * H := le_trans hQ_le_n hhi
  exact ⟨hQ_le, by lia⟩

/-- Clean-spine `A.7` One-Arm Ratchet Repeating Middle index interval `[P/8, 3P/8]`. -/
def cleanMiddleIndices (P : ℕ) : Finset ℕ :=
  Finset.Icc (P / 8) (3 * P / 8)

/-- **`LAW-5`-Clean `A.7` Middle-Core Reset Retention & Loss Bound (Replaces `replayed_middle`):**
    On any prime reset `P < Q` with certified gap `Q - P ≤ B`, the retained Repeating Middle core
    `C = cleanMiddleIndices P ∩ cleanMiddleIndices Q = [Q/8, 3P/8]` obeys exact cardinality bounds
    `2 P + 1 ≤ 8 |C| + B` and `8 (|cleanMiddleIndices P| - |C|) ≤ B + 7` (pure `ℕ`, `LAW-5`-clean)! -/
theorem clean_replayed_middle {P Q B : ℕ} (hPQ : P ≤ Q) (hgap : Q - P ≤ B) :
    let C := cleanMiddleIndices P ∩ cleanMiddleIndices Q
    C = Finset.Icc (Q / 8) (3 * P / 8) ∧
    (∀ T : ℕ, P ≤ T → T ≤ Q → ∀ i ∈ C, i ∈ cleanMiddleIndices T) ∧
    2 * P + 1 ≤ 8 * C.card + B ∧
    8 * ((cleanMiddleIndices P).card - C.card) ≤ B + 7 := by
  intro C
  have hP8_le : P / 8 ≤ Q / 8 := Nat.div_le_div_right hPQ
  have h3P_le : 3 * P / 8 ≤ 3 * Q / 8 := Nat.div_le_div_right (Nat.mul_le_mul_left 3 hPQ)
  have hI : C = Finset.Icc (Q / 8) (3 * P / 8) := by
    ext i
    simp only [C, cleanMiddleIndices, Finset.mem_inter, Finset.mem_Icc]
    lia
  have hmid : ∀ T : ℕ, P ≤ T → T ≤ Q → ∀ i ∈ C, i ∈ cleanMiddleIndices T := by
    intro T hPT hTQ i hi
    rw [hI, Finset.mem_Icc] at hi
    exact Finset.mem_Icc.mpr ⟨le_trans (Nat.div_le_div_right hTQ) hi.1,
      le_trans hi.2 (Nat.div_le_div_right (Nat.mul_le_mul_left 3 hPT))⟩
  have hCcard : C.card = 3 * P / 8 + 1 - Q / 8 := by rw [hI, Nat.card_Icc]
  have hPcard : (cleanMiddleIndices P).card = 3 * P / 8 + 1 - P / 8 := by
    rw [cleanMiddleIndices, Nat.card_Icc]
  have h3P_div := Nat.div_add_mod (3 * P) 8
  have h3P_mod : 3 * P % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hQ_div := Nat.div_add_mod Q 8
  have hP_div := Nat.div_add_mod P 8
  have hP_mod : P % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hbound1 : 2 * P + 1 ≤ 8 * C.card + B := by rw [hCcard]; lia
  have hbound2 : 8 * ((cleanMiddleIndices P).card - C.card) ≤ B + 7 := by
    rw [hPcard, hCcard]; lia
  exact ⟨hI, hmid, hbound1, hbound2⟩

/-- **Wide-Band Reflected Goldbach Witness Theorem (`NSC-15` + `H1`):**
    On ANY wide-band subset `T_E` of guarded `z`-rough integers `u ∈ [max 2 ((c-1)c^2+1), B_max]`
    whose Goldbach complements `E - u` are prime (`u < E`), positive guarded fourth-root bipartite
    balance unconditionally witnesses `HasGoldbachPair E` (exact zero-slack identity)! -/
theorem hasGoldbachPair_of_wideBand_guarded_bipartite_margin {E z c B_max : ℕ}
    (T_E : Finset ℕ) (hc1 : 1 ≤ c) (hz_le : z ≤ c) (hc_le_sq : c ≤ Nat.sqrt B_max)
    (hB_cube : B_max < (c + 1) ^ 3) (hz4 : B_max < (z + 1) ^ 4)
    (hT : ∀ u ∈ T_E, 2 ≤ u ∧ (c - 1) * c ^ 2 + 1 ≤ u ∧ u ≤ B_max ∧
      isGuardedRough z u ∧ u < E ∧ Nat.Prime (E - u))
    (hmargin :
      let A := primeBand z c
      let B := primeBand c (Nat.sqrt B_max)
      (∑ p ∈ A ∪ B, ((guardedOwnerFiber T_E p).card : ℤ)) <
        (T_E.card : ℤ) + (∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T_E p q).card : ℤ))) :
    HasGoldbachPair E := by
  have heq := wide_band_guarded_fourthRoot_bipartite_exact_identity (T := T_E)
    hc1 hz_le hc_le_sq hB_cube hz4
    (fun u hu => let ⟨h2, hlo, hhi, hr, _, _⟩ := hT u hu; ⟨h2, hlo, hhi, hr⟩)
  have hposZ : (0 : ℤ) < ((T_E.filter Nat.Prime).card : ℤ) := by linarith
  have hpos : 0 < (T_E.filter Nat.Prime).card := by exact_mod_cast hposZ
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  obtain ⟨huT, hu_pr⟩ := Finset.mem_filter.mp hu
  obtain ⟨_, _, _, _, hu_lt, hcomp_pr⟩ := hT u huT
  rcases le_or_gt (E - u) u with hle | hgt
  · refine ⟨E - u, hcomp_pr.two_le, by lia, hcomp_pr, ?_⟩
    have hsub : E - (E - u) = u := by lia
    rw [hsub]; exact hu_pr
  · exact ⟨u, hu_pr.two_le, by lia, hu_pr, hcomp_pr⟩

#print axioms isGuardedRough_of_isRough
#print axioms sum_guardedOwnerFiber_eq_sum_guardedDivSet
#print axioms sum_guardedPairFiber_eq_sum_mul_guardedDivSet
#print axioms carrier_guarded_bipartite_lower_bound
#print axioms carrier_guarded_bipartite_eq_of_split
#print axioms prime_iff_guardedDivSet_zero_of_rough
#print axioms guardedDivSet_card_le_three
#print axioms general_guarded_fourthRoot_bipartite_lower_bound
#print axioms wide_band_guarded_fourthRoot_bipartite_exact_identity
#print axioms wide_band_guarded_bipartite_exact_of_isRough
#print axioms cubic_shell_guarded_zero_slack_all_C
#print axioms nextPrime_le_and_shift_lt_of_guarded_bipartite_margin
#print axioms clean_replayed_middle
#print axioms hasGoldbachPair_of_wideBand_guarded_bipartite_margin

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
