module

public import Goldbach.Research.PairedContinuation.LegendreExactSpeciesAndOverlapCreditBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreExactSpeciesAndOverlapCreditBridge

@[expose] public section

/-!
# `21-M2` — Pure-`ℕ`/`ℤ`/`ℚ` Centered Divisor Phase, Even-Depth Bonferroni & Growing-Wheel Bridge
Pure discrete (`LAW-4` / `LAW-5`, zero floating-point/analytic imports, zero choice) bridge:
exact `Finset.powerset` inclusion-exclusion & centered divisor remainder identity, all-`r`
even-depth anchored-core + tail & coset-bisected product Bonferroni upper bounds with exact
centered fractional-part decomposition, growing-wheel / `δ = 0` zero-narrow-band credited
prime-existence receivers, and the Pillar-13 export bundle.
-/

-- SECTION 1: PURE `Finset.powerset` INCLUSION-EXCLUSION & CENTERED DIVISOR IDENTITY

/-- Count of integers in `(a, b]` not divisible by any element of `S`. -/
def sieveCoprimeCount (S : Finset ℕ) (a b : ℕ) : ℕ :=
  ((Finset.Ioc a b).filter (fun u => ∀ p ∈ S, ¬ p ∣ u)).card
/-- Exact rational Euler density `∏_{p ∈ S} (1 - 1 / p)`. -/
def sieveDensity (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 - (1 : ℚ) / (p : ℚ))

private theorem sieveCoprimeCount_filter_dvd_eq (S_core : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hcop : ∀ p ∈ S_core, Nat.Coprime p d) (a b : ℕ) :
    ((Finset.Ioc a b).filter (fun u => (∀ p ∈ S_core, ¬ p ∣ u) ∧ d ∣ u)).card =
      sieveCoprimeCount S_core (a / d) (b / d) := by
  unfold sieveCoprimeCount
  refine Finset.card_bij (fun u _ => u / d) (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ heq => ?_) (fun v hv => ?_)
  · obtain ⟨huIoc, hclr, hdvd⟩ := Finset.mem_filter.mp hu; obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp huIoc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr
      ((Nat.div_mul_cancel hdvd).symm ▸ hlo), Nat.div_le_div_right hhi⟩,
      fun p hp hpv => hclr p hp (dvd_trans hpv ⟨d, (Nat.div_mul_cancel hdvd).symm⟩)⟩
  · rw [← Nat.div_mul_cancel (Finset.mem_filter.mp hu₁).2.2, heq, Nat.div_mul_cancel (Finset.mem_filter.mp hu₂).2.2]
  · obtain ⟨hvIoc, hclr⟩ := Finset.mem_filter.mp hv; obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hvIoc
    exact ⟨v * d, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hd).mp hlo, (Nat.le_div_iff_mul_le hd).mp hhi⟩,
      fun p hp hpvd => hclr p hp ((hcop p hp).dvd_of_dvd_mul_right hpvd), dvd_mul_left d v⟩,
      Nat.mul_div_cancel v hd⟩
/-- Exact count of multiples of `d > 0` in `(a, b]`: `⌊b / d⌋ - ⌊a / d⌋`. -/
theorem divisible_Ioc_card_eq (a b d : ℕ) (hab : a ≤ b) (hd : 0 < d) :
    ((Finset.Ioc a b).filter (fun u => d ∣ u)).card = b / d - a / d := by
  have _ := hab
  simpa [sieveCoprimeCount, Nat.card_Ioc] using sieveCoprimeCount_filter_dvd_eq ∅ hd (by simp) a b

private theorem prod_pos_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : 0 < ∏ p ∈ s, p :=
  Finset.prod_pos fun p hp => (hs p hp).pos
private theorem prod_dvd_iff_forall_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (u : ℕ) :
    (∏ p ∈ s, p) ∣ u ↔ ∀ p ∈ s, p ∣ u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hp_pr := hs p (Finset.mem_insert_self p s)
    have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp]
    refine ⟨fun hdvd q hq => (Finset.mem_insert.mp hq).elim (fun h => h ▸ dvd_trans (dvd_mul_right _ _) hdvd)
        (fun hqs => (ih hs_pr).mp (dvd_trans (dvd_mul_left _ _) hdvd) q hqs), fun hall => ?_⟩
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp_pr (hs_pr q hq)).mpr fun heq => hp (heq ▸ hq)
    exact hcop.mul_dvd_of_dvd_of_dvd (hall p (Finset.mem_insert_self p s))
      ((ih hs_pr).mpr fun q hq => hall q (Finset.mem_insert_of_mem hq))
private theorem prod_one_sub_eq_powerset_sum {R : Type*} [CommRing R] (S : Finset ℕ) (g : ℕ → R) :
    ∏ p ∈ S, (1 - g p) = ∑ s ∈ S.powerset, (-1 : R) ^ s.card * ∏ p ∈ s, g p := by
  calc ∏ p ∈ S, (1 - g p) = ∏ p ∈ S, (-g p + 1) := Finset.prod_congr rfl fun p _ => by ring
    _ = ∑ s ∈ S.powerset, (∏ p ∈ s, (-g p)) * (∏ p ∈ S \ s, (1 : R)) := Finset.prod_add _ _ S
    _ = ∑ s ∈ S.powerset, (-1 : R) ^ s.card * ∏ p ∈ s, g p :=
        Finset.sum_congr rfl fun s _ => by rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
private theorem sieveDensity_eq_powerset_sum (S : Finset ℕ) :
    sieveDensity S = ∑ s ∈ S.powerset, (-1 : ℚ) ^ s.card / ∏ p ∈ s, (p : ℚ) := by
  unfold sieveDensity; rw [prod_one_sub_eq_powerset_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
private theorem prod_dvd_indicator_eq (s : Finset ℕ) (u : ℕ) :
    ∏ p ∈ s, (if p ∣ u then (1 : ℤ) else 0) = if ∀ p ∈ s, p ∣ u then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp | insert p s hp ih => rw [Finset.prod_insert hp, ih]; by_cases hpu : p ∣ u <;> simp [hpu]
private theorem prod_not_dvd_indicator_eq (S : Finset ℕ) (u : ℕ) :
    ∏ p ∈ S, (1 - if p ∣ u then (1 : ℤ) else 0) = if ∀ p ∈ S, ¬ p ∣ u then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp | insert p S hp ih => rw [Finset.prod_insert hp, ih]; by_cases hpu : p ∣ u <;> simp [hpu]
private theorem coprime_indicator_eq_powerset_sum (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (u : ℕ) :
    (if ∀ p ∈ S, ¬ p ∣ u then (1 : ℤ) else 0) =
      ∑ s ∈ S.powerset, (-1 : ℤ) ^ s.card * (if (∏ p ∈ s, p) ∣ u then (1 : ℤ) else 0) := by
  rw [← prod_not_dvd_indicator_eq S u, prod_one_sub_eq_powerset_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [prod_dvd_indicator_eq s u]; congr 1
  exact if_congr (prod_dvd_iff_forall_dvd (fun p hp => hS p (Finset.mem_powerset.mp hs hp)) u).symm rfl rfl

/-- **Exact Inclusion-Exclusion (`Run 25 B`):** pure `Finset.powerset` coprime count on `(a, b]`. -/
theorem sieveCoprimeCount_eq_inclusionExclusion (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (a b : ℕ) (hab : a ≤ b) :
    (sieveCoprimeCount S a b : ℤ) =
      ∑ s ∈ S.powerset, (-1 : ℤ) ^ s.card * (((b / ∏ p ∈ s, p : ℕ) : ℤ) - ((a / ∏ p ∈ s, p : ℕ) : ℤ)) := by
  have hcard : (sieveCoprimeCount S a b : ℤ) =
      ∑ u ∈ Finset.Ioc a b, (if ∀ p ∈ S, ¬ p ∣ u then (1 : ℤ) else 0) := by
    unfold sieveCoprimeCount; rw [Finset.sum_boole]
  rw [hcard, Finset.sum_congr rfl fun u _ => coprime_indicator_eq_powerset_sum S hS u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.mul_sum, Finset.sum_boole,
    divisible_Ioc_card_eq a b (∏ p ∈ s, p) hab (prod_pos_of_primes fun p hp => hS p (Finset.mem_powerset.mp hs hp)),
    Nat.cast_sub (Nat.div_le_div_right hab)]

private theorem sieveCoprimeCount_eq_inclusionExclusion_rat (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (a b : ℕ) (hab : a ≤ b) :
    (sieveCoprimeCount S a b : ℚ) =
      ∑ s ∈ S.powerset, (-1 : ℚ) ^ s.card * (((b / ∏ p ∈ s, p : ℕ) : ℚ) - ((a / ∏ p ∈ s, p : ℕ) : ℚ)) := by
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_sub] using
    congrArg (Int.cast (R := ℚ)) (sieveCoprimeCount_eq_inclusionExclusion S hS a b hab)
private theorem rat_div_sub_eq_main_add_rem {a b d : ℕ} (hab : a ≤ b) (hd : 0 < d) :
    ((b / d : ℕ) : ℚ) - ((a / d : ℕ) : ℚ) =
      ((b - a : ℕ) : ℚ) / (d : ℚ) + (((a % d : ℕ) : ℚ) / (d : ℚ) - ((b % d : ℕ) : ℚ) / (d : ℚ)) := by
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have ha : (d : ℚ) * ((a / d : ℕ) : ℚ) + ((a % d : ℕ) : ℚ) = (a : ℚ) := by exact_mod_cast Nat.div_add_mod a d
  have hb : (d : ℚ) * ((b / d : ℕ) : ℚ) + ((b % d : ℕ) : ℚ) = (b : ℚ) := by exact_mod_cast Nat.div_add_mod b d
  rw [Nat.cast_sub hab]; field_simp [hdq]; linarith

/-- **Centered Divisor Remainder Identity (`Run 25 B`):** exact rational deviation from `sieveDensity S * (b - a)`. -/
theorem sieveCoprimeCount_centered_divisor_identity (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (a b : ℕ) (hab : a ≤ b) :
    (sieveCoprimeCount S a b : ℚ) - sieveDensity S * ((b - a : ℕ) : ℚ) =
      ∑ s ∈ S.powerset, (-1 : ℚ) ^ s.card *
        (((a % ∏ p ∈ s, p : ℕ) : ℚ) / (∏ p ∈ s, (p : ℚ)) -
         ((b % ∏ p ∈ s, p : ℕ) : ℚ) / (∏ p ∈ s, (p : ℚ))) := by
  rw [sieveCoprimeCount_eq_inclusionExclusion_rat S hS a b hab,
    sieveDensity_eq_powerset_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hterm := rat_div_sub_eq_main_add_rem (d := ∏ p ∈ s, p) hab
    (prod_pos_of_primes fun p hp => hS p (Finset.mem_powerset.mp hs hp))
  rw [Nat.cast_prod] at hterm; rw [hterm]; ring

-- SECTION 2: ALL-`r` EVEN-DEPTH ANCHORED-CORE + TAIL & COSET-BISECTED BONFERRONI

/-- Exact all-`m` Pascal alternating binomial sum for `1 ≤ k`. -/
theorem alt_choose_sum_eq (k m : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (Nat.choose k j : ℤ) =
      (-1 : ℤ) ^ m * (Nat.choose (k - 1) m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpas : Nat.choose k (m + 1) = Nat.choose (k - 1) m + Nat.choose (k - 1) (m + 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel hk).symm]
      rw [Nat.choose_succ_succ]
    rw [hpas]; push_cast; ring
private theorem bonferroni_evenDepth_zero (r : ℕ) :
    ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (Nat.choose 0 j : ℤ) = 1 := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by simp [Nat.choose_zero_succ]]; simp
/-- **Even-Depth Bonferroni Indicator Inequality (`Run 26 B2`):** exact `≥` at every depth `2 * r`. -/
theorem bonferroni_evenDepth_indicator_le (k r : ℕ) :
    (if k = 0 then (1 : ℤ) else 0) ≤
      ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (Nat.choose k j : ℤ) := by
  cases k with
  | zero => rw [bonferroni_evenDepth_zero]; simp
  | succ k' =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [alt_choose_sum_eq (k' + 1) (2 * r) (Nat.succ_pos k'), Nat.add_sub_cancel, pow_mul,
      show ((-1 : ℤ) ^ 2) ^ r = 1 by norm_num, one_mul]; exact Nat.cast_nonneg _
/-- Exact equality of the even-depth `2 * r` Bonferroni sum whenever `k ≤ 2 * r`. -/
theorem bonferroni_evenDepth_indicator_eq_of_le (k r : ℕ) (hk : k ≤ 2 * r) :
    ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (Nat.choose k j : ℤ) = if k = 0 then (1 : ℤ) else 0 := by
  cases k with
  | zero => rw [bonferroni_evenDepth_zero]; simp
  | succ k' =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [alt_choose_sum_eq (k' + 1) (2 * r) (Nat.succ_pos k'), Nat.add_sub_cancel,
      Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk)]; simp
/-- Depth-2 (`r = 1`) explicit formula `1 - k + C(k, 2)`. -/
theorem bonferroni_depth2_indicator_eq (k : ℕ) :
    ∑ j ∈ Finset.range 3, (-1 : ℤ) ^ j * (Nat.choose k j : ℤ) = 1 - (k : ℤ) + (Nat.choose k 2 : ℤ) := by
  simp [Finset.sum_range_succ]; ring
/-- Depth-2 (`r = 1`) specialization of `bonferroni_evenDepth_indicator_le`. -/
theorem bonferroni_depth2_indicator_le (k : ℕ) :
    (if k = 0 then (1 : ℤ) else 0) ≤ 1 - (k : ℤ) + (Nat.choose k 2 : ℤ) := by
  rw [← bonferroni_depth2_indicator_eq]; exact bonferroni_evenDepth_indicator_le k 1
/-- Even-depth `2 * r` Bonferroni tail indicator on a finite prime set `T`. -/
def bonferroniTailIndicator (T : Finset ℕ) (r u : ℕ) : ℤ :=
  ∑ t ∈ T.powerset.filter (fun t => t.card ≤ 2 * r), (-1 : ℤ) ^ t.card * (if (∏ p ∈ t, p) ∣ u then (1 : ℤ) else 0)
private theorem bonferroniTailIndicator_eq_choose_sum (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) (r u : ℕ) :
    bonferroniTailIndicator T r u =
      ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (Nat.choose (T.filter (fun p => p ∣ u)).card j : ℤ) := by
  let D := T.filter (fun p => p ∣ u)
  have hset : (T.powerset.filter (fun t => t.card ≤ 2 * r)).filter (fun t => (∏ p ∈ t, p) ∣ u) =
      (Finset.range (2 * r + 1)).biUnion (fun j => D.powersetCard j) := by
    ext t; simp only [D, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨htT, hc⟩, hdvd⟩ => ⟨t.card, Nat.lt_succ_of_le hc, fun p hp => Finset.mem_filter.mpr
        ⟨htT hp, (prod_dvd_iff_forall_dvd (fun q hq => hT q (htT hq)) u).mp hdvd p hp⟩, rfl⟩,
      fun ⟨_, hj, htD, hc⟩ => ⟨⟨fun p hp => (Finset.mem_filter.mp (htD hp)).1, hc ▸ Nat.le_of_lt_succ hj⟩,
        (prod_dvd_iff_forall_dvd (fun q hq => hT q (Finset.mem_filter.mp (htD hq)).1) u).mpr
          fun p hp => (Finset.mem_filter.mp (htD hp)).2⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 1) : Set ℕ) (fun j => D.powersetCard j) :=
    fun _ _ _ _ hij => Finset.disjoint_left.mpr fun t hti htj =>
      hij ((Finset.mem_powersetCard.mp hti).2.symm.trans (Finset.mem_powersetCard.mp htj).2)
  calc bonferroniTailIndicator T r u
      = ∑ t ∈ T.powerset.filter (fun t => t.card ≤ 2 * r), if (∏ p ∈ t, p) ∣ u then (-1 : ℤ) ^ t.card else 0 :=
          Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
    _ = ∑ j ∈ Finset.range (2 * r + 1), ∑ t ∈ D.powersetCard j, (-1 : ℤ) ^ t.card := by
          rw [← Finset.sum_filter, hset, Finset.sum_biUnion hdisj]
    _ = ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (Nat.choose D.card j : ℤ) :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_powersetCard.mp ht).2],
              Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
private theorem coprime_indicator_le_bonferroniTailIndicator (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) (r u : ℕ) :
    (if ∀ p ∈ T, ¬ p ∣ u then (1 : ℤ) else 0) ≤ bonferroniTailIndicator T r u := by
  rw [bonferroniTailIndicator_eq_choose_sum T hT r u]
  have hiff : (∀ p ∈ T, ¬ p ∣ u) ↔ (T.filter (fun p => p ∣ u)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simpa only [hiff] using bonferroni_evenDepth_indicator_le (T.filter (fun p => p ∣ u)).card r
private theorem coprime_union_indicator (A B : Finset ℕ) (u : ℕ) :
    (if ∀ p ∈ A ∪ B, ¬ p ∣ u then (1 : ℤ) else 0) =
      (if ∀ p ∈ A, ¬ p ∣ u then (1 : ℤ) else 0) * (if ∀ p ∈ B, ¬ p ∣ u then (1 : ℤ) else 0) := by
  have hiff : (∀ p ∈ A ∪ B, ¬ p ∣ u) ↔ (∀ p ∈ A, ¬ p ∣ u) ∧ (∀ p ∈ B, ¬ p ∣ u) :=
    ⟨fun h => ⟨fun p hp => h p (Finset.mem_union_left _ hp), fun p hp => h p (Finset.mem_union_right _ hp)⟩,
     fun ⟨ha, hb⟩ p hp => (Finset.mem_union.mp hp).elim (ha p) (hb p)⟩
  rw [if_congr hiff rfl rfl, ite_and]; split_ifs <;> norm_num
private theorem prod_coprime_of_disjoint_primes {t₁ t₂ : Finset ℕ}
    (h1 : ∀ p ∈ t₁, Nat.Prime p) (h2 : ∀ q ∈ t₂, Nat.Prime q) (hd : Disjoint t₁ t₂) :
    Nat.Coprime (∏ p ∈ t₁, p) (∏ q ∈ t₂, q) :=
  Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes (h1 p hp) (h2 q hq)).mpr fun heq => Finset.disjoint_left.mp hd hp (heq ▸ hq)

/-- **Coset-Bisected Product Bonferroni Upper Bound (`Run 26 B2`):** covers Dual-Core Absorption and Product Depth-2. -/
theorem anchoredCore_cosetBisected_product_upper_bound (S_core B₁ B₂ : Finset ℕ)
    (hD1 : Disjoint S_core B₁) (hD2 : Disjoint S_core B₂) (hD12 : Disjoint B₁ B₂)
    (hPr : ∀ p ∈ S_core ∪ B₁ ∪ B₂, Nat.Prime p) (a b r₁ r₂ : ℕ) (hab : a ≤ b) :
    (sieveCoprimeCount (S_core ∪ B₁ ∪ B₂) a b : ℤ) ≤
      ∑ t₁ ∈ B₁.powerset.filter (fun t => t.card ≤ 2 * r₁),
        ∑ t₂ ∈ B₂.powerset.filter (fun t => t.card ≤ 2 * r₂), (-1 : ℤ) ^ (t₁.card + t₂.card) *
          (sieveCoprimeCount S_core (a / ((∏ p ∈ t₁, p) * (∏ p ∈ t₂, p)))
            (b / ((∏ p ∈ t₁, p) * (∏ p ∈ t₂, p))) : ℤ) := by
  have _ := hab
  have hCore : ∀ p ∈ S_core, Nat.Prime p := fun p hp => hPr p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have hB1 : ∀ p ∈ B₁, Nat.Prime p := fun p hp => hPr p (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
  have hB2 : ∀ p ∈ B₂, Nat.Prime p := fun p hp => hPr p (Finset.mem_union_right _ hp)
  calc (sieveCoprimeCount (S_core ∪ B₁ ∪ B₂) a b : ℤ)
      = ∑ u ∈ Finset.Ioc a b, (if ∀ p ∈ S_core ∪ B₁ ∪ B₂, ¬ p ∣ u then (1 : ℤ) else 0) := by
          unfold sieveCoprimeCount; rw [Finset.sum_boole]
    _ ≤ ∑ u ∈ Finset.Ioc a b, (if ∀ p ∈ S_core, ¬ p ∣ u then (1 : ℤ) else 0) *
          (bonferroniTailIndicator B₁ r₁ u * bonferroniTailIndicator B₂ r₂ u) :=
        Finset.sum_le_sum fun u _ => by
          rw [coprime_union_indicator, coprime_union_indicator, mul_assoc]
          have h1 := coprime_indicator_le_bonferroniTailIndicator B₁ hB1 r₁ u
          have h2 := coprime_indicator_le_bonferroniTailIndicator B₂ hB2 r₂ u
          have h1nn : (0 : ℤ) ≤ if ∀ p ∈ B₁, ¬ p ∣ u then 1 else 0 := by split_ifs <;> norm_num
          have h2nn : (0 : ℤ) ≤ if ∀ p ∈ B₂, ¬ p ∣ u then 1 else 0 := by split_ifs <;> norm_num
          exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h2nn (le_trans h1nn h1)) (by split_ifs <;> norm_num)
    _ = ∑ u ∈ Finset.Ioc a b, ∑ t₁ ∈ B₁.powerset.filter (fun t => t.card ≤ 2 * r₁),
          ∑ t₂ ∈ B₂.powerset.filter (fun t => t.card ≤ 2 * r₂), (-1 : ℤ) ^ (t₁.card + t₂.card) *
            (if (∀ p ∈ S_core, ¬ p ∣ u) ∧ ((∏ p ∈ t₁, p) * (∏ p ∈ t₂, p)) ∣ u then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun u _ => by
          unfold bonferroniTailIndicator; rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₁ ht₁ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
          have ht1 := Finset.mem_powerset.mp (Finset.mem_filter.mp ht₁).1; have ht2 := Finset.mem_powerset.mp (Finset.mem_filter.mp ht₂).1
          have hcop12 := prod_coprime_of_disjoint_primes (fun p hp => hB1 p (ht1 hp)) (fun q hq => hB2 q (ht2 hq)) (Disjoint.mono ht1 ht2 hD12)
          have hiff : ((∏ p ∈ t₁, p) * (∏ p ∈ t₂, p)) ∣ u ↔ (∏ p ∈ t₁, p) ∣ u ∧ (∏ p ∈ t₂, p) ∣ u :=
            ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩, fun ⟨h1, h2⟩ => hcop12.mul_dvd_of_dvd_of_dvd h1 h2⟩
          rw [pow_add, if_congr (and_congr_right fun _ => hiff) rfl rfl]; split_ifs <;> simp_all
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
        have ht1 := Finset.mem_powerset.mp (Finset.mem_filter.mp ht₁).1; have ht2 := Finset.mem_powerset.mp (Finset.mem_filter.mp ht₂).1
        have ht1_pr : ∀ p ∈ t₁, Nat.Prime p := fun p hp => hB1 p (ht1 hp); have ht2_pr : ∀ p ∈ t₂, Nat.Prime p := fun p hp => hB2 p (ht2 hp)
        have hpos := Nat.mul_pos (prod_pos_of_primes ht1_pr) (prod_pos_of_primes ht2_pr)
        have hcop : ∀ p ∈ S_core, Nat.Coprime p ((∏ q ∈ t₁, q) * (∏ q ∈ t₂, q)) := fun p hp =>
          (Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes (hCore p hp) (ht1_pr q hq)).mpr fun heq => Finset.disjoint_left.mp hD1 hp (heq ▸ ht1 hq)).mul_right
          (Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes (hCore p hp) (ht2_pr q hq)).mpr fun heq => Finset.disjoint_left.mp hD2 hp (heq ▸ ht2 hq))
        rw [← Finset.mul_sum, Finset.sum_boole, sieveCoprimeCount_filter_dvd_eq S_core hpos hcop a b]
/-- **Anchored-Core + Even-Depth Tail Bonferroni Upper Bound (`Run 26 B2`):** exact core `S_core` + depth-`2 * r` tail. -/
theorem anchoredCore_evenDepthTail_upper_bound (S_core S_tail : Finset ℕ)
    (hDisj : Disjoint S_core S_tail) (hPr : ∀ p ∈ S_core ∪ S_tail, Nat.Prime p) (a b r : ℕ) (hab : a ≤ b) :
    (sieveCoprimeCount (S_core ∪ S_tail) a b : ℤ) ≤
      ∑ t ∈ S_tail.powerset.filter (fun t => t.card ≤ 2 * r),
        (-1 : ℤ) ^ t.card * (sieveCoprimeCount S_core (a / ∏ p ∈ t, p) (b / ∏ p ∈ t, p) : ℤ) := by
  have h := anchoredCore_cosetBisected_product_upper_bound S_core S_tail ∅ hDisj
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (by simpa using hPr) a b r 0 hab
  have hf : (∅ : Finset ℕ).powerset.filter (fun t => t.card ≤ 2 * 0) = {∅} := by ext t; simp
  rw [hf] at h; simpa using h
/-- **Centered Fractional-Part Identity (`Nat.div_div_eq_div_mul`):** main density + exact centered remainder. -/
theorem anchoredCore_evenDepthTail_centered_identity (S_core S_tail : Finset ℕ)
    (hCore : ∀ p ∈ S_core, Nat.Prime p) (hTail : ∀ p ∈ S_tail, Nat.Prime p) (a b r : ℕ) (hab : a ≤ b) :
    (∑ t ∈ S_tail.powerset.filter (fun t => t.card ≤ 2 * r),
        (-1 : ℚ) ^ t.card * (sieveCoprimeCount S_core (a / ∏ p ∈ t, p) (b / ∏ p ∈ t, p) : ℚ)) =
      sieveDensity S_core * (∑ t ∈ S_tail.powerset.filter (fun t => t.card ≤ 2 * r),
          (-1 : ℚ) ^ t.card / ∏ p ∈ t, (p : ℚ)) * ((b - a : ℕ) : ℚ) +
      ∑ t ∈ S_tail.powerset.filter (fun t => t.card ≤ 2 * r),
        ∑ s ∈ S_core.powerset, (-1 : ℚ) ^ (t.card + s.card) *
          (((a % ((∏ p ∈ t, p) * (∏ p ∈ s, p)) : ℕ) : ℚ) / ((∏ p ∈ t, (p : ℚ)) * (∏ p ∈ s, (p : ℚ))) -
           ((b % ((∏ p ∈ t, p) * (∏ p ∈ s, p)) : ℕ) : ℚ) / ((∏ p ∈ t, (p : ℚ)) * (∏ p ∈ s, (p : ℚ)))) := by
  rw [sieveDensity_eq_powerset_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht_pr : ∀ p ∈ t, Nat.Prime p := fun p hp => hTail p (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 hp)
  rw [sieveCoprimeCount_eq_inclusionExclusion_rat S_core hCore (a / ∏ p ∈ t, p) (b / ∏ p ∈ t, p)
      (Nat.div_le_div_right hab), Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hterm := rat_div_sub_eq_main_add_rem (d := (∏ p ∈ t, p) * (∏ p ∈ s, p)) hab
    (Nat.mul_pos (prod_pos_of_primes ht_pr) (prod_pos_of_primes fun p hp => hCore p (Finset.mem_powerset.mp hs hp)))
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_prod] at hterm; rw [hterm, pow_add]; ring

-- SECTION 3: GROWING-WHEEL & `δ = 0` ZERO-NARROW-BAND CREDITED PRIME-EXISTENCE RECEIVERS

/-- Every finite prime wheel `S ⊆ [2, h]` upper-bounds `cofactorClearSet N h q`. -/
theorem cofactorClearSet_card_le_sieveCoprimeCount (N h q : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ h) :
    (cofactorClearSet N h q).card ≤ sieveCoprimeCount S (N * N / q) (((N + 1) * (N + 1) - 1) / q) :=
  Finset.card_le_card fun u hu => by
    obtain ⟨huIoc, hclr⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huIoc, fun p hp => hclr p (hS p hp).1 (hS p hp).2⟩
/-- Exact equality between `cofactorClearSet N h q` and `sieveCoprimeCount` over primes `≤ h`. -/
theorem cofactorClearSet_card_eq_sieveCoprimeCount_primesUpTo (N h q : ℕ) :
    (cofactorClearSet N h q).card =
      sieveCoprimeCount ((Finset.Icc 2 h).filter Nat.Prime) (N * N / q) (((N + 1) * (N + 1) - 1) / q) := by
  unfold cofactorClearSet sieveCoprimeCount; congr 1
  exact Finset.filter_congr fun u _ =>
    ⟨fun hclr p hp => hclr p (Finset.mem_filter.mp hp).2 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2,
     fun hs p hp hph => hs p (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hph⟩, hp⟩)⟩
/-- Growing-wheel debit upper bound: any `q`-indexed prime wheel `S q ⊆ [2, ⌊√N⌋]` bounds `headAlignedDebit`. -/
theorem headAlignedDebit_le_sum_sieveCoprimeCount (N : ℕ) (S : ℕ → Finset ℕ)
    (hS : ∀ q ∈ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime, ∀ p ∈ S q, Nat.Prime p ∧ p ≤ Nat.sqrt N) :
    headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) ≤
      ∑ q ∈ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime,
        sieveCoprimeCount (S q) (N * N / q) (((N + 1) * (N + 1) - 1) / q) :=
  Finset.sum_le_sum fun q hq => cofactorClearSet_card_le_sieveCoprimeCount N (Nat.sqrt N) q (S q) (hS q hq)
/-- **`δ = 0` Zero-Narrow-Band Credited Prime-Existence Receiver (`Run 26 B2`):** `D_narrow = 0` lift of `20-M2`. -/
theorem legendre_zeroNarrow_credited_prime_exists {N U_all C_lo : ℕ} (hN : 1 ≤ N)
    (hD : headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) ≤ U_all) (hC : C_lo ≤ overlapCredit N (Nat.sqrt N))
    (hmargin : U_all < (headSurvivors N (Nat.sqrt N)).card + C_lo) : ∃ p ∈ shellIoc N, Nat.Prime p :=
  legendre_credited_hybrid_prime_exists (D_narrow := 0) hN (by simpa using hD) hC (by simpa using hmargin)
/-- **Pure-`ℚ` Centered-Phase Credited Prime-Existence Receiver (`Run 25 B / Run 26 B2`).** -/
theorem legendre_centered_phase_prime_exists {N C_lo : ℕ} {mean_wide E_rem : ℚ} (hN : 1 ≤ N)
    (hC : C_lo ≤ overlapCredit N (Nat.sqrt N)) (hD : (headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) : ℚ) ≤ mean_wide + E_rem)
    (hmargin : E_rem < ((headSurvivors N (Nat.sqrt N)).card : ℚ) + (C_lo : ℚ) - mean_wide) :
    ∃ p ∈ shellIoc N, Nat.Prime p := by
  have hlt_q : (headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) : ℚ) <
      (((headSurvivors N (Nat.sqrt N)).card + C_lo : ℕ) : ℚ) := by push_cast; linarith
  exact legendre_zeroNarrow_credited_prime_exists hN (le_refl _) hC (Nat.cast_lt.mp hlt_q)
/-- **Growing-Wheel Centered-Phase Prime-Existence Receiver:** couples per-owner wheels `S q` with centered phase. -/
theorem legendre_growingWheel_centered_phase_prime_exists {N C_lo : ℕ} (S : ℕ → Finset ℕ) (hN : 1 ≤ N)
    (hS : ∀ q ∈ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime, ∀ p ∈ S q, Nat.Prime p ∧ p ≤ Nat.sqrt N)
    (hC : C_lo ≤ overlapCredit N (Nat.sqrt N))
    (hmargin : (∑ q ∈ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime, ∑ s ∈ (S q).powerset, (-1 : ℚ) ^ s.card *
          ((((N * N / q) % ∏ p ∈ s, p : ℕ) : ℚ) / (∏ p ∈ s, (p : ℚ)) -
           (((((N + 1) * (N + 1) - 1) / q) % ∏ p ∈ s, p : ℕ) : ℚ) / (∏ p ∈ s, (p : ℚ)))) <
      ((headSurvivors N (Nat.sqrt N)).card : ℚ) + (C_lo : ℚ) -
        ∑ q ∈ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime,
          sieveDensity (S q) * ((((N + 1) * (N + 1) - 1) / q - N * N / q : ℕ) : ℚ)) :
    ∃ p ∈ shellIoc N, Nat.Prime p := by
  have hshell : N * N ≤ (N + 1) * (N + 1) - 1 := Nat.le_sub_of_add_le (by nlinarith)
  refine legendre_centered_phase_prime_exists hN hC ?_ hmargin; rw [← Finset.sum_add_distrib]
  calc (headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) : ℚ)
      ≤ ∑ q ∈ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime,
          (sieveCoprimeCount (S q) (N * N / q) (((N + 1) * (N + 1) - 1) / q) : ℚ) := by
            exact_mod_cast headAlignedDebit_le_sum_sieveCoprimeCount N S hS
    _ = _ := Finset.sum_congr rfl fun q hq => by
          have hcid := sieveCoprimeCount_centered_divisor_identity (S q) (fun p hp => (hS q hq p hp).1)
            (N * N / q) (((N + 1) * (N + 1) - 1) / q) (Nat.div_le_div_right hshell); linarith

-- SECTION 4: COMPACT PILLAR-13 EXPORT BUNDLE (`def`, NOT `abbrev`)

/-- Compact Pillar-13 export bundle (`def` to keep Capstone `.olean` `< 215 KB`) uniting all `21-M2` headline theorems. -/
def Pillar13CenteredPhaseAndBonferroniBundle : Prop :=
  (∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ (a b : ℕ), a ≤ b →
      (sieveCoprimeCount S a b : ℤ) = ∑ s ∈ S.powerset, (-1 : ℤ) ^ s.card * (((b / ∏ p ∈ s, p : ℕ) : ℤ) - ((a / ∏ p ∈ s, p : ℕ) : ℤ))) ∧
  (∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) → ∀ (a b : ℕ), a ≤ b →
      (sieveCoprimeCount S a b : ℚ) - sieveDensity S * ((b - a : ℕ) : ℚ) = ∑ s ∈ S.powerset, (-1 : ℚ) ^ s.card *
        (((a % ∏ p ∈ s, p : ℕ) : ℚ) / (∏ p ∈ s, (p : ℚ)) - ((b % ∏ p ∈ s, p : ℕ) : ℚ) / (∏ p ∈ s, (p : ℚ)))) ∧
  (∀ (k r : ℕ), (if k = 0 then (1 : ℤ) else 0) ≤ ∑ j ∈ Finset.range (2 * r + 1), (-1 : ℤ) ^ j * (Nat.choose k j : ℤ)) ∧
  (∀ (S_core S_tail : Finset ℕ), Disjoint S_core S_tail → (∀ p ∈ S_core ∪ S_tail, Nat.Prime p) → ∀ (a b r : ℕ), a ≤ b →
      (sieveCoprimeCount (S_core ∪ S_tail) a b : ℤ) ≤ ∑ t ∈ S_tail.powerset.filter (fun t => t.card ≤ 2 * r),
        (-1 : ℤ) ^ t.card * (sieveCoprimeCount S_core (a / ∏ p ∈ t, p) (b / ∏ p ∈ t, p) : ℤ)) ∧
  (∀ (S_core B₁ B₂ : Finset ℕ), Disjoint S_core B₁ → Disjoint S_core B₂ → Disjoint B₁ B₂ →
      (∀ p ∈ S_core ∪ B₁ ∪ B₂, Nat.Prime p) → ∀ (a b r₁ r₂ : ℕ), a ≤ b →
      (sieveCoprimeCount (S_core ∪ B₁ ∪ B₂) a b : ℤ) ≤ ∑ t₁ ∈ B₁.powerset.filter (fun t => t.card ≤ 2 * r₁),
        ∑ t₂ ∈ B₂.powerset.filter (fun t => t.card ≤ 2 * r₂), (-1 : ℤ) ^ (t₁.card + t₂.card) *
          (sieveCoprimeCount S_core (a / ((∏ p ∈ t₁, p) * (∏ p ∈ t₂, p))) (b / ((∏ p ∈ t₁, p) * (∏ p ∈ t₂, p))) : ℤ)) ∧
  (∀ (S_core S_tail : Finset ℕ), (∀ p ∈ S_core, Nat.Prime p) → (∀ p ∈ S_tail, Nat.Prime p) → ∀ (a b r : ℕ), a ≤ b →
      (∑ t ∈ S_tail.powerset.filter (fun t => t.card ≤ 2 * r),
          (-1 : ℚ) ^ t.card * (sieveCoprimeCount S_core (a / ∏ p ∈ t, p) (b / ∏ p ∈ t, p) : ℚ)) =
        sieveDensity S_core * (∑ t ∈ S_tail.powerset.filter (fun t => t.card ≤ 2 * r), (-1 : ℚ) ^ t.card / ∏ p ∈ t, (p : ℚ)) * ((b - a : ℕ) : ℚ) +
        ∑ t ∈ S_tail.powerset.filter (fun t => t.card ≤ 2 * r), ∑ s ∈ S_core.powerset, (-1 : ℚ) ^ (t.card + s.card) *
          (((a % ((∏ p ∈ t, p) * (∏ p ∈ s, p)) : ℕ) : ℚ) / ((∏ p ∈ t, (p : ℚ)) * (∏ p ∈ s, (p : ℚ))) -
           ((b % ((∏ p ∈ t, p) * (∏ p ∈ s, p)) : ℕ) : ℚ) / ((∏ p ∈ t, (p : ℚ)) * (∏ p ∈ s, (p : ℚ))))) ∧
  (∀ {N U_all C_lo : ℕ}, 1 ≤ N → headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) ≤ U_all →
      C_lo ≤ overlapCredit N (Nat.sqrt N) → U_all < (headSurvivors N (Nat.sqrt N)).card + C_lo → ∃ p ∈ shellIoc N, Nat.Prime p) ∧
  (∀ {N C_lo : ℕ} {mean_wide E_rem : ℚ}, 1 ≤ N → C_lo ≤ overlapCredit N (Nat.sqrt N) →
      (headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) : ℚ) ≤ mean_wide + E_rem →
      E_rem < ((headSurvivors N (Nat.sqrt N)).card : ℚ) + (C_lo : ℚ) - mean_wide → ∃ p ∈ shellIoc N, Nat.Prime p)
/-- Unconditional proof of `Pillar13CenteredPhaseAndBonferroniBundle`. -/
theorem pillar13CenteredPhaseAndBonferroniBundle_holds : Pillar13CenteredPhaseAndBonferroniBundle :=
  ⟨sieveCoprimeCount_eq_inclusionExclusion, sieveCoprimeCount_centered_divisor_identity,
   bonferroni_evenDepth_indicator_le, anchoredCore_evenDepthTail_upper_bound,
   anchoredCore_cosetBisected_product_upper_bound, anchoredCore_evenDepthTail_centered_identity,
   fun hN hD hC hmargin => legendre_zeroNarrow_credited_prime_exists hN hD hC hmargin,
   fun hN hC hD hmargin => legendre_centered_phase_prime_exists hN hC hD hmargin⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
