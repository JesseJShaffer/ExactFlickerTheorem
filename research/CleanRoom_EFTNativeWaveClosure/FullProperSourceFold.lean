module

public import SharedPhysicalCutoff
public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (ProperFlicker)

/-- On a square-onset carrier, the proper Flicker read supplies every
prime label through the chosen cutoff, including its first square. -/
theorem full_fold_proper_support {x T : ℕ} (hx : 0 < x) (hT : T * T ≤ x) :
    x.primeFactors.filter (fun p => p ≤ T) =
      (Finset.Icc 2 T).filter (fun p => ProperFlicker p x) := by
  apply Finset.ext
  intro p
  constructor
  · intro h
    obtain ⟨hm, hle⟩ := Finset.mem_filter.mp h
    obtain ⟨hp, hd⟩ := (Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt hx)).mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩,
      ⟨hp, hd, (Nat.mul_le_mul hle hle).trans hT⟩⟩
  · intro h
    obtain ⟨ht, hf⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨(Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt hx)).mpr ⟨hf.1, hf.2.1⟩,
      (Finset.mem_Icc.mp ht).2⟩

theorem shadow_constant_zero {S : Finset ℕ} (hS : S.Nonempty) (a : ℚ) :
    shadowDivisorWeight S (fun _ => a) = 0 := by
  obtain ⟨p, hp⟩ := hS
  rw [shadow_divisor_weight_pivot hp]
  simp [shadowDivisorWeight]

theorem full_shadow_clear_flag (S : Finset ℕ) :
    shadowDivisorWeight S (fun _ => 1) = if S = ∅ then 1 else 0 := by
  rcases S.eq_empty_or_nonempty with he | hn
  · simp [he, shadowDivisorWeight]
  · rw [shadow_constant_zero hn, ite_eq_right hn.ne_empty]

/-- A prime beyond the fold truncates all supported divisor labels by
its exact quotient, including on rows with higher valuation depths. -/
theorem full_shadow_high_zero_of_large_prime {x p T B : ℕ} (hx : 0 < x)
    (hp : p.Prime) (hpx : p ∣ x) (hpT : T < p) (hcut : x ≤ B * p) :
    shadowDivisorWeight (x.primeFactors.filter (fun r => r ≤ T))
      (fun d => if B < d then 1 else 0) = 0 := by
  unfold shadowDivisorWeight
  apply Finset.sum_eq_zero
  intro t ht
  have hts := Finset.mem_powerset.mp ht
  have hsub : t ⊆ x.primeFactors := fun _ hr => (Finset.mem_filter.mp (hts hr)).1
  have hps : p ∈ x.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero (Nat.ne_of_gt hx)).mpr ⟨hp, hpx⟩
  have hpt : p ∉ t := fun h => (not_le_of_gt hpT) (Finset.mem_filter.mp (hts h)).2
  have hpd : p ∣ ∏ r ∈ x.primeFactors \ t, r :=
    Finset.dvd_prod_of_mem id (Finset.mem_sdiff.mpr ⟨hps, hpt⟩)
  have hsplit : (∏ r ∈ x.primeFactors \ t, r) * (∏ r ∈ t, r) = ∏ r ∈ x.primeFactors, r :=
    Finset.prod_sdiff hsub
  have hdiv := (Nat.mul_dvd_mul_right hpd (∏ r ∈ t, r)).trans
    (hsplit ▸ Nat.prod_primeFactors_dvd x)
  have hle : (∏ r ∈ t, r) ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    exact (Nat.le_of_dvd hx hdiv).trans (by simpa [Nat.mul_comm] using hcut)
  simp only [not_lt_of_ge hle, ↓reduceIte, mul_zero]

def fullShadowLow (S : Finset ℕ) (B : ℕ) : ℚ :=
  shadowDivisorWeight S (fun d => if d ≤ B then 1 else 0)

theorem full_shadow_low_neg_high {S : Finset ℕ} (hS : S.Nonempty) (B : ℕ) :
    fullShadowLow S B = -shadowDivisorWeight S (fun d => if B < d then 1 else 0) := by
  apply eq_neg_of_add_eq_zero_left
  rw [fullShadowLow, shadowDivisorWeight, shadowDivisorWeight, ← Finset.sum_add_distrib]
  have hz := shadow_constant_zero hS 1
  unfold shadowDivisorWeight at hz
  convert hz using 1
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : (∏ p ∈ t, p) ≤ B
  · simp [h, not_lt_of_ge h]
  · simp [h, lt_of_not_ge h]

/-- Exact complement transport keeps the squarefree sign of the full
row as a separate phase from the sign of the quotient label. -/
theorem shadow_divisor_reverse (S : Finset ℕ) (F : ℕ → ℚ) :
    shadowDivisorWeight S F =
      (-1 : ℚ) ^ S.card *
        ∑ t ∈ S.powerset, (-1 : ℚ) ^ t.card * F (∏ p ∈ S \ t, p) := by
  rw [shadowDivisorWeight, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun t _ => S \ t) ?_ ?_ ?_ ?_
  · intro t _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro t ht s hs h
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hs)] using
        congrArg (fun r => S \ r) h
  · intro t ht
    exact ⟨S \ t, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)⟩
  · intro t ht
    have hsub := Finset.mem_powerset.mp ht
    have hcard : (S \ t).card + t.card = S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
        Nat.sub_add_cancel (Finset.card_le_card hsub)]
    rw [← hcard, pow_add]
    have hsq : (-1 : ℚ) ^ t.card * (-1 : ℚ) ^ t.card = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = (-1 : ℚ) ^ (S \ t).card * ((-1) ^ t.card * (-1) ^ t.card) *
          F (∏ p ∈ S \ t, p) := by ring
      _ = _ := by rw [hsq, mul_one]

/-- Even ranks spend their entire signed cutoff coefficient on
balanced complementary cells. Both addresses are computed in the
same divisor product, including the integer square boundary. -/
theorem even_full_shadow_balanced {S : Finset ℕ} {B : ℕ}
    (hS : S.Nonempty) (he : Even S.card) (hcap : (∏ p ∈ S, p) < (B + 1) * (B + 1)) :
    2 * fullShadowLow S B =
      ∑ t ∈ S.powerset, (-1 : ℚ) ^ t.card *
        (if (∏ p ∈ t, p) ≤ B ∧ (∏ p ∈ S \ t, p) ≤ B then 1 else 0) := by
  have hr := shadow_divisor_reverse S (fun d => if d ≤ B then 1 else 0)
  have hsign : (-1 : ℚ) ^ S.card = 1 := by
    obtain ⟨r, hr⟩ := he
    rw [hr, pow_add, ← mul_pow]
    norm_num
  rw [hsign, one_mul] at hr
  let low (t : Finset ℕ) : ℚ := if (∏ p ∈ t, p) ≤ B then 1 else 0
  let phase (t : Finset ℕ) : ℚ := (-1 : ℚ) ^ t.card
  let balanced (t : Finset ℕ) : ℚ :=
    if (∏ p ∈ t, p) ≤ B ∧ (∏ p ∈ S \ t, p) ≤ B then 1 else 0
  have hzero : ∑ t ∈ S.powerset, phase t = 0 := by
    simpa only [shadowDivisorWeight, phase, mul_one] using shadow_constant_zero hS 1
  calc
    2 * fullShadowLow S B =
        (∑ t ∈ S.powerset, phase t * low t) + ∑ t ∈ S.powerset, phase t * low (S \ t) := by
      rw [two_mul, fullShadowLow]
      exact congrArg (fun z => shadowDivisorWeight S (fun d => if d ≤ B then 1 else 0) + z) hr
    _ = ∑ t ∈ S.powerset, (phase t + phase t * balanced t) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hsplit : (∏ p ∈ S \ t, p) * (∏ p ∈ t, p) = ∏ p ∈ S, p :=
        Finset.prod_sdiff (Finset.mem_powerset.mp ht)
      by_cases h1 : (∏ p ∈ t, p) ≤ B
      · by_cases h2 : (∏ p ∈ S \ t, p) ≤ B <;> simp [h1, h2, low, balanced]
      · have h2 : (∏ p ∈ S \ t, p) ≤ B := by
          by_contra! h
          exact (not_le_of_gt hcap)
            (hsplit ▸ Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt (lt_of_not_ge h1)))
        simp [h1, h2, low, balanced]
    _ = _ := by rw [Finset.sum_add_distrib, hzero, zero_add]

theorem even_full_shadow_square_midpoint {S : Finset ℕ} {N : ℕ}
    (hS : S.Nonempty) (he : Even S.card)
    (hL : N * N < ∏ p ∈ S, p) (hU : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    fullShadowLow S N = 0 := by
  have hb := even_full_shadow_balanced hS he hU
  have hz : ∑ t ∈ S.powerset, (-1 : ℚ) ^ t.card *
      (if (∏ p ∈ t, p) ≤ N ∧ (∏ p ∈ S \ t, p) ≤ N then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have hsplit : (∏ p ∈ S \ t, p) * (∏ p ∈ t, p) = ∏ p ∈ S, p :=
      Finset.prod_sdiff (Finset.mem_powerset.mp ht)
    have hno : ¬ ((∏ p ∈ t, p) ≤ N ∧ (∏ p ∈ S \ t, p) ≤ N) :=
      fun h => (not_le_of_gt hL) (hsplit ▸ Nat.mul_le_mul h.2 h.1)
    rw [ite_eq_right hno, mul_zero]
  linarith [hb.trans hz]

/-- Peeling one source on an odd-depth row gives an even divisor
support. The square shell makes the two pivot faces complementary. -/
theorem odd_full_shadow_midpoint_peel {S : Finset ℕ} {q N : ℕ}
    (hq : q ∈ S) (hS : (S.erase q).Nonempty) (he : Even (S.erase q).card)
    (hL : N * N < ∏ p ∈ S, p) (hU : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    fullShadowLow S N = 2 * fullShadowLow (S.erase q) N := by
  let A := S.erase q
  let low (d : ℕ) : ℚ := if d ≤ N then 1 else 0
  let lower (d : ℕ) : ℚ := if q * d ≤ N then 1 else 0
  let upper (d : ℕ) : ℚ := if N < d then 1 else 0
  have hprod : q * (∏ p ∈ A, p) = ∏ p ∈ S, p := Finset.mul_prod_erase S id hq
  have hcomp : ∀ t ∈ A.powerset, q * (∏ p ∈ A \ t, p) ≤ N ↔ N < ∏ p ∈ t, p := by
    intro t ht
    have hsplit : (q * ∏ p ∈ A \ t, p) * (∏ p ∈ t, p) = ∏ p ∈ S, p := by
      rw [mul_assoc, Finset.prod_sdiff (Finset.mem_powerset.mp ht), hprod]
    constructor
    · intro hc
      by_contra! ht
      exact (not_le_of_gt hL) (hsplit ▸ Nat.mul_le_mul hc ht)
    · intro ht
      by_contra! hc
      exact (not_le_of_gt hU) (hsplit ▸ Nat.mul_le_mul (Nat.succ_le_of_lt hc) (Nat.succ_le_of_lt ht))
  have hsign : (-1 : ℚ) ^ A.card = 1 := by
    obtain ⟨r, hr⟩ := he
    change A.card = r + r at hr
    rw [hr, pow_add, ← mul_pow]
    norm_num
  have hhi : shadowDivisorWeight A lower = shadowDivisorWeight A upper := by
    rw [shadow_divisor_reverse A lower, hsign, one_mul, shadowDivisorWeight]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [lower, upper, hcomp t ht]
  have hs := full_shadow_low_neg_high hS N
  have hdiff : shadowDivisorWeight A (fun d => low d - lower d) =
      shadowDivisorWeight A low - shadowDivisorWeight A lower := by
    simp only [shadowDivisorWeight, mul_sub, Finset.sum_sub_distrib]
  calc
    fullShadowLow S N = shadowDivisorWeight A (fun d => low d - lower d) :=
      shadow_divisor_weight_pivot hq low
    _ = fullShadowLow A N - shadowDivisorWeight A upper := by rw [hdiff, hhi]; rfl
    _ = 2 * fullShadowLow A N := by
      have hu : fullShadowLow A N = -shadowDivisorWeight A upper := hs
      linarith

theorem odd_full_shadow_balanced_peel {S : Finset ℕ} {q N : ℕ}
    (hq : q ∈ S) (hq1 : 1 ≤ q) (hS : (S.erase q).Nonempty)
    (he : Even (S.erase q).card)
    (hL : N * N < ∏ p ∈ S, p) (hU : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    fullShadowLow S N =
      ∑ t ∈ (S.erase q).powerset, (-1 : ℚ) ^ t.card *
        (if (∏ p ∈ t, p) ≤ N ∧ (∏ p ∈ (S.erase q) \ t, p) ≤ N then 1 else 0) := by
  let A := S.erase q
  have hprod : q * (∏ p ∈ A, p) = ∏ p ∈ S, p := Finset.mul_prod_erase S id hq
  have hle : (∏ p ∈ A, p) ≤ ∏ p ∈ S, p := by
    rw [← hprod]
    exact Nat.le_mul_of_pos_left _ hq1
  exact (odd_full_shadow_midpoint_peel hq hS he hL hU).trans
    (even_full_shadow_balanced hS he (hle.trans_lt hU))

/-- Only the six two-label faces of the peeled four-label support
can charge positive mass in the five-factor midpoint fold. -/
theorem five_factor_midpoint_le_six {S : Finset ℕ} {q N : ℕ}
    (hq : q ∈ S) (hq1 : 1 ≤ q) (hc : (S.erase q).card = 4)
    (hy : N < ∏ p ∈ S.erase q, p)
    (hL : N * N < ∏ p ∈ S, p) (hU : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    fullShadowLow S N ≤ 6 := by
  let A := S.erase q
  have ha : A.card = 4 := hc
  have hA : A.Nonempty := Finset.card_pos.mp (by rw [ha]; norm_num)
  have he : Even A.card := ⟨2, by norm_num [ha]⟩
  rw [odd_full_shadow_balanced_peel hq hq1 hA he hL hU]
  calc
    _ ≤ ∑ t ∈ A.powerset, if t.card = 2 then (1 : ℚ) else 0 := by
      apply Finset.sum_le_sum
      intro t ht
      have hsub := Finset.mem_powerset.mp ht
      have hb : t.card ≤ 4 := (Finset.card_le_card hsub).trans ha.le
      by_cases h0 : t.card = 0
      · have ht0 := Finset.card_eq_zero.mp h0
        subst t
        simp [not_le_of_gt hy]
      by_cases h4 : t.card = 4
      · have ht4 := Finset.eq_of_subset_of_card_le hsub (ha.trans h4.symm).le
        subst t
        simp [hc, hy.not_ge]
      have hpos : 1 ≤ t.card := Nat.pos_of_ne_zero h0
      have hlt : t.card < 4 := lt_of_le_of_ne hb h4
      interval_cases htcard : t.card <;> split <;> norm_num
    _ = ((A.powersetCard 2).card : ℚ) := by
      rw [Finset.powersetCard_eq_filter]
      have ht : ∑ t ∈ A.powerset.filter (fun t => t.card = 2), (1 : ℚ) =
          ↑(A.powerset.filter (fun t => t.card = 2)).card := by simp
      rw [Finset.sum_filter] at ht
      exact ht
    _ = 6 := by
      have h : Nat.choose 4 2 = 6 := rfl
      rw [Finset.card_powersetCard, ha, h]
      norm_num

theorem five_factor_quadratic_budget :
    (3 : ℚ) / 5 * (25 / 4) * (1 / 36) = 5 / 48 ∧ (5 : ℚ) / 48 < 105 / 1000 := by
  norm_num

/-- The larger pair in an ordered triprime lies outside every
cutoff below its two-thirds power. Its signed low face is nonpositive. -/
theorem triprime_full_shadow_nonpos {p q r B : ℕ} (hpq : p < q) (hqr : q < r)
    (h1 : 1 ≤ B) (hr : r ≤ B) (hcut : B ^ 3 < (p * q * r) ^ 2) :
    fullShadowLow {p, q, r} B ≤ 0 := by
  have hlarge : ¬ q * r ≤ B := by
    intro h
    apply (not_le_of_gt hcut)
    calc
      (p * q * r) ^ 2 = (p * p) * (q * r) ^ 2 := by ring
      _ ≤ (q * r) * (q * r) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hpq.le (hpq.le.trans hqr.le))
      _ = (q * r) ^ 3 := by ring
      _ ≤ B ^ 3 := Nat.pow_le_pow_left h 3
  have hp : p ∈ ({p, q, r} : Finset ℕ) := Finset.mem_insert_self _ _
  have hpe : p ∉ ({q, r} : Finset ℕ) := by
    simp [hpq.ne, (hpq.trans hqr).ne]
  unfold fullShadowLow
  rw [shadow_divisor_weight_pivot hp, Finset.erase_insert hpe, shadow_divisor_weight_double_hit hqr.ne.symm]
  simp only [Nat.mul_one, h1, hlarge, ↓reduceIte, hpq.le.trans (hqr.le.trans hr), hqr.le.trans hr, hr]
  split <;> split <;> split <;> norm_num

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
