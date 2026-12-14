module

public import SmoothedShadowPairing
public import LimitsAndBounds.LPFownershipRules
public import LimitsAndBounds.GPFownershipRules
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import Topologies.EuclideanFractionSignatures

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.LPFownershipRules
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures

def bankPrimeHits (K x : ℕ) : Finset ℕ :=
  x.primeFactors.filter (fun p => p ≤ K)

def bankRadical (K x : ℕ) : ℕ := ∏ p ∈ bankPrimeHits K x, p

/-- A struck bank is owned by the physical least prime. Peeling it leaves
exactly the later labels of the squarefree bank product. -/
theorem bank_lpf_peel {K x : ℕ} (hbank : bankRadical K x ≠ 1) :
    let q := lpfOf (bankRadical K x)
    q ∈ bankPrimeHits K x ∧ q = lpfOf x ∧
      (lpfCofactor (bankRadical K x)).primeFactors = (bankPrimeHits K x).erase q ∧
      (∀ p ∈ (bankPrimeHits K x).erase q, q < p) := by
  dsimp only
  let S := bankPrimeHits K x
  let D := bankRadical K x
  let q := lpfOf D
  have hpr : ∀ p ∈ S, Nat.Prime p :=
    fun _ hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  have hDpos : 0 < D := Finset.prod_pos (fun p hp => (hpr p hp).pos)
  have hqpr : Nat.Prime q := Nat.minFac_prime hbank
  have hq_mem : q ∈ D.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hqpr, Nat.minFac_dvd D, Nat.ne_of_gt hDpos⟩
  have hDS : D.primeFactors = S := Nat.primeFactors_prod hpr
  have hqS : q ∈ S := hDS ▸ hq_mem
  have hqx := Finset.mem_filter.mp hqS
  have hx1 : x ≠ 1 := by
    intro h
    subst x
    have hdiv := (Nat.mem_primeFactors.mp hqx.1).2.1
    exact hqpr.not_dvd_one hdiv
  have hxpr : Nat.Prime (lpfOf x) := Nat.minFac_prime hx1
  have hminx : lpfOf x ≤ q :=
    Nat.minFac_le_of_dvd hqpr.two_le (Nat.mem_primeFactors.mp hqx.1).2.1
  have hxS : lpfOf x ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hxpr, Nat.minFac_dvd x,
      (Nat.mem_primeFactors.mp hqx.1).2.2⟩, hminx.trans hqx.2⟩
  have hmin : ∀ p ∈ S, q ≤ p :=
    fun p hp => Nat.minFac_le_of_dvd (hpr p hp).two_le (Finset.dvd_prod_of_mem id hp)
  have hc : lpfCofactor D = ∏ p ∈ S.erase q, p := by
    apply Nat.eq_of_mul_eq_mul_left hqpr.pos
    rw [lpfOf_mul_lpfCofactor]
    exact (Finset.mul_prod_erase S id hqS).symm
  refine ⟨hqS, le_antisymm (hmin _ hxS) hminx, ?_, ?_⟩
  · rw [hc, Nat.primeFactors_prod (fun p hp => hpr p (Finset.mem_of_mem_erase hp))]
  · intro p hp
    exact lt_of_le_of_ne (hmin p (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp).symm

/-- A divisor that omits (j) bank labels and (c) other labels cannot
reach the high transition if the omitted product would exceed its clip. -/
theorem transition_cutoff_from_complement
    {S t : Finset ℕ} {a v q B U c j : ℕ} (ht : t ⊆ S) (hq : 1 ≤ q)
    (hrough : ∀ p ∈ S, q ≤ p) (hc : q ^ c ≤ v) (hj : j ≤ (S \ t).card)
    (hx : a * (∏ p ∈ S, p) * v ≤ U) (hwall : U < (B + 1) * q ^ (c + j)) :
    a * (∏ p ∈ t, p) ≤ B := by
  have hprod : q ^ j ≤ ∏ p ∈ S \ t, p := by
    refine (Nat.pow_le_pow_right hq hj).trans ?_
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp => hrough p (Finset.mem_sdiff.mp hp).1)
  by_contra! h
  apply (not_le_of_gt hwall)
  calc
    (B + 1) * q ^ (c + j) = ((B + 1) * q ^ j) * q ^ c := by rw [pow_add]; ring
    _ ≤ (a * (∏ p ∈ t, p)) * (∏ p ∈ S \ t, p) * v :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_of_lt h) hprod) hc
    _ = a * (∏ p ∈ S, p) * v := by
      have hsplit : (∏ p ∈ S \ t, p) * (∏ p ∈ t, p) = ∏ p ∈ S, p :=
        Finset.prod_sdiff ht
      rw [← hsplit]
      ring
    _ ≤ U := hx

theorem lp_pair_zero_off_transition {F : ℕ → ℚ} {m q Bmin Bmax : ℕ}
    (hqm : m ≤ q * m) (hzero : ∀ d ≤ Bmin, F d = 0)
    (hone : ∀ d, Bmax < d → F d = 1)
    (h : q * m ≤ Bmin ∨ Bmax < m) : F m - F (q * m) = 0 := by
  rcases h with h | h
  · rw [hzero _ (hqm.trans h), hzero _ h, sub_self]
  · rw [hone _ h, hone _ (h.trans_le hqm), sub_self]

/-- Both divisor evaluations use one physical address, with the lifted
quotient and remainder of the second evaluation determined by the first. -/
theorem lp_pair_lifted_quotient {x m q : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hit : q * m ∣ x) :
    x % m = 0 ∧ (x / m) % q = 0 ∧ x = (q * m) * ((x / m) / q) := by
  obtain ⟨u, rfl⟩ := hit
  have he : q * m * u = m * (q * u) := by ring
  have hdiv : q * m * u / m = q * u := by rw [he, Nat.mul_comm m, Nat.mul_div_cancel _ hm]
  have hrem : q * m * u % m = 0 := Nat.mod_eq_zero_of_dvd ⟨q * u, he⟩
  have hr' : (q * m * u / m) % q = 0 :=
    Nat.mod_eq_zero_of_dvd (hdiv ▸ dvd_mul_right q u)
  have hw := lifted_quotient_remainder_identity (q * m * u) m q hm hq
  exact ⟨hrem, hr', by simpa only [hrem, hr', mul_zero, add_zero] using hw.1.symm⟩

/-- A shear step in the same predecessor bank phase retains its placed
owner after square onset. Both endpoint products carry their quotient. -/
theorem lp_pair_owner_stride {A x m q h : ℕ} (hm : 0 < m) (hq : 0 < q)
    (hproper : q * q ≤ x) (hstride : q * A ∣ h) (hprod : q * m ∣ x) :
    shadowProperOwner A q (x + h) = shadowProperOwner A q x ∧
      x = (q * m) * ((x / m) / q) := by
  have h := newtons_shadow_clock_stride_cancel (x := x) hstride
  rw [ite_eq_right (fun hc => (not_lt_of_ge hproper) hc.1), sub_eq_zero] at h
  exact ⟨h, (lp_pair_lifted_quotient hm hq hprod).2.2⟩

/-- The reciprocal cofactor left after an active squarefree owner has no
source at or below the owner. Apply the native species birth and GPF caps. -/
theorem lp_transition_species_horizons {x m v q V : ℕ} (hsq : Squarefree x)
    (hq : q.Prime) (howner : q = lpfOf x) (hx : q * m * v = x)
    (hv : 2 ≤ v) (hV : v ≤ V) :
    speciesMinBirth (exactSpeciesOf v) (q + 1) (q + 2) (q + 3) ≤ v ∧
      gpfOf v ≤ speciesGPFMaxBound (exactSpeciesOf v) (q + 1) (q + 2) (q + 3) V := by
  refine speciesGPFMaxBound_sound ⟨by linarith [hq.two_le], by simp, by simp⟩ hv hV ?_
  intro p hp
  obtain ⟨hpprime, hdiv⟩ := (mem_primeSupportFinset_iff (by linarith : 1 ≤ v)).mp hp
  have hpx : p ∣ x := hx ▸ dvd_mul_of_dvd_right hdiv (q * m)
  have hpq : q ≤ p := howner.symm ▸ Nat.minFac_le_of_dvd hpprime.two_le hpx
  have hne : p ≠ q := by
    intro he
    subst p
    obtain ⟨w, hw⟩ := hdiv
    apply (Nat.squarefree_iff_prime_squarefree.mp hsq) q hq
    exact ⟨m * w, by rw [← hx, hw]; ring⟩
  have hlt : q < p := lt_of_le_of_ne hpq hne.symm
  by_cases h1 : p = q + 1
  · exact Or.inl h1
  by_cases h2 : p = q + 2
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (by
    have hp1 := lt_of_le_of_ne (Nat.succ_le_of_lt hlt) (fun he => h1 he.symm)
    have hp2 := lt_of_le_of_ne (Nat.succ_le_of_lt hp1) (fun he => h2 he.symm)
    exact Nat.succ_le_of_lt hp2))

/-- With one omitted label already present outside the bank, the full
bank product is the only term left on the high side of the cutoff. -/
theorem shadow_only_full_bank {S : Finset ℕ} {F : ℕ → ℚ}
    (hzero : ∀ t ∈ S.powerset, t ≠ S → F (∏ p ∈ t, p) = 0) :
    shadowDivisorWeight S F = (-1 : ℚ) ^ S.card * F (∏ p ∈ S, p) := by
  unfold shadowDivisorWeight
  exact Finset.sum_eq_single_of_mem S (Finset.mem_powerset.mpr (fun _ hp => hp))
    (fun t ht hne => by rw [hzero t ht hne, mul_zero])

/-- A one-label complement cap replaces the complete divisor sum by at
most one top term and one term for each bank label. -/
theorem shadow_single_omission {S : Finset ℕ} {F : ℕ → ℚ}
    (hzero : ∀ t ∈ S.powerset, 2 ≤ (S \ t).card → F (∏ p ∈ t, p) = 0) :
    shadowDivisorWeight S F = (-1 : ℚ) ^ S.card * F (∏ p ∈ S, p) +
      ∑ p ∈ S, (-1 : ℚ) ^ (S.card - 1) * F (∏ r ∈ S.erase p, r) := by
  let T := S.image S.erase
  have hmem : ∀ p ∈ S, S.erase p ≠ S :=
    fun p hp he => Finset.notMem_erase p S (he.symm ▸ hp)
  have hS : S ∉ T := by
    intro hs
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hs
    exact hmem p hp he
  have hsub : insert S T ⊆ S.powerset := by
    intro t ht
    apply Finset.mem_powerset.mpr
    rcases Finset.mem_insert.mp ht with rfl | h
    · exact fun _ hp => hp
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.erase_subset _ _
  have hrest : ∀ t ∈ S.powerset, t ∉ insert S T →
      (-1 : ℚ) ^ t.card * F (∏ p ∈ t, p) = 0 := by
    intro t ht hnot
    have hts := Finset.mem_powerset.mp ht
    suffices 2 ≤ (S \ t).card by rw [hzero t ht this, mul_zero]
    by_contra! hlt
    rcases Nat.eq_zero_or_pos (S \ t).card with h | h
    · have hst := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h)
      exact hnot (Finset.mem_insert.mpr (Or.inl (Finset.Subset.antisymm hts hst)))
    · have he : (S \ t).card = 1 := le_antisymm (Nat.le_of_lt_succ hlt) h
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp he
      have hps : p ∈ S := (Finset.mem_sdiff.mp (hp.symm ▸ Finset.mem_singleton_self p)).1
      have hte : t = S.erase p := by
        ext r
        have hu := Finset.sdiff_union_of_subset hts
        rw [hp] at hu
        by_cases hr : r = p
        · subst r
          exact iff_of_false (Finset.mem_sdiff.mp (hp.symm ▸ Finset.mem_singleton_self p)).2
            (Finset.notMem_erase _ _)
        · rw [Finset.mem_erase, and_iff_right hr, ← hu, Finset.mem_union,
            Finset.mem_singleton, or_iff_right hr]
      exact hnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hps, hte.symm⟩))
  rw [shadowDivisorWeight, ← Finset.sum_subset hsub hrest, Finset.sum_insert hS,
    Finset.sum_image (Finset.erase_injOn S)]
  congr 1
  exact Finset.sum_congr rfl (fun p hp => by rw [Finset.card_erase_of_mem hp])

def jointBankShadow (S P : Finset ℕ) (pairs : Finset (ℕ × ℕ))
    (coefficient : ℕ × ℕ → ℚ) (F : ℕ → ℚ) : ℚ :=
  (∑ p ∈ P, shadowDivisorWeight S (fun d => F (p * d))) - shadowDivisorWeight S F -
    ∑ a ∈ pairs, coefficient a * shadowDivisorWeight S (fun d => F (a.1 * a.2 * d))

theorem joint_shadow_at_clear_bank {P : Finset ℕ} {pairs : Finset (ℕ × ℕ)}
    {coefficient : ℕ × ℕ → ℚ} {F : ℕ → ℚ} (hunit : F 1 = 0)
    (hsingle : ∀ p ∈ P, F p = 0) (hpair : ∀ a ∈ pairs, 0 ≤ coefficient a ∧ 0 ≤ F (a.1 * a.2)) :
    jointBankShadow ∅ P pairs coefficient F ≤ 0 := by
  simp only [jointBankShadow, shadowDivisorWeight, Finset.powerset_empty, Finset.sum_singleton,
    Finset.card_empty, pow_zero, Finset.prod_empty, mul_one, one_mul, hunit, sub_zero]
  rw [Finset.sum_eq_zero hsingle, zero_sub]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun a ha => mul_nonneg (hpair a ha).1 (hpair a ha).2)

theorem joint_shadow_first_bank_pair {K x : ℕ} {P : Finset ℕ}
    {pairs : Finset (ℕ × ℕ)} (coefficient : ℕ × ℕ → ℚ) (F : ℕ → ℚ)
    (hbank : bankRadical K x ≠ 1) :
    let q := lpfOf (bankRadical K x)
    jointBankShadow (bankPrimeHits K x) P pairs coefficient F =
      jointBankShadow ((bankPrimeHits K x).erase q) P pairs coefficient
        (fun d => F d - F (q * d)) := by
  dsimp only
  have hq := (bank_lpf_peel hbank).1
  unfold jointBankShadow
  simp only [shadow_divisor_weight_pivot hq, mul_left_comm, mul_comm, mul_assoc]

theorem one_bank_no_pair_shadow_nonpos {q : ℕ} {P : Finset ℕ} {F : ℕ → ℚ}
    (hunit : F 1 = 0) (hq : F q = 0)
    (hsingle : ∀ p ∈ P, F p = 0 ∧ 0 ≤ F (q * p)) :
    jointBankShadow {q} P ∅ (fun _ => 0) F ≤ 0 := by
  have hs : shadowDivisorWeight {q} F = 0 := by
    rw [shadow_divisor_weight_single_hit, hunit, hq, sub_zero]
  simp only [jointBankShadow, hs, Finset.sum_empty, sub_zero]
  apply Finset.sum_nonpos
  intro p hp
  rw [shadow_divisor_weight_single_hit, mul_one, (hsingle p hp).1, mul_comm p q]
  exact sub_nonpos.mpr (hsingle p hp).2

theorem two_bank_one_source_shadow_nonpos {q s p : ℕ} {F : ℕ → ℚ}
    (hqs : s ≠ q) (hunit : F 1 = 0) (hq : F q = 0) (hs : F s = 0)
    (hpair : F (q * s) = 0) (hp : F p = 0) (hpq : F (p * q) = 1)
    (hps : F (p * s) = 1) (hfull : F (p * (q * s)) = 1) :
    jointBankShadow {q, s} {p} ∅ (fun _ => 0) F = -1 := by
  simp only [jointBankShadow, Finset.sum_singleton, Finset.sum_empty, sub_zero,
    shadow_divisor_weight_double_hit hqs, mul_one, hunit, hq, hs, hpair, hp, hpq, hps, hfull]
  norm_num

theorem below_shell_pair_catalog_exclusion {L K C q p s : ℕ}
    (h : L < q * (p * s)) (hq : q ≤ K) (hc : K * C ≤ L) : C < p * s := by
  by_contra! hle
  exact (not_le_of_gt h) ((Nat.mul_le_mul hq hle).trans hc)

/-- A safe pair leaves the product of the bank prime and the omitted
nonbank prime below the first two bank-clear primes. -/
theorem safe_pair_least_product {q p s a Q x U : ℕ}
    (hQ : 0 < Q) (hps : p ≤ s) (hx : a * (q * s) = x)
    (hU : x ≤ U) (ha : U / Q < a) : q * p < Q := by
  have h := (Nat.div_lt_iff_lt_mul hQ).mp ha
  by_contra! hle
  apply (not_le_of_gt h)
  exact (Nat.mul_le_mul_left a (hle.trans (Nat.mul_le_mul_left q hps))).trans (hx ▸ hU)

/-- Three safe omissions would put the entire quartet below the shell. -/
theorem quartet_three_safe_omissions_impossible {q p r s Q L : ℕ}
    (hq : 0 < q) (hx : L < q * (p * r * s)) (hQ : Q ^ 3 ≤ L * q ^ 2) :
    ¬ (q * p < Q ∧ q * r < Q ∧ q * s < Q) := by
  rintro ⟨hp, hr, hs⟩
  have hcap : (q * p) * (q * r) * (q * s) ≤ Q ^ 3 := by
    simpa only [pow_succ, pow_zero, one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul hp.le hr.le) hs.le
  have hlt : L * q ^ 2 < (q * p) * (q * r) * (q * s) := by
    rw [show (q * p) * (q * r) * (q * s) = (q * (p * r * s)) * q ^ 2 by ring]
    exact Nat.mul_lt_mul_of_pos_right hx (pow_pos hq _)
  exact (not_le_of_gt hlt) (hcap.trans hQ)

/-- The native coset filter can also be read off the first owner when
the prefix contains exactly the primes through the indicated bound. -/
theorem bank_owner_unit_prefix {K x W b : ℕ} (hbank : bankRadical K x ≠ 1)
    (hprefix : ∀ p, p.Prime → (p ∣ W ↔ p ≤ b)) :
    Nat.Coprime x W ↔ b < lpfOf (bankRadical K x) := by
  let q := lpfOf (bankRadical K x)
  have hb := (bank_lpf_peel hbank)
  have hqS : q ∈ bankPrimeHits K x := hb.1
  have hq := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqS).1
  constructor
  · intro hcop
    by_contra! hle
    have hw := (hprefix q hq.1).mpr hle
    exact hq.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq.2.1 hw)
  · intro hlt
    by_contra! hcop
    have hG : Nat.gcd x W ≠ 1 := hcop
    have hp := Nat.minFac_prime hG
    have hd := Nat.minFac_dvd (Nat.gcd x W)
    have hpx := hd.trans (Nat.gcd_dvd_left x W)
    have hpW := hd.trans (Nat.gcd_dvd_right x W)
    have hm : lpfOf x ≤ (Nat.gcd x W).minFac := Nat.minFac_le_of_dvd hp.two_le hpx
    rw [← hb.2.1] at hm
    exact (not_le_of_gt hlt) (hm.trans ((hprefix _ hp).mp hpW))

/-- Geode upper and lower reads apply to opposite signs of the same
transition coefficient. The earlier-owner rank stays in the physical cell. -/
theorem signed_first_owner_geode {r m : ℕ} (z : ℚ) :
    (if r = 0 then z else 0) ≤
      max z 0 * (bonfPoly (2 * m) r : ℚ) + min z 0 * (bonfPoly (2 * m + 1) r : ℚ) := by
  by_cases hr : r = 0
  · subst r
    rw [ite_eq_left rfl, bonfPoly_zero_right, bonfPoly_zero_right]
    push_cast
    linarith [max_add_min z 0]
  · rw [ite_eq_right hr]
    have hu : 0 ≤ (bonfPoly (2 * m) r : ℚ) := by
      exact_mod_cast (bonfPoly_even_nonneg_and_ge_ind m r).1
    have hl := bonfPoly_odd_le_ind m r
    rw [ite_eq_right hr] at hl
    have hlq : (bonfPoly (2 * m + 1) r : ℚ) ≤ 0 := by exact_mod_cast hl
    exact add_nonneg (mul_nonneg (le_max_right _ _) hu)
      (mul_nonneg_of_nonpos_of_nonpos (min_le_right _ _) hlq)

/-- The product of the even Geodes of disjoint source bands is an
upper envelope for clearing every band. -/
theorem disjoint_bank_geode_majorant {ι : Type*} (I : Finset ι)
    (r degree : ι → ℕ) :
    (∏ i ∈ I, if r i = 0 then (1 : ℤ) else 0) ≤
      ∏ i ∈ I, bonfPoly (2 * degree i) (r i) := by
  apply Finset.prod_le_prod₀
  · intro i _
    split <;> norm_num
  · intro i _
    exact (bonfPoly_even_nonneg_and_ge_ind (degree i) (r i)).2

theorem top_owner_geode_coefficients :
    (8 : ℚ) / 5040 * (72 / 71) < 1 / 600 ∧
    (57 : ℚ) / 100 * (600 / 599) / (3 / 250) < 48 ∧
    (6 : ℚ) * 48 * (1 / 449) * (204 / 1347) < 1 / 10 ∧
    (6 : ℚ) * 48 * (1 / 479) * (84 / 1437) < 9 / 250 := by
  norm_num

theorem wider_owner_geode_coefficients :
    (100 : ℚ) / 49 * (7 / 10) ^ 5 / 120 * (4200 / 4151) < 3 / 1000 ∧
    (57 : ℚ) / 100 * (67 / 60) ^ 4 * (1000 / 997) / (11 / 250) < 81 / 4 ∧
    (81 : ℚ) / 4 * (24 * 248 + 2 * 24 ^ 2) / (426 ^ 2) < 794 / 1000 ∧
    (81 : ℚ) / 4 * (30 * 140 + 2 * 30 ^ 2) / (450 ^ 2) < 601 / 1000 := by
  norm_num

/-- Translate the unit Euler tail cell to a directed log read on the
factorial ruler, using one common denominator for the receipt. -/
def shiftedEulerCell (m : ℕ) (hm : 0 < m) (a : ℤ) : RationalPincer :=
  let P := eulerTailPincer 0 m hm
  { loNum := a, loDen := P.hiDen, hiNum := a + 1, hiDen := P.hiDen,
    hlo := P.hhi, hhi := P.hhi,
    hord := mul_le_mul_of_nonneg_right (by linarith) (Int.natCast_nonneg _) }

theorem shifted_euler_cell_width (m : ℕ) (hm : 0 < m) (a : ℤ) :
    (shiftedEulerCell m hm a).loDen = m * factorialAnchor.prod m ∧
      pincerWidthQ (shiftedEulerCell m hm a) = pincerWidthQ (eulerTailPincer 0 m hm) := by
  refine ⟨by simp [shiftedEulerCell, eulerTailPincer, factorialAnchor_prod], ?_⟩
  rw [(ef25_factorial_tail_pincer 0 m hm).2]
  unfold pincerWidthQ shiftedEulerCell eulerTailPincer
  dsimp only
  rw [show (a + 1) * (↑(m * m.factorial) : ℤ) - a * ↑(m * m.factorial) =
    ↑(m * m.factorial) by ring]
  simp only [Rat.divInt_eq_div, Nat.cast_mul, Int.cast_one]
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hf0 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.factorial_pos m)
  field_simp
  push_cast
  ring

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
