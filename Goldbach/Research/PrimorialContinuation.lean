module

public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGap
public import LimitsAndBounds.PrimorialProgressionPnPlusOneRules
public import Goldbach.limits.PrimeToPrimeComplementRelationships

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PrimorialContinuation

@[expose] public section

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
open LimitsAndBounds.GPFownershipRules
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- The cheapest eligible primes through `B` cost at most any at-least-as-large
    selection of eligible prime factors of the cofactor `m`. -/
theorem eligible_primorial_le_cofactor
    (eligible : ℕ → Prop) [DecidablePred eligible] {B m : ℕ} (hB : 1 ≤ B)
    (hm : 0 < m) (S : Finset ℕ) (hS : S ⊆ m.primeFactors)
    (helig : ∀ p ∈ S, eligible p)
    (hk : ((derivedGeneratorFinset B).filter eligible).card ≤ S.card) :
    (∏ p ∈ (derivedGeneratorFinset B).filter eligible, p) ≤ m := by
  let C := (derivedGeneratorFinset B).filter eligible
  have hcard : (C \ S).card ≤ (S \ C).card := by
    have h₁ := Finset.card_sdiff_add_card_inter C S
    have h₂ := Finset.card_sdiff_add_card_inter S C
    rw [Finset.inter_comm S C] at h₂
    change C.card ≤ S.card at hk
    linarith
  have small (p : ℕ) (hp : p ∈ C \ S) : p ≤ B :=
    (mem_derivedGeneratorFinset_iff_prime.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).1
  have large (p : ℕ) (hp : p ∈ S \ C) : B ≤ p := by
    obtain ⟨hs, hc⟩ := Finset.mem_sdiff.mp hp
    by_contra hlt
    exact hc (Finset.mem_filter.mpr ⟨mem_derivedGeneratorFinset_iff_prime.mpr
      ⟨(lt_of_not_ge hlt).le, (Nat.mem_primeFactors.mp (hS hs)).1⟩, helig p hs⟩)
  have hexchange : (∏ p ∈ C \ S, p) ≤ ∏ p ∈ S \ C, p := calc
    _ ≤ ∏ _p ∈ C \ S, B := Finset.prod_le_prod small
    _ = B ^ (C \ S).card := by simp
    _ ≤ B ^ (S \ C).card := Nat.pow_le_pow_right hB hcard
    _ = ∏ _p ∈ S \ C, B := by simp
    _ ≤ _ := Finset.prod_le_prod large
  have split (X Y : Finset ℕ) :
      (∏ p ∈ X \ Y, p) * (∏ p ∈ X ∩ Y, p) = ∏ p ∈ X, p := by
    simpa only [Finset.sdiff_inter_self_left] using
      (Finset.prod_sdiff (f := fun p : ℕ => p) (show X ∩ Y ⊆ X from Finset.inter_subset_left))
  have hs := split S C
  rw [Finset.inter_comm S C] at hs
  calc
    _ = _ := (split C S).symm
    _ ≤ _ := Nat.mul_le_mul_right (∏ p ∈ C ∩ S, p) hexchange
    _ = _ := hs
    _ ≤ m := Nat.le_of_dvd hm
      ((Finset.prod_dvd_prod_of_subset S m.primeFactors id hS).trans m.prod_primeFactors_dvd)

/-- A pure P-k coordinate can first occur at the kth-prime primorial.
    The bound also applies at any earlier prime cutoff. -/
theorem purePk_primorial_floor {B k n : ℕ} (hB : 1 ≤ B)
    (hk : (derivedGeneratorFinset B).card ≤ k) (h : ExactSpecies.RSC_canonicalDefinitions.IsPurePk k n) :
    primorialUpTo B ≤ n := by
  obtain ⟨hn, hlin, hsq, hcube⟩ := h
  have laws := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn
  have hshared := Nat.eq_zero_of_le_zero (laws.1.trans hsq.le)
  let S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  have hsize : k = S.card := by
    simpa only [hlin, hsq, hcube, hshared, Nat.add_zero, Nat.sub_zero, smallOmega_eq_card, S]
      using laws.2.2.2.2.2.1
  have hS : S ⊆ n.primeFactors := fun _ hp => (Nat.mem_primeFactors_of_ne_zero (by linarith)).mpr
    ((mem_primeSupportFinset_iff hn).mp hp)
  simpa only [Finset.filter_true, primorialUpTo] using
    (eligible_primorial_le_cofactor (fun _ => True) hB hn S hS (fun _ _ => trivial)
      (by simpa only [Finset.filter_true, ← hsize] using hk))

/-- For an actual `P(n+1)` phase hit on a translated slot, reserve its full
    prime power before charging the distinct eligible cofactor contributors. -/
theorem power_phase_contributor_bound
    (eligible : ℕ → Prop) [DecidablePred eligible] {A B q e X u H : ℕ}
    (hq : Nat.Prime q) (he : 1 ≤ e) (hcop : Nat.Coprime A q)
    (hphase : X % (q ^ e) = FlickerWaveform.PrimeFlicker_Definitions.clockPhaseNat A (q ^ e) (u : ℤ))
    (hpos : 0 < X * A + u) (hhi : X * A + u ≤ H) (hB : 1 ≤ B)
    (S : Finset ℕ) (hS : S ⊆ ((X * A + u) / q ^ e).primeFactors)
    (helig : ∀ p ∈ S, eligible p)
    (hk : ((derivedGeneratorFinset B).filter eligible).card ≤ S.card) :
    q ^ e * (∏ p ∈ (derivedGeneratorFinset B).filter eligible, p) ≤ H := by
  have hd := (higher_power_clock_placement_and_species_cofactor_shift
    (W := 1) (k := 0) hq he (one_dvd A) hcop (Nat.coprime_one_right q)).1.mpr hphase
  have hrecon := Nat.mul_div_cancel' hd
  have hm : 0 < (X * A + u) / q ^ e := by
    by_contra hz
    rw [Nat.eq_zero_of_not_pos hz, mul_zero] at hrecon
    exact hpos.ne' hrecon.symm
  exact ((Nat.mul_le_mul_left (q ^ e)
    (eligible_primorial_le_cofactor eligible hB hm S hS helig hk)).trans hrecon.le).trans hhi

/-- Physical cofactor positions for the last owner below the square-root horizon.
    The first cofactor is the square pulse. Larger cofactors give distinct-prime products. -/
def finalPrimeCofactors (q H : ℕ) : Finset ℕ :=
  (Finset.Icc q (H / q)).filter Nat.Prime

theorem rough_iff_primorial_coprime {N q n : ℕ} (hnext : IsNextPrimeAboveCutoff N q)
    (hn : 2 ≤ n) : q ≤ n.minFac ↔ Nat.Coprime n (primorialUpTo N) := by
  constructor
  · intro hrough
    by_contra hcop
    obtain ⟨p, hp, hpn, hpW⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    exact hnext.2.1.not_ge ((hrough.trans (Nat.minFac_le_of_dvd hp.two_le hpn)).trans
      ((prime_dvd_primorialUpTo_iff hp).mp hpW))
  · intro hcop
    have hp := Nat.minFac_prime (show n ≠ 1 by linarith)
    by_contra hlt
    have hle : n.minFac ≤ N := le_of_not_gt fun h => hnext.2.2 _ h (lt_of_not_ge hlt) hp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨n.minFac, hp, Nat.minFac_dvd n, (prime_dvd_primorialUpTo_iff hp).mpr hle⟩) hcop

/-- Above the prime-self endpoints, a resonant owner in the final square-root
    band cannot strike a surviving pair. A strike would require two endpoints
    of size at least q², exceeding their sum. -/
theorem resonant_owner_clears_both {L U E q : ℕ} (hq : Nat.Prime q) (hE : q ∣ E)
    (hsum : L + U = E) (hband : E < 2 * q ^ 2) (hL : q < L) (hU : q < U)
    (hlo : q ≤ L.minFac) (hhi : q ≤ U.minFac) : ¬ q ∣ L ∧ ¬ q ∣ U := by
  have size (n : ℕ) (hn : q < n) (hr : q ≤ n.minFac) (hd : q ∣ n) : q ^ 2 ≤ n := by
    have hcomp : ¬ Nat.Prime n := fun hpr =>
      hn.ne ((Nat.prime_dvd_prime_iff_eq hq hpr).mp hd)
    exact (Nat.pow_le_pow_left hr 2).trans (Nat.minFac_sq_le_self (hq.pos.trans hn) hcomp)
  have hsumdvd : q ∣ L + U := hsum.symm ▸ hE
  have block (hl : q ∣ L) (hu : q ∣ U) : False := by
    linarith [size L hL hlo hl, size U hU hhi hu]
  exact ⟨fun hl => block hl ((Nat.dvd_add_right hl).mp hsumdvd),
    fun hu => block ((Nat.dvd_add_left hu).mp hsumdvd) hu⟩

theorem finalPrimeCofactors_eq_singleton {q s H : ℕ} (hq : Nat.Prime q)
    (hs : IsNextPrimeAboveCutoff q s) (hon : q ^ 2 ≤ H) (hoff : H < q * s) :
    finalPrimeCofactors q H = {q} := by
  ext r
  rw [Finset.mem_singleton]
  constructor
  · intro hr
    obtain ⟨hrange, hpr⟩ := Finset.mem_filter.mp hr
    obtain ⟨hqr, hrH⟩ := Finset.mem_Icc.mp hrange
    have hmul := (Nat.le_div_iff_mul_le hq.pos).mp hrH
    have hrs : r < s := by
      by_contra h
      have := Nat.mul_le_mul_left q (le_of_not_gt h)
      nlinarith
    exact (eq_or_lt_of_le hqr).elim Eq.symm (fun h => False.elim (hs.2.2 r h hrs hpr))
  · rintro rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨le_rfl, (Nat.le_div_iff_mul_le hq.pos).mpr (by simpa only [sq] using hon)⟩, hq⟩

private theorem rough_composite_factors {b n H : ℕ} (hn : 2 ≤ n) (hr : b ≤ n.minFac)
    (hhi : n ≤ H) (hcube : H < b ^ 3) (hcomp : ¬ Nat.Prime n) :
    ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ b ≤ p ∧ p ≤ r ∧ n = p * r := by
  rcases LimitsAndBounds.PrimeGaps.MaxNextPrimeGap.post_cube_root_omega_ge_three_empty
      hn hr (hhi.trans_lt hcube) with hone | htwo
  · exact False.elim (hcomp (bigOmega_eq_one_imp_prime hn hone))
  obtain ⟨p, r, hp, hpr, hle, hprod⟩ := (bigOmega_two_factor_unique hn).mp htwo
  rw [hprod, (minFac_and_gpfOf_semiprime hp hpr hle).1] at hr
  exact ⟨p, r, hp, hpr, hr, hle, hprod⟩

theorem finalOwner_composite_iff {n H q s : ℕ} (hq : Nat.Prime q)
    (hs : IsNextPrimeAboveCutoff q s) (hstop : H < s ^ 2) (hcube : H < q ^ 3)
    (hn : 2 ≤ n) (hrough : q ≤ n.minFac) (hhi : n ≤ H) :
    ¬ Nat.Prime n ↔ ∃ r ∈ finalPrimeCofactors q H, n = q * r := by
  constructor
  · intro hcomp
    obtain ⟨p, r, hp, hr, hqp, hpr, hprod⟩ := rough_composite_factors hn hrough hhi hcube hcomp
    have hps : p < s := by
      by_contra h
      have hh := Nat.mul_le_mul (le_of_not_gt h) ((le_of_not_gt h).trans hpr)
      nlinarith [sq s]
    have hpq : p = q := (eq_or_lt_of_le hqp).elim Eq.symm
      (fun hlt => False.elim (hs.2.2 p hlt hps hp))
    subst p
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hpr, (Nat.le_div_iff_mul_le hq.pos).mpr (by simpa only [hprod, mul_comm] using hhi)⟩, hr⟩, hprod⟩
  · rintro ⟨r, hr, rfl⟩ hprime
    have hr2 := (Finset.mem_filter.mp hr).2.two_le
    have hlt : q < q * r := by nlinarith [hq.two_le]
    rcases hprime.eq_one_or_self_of_dvd q (dvd_mul_right q r) with h | h <;> linarith [hq.two_le]

/-- Each physical blocked endpoint determines one unordered pair. Folding both
    endpoint strikes onto the lower coordinate also handles the diagonal. -/
def finalOwnerLowerCoordinates (E q H : ℕ) : Finset ℕ :=
  (finalPrimeCofactors q H).image (fun r => min (q * r) (E - q * r))

theorem primePairs_after_finalOwner {E q s H : ℕ} (T : Finset ℕ)
    (hq : Nat.Prime q) (hs : IsNextPrimeAboveCutoff q s) (hstop : H < s ^ 2) (hcube : H < q ^ 3)
    (hT : ∀ p ∈ T, 2 ≤ p ∧ p ≤ E - p ∧ E - p ≤ H ∧ q ≤ p.minFac ∧ q ≤ (E - p).minFac) :
    T.filter (fun p => Nat.Prime p ∧ Nat.Prime (E - p)) = T \ finalOwnerLowerCoordinates E q H := by
  ext p
  rw [Finset.mem_filter, Finset.mem_sdiff]
  refine and_congr_right fun hp => ?_
  obtain ⟨hp2, horder, hbound, hl, hu⟩ := hT p hp
  have hpe : p ≤ E := horder.trans (Nat.sub_le _ _)
  have hflip : E - (E - p) = p := Nat.sub_sub_self hpe
  have low := finalOwner_composite_iff hq hs hstop hcube hp2 hl (horder.trans hbound)
  have high := finalOwner_composite_iff hq hs hstop hcube (hp2.trans horder) hu hbound
  constructor
  · rintro ⟨hppr, hupr⟩ hmem
    obtain ⟨r, hr, hmin⟩ := Finset.mem_image.mp hmem
    rcases le_total (q * r) (E - q * r) with h | h
    · rw [min_eq_left h] at hmin
      exact low.mpr ⟨r, hr, hmin.symm⟩ hppr
    · rw [min_eq_right h] at hmin
      have hqr : q * r ≤ E := by
        by_contra hgt
        rw [Nat.sub_eq_zero_of_le (le_of_not_ge hgt)] at hmin
        linarith
      exact high.mpr ⟨r, hr, by rw [← hmin, Nat.sub_sub_self hqr]⟩ hupr
  · intro hout
    constructor
    · by_contra hnp
      obtain ⟨r, hr, h⟩ := low.mp hnp
      exact hout (Finset.mem_image.mpr ⟨r, hr, by rw [← h, min_eq_left horder]⟩)
    · by_contra hnp
      obtain ⟨r, hr, h⟩ := high.mp hnp
      exact hout (Finset.mem_image.mpr ⟨r, hr, by rw [← h, hflip, min_eq_right horder]⟩)

theorem goldbachPrimePair_of_finalOwner_budget {E N q s H : ℕ} (T : Finset ℕ)
    (hnext : IsNextPrimeAboveCutoff N q) (hs : IsNextPrimeAboveCutoff q s)
    (hstop : H < s ^ 2) (hcube : H < q ^ 3)
    (hT : ∀ p ∈ T, 2 ≤ p ∧ p ≤ E - p ∧ E - p ≤ H ∧
      Nat.Coprime p (primorialUpTo N) ∧ Nat.Coprime (E - p) (primorialUpTo N))
    (hbudget : (finalPrimeCofactors q H).card < T.card) : Nonempty (GoldbachPrimePair E) := by
  obtain ⟨p, hp, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (finalOwnerLowerCoordinates E q H).card < T.card from Finset.card_image_le.trans_lt hbudget)
  have hmem := Finset.mem_sdiff.mpr ⟨hp, hout⟩
  have hrough (p : ℕ) (hpT : p ∈ T) : 2 ≤ p ∧ p ≤ E - p ∧ E - p ≤ H ∧
      q ≤ p.minFac ∧ q ≤ (E - p).minFac := by
    obtain ⟨hp2, hord, hhi, hl, hu⟩ := hT p hpT
    exact And.intro hp2 ⟨hord, hhi, (rough_iff_primorial_coprime hnext hp2).mpr hl,
      (rough_iff_primorial_coprime hnext (hp2.trans hord)).mpr hu⟩
  rw [← primePairs_after_finalOwner T hnext.1 hs hstop hcube hrough] at hmem
  obtain ⟨_, hppr, hupr⟩ := Finset.mem_filter.mp hmem
  have horder := (hT p hp).2.1
  exact ⟨⟨p, E - p, hppr, hupr, horder, Nat.add_sub_of_le (horder.trans (Nat.sub_le _ _))⟩⟩

/-- Enumerate the square and distinct-prime product species for a single
    endpoint. This table is independent of the reflected endpoint. -/
def cubeProducts (b H : ℕ) : Finset ℕ :=
  (((derivedGeneratorFinset H.sqrt) ×ˢ (derivedGeneratorFinset (H / b))).filter
    fun pr => b ≤ pr.1 ∧ pr.1 ≤ pr.2 ∧ pr.1 * pr.2 ≤ H).image fun pr => pr.1 * pr.2

theorem prime_iff_notMem_cubeProducts {n N b H : ℕ} (hb : IsNextPrimeAboveCutoff N b)
    (hn : 2 ≤ n) (hnH : n ≤ H) (hcube : H < b^3) (hcop : n.Coprime (primorialUpTo N)) :
    Nat.Prime n ↔ n ∉ cubeProducts b H := by
  constructor
  · intro hp hmem
    obtain ⟨⟨d,r⟩,ht,he⟩ := Finset.mem_image.mp hmem
    obtain ⟨hd,hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
    have hd2 := (mem_derivedGeneratorFinset_iff_prime.mp hd).2.two_le
    have hr2 := (mem_derivedGeneratorFinset_iff_prime.mp hr).2.two_le
    change d*r = n at he
    rw [← he, Nat.prime_mul_iff] at hp
    rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  · intro hmiss
    by_contra hcomp
    obtain ⟨d,r,hd,hr,hbd,hdr,hprod⟩ := rough_composite_factors hn
      ((rough_iff_primorial_coprime hb hn).mpr hcop) hnH hcube hcomp
    have hmul : d*r ≤ H := hprod ▸ hnH
    have hdH := Nat.le_sqrt.mpr ((Nat.mul_le_mul_left d hdr).trans hmul)
    have hrH : r ≤ H / b := (Nat.le_div_iff_mul_le hb.1.pos).mpr
      (by simpa only [mul_comm r b] using (Nat.mul_le_mul_right r hbd).trans hmul)
    exact hmiss (Finset.mem_image.mpr ⟨(d,r), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_derivedGeneratorFinset_iff_prime.mpr ⟨hdH,hd⟩,
       mem_derivedGeneratorFinset_iff_prime.mpr ⟨hrH,hr⟩⟩,hbd,hdr,hmul⟩,hprod.symm⟩)

/-- All remaining physical product strikes after the bilateral cube screen.
    The two prime tables stop at sqrt(H) and H/b. Membership of the folded
    coordinate in T applies the phase of the actual window. -/
def clippedCofactorPairs (T : Finset ℕ) (E b H : ℕ) : Finset (ℕ × ℕ) :=
  ((derivedGeneratorFinset H.sqrt) ×ˢ (derivedGeneratorFinset (H / b))).filter fun pr =>
    b ≤ pr.1 ∧ pr.1 ≤ pr.2 ∧ pr.1 * pr.2 ≤ H ∧ min (pr.1 * pr.2) (E - pr.1 * pr.2) ∈ T

theorem primePair_card_floor_from_clippedCofactors {N b E H : ℕ}
    (T : Finset ℕ) (hb : IsNextPrimeAboveCutoff N b) (hcube : H < b ^ 3)
    (hT : ∀ p ∈ T, 2 ≤ p ∧ p ≤ E - p ∧ E - p ≤ H ∧
      Nat.Coprime p (primorialUpTo N) ∧ Nat.Coprime (E - p) (primorialUpTo N)) :
    T.card ≤ (T.filter (fun p => Nat.Prime p ∧ Nat.Prime (E - p))).card +
      (clippedCofactorPairs T E b H).card := by
  by_contra hover
  let good := T.filter (fun p => Nat.Prime p ∧ Nat.Prime (E - p))
  let fold := fun pr : ℕ × ℕ => min (pr.1 * pr.2) (E - pr.1 * pr.2)
  let strikes := (clippedCofactorPairs T E b H).image fold
  have hsmall : (good ∪ strikes).card < T.card := calc
    _ ≤ good.card + strikes.card := Finset.card_union_le _ _
    _ ≤ good.card + (clippedCofactorPairs T E b H).card := Nat.add_le_add_left Finset.card_image_le _
    _ < _ := lt_of_not_ge hover
  obtain ⟨p, hp, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  obtain ⟨hp2, hord, hhi, hl, hu⟩ := hT p hp
  have hpe := hord.trans (Nat.sub_le E p)
  have clear (n : ℕ) (hn : 2 ≤ n) (hnH : n ≤ H) (hcop : Nat.Coprime n (primorialUpTo N))
      (hfold : min n (E - n) = p) : Nat.Prime n := by
    apply (prime_iff_notMem_cubeProducts hb hn hnH hcube hcop).mpr
    intro hit
    obtain ⟨pr,ht,hprod⟩ := Finset.mem_image.mp hit
    obtain ⟨hpr,hbd,hdr,hhi⟩ := Finset.mem_filter.mp ht
    have hf : fold pr = p := by dsimp only [fold]; rwa [hprod]
    have hmem : pr ∈ clippedCofactorPairs T E b H := Finset.mem_filter.mpr
      ⟨hpr,hbd,hdr,hhi,by change fold pr ∈ T; rwa [hf]⟩
    exact hout (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pr,hmem,hf⟩))
  exact hout (Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨hp, clear p hp2 (hord.trans hhi) hl (min_eq_left hord),
      clear (E - p) (hp2.trans hord) hhi hu (by rw [Nat.sub_sub_self hpe, min_eq_right hord])⟩))

theorem goldbachPrimePair_of_clippedCofactor_budget {N b E H : ℕ}
    (T : Finset ℕ) (hb : IsNextPrimeAboveCutoff N b) (hcube : H < b ^ 3)
    (hT : ∀ p ∈ T, 2 ≤ p ∧ p ≤ E - p ∧ E - p ≤ H ∧
      Nat.Coprime p (primorialUpTo N) ∧ Nat.Coprime (E - p) (primorialUpTo N))
    (hbudget : (clippedCofactorPairs T E b H).card < T.card) : Nonempty (GoldbachPrimePair E) := by
  have hfloor := primePair_card_floor_from_clippedCofactors T hb hcube hT
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (show 0 < (T.filter (fun p => Nat.Prime p ∧ Nat.Prime (E - p))).card by linarith)
  obtain ⟨hpT, hprime, hmirror⟩ := Finset.mem_filter.mp hp
  have hord := (hT p hpT).2.1
  exact ⟨⟨p, E - p, hprime, hmirror, hord, Nat.add_sub_of_le (hord.trans (Nat.sub_le _ _))⟩⟩

/-- Two surviving slots on the same mod-30 track suffice at 60068.
    The second has upper endpoint 241², the only remaining product strike. -/
theorem goldbach_60068_by_last_square : Nonempty (GoldbachPrimePair 60068) := by
  have hq : IsNextPrimeAboveCutoff 239 241 := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    intro p hlo hhi
    interval_cases p
    norm_num
  have hs : IsNextPrimeAboveCutoff 241 251 := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    intro p hlo hhi
    interval_cases p <;> norm_num
  have clearsOfPrime {n : ℕ} (hn : Nat.Prime n) (hgt : 239 < n) :
      Nat.Coprime n (primorialUpTo 239) := by
    by_contra hbad
    obtain ⟨r, hr, hd, hW⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hrn := (Nat.prime_dvd_prime_iff_eq hr hn).mp hd
    have hle := (prime_dvd_primorialUpTo_iff hr).mp hW
    linarith
  have clears241sq : Nat.Coprime (60068 - 1987) (primorialUpTo 239) := by
    have hsq : 60068 - 1987 = 241 * 241 := rfl
    rw [hsq]
    have h241 := clearsOfPrime hq.1 (by norm_num)
    exact h241.mul_left h241
  apply goldbachPrimePair_of_finalOwner_budget ({277, 1987} : Finset ℕ) hq hs
    (H := 60068) (by norm_num) (by norm_num)
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by norm_num, by norm_num,
        clearsOfPrime (by norm_num) (by norm_num),
        clearsOfPrime (by norm_num) (by norm_num)⟩
    · exact ⟨by norm_num, by norm_num, by norm_num,
        clearsOfPrime (by norm_num) (by norm_num),
        clears241sq⟩
  · rw [finalPrimeCofactors_eq_singleton hq.1 hs (by norm_num) (by norm_num)]
    norm_num

end
end ExactFlickerTheorem.Goldbach.Research.PrimorialContinuation
