module

public import Goldbach.Research.TwinGoldbachTransfer

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.CubeFloorSecantWing

@[expose] public section

open PrimePulseGenerator.FactorialPrimorialGeneratorSource
open SecantParabola (secantProduct secantProduct_strict_antitone_in_radius)
open PairedFTDMWave (clockPulse clockPulse_eq)
open FlickerFTDMTransmission (frameWinners)
open ForwardBitmapStepping (mem_frameWinners)
open Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega)
open LimitsAndBounds.GPFownershipRules (bigOmega_mul_prime_gpf bigOmega_prime_eq_one)

/-- Part (b) on the physical secant radius. At source five this is M²+4r². -/
def quadraticDecoder (ℓ M r : ℕ) : ℕ := M^2+(ℓ-1)*r^2

def clearsDecoder (N M r : ℕ) : Prop :=
  ∀ ℓ ∈ derivedGeneratorFinset N, ℓ%2 = 1 → ¬ ℓ ∣ quadraticDecoder ℓ M r

instance (N M r : ℕ) : Decidable (clearsDecoder N M r) :=
  inferInstanceAs (Decidable (∀ ℓ ∈ derivedGeneratorFinset N, ℓ%2 = 1 → ¬ ℓ ∣ quadraticDecoder ℓ M r))

/-- First nonnegative radius with strictly subcubic product, before imposing parity or the upper radius. -/
def wingStart (M q : ℕ) : ℕ :=
  if M^2 < q^3 then 0 else (M^2-q^3).sqrt+1

def wingRadii (M q : ℕ) : Finset ℕ :=
  (Finset.Icc (wingStart M q) (M-q)).filter fun r => q ≤ M ∧ (M-r)%2 = 1

def wingHits (N M q : ℕ) : Finset ℕ := (wingRadii M q).filter (clearsDecoder N M)

theorem product_add_radius_sq {M r : ℕ} (hr : r ≤ M) :
    secantProduct M r+r^2 = M^2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [secantProduct, Nat.add_sub_cancel_left]
  ring

theorem quadraticDecoder_eq_product_add {ℓ M r : ℕ} (hℓ : 1 ≤ ℓ) (hr : r ≤ M) :
    quadraticDecoder ℓ M r = secantProduct M r+ℓ*r^2 := by
  unfold quadraticDecoder
  calc
    _ = secantProduct M r+((ℓ-1)+1)*r^2 := by rw [← product_add_radius_sq hr]; ring
    _ = _ := by rw [Nat.sub_add_cancel hℓ]

theorem dvd_decoder_iff_endpoints {ℓ M r : ℕ} (hℓ : ℓ.Prime) (hr : r ≤ M) :
    ℓ ∣ quadraticDecoder ℓ M r ↔ ℓ ∣ M-r ∨ ℓ ∣ M+r := by
  rw [quadraticDecoder_eq_product_add hℓ.pos hr, Nat.dvd_add_left (dvd_mul_right ℓ _)]
  exact hℓ.dvd_mul

/-- The common quadratic pulse reads both endpoints on their quotient and slot addresses. -/
theorem decoder_pulse_iff_endpoint_pulses {A ℓ M r : ℕ} (hℓ : ℓ.Prime) (hr : r ≤ M) :
    clockPulse A ℓ 1 (quadraticDecoder ℓ M r) = 1 ↔
      clockPulse A ℓ 1 (M-r) = 1 ∨ clockPulse A ℓ 1 (M+r) = 1 := by
  simpa only [clockPulse_eq hℓ.pos, pow_one, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    using dvd_decoder_iff_endpoints hℓ hr

/-- Computational form of the same clearance gate. The secant product is shared by all odd divisors. -/
def oddDivisorCheck (N M r : ℕ) : Bool :=
  let W := secantProduct M r
  (List.range ((N-1)/2)).all fun i => W % (3+2*i) != 0

theorem oddDivisorCheck_iff {N M r : ℕ} (hr : r ≤ M) :
    oddDivisorCheck N M r = true ↔ clearsDecoder N M r := by
  constructor
  · intro h ℓ hℓ ho hd
    obtain ⟨hN, hp⟩ := mem_derivedGeneratorFinset_iff_prime.mp hℓ
    have htwo := hp.two_le
    have h3 : 3 ≤ ℓ := by
      rcases eq_or_lt_of_le htwo with h2 | hgt
      · rw [← h2] at ho; norm_num at ho
      · exact hgt
    have hmod : (ℓ - 3) % 2 = 0 := by
      have hm := Nat.add_mod (ℓ - 3) 3 2
      rw [Nat.sub_add_cancel h3, ho] at hm
      rcases Nat.mod_two_eq_zero_or_one (ℓ - 3) with h0 | h1
      · exact h0
      · rw [h1] at hm; norm_num at hm
    have he : 3+2*((ℓ-3)/2) = ℓ := by
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod), Nat.add_sub_cancel' h3]
    have hi : (ℓ-3)/2 < (N-1)/2 := by
      have h2lt : ((ℓ - 3) / 2 + 1) * 2 ≤ N - 1 := by
        have hmul : 2 * ((ℓ - 3) / 2) = ℓ - 3 :=
          Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        have hsub : ℓ - 3 + 2 = ℓ - 1 := by
          calc ℓ - 3 + 2 = ℓ - (1 + 2) + 2 := rfl
            _ = ℓ - 1 - 2 + 2 := by rw [Nat.sub_add_eq]
            _ = ℓ - 1 := Nat.sub_add_cancel (Nat.le_sub_of_add_le (by linarith))
        calc ((ℓ - 3) / 2 + 1) * 2 = 2 * ((ℓ - 3) / 2) + 2 := by ring
          _ = ℓ - 3 + 2 := by rw [hmul]
          _ = ℓ - 1 := hsub
          _ ≤ N - 1 := Nat.sub_le_sub_right hN 1
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_div_iff_mul_le (by norm_num) |>.mpr h2lt)
    have hc := List.all_eq_true.mp h _ (List.mem_range.mpr hi)
    change (secantProduct M r % (3+2*((ℓ-3)/2)) != 0) = true at hc
    rw [he] at hc
    rw [quadraticDecoder_eq_product_add hp.pos hr, Nat.dvd_add_left (dvd_mul_right ℓ _)] at hd
    simp [Nat.mod_eq_zero_of_dvd hd] at hc
  · intro hc
    apply List.all_eq_true.mpr
    intro i hi
    have hi' := List.mem_range.mp hi
    let d := 3+2*i
    change (secantProduct M r % d != 0) = true
    have h2n : 2 * i + 2 ≤ N - 1 := by
      have := Nat.mul_div_le (N - 1) 2
      linarith
    have hN1 : 1 ≤ N := by
      by_contra! h0
      have h0' : N = 0 := Nat.lt_one_iff.mp h0
      subst h0'
      norm_num at hi'
    have hd : 3 ≤ d ∧ d ≤ N ∧ d%2 = 1 := by
      refine ⟨by dsimp [d]; linarith, by dsimp [d]; zify [hN1] at h2n ⊢; linarith, ?_⟩
      dsimp [d]
      rw [Nat.add_mod, Nat.mul_mod_right, add_zero]
    by_contra! hn
    have hv : d ∣ secantProduct M r := Nat.dvd_of_mod_eq_zero (by simpa using hn)
    have hd_ne1 : d ≠ 1 := by linarith [hd.1]
    have hp := Nat.minFac_prime hd_ne1
    have hdiv := Nat.minFac_dvd d
    have hodd : d.minFac % 2 = 1 := hp.eq_two_or_odd.resolve_left (by
      intro he; rw [he] at hdiv
      have := Nat.mod_eq_zero_of_dvd hdiv
      rw [hd.2.2] at this; norm_num at this)
    have hd_pos : 0 < d := by linarith [hd.1]
    have hsrc := mem_derivedGeneratorFinset_iff_prime.mpr ⟨(Nat.minFac_le hd_pos).trans hd.2.1, hp⟩
    apply hc _ hsrc hodd
    rw [quadraticDecoder_eq_product_add hp.pos hr, Nat.dvd_add_left (dvd_mul_right d.minFac _)]
    exact hdiv.trans hv

theorem wingStart_le_iff {M q r : ℕ} (hr : r ≤ M) :
    wingStart M q ≤ r ↔ secantProduct M r < q^3 := by
  have hid := product_add_radius_sq hr
  unfold wingStart
  split_ifs with h
  · constructor
    · intro _; exact lt_of_le_of_lt (Nat.le_add_right _ _ |>.trans hid.le) h
    · intro _; exact Nat.zero_le r
  · rw [Nat.add_one_le_iff, Nat.sqrt_lt']
    have hge : q ^ 3 ≤ M ^ 2 := le_of_not_gt h
    zify [hge]
    constructor <;> intro hlt <;> linarith [hid]

theorem mem_wingRadii {M q r : ℕ} :
    r ∈ wingRadii M q ↔ r ≤ M ∧ q ≤ M-r ∧ (M-r)%2 = 1 ∧ secantProduct M r < q^3 := by
  simp only [wingRadii, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hM, ho⟩
    have hr : r ≤ M := le_trans hhi (Nat.sub_le M q)
    exact ⟨hr, Nat.le_sub_of_add_le (by zify [hr, hM] at hhi ⊢; linarith), ho,
      (wingStart_le_iff hr).mp hlo⟩
  · rintro ⟨hr, hqlo, ho, hc⟩
    have hqM : q ≤ M := le_trans hqlo (Nat.sub_le M r)
    have hrMq : r ≤ M - q := by zify [hr, hqM] at hqlo ⊢; linarith
    exact ⟨⟨(wingStart_le_iff hr).mpr hc, hrMq⟩, hqM, ho⟩

private theorem rough_of_clear_odd {N q n : ℕ} (hq : IsNextPrimeAboveCutoff N q)
    (hn : 2 ≤ n) (ho : n%2 = 1)
    (hc : ∀ ℓ ∈ derivedGeneratorFinset N, ℓ%2 = 1 → ¬ ℓ ∣ n) : q ≤ n.minFac := by
  have hn1 : n ≠ 1 := by linarith
  have hp := Nat.minFac_prime hn1
  have hd := Nat.minFac_dvd n
  have hodd := hp.eq_two_or_odd.resolve_left (by
    rintro he; rw [he] at hd
    have := Nat.mod_eq_zero_of_dvd hd
    rw [ho] at this; norm_num at this)
  by_contra! hlt
  have hN : n.minFac ≤ N := le_of_not_gt fun h => hq.2.2 _ h hlt hp
  exact hc _ (mem_derivedGeneratorFinset_iff_prime.mpr ⟨hN, hp⟩) hodd hd

theorem clearsDecoder_iff_rough {N q M r : ℕ} (hq : IsNextPrimeAboveCutoff N q)
    (hs : 2 ≤ M-r) (ho : (M-r)%2 = 1) :
    clearsDecoder N M r ↔ q ≤ (M-r).minFac ∧ q ≤ (M+r).minFac := by
  have hr : r ≤ M := by
    by_contra! hgt
    have h0 : M - r = 0 := Nat.sub_eq_zero_of_le hgt.le
    rw [h0] at hs; norm_num at hs
  have h2u : 2 ≤ M + r := le_trans hs (le_trans (Nat.sub_le M r) (Nat.le_add_right M r))
  have hou : (M + r) % 2 = 1 := by
    have hadd : M + r = (M - r) + 2 * r := by zify [hr]; ring
    rw [hadd, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, ho]
  constructor
  · intro hc
    have miss (ℓ : ℕ) (hℓ : ℓ ∈ derivedGeneratorFinset N) (hodd : ℓ%2 = 1) :
        ¬ ℓ ∣ M-r ∧ ¬ ℓ ∣ M+r := by
      have hp := (mem_derivedGeneratorFinset_iff_prime.mp hℓ).2
      exact not_or.mp (fun hd => hc ℓ hℓ hodd ((dvd_decoder_iff_endpoints hp hr).mpr hd))
    exact ⟨rough_of_clear_odd hq hs ho (fun ℓ hl h => (miss ℓ hl h).1),
      rough_of_clear_odd hq h2u hou (fun ℓ hl h => (miss ℓ hl h).2)⟩
  · rintro ⟨hl, hu⟩ ℓ hℓ _ hd
    obtain ⟨hN, hp⟩ := mem_derivedGeneratorFinset_iff_prime.mp hℓ
    rcases (dvd_decoder_iff_endpoints hp hr).mp hd with hd | hd
    · have := hl.trans (Nat.minFac_le_of_dvd hp.two_le hd)
      exact hq.2.1.not_ge (this.trans hN)
    · have := hu.trans (Nat.minFac_le_of_dvd hp.two_le hd)
      exact hq.2.1.not_ge (this.trans hN)

/-- Square-onset extension at the same cutoff. Both endpoints fit below the first uncleared source's square. -/
theorem square_decoder_iff_pair {N q M r : ℕ} (hq : IsNextPrimeAboveCutoff N q)
    (hs : q ≤ M-r) (ho : (M-r)%2 = 1) (hu : M+r < q^2) :
    clearsDecoder N M r ↔ (M-r).Prime ∧ (M+r).Prime := by
  have hs₂ := hq.1.two_le.trans hs
  have horder : M-r ≤ M+r := le_trans (Nat.sub_le M r) (Nat.le_add_right M r)
  rw [clearsDecoder_iff_rough hq hs₂ ho]
  have prime {n : ℕ} (hn : 2 ≤ n) (hb : n < q^2) (hrough : q ≤ n.minFac) : n.Prime := by
    by_contra hc
    have he := Nat.pow_le_pow_left hrough 2
    have hn0 : 0 < n := by linarith
    have hsq := Nat.minFac_sq_le_self hn0 hc
    rw [sq] at he hb
    linarith
  exact ⟨fun ⟨hl, hh⟩ => ⟨prime hs₂ (horder.trans_lt hu) hl, prime (hs₂.trans horder) hu hh⟩,
    fun ⟨hl, hh⟩ => by rw [hl.minFac_eq, hh.minFac_eq]; exact ⟨hs, hs.trans horder⟩⟩

theorem upper_lt_square_of_cube {M r q : ℕ} (hs : q ≤ M-r)
    (hc : secantProduct M r < q^3) : M+r < q^2 := by
  by_contra! h
  have hm := Nat.mul_le_mul hs h
  rw [show q*q^2 = q^3 by ring] at hm
  exact hc.not_ge hm

/-- The proposed iff throughout its strict physical cube-floor wing, including radius zero when eligible. -/
theorem cube_floor_secant_wing_zero_obstruction {N q M r : ℕ}
    (hq : IsNextPrimeAboveCutoff N q) (hw : r ∈ wingRadii M q) :
    clearsDecoder N M r ↔ (M-r).Prime ∧ (M+r).Prime := by
  obtain ⟨_, hs, ho, hc⟩ := mem_wingRadii.mp hw
  exact square_decoder_iff_pair hq hs ho (upper_lt_square_of_cube hs hc)

theorem wing_hit_orders {N q M r : ℕ} (hq : IsNextPrimeAboveCutoff N q) (hw : r ∈ wingHits N M q) :
    bigOmega (M-r) = 1 ∧ bigOmega (M+r) = 1 ∧ bigOmega (secantProduct M r) = 2 := by
  obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hw
  obtain ⟨hl, hu⟩ := (cube_floor_secant_wing_zero_obstruction hq hr).mp hc
  exact ⟨bigOmega_prime_eq_one hl, bigOmega_prime_eq_one hu,
    by rw [secantProduct, bigOmega_mul_prime_gpf hl hu.pos, bigOmega_prime_eq_one hu]⟩

theorem wing_hits_eq_frame_filter {A N q M : ℕ} (hA : 0 < A) (hq : IsNextPrimeAboveCutoff N q) :
    wingHits N M q = (wingRadii M q).filter fun r => M-r ∈ frameWinners A (2*M) := by
  apply Finset.filter_congr
  intro r hw
  obtain ⟨hr, hs, _, _⟩ := mem_wingRadii.mp hw
  have hlo := hq.1.two_le.trans hs
  have hhalf : M - r ≤ 2 * M / 2 := by
    rw [Nat.mul_div_cancel_left M (by norm_num)]
    exact Nat.sub_le M r
  have hsub : 2 * M - (M - r) = M + r := by
    have hle : M - r ≤ 2 * M := le_trans (Nat.sub_le M r) (by linarith)
    zify [hr, hle]; ring
  rw [cube_floor_secant_wing_zero_obstruction hq hw, mem_frameWinners hA, hsub]
  simp [hlo]

theorem goldbach_pair_of_wing_hit {N q M r : ℕ} (hq : IsNextPrimeAboveCutoff N q) (hw : r ∈ wingHits N M q) :
    ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2*M),
      G.p₁ = M-r ∧ G.p₂ = M+r := by
  obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hw
  obtain ⟨hl, hu⟩ := (cube_floor_secant_wing_zero_obstruction hq hr).mp hc
  have hrm := (mem_wingRadii.mp hr).1
  have hlt : r < M := by
    by_contra! hle
    have h0 : M - r = 0 := Nat.sub_eq_zero_of_le hle
    have h2 := hl.two_le
    rw [h0] at h2; norm_num at h2
  have h2mr : M - r ≤ 2 * M := le_trans (Nat.sub_le M r) (by linarith)
  have h2Mr : 2 * M - (M - r) = M + r := by zify [hrm, h2mr]; ring
  exact limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius hlt hl
    (by simpa only [h2Mr] using hu)

/-- The square-onset region at the same prefix keeps all odd rows with q ≤ lower and upper < q². -/
def squareRadii (M q : ℕ) : Finset ℕ :=
  (Finset.range (M+1)).filter fun r => q ≤ M-r ∧ (M-r)%2 = 1 ∧ M+r < q^2

def squareHits (N M q : ℕ) : Finset ℕ := (squareRadii M q).filter (clearsDecoder N M)

theorem cubeHits_subset_squareHits (N M q : ℕ) : wingHits N M q ⊆ squareHits N M q := by
  intro r hx
  obtain ⟨hw, hc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hr, hs, ho, hcube⟩ := mem_wingRadii.mp hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hs, ho, upper_lt_square_of_cube hs hcube⟩, hc⟩

/-- An odd physical wing exists exactly when even its outside edge has strictly subcubic area. -/
theorem wingRadii_nonempty_iff {M q : ℕ} (ho : q%2 = 1) :
    (wingRadii M q).Nonempty ↔ q ≤ M ∧ 2*M < q^2+q := by
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hp
    · norm_num at ho
    · exact hp
  have edge (h : q ≤ M) : secantProduct M (M-q) = q*(2*M-q) := by
    unfold secantProduct
    have h1 : M - (M - q) = q := Nat.sub_sub_self h
    have h2m : q ≤ 2 * M := le_trans h (by linarith)
    have h2 : M + (M - q) = 2 * M - q := by zify [h, h2m]; ring
    rw [h1, h2]
  constructor
  · rintro ⟨r, hw⟩
    obtain ⟨hr, hs, _, hc⟩ := mem_wingRadii.mp hw
    have hM : q ≤ M := le_trans hs (Nat.sub_le M r)
    have hr_le : r ≤ M - q := by zify [hr, hM] at hs ⊢; linarith
    have hmono : secantProduct M (M-q) ≤ secantProduct M r := by
      rcases eq_or_lt_of_le hr_le with h | h
      · rw [h]
      · exact (secantProduct_strict_antitone_in_radius (Nat.sub_le _ _) h).le
    have hprod := hmono.trans_lt hc
    rw [edge hM, show q^3 = q*q^2 by ring] at hprod
    have hupper := (Nat.mul_lt_mul_left hq).mp hprod
    have h2M : q ≤ 2 * M := le_trans hM (by linarith)
    zify [h2M] at hupper
    exact ⟨hM, by linarith⟩
  · rintro ⟨hM, hcap⟩
    have hsub : M - (M - q) = q := Nat.sub_sub_self hM
    refine ⟨M-q, mem_wingRadii.mpr ⟨Nat.sub_le _ _, hsub.symm.le, by rwa [hsub], ?_⟩⟩
    rw [edge hM, show q^3 = q*q^2 by ring]
    have h2M : q ≤ 2 * M := le_trans hM (by linarith)
    exact (Nat.mul_lt_mul_left hq).mpr (by zify [h2M]; linarith)

/-- Whenever the odd cube wing exists, square onset covers the whole odd interval with lower endpoint at least q. -/
theorem full_squareRadii_of_nonempty_wing {M q : ℕ} (ho : q%2 = 1) (hw : (wingRadii M q).Nonempty) :
    squareRadii M q = (Finset.Icc 0 (M-q)).filter fun r => (M-r)%2 = 1 := by
  obtain ⟨hM, hb⟩ := (wingRadii_nonempty_iff ho).mp hw
  ext r
  simp only [squareRadii, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]
  constructor
  · rintro ⟨hr_lt, hq, ho', _⟩
    have hr : r ≤ M := Nat.lt_succ_iff.mp hr_lt
    exact ⟨by zify [hr, hM] at hq ⊢; linarith, ho'⟩
  · rintro ⟨hrq, ho'⟩
    have hr : r ≤ M := le_trans hrq (Nat.sub_le M q)
    have hq : q ≤ M - r := by zify [hr, hM] at hrq ⊢; linarith
    refine ⟨Nat.lt_succ_of_le hr, hq, ho', ?_⟩
    zify [hr, hM] at hrq hb ⊢
    linarith

/-- Union over every next-prime cutoff at a fixed odd lower address. The largest eligible q for a prime pair is its lower prime. -/
theorem some_wing_iff_pair_below_lower_square {M r : ℕ} (hs : 3 ≤ M-r) :
    (∃ N q, IsNextPrimeAboveCutoff N q ∧ r ∈ wingHits N M q) ↔
      (M-r).Prime ∧ (M+r).Prime ∧ M+r < (M-r)^2 := by
  have hr : r ≤ M := by
    by_contra! hgt
    have h0 : M - r = 0 := Nat.sub_eq_zero_of_le hgt.le
    rw [h0] at hs; norm_num at hs
  constructor
  · rintro ⟨N, q, hq, hh⟩
    obtain ⟨hw, hc⟩ := Finset.mem_filter.mp hh
    obtain ⟨_, hlo, _, hcube⟩ := mem_wingRadii.mp hw
    obtain ⟨hl, hu⟩ := (cube_floor_secant_wing_zero_obstruction hq hw).mp hc
    exact ⟨hl, hu, (upper_lt_square_of_cube hlo hcube).trans_le (Nat.pow_le_pow_left hlo 2)⟩
  · rintro ⟨hl, hu, hb⟩
    have hnext : IsNextPrimeAboveCutoff (M-r-1) (M-r) := by
      refine ⟨hl, Nat.sub_lt (by linarith) (by norm_num), ?_⟩
      intro n h₁ h₂
      have hle : n ≤ M - r - 1 := Nat.le_pred_of_lt h₂
      exact absurd (lt_of_lt_of_le h₁ hle) (lt_irrefl _)
    have hcube : secantProduct M r < (M-r)^3 := by
      change (M-r)*(M+r) < (M-r)^3
      rw [show (M-r)^3 = (M-r)*(M-r)^2 by ring]
      exact (Nat.mul_lt_mul_left hl.pos).mpr hb
    have hne2 : M - r ≠ 2 := by intro h2; rw [h2] at hs; norm_num at hs
    have hw : r ∈ wingRadii M (M-r) := mem_wingRadii.mpr
      ⟨hr, le_rfl, hl.eq_two_or_odd.resolve_left hne2, hcube⟩
    exact ⟨_, _, hnext, Finset.mem_filter.mpr
      ⟨hw, (cube_floor_secant_wing_zero_obstruction hnext hw).mpr ⟨hl, hu⟩⟩⟩

/-- Last integer t with t(t+1) ≤ 2M, computed before reading any candidate endpoint. -/
def squareCutoff (M : ℕ) : ℕ := ((8*M+1).sqrt-1)/2

theorem le_squareCutoff_iff (M t : ℕ) : t ≤ squareCutoff M ↔ t^2+t ≤ 2*M := by
  have hs : 1 ≤ (8*M+1).sqrt := Nat.le_sqrt.mpr (by linarith)
  have hb : t ≤ squareCutoff M ↔ 2*t+1 ≤ (8*M+1).sqrt := by
    unfold squareCutoff
    constructor
    · intro h
      have hmul : 2 * t ≤ 2 * (((8 * M + 1).sqrt - 1) / 2) := Nat.mul_le_mul_left 2 h
      have hdiv := Nat.mul_div_le ((8 * M + 1).sqrt - 1) 2
      zify [hs] at hmul hdiv ⊢
      linarith
    · intro h
      refine Nat.le_div_iff_mul_le (by norm_num) |>.mpr ?_
      zify [hs] at h ⊢
      linarith
  rw [hb, Nat.le_sqrt', show (2*t+1)^2 = 4*(t^2+t)+1 by ring]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- A single target-determined square screen recovers the union of all valid cube cutoffs on each odd lower address. -/
theorem single_square_screen_eq_all_cube_cutoffs {M r q : ℕ} (hs : 3 ≤ M-r)
    (hq : IsNextPrimeAboveCutoff (squareCutoff M) q) :
    r ∈ squareHits (squareCutoff M) M q ↔ ∃ N b, IsNextPrimeAboveCutoff N b ∧ r ∈ wingHits N M b := by
  have hr : r ≤ M := by
    by_contra! hgt
    have h0 : M - r = 0 := Nat.sub_eq_zero_of_le hgt.le
    rw [h0] at hs; norm_num at hs
  have hsum : (M-r)+(M+r) = 2*M := by zify [hr]; ring
  rw [some_wing_iff_pair_below_lower_square hs]
  constructor
  · intro hx
    obtain ⟨hw, hc⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hlo, ho, hb⟩ := Finset.mem_filter.mp hw
    obtain ⟨hl, hu⟩ := (square_decoder_iff_pair hq hlo ho hb).mp hc
    exact ⟨hl, hu, hb.trans_le (Nat.pow_le_pow_left hlo 2)⟩
  · rintro ⟨hl, hu, hb⟩
    have hlarge : squareCutoff M < M-r := by
      by_contra! h
      have hle := (le_squareCutoff_iff M (M-r)).mp h
      nlinarith [hb, hsum]
    have hlo : q ≤ M-r := le_of_not_gt fun h => hq.2.2 _ hlarge h hl
    have hsize : 2*M < q^2+q := by
      by_contra! h
      exact hq.2.1.not_ge ((le_squareCutoff_iff M q).mpr h)
    have hbudget : M+r < q^2 := by
      have hq_le : q ≤ M - r := hlo
      linarith
    have hne2 : M - r ≠ 2 := by intro h2; rw [h2] at hs; norm_num at hs
    have ho := hl.eq_two_or_odd.resolve_left hne2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr), hlo, ho, hbudget⟩,
      (square_decoder_iff_pair hq hlo ho hbudget).mpr ⟨hl, hu⟩⟩

/-- A square-screen hit gives the certified pair at these same physical endpoints. -/
theorem goldbach_pair_of_square_hit {N q M r : ℕ} (hq : IsNextPrimeAboveCutoff N q)
    (hh : r ∈ squareHits N M q) :
    ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2*M),
      G.p₁ = M-r ∧ G.p₂ = M+r := by
  obtain ⟨hw, hc⟩ := Finset.mem_filter.mp hh
  obtain ⟨hr_lt, hs, ho, hb⟩ := Finset.mem_filter.mp hw
  have hrm : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_lt)
  obtain ⟨hl, hu⟩ := (square_decoder_iff_pair hq hs ho hb).mp hc
  have hlt : r < M := by
    by_contra! hle
    have h0 : M - r = 0 := Nat.sub_eq_zero_of_le hle
    have h2 := hl.two_le
    rw [h0] at h2; norm_num at h2
  have h2mr : M - r ≤ 2 * M := le_trans (Nat.sub_le M r) (by linarith)
  have h2Mr : 2 * M - (M - r) = M + r := by zify [hrm, h2mr]; ring
  exact limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius hlt hl
    (by simpa only [h2Mr] using hu)

/-- The target-only cutoff detects exactly the pairs with s(s+1) > 2M, where s is the lower endpoint. -/
theorem single_square_screen_iff {M r q : ℕ} (hs : 3 ≤ M-r)
    (hq : IsNextPrimeAboveCutoff (squareCutoff M) q) :
    r ∈ squareHits (squareCutoff M) M q ↔
      (M-r).Prime ∧ (M+r).Prime ∧ 2*M < (M-r)^2+(M-r) := by
  have hr : r ≤ M := by
    by_contra! hgt
    have h0 : M - r = 0 := Nat.sub_eq_zero_of_le hgt.le
    rw [h0] at hs; norm_num at hs
  rw [single_square_screen_eq_all_cube_cutoffs hs hq, some_wing_iff_pair_below_lower_square hs]
  have hsum : (M-r)+(M+r) = 2*M := by zify [hr]; ring
  have hb : M+r < (M-r)^2 ↔ 2*M < (M-r)^2+(M-r) := by
    constructor <;> intro h <;> linarith
  rw [hb]

/-- Every eligible lower address is handled by the small-prime branch or the one square screen, on disjoint ranges. -/
theorem frame_iff_small_or_square {A M a q : ℕ} (hA : 0 < A) (hM : 3 ≤ M)
    (ha : 2 ≤ a ∧ a ≤ M) (hq : IsNextPrimeAboveCutoff (squareCutoff M) q) :
    a ∈ frameWinners A (2*M) ↔
      (a ≤ squareCutoff M ∧ a.Prime ∧ (2*M-a).Prime) ∨
      (squareCutoff M < a ∧ M-a ∈ squareHits (squareCutoff M) M q) := by
  rw [mem_frameWinners hA]
  have hwin : 2 ≤ a ∧ a ≤ 2*M/2 := by
    rw [Nat.mul_div_cancel_left M (by norm_num)]
    exact ha
  by_cases hsmall : a ≤ squareCutoff M
  · simp [hwin, ha.2, hsmall, Nat.not_lt.mpr hsmall]
  · have ht : 2 ≤ squareCutoff M := (le_squareCutoff_iff M 2).mpr (by linarith)
    have hbal : 2*M < a^2+a := lt_of_not_ge fun h => hsmall ((le_squareCutoff_iff M a).mpr h)
    have ha_gt : squareCutoff M < a := lt_of_not_ge hsmall
    have ha3 : 3 ≤ M-(M-a) := by
      rw [Nat.sub_sub_self ha.2]
      linarith
    have hsub_a : M - (M - a) = a := Nat.sub_sub_self ha.2
    have hadd_a : M + (M - a) = 2 * M - a := by zify [ha.2, show a ≤ 2*M by linarith]; ring
    rw [single_square_screen_iff ha3 hq, hsub_a, hadd_a]
    simp [hwin, hsmall, ha_gt, hbal, ha.2]

/-- One sufficient dispatch for the residual capstone. Small prime summands stay eligible. -/
theorem binary_goldbach_of_residual_decoder_hits
    (hits : ∀ M, 2097152 < M → LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M →
      ∀ q, IsNextPrimeAboveCutoff (squareCutoff M) q →
      (∃ a, (2 ≤ a ∧ a ≤ M) ∧ a ≤ squareCutoff M ∧ a.Prime ∧ (2*M-a).Prime) ∨
        (squareHits (squareCutoff M) M q).Nonempty) :
    ∀ E, 4 ≤ E → E%2 = 0 → Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  apply SquareTailCoverage.binary_goldbach_from_activation_above_2097152
  intro M hlarge hres
  obtain ⟨q, hq, _⟩ := exists_unique_nextPrimeAboveCutoff (squareCutoff M)
  have hM3 : 3 ≤ M := by linarith
  apply (WaveActivation.midpointWaveActivation_iff_goldbachPrimePair hM3).mpr
  rcases hits M hlarge hres q hq with ⟨a, ha, hsmall, hl, hu⟩ | ⟨r, hr⟩
  · have hmem := (frame_iff_small_or_square (A := 1) (by norm_num) hM3 ha hq).mpr (Or.inl ⟨hsmall, hl, hu⟩)
    exact (FlickerFTDMTransmission.frameWinners_nonempty_iff_goldbach (by norm_num : 0 < 1) _).mp ⟨a, hmem⟩
  · obtain ⟨G, _, _⟩ := goldbach_pair_of_square_hit hq hr
    exact ⟨G⟩

/-- A cleared destination radius with an old composite upper endpoint is a release on the native FTDM step. -/
theorem decoder_iff_release_on_advance {A N q M r : ℕ} (hA : 0 < A)
    (hq : IsNextPrimeAboveCutoff N q) (hw : r ∈ wingRadii (M+1) q) (hpos : 0 < r)
    (hold : ¬ (2*M-(M+1-r)).Prime) :
    clearsDecoder N (M+1) r ↔ M+1-r ∈ TwinGoldbachTransfer.released A (2*M) := by
  obtain ⟨hr, hlo, _, _⟩ := mem_wingRadii.mp hw
  have ha := hq.1.two_le.trans hlo
  have hsub_le : M + 1 - r ≤ M := by zify [hr, hpos]; linarith
  have hsum : 2 * M - (M + 1 - r) + 2 = M + 1 + r := by
    have h1 : M + 1 - r ≤ 2 * M := le_trans hsub_le (by linarith)
    zify [hr, h1]; ring
  rw [cube_floor_secant_wing_zero_obstruction hq hw, TwinGoldbachTransfer.mem_released hA]
  simp [ha, hsub_le, hold, hsum]

private def allTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => f s
  | d + 1, s => allTree f d s && allTree f d (s + 2 ^ d)

private theorem allTree_sound (f : ℕ → Bool) :
    ∀ d s i : ℕ, allTree f d s = true → s ≤ i → i < s + 2 ^ d → f i = true
  | 0, s, i, h, hlo, hhi => by
    have : i = s := le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    rwa [this]
  | d + 1, s, i, h, hlo, hhi => by
    simp only [allTree, Bool.and_eq_true] at h
    rcases lt_or_ge i (s + 2 ^ d) with hlt | hge
    · exact allTree_sound f d s i h.1 hlo hlt
    · exact allTree_sound f d (s + 2 ^ d) i h.2 hge (by rw [pow_succ] at hhi; linarith)

private theorem prime2053 : (2053 : ℕ).Prime := by
  have hchk : allTree (fun i => !Nat.blt i 46 || !Nat.ble 2 i || (2053 % i != 0)) 6 0 = true := rfl
  by_contra hc
  have hm := Nat.minFac_sq_le_self (by norm_num : 0 < 2053) hc
  have hp := Nat.minFac_prime (by norm_num : (2053 : ℕ) ≠ 1)
  have hlt : (2053 : ℕ).minFac < 46 := by
    by_contra! hge
    have hmul := Nat.mul_le_mul hge hge
    rw [sq] at hm
    linarith
  have hc' := allTree_sound _ 6 0 (2053 : ℕ).minFac hchk (Nat.zero_le _) (lt_of_lt_of_le hlt (by norm_num))
  simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc'
  rcases hc' with (hc1 | hc2) | hc3
  · rw [Nat.blt_eq.mpr hlt] at hc1; exact Bool.noConfusion hc1
  · rw [Nat.ble_eq.mpr hp.two_le] at hc2; exact Bool.noConfusion hc2
  · exact hc3 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd 2053))

private theorem prime3 : (3 : ℕ).Prime := Nat.prime_three
private theorem prime5 : (5 : ℕ).Prime := by norm_num
private theorem prime7 : (7 : ℕ).Prime := by norm_num
private theorem prime11 : (11 : ℕ).Prime := by norm_num
private theorem prime13 : (13 : ℕ).Prime := by norm_num
private theorem prime29 : (29 : ℕ).Prime := by norm_num

private theorem clearsDecoder5_26_iff (r : ℕ) (hr : r ≤ 26) :
    clearsDecoder 5 26 r ↔ (oddDivisorCheck 5 26 r = true) :=
  (oddDivisorCheck_iff hr).symm

private theorem clearsDecoder7_26_iff (r : ℕ) (hr : r ≤ 26) :
    clearsDecoder 7 26 r ↔ (oddDivisorCheck 7 26 r = true) :=
  (oddDivisorCheck_iff hr).symm

/-- At target 52 both the midpoint and the complement of 3 are composite. -/
theorem target52_two_cutoffs :
    wingRadii 26 7 = {19} ∧ wingHits 5 26 7 = ∅ ∧ squareHits 5 26 7 = {3,15} ∧
      wingHits 7 26 11 = {3,15} ∧ squareCutoff 26 = 6 := by
  have hws7 : wingStart 26 7 = 19 := by
    unfold wingStart
    have hlt : ¬ 26 ^ 2 < 7 ^ 3 := by norm_num
    simp only [hlt, ↓reduceIte]
    have hsub : 26 ^ 2 - 7 ^ 3 = 333 := by norm_num
    rw [hsub]
    have hsq : (333 : ℕ).sqrt = 18 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num))
      · exact Nat.le_sqrt.mpr (by norm_num)
    rw [hsq]
  have hws11 : wingStart 26 11 = 0 := by
    unfold wingStart
    have hlt : 26 ^ 2 < 11 ^ 3 := by norm_num
    simp only [hlt, ↓reduceIte]
  have hwr7 : wingRadii 26 7 = {19} := by
    ext r
    simp only [wingRadii, hws7, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, _⟩
      have : 26 - 7 = 19 := by norm_num
      linarith
    · rintro rfl
      norm_num
  have hwh5 : wingHits 5 26 7 = ∅ := by
    ext r
    simp only [wingHits, hwr7, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro rfl
    rw [clearsDecoder5_26_iff 19 (by norm_num)]
    intro h
    have hf : oddDivisorCheck 5 26 19 = false := rfl
    rw [hf] at h; exact Bool.noConfusion h
  have hsh5 : squareHits 5 26 7 = {3, 15} := by
    have hchk : allTree (fun r => !Nat.blt r 27 ||
        ((Nat.ble 7 (26 - r) && ((26 - r) % 2 == 1) && Nat.blt (26 + r) (7 ^ 2) &&
          oddDivisorCheck 5 26 r) == (r == 3 || r == 15))) 5 0 = true := rfl
    ext r
    simp only [squareHits, squareRadii, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hr_lt, hlo, ho, hhi⟩, hclr⟩
      have hclr' := (clearsDecoder5_26_iff r (Nat.lt_succ_iff.mp hr_lt)).mp hclr
      have hc := allTree_sound _ 5 0 r hchk (Nat.zero_le r) (lt_trans hr_lt (by norm_num))
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      rcases hc with h1 | h2
      · exact absurd hr_lt (Nat.not_lt.mpr (le_of_not_gt (by
          intro hlt; rw [Nat.blt_eq.mpr hlt] at h1; exact Bool.noConfusion h1)))
      · have hhi' : 26 + r < 49 := by rw [show (49 : ℕ) = 7 ^ 2 by norm_num]; exact hhi
        have hlhs : (Nat.ble 7 (26 - r) && ((26 - r) % 2 == 1) && Nat.blt (26 + r) (7 ^ 2) &&
            oddDivisorCheck 5 26 r) = true := by
          simp [Nat.ble_eq.mpr hlo, ho, hhi', hclr']
        rw [hlhs] at h2
        rcases Bool.or_eq_true _ _ |>.mp h2.symm with he | he
        · left; exact beq_iff_eq.mp he
        · right; exact beq_iff_eq.mp he
    · rintro (rfl | rfl)
      · exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
          (clearsDecoder5_26_iff 3 (by norm_num)).mpr rfl⟩
      · exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
          (clearsDecoder5_26_iff 15 (by norm_num)).mpr rfl⟩
  have hwh7 : wingHits 7 26 11 = {3, 15} := by
    have hchk : allTree (fun r => !Nat.blt r 16 ||
        ((((26 - r) % 2 == 1) && oddDivisorCheck 7 26 r) == (r == 3 || r == 15))) 4 0 = true := rfl
    ext r
    simp only [wingHits, wingRadii, hws11, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨_, hr15⟩, _, ho⟩, hclr⟩
      have hr16 : r < 16 := lt_of_le_of_lt hr15 (by norm_num)
      have hclr' := (clearsDecoder7_26_iff r (le_trans hr15 (by norm_num))).mp hclr
      have hc := allTree_sound _ 4 0 r hchk (Nat.zero_le r) hr16
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
      rcases hc with h1 | h2
      · rw [Nat.blt_eq.mpr hr16] at h1; exact Bool.noConfusion h1
      · have hlhs : (((26 - r) % 2 == 1) && oddDivisorCheck 7 26 r) = true := by
          simp [ho, hclr']
        rw [hlhs] at h2
        rcases Bool.or_eq_true _ _ |>.mp h2.symm with he | he
        · left; exact beq_iff_eq.mp he
        · right; exact beq_iff_eq.mp he
    · rintro (rfl | rfl)
      · exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
          (clearsDecoder7_26_iff 3 (by norm_num)).mpr rfl⟩
      · exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
          (clearsDecoder7_26_iff 15 (by norm_num)).mpr rfl⟩
  have hsc : squareCutoff 26 = 6 := by
    unfold squareCutoff
    have hsq : (8 * 26 + 1 : ℕ).sqrt = 14 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num))
      · exact Nat.le_sqrt.mpr (by norm_num)
    rw [hsq]
  exact ⟨hwr7, hwh5, hsh5, hwh7, hsc⟩

/-- Relaxing the strict cube limit would admit (5,25). Skipping prime 5 would admit (7,25). -/
theorem cube_equality_and_skipped_source :
    secantProduct 15 10 = 5^3 ∧ clearsDecoder 3 15 10 ∧ ¬ (15+10).Prime ∧
      9 ∈ wingRadii 16 7 ∧ clearsDecoder 3 16 9 ∧ ¬ (16+9).Prime := by
  have hc1 : clearsDecoder 3 15 10 := (oddDivisorCheck_iff (by norm_num)).mp rfl
  have hc2 : clearsDecoder 3 16 9 := (oddDivisorCheck_iff (by norm_num)).mp rfl
  have hnp : ¬ (25 : ℕ).Prime := by
    intro h
    have hd := h.eq_one_or_self_of_dvd 5 (by norm_num)
    norm_num at hd
  have hwr : 9 ∈ wingRadii 16 7 := mem_wingRadii.mpr ⟨by norm_num, by norm_num, by norm_num, by
    unfold secantProduct; norm_num⟩
  exact ⟨by unfold secantProduct; norm_num, hc1, by simpa using hnp, hwr, hc2, by simpa using hnp⟩

private theorem next2053 : IsNextPrimeAboveCutoff 2047 2053 := by
  refine ⟨prime2053, by norm_num, ?_⟩
  intro n hlo hhi hp
  have hc : n = 2048 ∨ n = 2049 ∨ n = 2050 ∨ n = 2051 ∨ n = 2052 := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlo) with h | h; · exact Or.inl h.symm
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inl h.symm)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inr (Or.inl h.symm))
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (le_antisymm (Nat.lt_succ_iff.mp hhi) (Nat.succ_le_of_lt h)))))
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact absurd (hp.eq_one_or_self_of_dvd 2 (by norm_num)) (by norm_num)
  · exact absurd (hp.eq_one_or_self_of_dvd 3 (by norm_num)) (by norm_num)
  · exact absurd (hp.eq_one_or_self_of_dvd 2 (by norm_num)) (by norm_num)
  · exact absurd (hp.eq_one_or_self_of_dvd 7 (by norm_num)) (by norm_num)
  · exact absurd (hp.eq_one_or_self_of_dvd 2 (by norm_num)) (by norm_num)

private def oddDivTree (W : ℕ) : ℕ → ℕ → Bool
  | 0, i => Nat.ble 1023 i || (W % (3 + 2 * i) != 0)
  | d + 1, i => oddDivTree W d i && oddDivTree W d (i + 2 ^ d)

private theorem oddDivTree_sound (W : ℕ) :
    ∀ d s i : ℕ, oddDivTree W d s = true → s ≤ i → i < s + 2 ^ d →
      i < 1023 → (W % (3 + 2 * i) != 0) = true
  | 0, s, i, h, hlo, hhi, hlt => by
    have heq : i = s := le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    rw [heq] at hlt
    simp only [oddDivTree, Bool.or_eq_true, Nat.ble_eq] at h
    rcases h with h1 | h2
    · exact absurd hlt (Nat.not_lt.mpr h1)
    · rwa [heq]
  | d + 1, s, i, h, hlo, hhi, hlt => by
    simp only [oddDivTree, Bool.and_eq_true] at h
    rcases lt_or_ge i (s + 2 ^ d) with h1 | h2
    · exact oddDivTree_sound W d s i h.1 hlo h1 hlt
    · exact oddDivTree_sound W d (s + 2 ^ d) i h.2 h2 (by rw [pow_succ] at hhi; linarith) hlt

private theorem oddDivisorCheck_2047 {M r : ℕ}
    (h0 : oddDivTree (secantProduct M r) 8 0 = true)
    (h1 : oddDivTree (secantProduct M r) 8 256 = true)
    (h2 : oddDivTree (secantProduct M r) 8 512 = true)
    (h3 : oddDivTree (secantProduct M r) 8 768 = true) :
    oddDivisorCheck 2047 M r = true := by
  unfold oddDivisorCheck
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i < 1023 := by simpa using List.mem_range.mp hi
  rcases lt_or_ge i 512 with hlt2 | hge2
  · rcases lt_or_ge i 256 with hlt1 | hge1
    · exact oddDivTree_sound _ 8 0 i h0 (Nat.zero_le i) hlt1 hi'
    · exact oddDivTree_sound _ 8 256 i h1 hge1 hlt2 hi'
  · rcases lt_or_ge i 768 with hlt3 | hge3
    · exact oddDivTree_sound _ 8 512 i h2 hge2 hlt3 hi'
    · exact oddDivTree_sound _ 8 768 i h3 hge3 (lt_of_lt_of_le hi' (by norm_num)) hi'

private theorem chk_4194314_0 : oddDivTree (secantProduct 2097157 2095104) 8 0 = true := rfl
private theorem chk_4194314_1 : oddDivTree (secantProduct 2097157 2095104) 8 256 = true := rfl
private theorem chk_4194314_2 : oddDivTree (secantProduct 2097157 2095104) 8 512 = true := rfl
private theorem chk_4194314_3 : oddDivTree (secantProduct 2097157 2095104) 8 768 = true := rfl

private theorem chk_4194316_0 : oddDivTree (secantProduct 2097158 291) 8 0 = true := rfl
private theorem chk_4194316_1 : oddDivTree (secantProduct 2097158 291) 8 256 = true := rfl
private theorem chk_4194316_2 : oddDivTree (secantProduct 2097158 291) 8 512 = true := rfl
private theorem chk_4194316_3 : oddDivTree (secantProduct 2097158 291) 8 768 = true := rfl

/-- The strict wing at E=4,194,314 yields a prime seed and its reflected prime partner. -/
theorem target4194314_cube_pair :
    ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair 4194314,
      G.p₁ = 2053 ∧ G.p₂ = 4192261 := by
  apply goldbach_pair_of_wing_hit (M := 2097157) (r := 2095104) next2053
  exact Finset.mem_filter.mpr ⟨mem_wingRadii.mpr (by unfold secantProduct; norm_num),
    (oddDivisorCheck_iff (by norm_num)).mp
      (oddDivisorCheck_2047 chk_4194314_0 chk_4194314_1 chk_4194314_2 chk_4194314_3)⟩

private theorem fail_of_small_dvd {M r d : ℕ} (hd_pr : d.Prime) (hd2047 : d ≤ 2047)
    (hodd : d % 2 = 1) (hr : r ≤ M) (hdvd : d ∣ M - r ∨ d ∣ M + r) :
    ¬ clearsDecoder 2047 M r := by
  intro hc
  exact hc d (mem_derivedGeneratorFinset_iff_prime.mpr ⟨hd2047, hd_pr⟩) hodd
    ((dvd_decoder_iff_endpoints hd_pr hr).mpr hdvd)

/-- At the next even target the same cutoff certifies a square-screen pair outside the whole strict wing. -/
theorem target4194316_square_pair :
    wingHits 2047 2097158 2053 = ∅ ∧
      ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair 4194316,
        G.p₁ = 2096867 ∧ G.p₂ = 2097449 := by
  have hws : wingStart 2097158 2053 = 2095094 := by
    unfold wingStart
    have hlt : ¬ 2097158 ^ 2 < 2053 ^ 3 := by norm_num
    simp only [hlt, ↓reduceIte]
    have hsq : (2097158 ^ 2 - 2053 ^ 3 : ℕ).sqrt = 2095093 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by norm_num))
      · exact Nat.le_sqrt.mpr (by norm_num)
    rw [hsq]
  have hempty : wingHits 2047 2097158 2053 = ∅ := by
    ext r
    simp only [wingHits, wingRadii, hws, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
      iff_false, not_and]
    intro ⟨⟨hlo, hhi⟩, _, ho⟩
    have hr : r ≤ 2097158 := le_trans hhi (by norm_num)
    have h6 : r = 2095095 ∨ r = 2095097 ∨ r = 2095099 ∨ r = 2095101 ∨ r = 2095103 ∨ r = 2095105 := by
      have hsub : 2097158 - 2053 = 2095105 := by norm_num
      rw [hsub] at hhi
      have hodd_r : r % 2 = 1 := by
        have hm := Nat.add_mod (2097158 - r) r 2
        rw [Nat.sub_add_cancel hr, ho] at hm
        rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
        · rw [h0] at hm; norm_num at hm
        · exact h1
      have hmod_r : ∀ k : ℕ, r ≠ 2 * k := fun k hk => by
        rw [hk, Nat.mul_mod_right] at hodd_r; norm_num at hodd_r
      rcases eq_or_lt_of_le hlo with rfl | h1; · exact absurd (by norm_num : (2095094 : ℕ) = 2 * 1047547) (hmod_r 1047547)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with rfl | h2; · exact Or.inl rfl
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2) with rfl | h3; · exact absurd (by norm_num : (2095096 : ℕ) = 2 * 1047548) (hmod_r 1047548)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h3) with rfl | h4; · exact Or.inr (Or.inl rfl)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h4) with rfl | h5; · exact absurd (by norm_num : (2095098 : ℕ) = 2 * 1047549) (hmod_r 1047549)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h5) with rfl | h6; · exact Or.inr (Or.inr (Or.inl rfl))
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h6) with rfl | h7; · exact absurd (by norm_num : (2095100 : ℕ) = 2 * 1047550) (hmod_r 1047550)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h7) with rfl | h8; · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h8) with rfl | h9; · exact absurd (by norm_num : (2095102 : ℕ) = 2 * 1047551) (hmod_r 1047551)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h9) with rfl | h10; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt h10) with rfl | h11; · exact absurd (by norm_num : (2095104 : ℕ) = 2 * 1047552) (hmod_r 1047552)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (le_antisymm hhi (Nat.succ_le_of_lt h11))))))
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fail_of_small_dvd prime13 (by norm_num) (by norm_num) hr (Or.inr (by norm_num))
    · exact fail_of_small_dvd prime3 (by norm_num) (by norm_num) hr (Or.inl (by norm_num))
    · exact fail_of_small_dvd prime29 (by norm_num) (by norm_num) hr (Or.inl (by norm_num))
    · exact fail_of_small_dvd prime11 (by norm_num) (by norm_num) hr (Or.inl (by norm_num))
    · exact fail_of_small_dvd prime3 (by norm_num) (by norm_num) hr (Or.inl (by norm_num))
    · exact fail_of_small_dvd prime3 (by norm_num) (by norm_num) hr (Or.inr (by norm_num))
  refine ⟨hempty, ?_⟩
  apply goldbach_pair_of_square_hit (M := 2097158) (r := 291) next2053
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩,
    (oddDivisorCheck_iff (by norm_num)).mp
      (oddDivisorCheck_2047 chk_4194316_0 chk_4194316_1 chk_4194316_2 chk_4194316_3)⟩

end

end ExactFlickerTheorem.Goldbach.Research.CubeFloorSecantWing
