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
    have he : 3+2*((ℓ-3)/2) = ℓ := by omega
    have hi : (ℓ-3)/2 < (N-1)/2 := by omega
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
    have hd : 3 ≤ d ∧ d ≤ N ∧ d%2 = 1 := by dsimp [d]; omega
    by_contra! hn
    have hv : d ∣ secantProduct M r := Nat.dvd_of_mod_eq_zero (by simpa using hn)
    have hp := Nat.minFac_prime (by omega : d ≠ 1)
    have hdiv := Nat.minFac_dvd d
    have hodd := hp.eq_two_or_odd.resolve_left (by intro he; rw [he] at hdiv; omega)
    have hsrc := mem_derivedGeneratorFinset_iff_prime.mpr ⟨(Nat.minFac_le (by omega : 0 < d)).trans hd.2.1, hp⟩
    apply hc _ hsrc hodd
    rw [quadraticDecoder_eq_product_add hp.pos hr, Nat.dvd_add_left (dvd_mul_right d.minFac _)]
    exact hdiv.trans hv

theorem wingStart_le_iff {M q r : ℕ} (hr : r ≤ M) :
    wingStart M q ≤ r ↔ secantProduct M r < q^3 := by
  have hid := product_add_radius_sq hr
  unfold wingStart
  split_ifs with h
  · omega
  · rw [Nat.add_one_le_iff, Nat.sqrt_lt']
    omega

theorem mem_wingRadii {M q r : ℕ} :
    r ∈ wingRadii M q ↔ r ≤ M ∧ q ≤ M-r ∧ (M-r)%2 = 1 ∧ secantProduct M r < q^3 := by
  simp only [wingRadii, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hM, ho⟩
    have hr : r ≤ M := by omega
    exact ⟨hr, by omega, ho, (wingStart_le_iff hr).mp hlo⟩
  · rintro ⟨hr, hqlo, ho, hc⟩
    exact ⟨⟨(wingStart_le_iff hr).mpr hc, by omega⟩, by omega, ho⟩

private theorem rough_of_clear_odd {N q n : ℕ} (hq : IsNextPrimeAboveCutoff N q)
    (hn : 2 ≤ n) (ho : n%2 = 1)
    (hc : ∀ ℓ ∈ derivedGeneratorFinset N, ℓ%2 = 1 → ¬ ℓ ∣ n) : q ≤ n.minFac := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hd := Nat.minFac_dvd n
  have hodd := hp.eq_two_or_odd.resolve_left (by rintro he; rw [he] at hd; omega)
  by_contra! hlt
  have hN : n.minFac ≤ N := le_of_not_gt fun h => hq.2.2 _ h hlt hp
  exact hc _ (mem_derivedGeneratorFinset_iff_prime.mpr ⟨hN, hp⟩) hodd hd

theorem clearsDecoder_iff_rough {N q M r : ℕ} (hq : IsNextPrimeAboveCutoff N q)
    (hs : 2 ≤ M-r) (ho : (M-r)%2 = 1) :
    clearsDecoder N M r ↔ q ≤ (M-r).minFac ∧ q ≤ (M+r).minFac := by
  have hr : r ≤ M := by omega
  constructor
  · intro hc
    have miss (ℓ : ℕ) (hℓ : ℓ ∈ derivedGeneratorFinset N) (hodd : ℓ%2 = 1) :
        ¬ ℓ ∣ M-r ∧ ¬ ℓ ∣ M+r := by
      have hp := (mem_derivedGeneratorFinset_iff_prime.mp hℓ).2
      exact not_or.mp (fun hd => hc ℓ hℓ hodd ((dvd_decoder_iff_endpoints hp hr).mpr hd))
    exact ⟨rough_of_clear_odd hq hs ho (fun ℓ hl h => (miss ℓ hl h).1),
      rough_of_clear_odd hq (by omega) (by omega) (fun ℓ hl h => (miss ℓ hl h).2)⟩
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
  have horder : M-r ≤ M+r := by omega
  rw [clearsDecoder_iff_rough hq hs₂ ho]
  have prime {n : ℕ} (hn : 2 ≤ n) (hb : n < q^2) (hrough : q ≤ n.minFac) : n.Prime := by
    by_contra hc
    have he := Nat.pow_le_pow_left hrough 2
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hc
    rw [sq] at he hb
    omega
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
  rw [cube_floor_secant_wing_zero_obstruction hq hw, mem_frameWinners hA]
  simp [hlo, show 2*M-(M-r) = M+r by omega]

theorem goldbach_pair_of_wing_hit {N q M r : ℕ} (hq : IsNextPrimeAboveCutoff N q) (hw : r ∈ wingHits N M q) :
    ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2*M),
      G.p₁ = M-r ∧ G.p₂ = M+r := by
  obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hw
  obtain ⟨hl, hu⟩ := (cube_floor_secant_wing_zero_obstruction hq hr).mp hc
  exact limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius
    (by have := hl.two_le; omega) hl hu

/-- The square-onset region at the same prefix keeps all odd rows with q ≤ lower and upper < q². -/
def squareRadii (M q : ℕ) : Finset ℕ :=
  (Finset.range (M+1)).filter fun r => q ≤ M-r ∧ (M-r)%2 = 1 ∧ M+r < q^2

def squareHits (N M q : ℕ) : Finset ℕ := (squareRadii M q).filter (clearsDecoder N M)

theorem cubeHits_subset_squareHits (N M q : ℕ) : wingHits N M q ⊆ squareHits N M q := by
  intro r hx
  obtain ⟨hw, hc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hr, hs, ho, hcube⟩ := mem_wingRadii.mp hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hs, ho, upper_lt_square_of_cube hs hcube⟩, hc⟩

/-- An odd physical wing exists exactly when even its outside edge has strictly subcubic area. -/
theorem wingRadii_nonempty_iff {M q : ℕ} (ho : q%2 = 1) :
    (wingRadii M q).Nonempty ↔ q ≤ M ∧ 2*M < q^2+q := by
  have hq : 0 < q := by omega
  have edge (h : q ≤ M) : secantProduct M (M-q) = q*(2*M-q) := by
    unfold secantProduct
    rw [show M-(M-q) = q by omega, show M+(M-q) = 2*M-q by omega]
  constructor
  · rintro ⟨r, hw⟩
    obtain ⟨hr, hs, _, hc⟩ := mem_wingRadii.mp hw
    have hM : q ≤ M := by omega
    have hmono : secantProduct M (M-q) ≤ secantProduct M r := by
      rcases eq_or_lt_of_le (show r ≤ M-q by omega) with h | h
      · rw [h]
      · exact (secantProduct_strict_antitone_in_radius (Nat.sub_le _ _) h).le
    have hprod := hmono.trans_lt hc
    rw [edge hM, show q^3 = q*q^2 by ring] at hprod
    have hupper := (Nat.mul_lt_mul_left hq).mp hprod
    exact ⟨hM, by omega⟩
  · rintro ⟨hM, hcap⟩
    refine ⟨M-q, mem_wingRadii.mpr ⟨Nat.sub_le _ _, by omega, by omega, ?_⟩⟩
    rw [edge hM, show q^3 = q*q^2 by ring]
    exact (Nat.mul_lt_mul_left hq).mpr (by omega)

/-- Whenever the odd cube wing exists, square onset covers the whole odd interval with lower endpoint at least q. -/
theorem full_squareRadii_of_nonempty_wing {M q : ℕ} (ho : q%2 = 1) (hw : (wingRadii M q).Nonempty) :
    squareRadii M q = (Finset.Icc 0 (M-q)).filter fun r => (M-r)%2 = 1 := by
  obtain ⟨hM, hb⟩ := (wingRadii_nonempty_iff ho).mp hw
  ext r
  simp only [squareRadii, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.zero_le, true_and]
  omega

/-- Union over every next-prime cutoff at a fixed odd lower address. The largest eligible q for a prime pair is its lower prime. -/
theorem some_wing_iff_pair_below_lower_square {M r : ℕ} (hs : 3 ≤ M-r) :
    (∃ N q, IsNextPrimeAboveCutoff N q ∧ r ∈ wingHits N M q) ↔
      (M-r).Prime ∧ (M+r).Prime ∧ M+r < (M-r)^2 := by
  constructor
  · rintro ⟨N, q, hq, hh⟩
    obtain ⟨hw, hc⟩ := Finset.mem_filter.mp hh
    obtain ⟨_, hlo, _, hcube⟩ := mem_wingRadii.mp hw
    obtain ⟨hl, hu⟩ := (cube_floor_secant_wing_zero_obstruction hq hw).mp hc
    exact ⟨hl, hu, (upper_lt_square_of_cube hlo hcube).trans_le (Nat.pow_le_pow_left hlo 2)⟩
  · rintro ⟨hl, hu, hb⟩
    have hnext : IsNextPrimeAboveCutoff (M-r-1) (M-r) := ⟨hl, by omega, by intro n h₁ h₂; omega⟩
    have hcube : secantProduct M r < (M-r)^3 := by
      change (M-r)*(M+r) < (M-r)^3
      rw [show (M-r)^3 = (M-r)*(M-r)^2 by ring]
      exact (Nat.mul_lt_mul_left hl.pos).mpr hb
    have hw : r ∈ wingRadii M (M-r) := mem_wingRadii.mpr
      ⟨by omega, le_rfl, hl.eq_two_or_odd.resolve_left (by omega), hcube⟩
    exact ⟨_, _, hnext, Finset.mem_filter.mpr
      ⟨hw, (cube_floor_secant_wing_zero_obstruction hnext hw).mpr ⟨hl, hu⟩⟩⟩

/-- Last integer t with t(t+1) ≤ 2M, computed before reading any candidate endpoint. -/
def squareCutoff (M : ℕ) : ℕ := ((8*M+1).sqrt-1)/2

theorem le_squareCutoff_iff (M t : ℕ) : t ≤ squareCutoff M ↔ t^2+t ≤ 2*M := by
  have hs : 1 ≤ (8*M+1).sqrt := Nat.le_sqrt.mpr (by omega)
  have hb : t ≤ squareCutoff M ↔ 2*t+1 ≤ (8*M+1).sqrt := by unfold squareCutoff; omega
  rw [hb, Nat.le_sqrt', show (2*t+1)^2 = 4*(t^2+t)+1 by ring]
  omega

/-- A single target-determined square screen recovers the union of all valid cube cutoffs on each odd lower address. -/
theorem single_square_screen_eq_all_cube_cutoffs {M r q : ℕ} (hs : 3 ≤ M-r)
    (hq : IsNextPrimeAboveCutoff (squareCutoff M) q) :
    r ∈ squareHits (squareCutoff M) M q ↔ ∃ N b, IsNextPrimeAboveCutoff N b ∧ r ∈ wingHits N M b := by
  rw [some_wing_iff_pair_below_lower_square hs]
  constructor
  · intro hx
    obtain ⟨hw, hc⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hlo, ho, hb⟩ := Finset.mem_filter.mp hw
    obtain ⟨hl, hu⟩ := (square_decoder_iff_pair hq hlo ho hb).mp hc
    exact ⟨hl, hu, hb.trans_le (Nat.pow_le_pow_left hlo 2)⟩
  · rintro ⟨hl, hu, hb⟩
    have hsum : (M-r)+(M+r) = 2*M := by omega
    have hlarge : squareCutoff M < M-r := by
      by_contra! h
      have := (le_squareCutoff_iff M (M-r)).mp h
      omega
    have hlo : q ≤ M-r := le_of_not_gt fun h => hq.2.2 _ hlarge h hl
    have hsize : 2*M < q^2+q := by
      by_contra! h
      exact hq.2.1.not_ge ((le_squareCutoff_iff M q).mpr h)
    have hbudget : M+r < q^2 := by omega
    have ho := hl.eq_two_or_odd.resolve_left (by omega : M-r ≠ 2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hlo, ho, hbudget⟩,
      (square_decoder_iff_pair hq hlo ho hbudget).mpr ⟨hl, hu⟩⟩

/-- A square-screen hit gives the certified pair at these same physical endpoints. -/
theorem goldbach_pair_of_square_hit {N q M r : ℕ} (hq : IsNextPrimeAboveCutoff N q)
    (hh : r ∈ squareHits N M q) :
    ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2*M),
      G.p₁ = M-r ∧ G.p₂ = M+r := by
  obtain ⟨hw, hc⟩ := Finset.mem_filter.mp hh
  obtain ⟨_, hs, ho, hb⟩ := Finset.mem_filter.mp hw
  obtain ⟨hl, hu⟩ := (square_decoder_iff_pair hq hs ho hb).mp hc
  exact limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius
    (by have := hl.two_le; omega) hl hu

/-- The target-only cutoff detects exactly the pairs with s(s+1) > 2M, where s is the lower endpoint. -/
theorem single_square_screen_iff {M r q : ℕ} (hs : 3 ≤ M-r)
    (hq : IsNextPrimeAboveCutoff (squareCutoff M) q) :
    r ∈ squareHits (squareCutoff M) M q ↔
      (M-r).Prime ∧ (M+r).Prime ∧ 2*M < (M-r)^2+(M-r) := by
  rw [single_square_screen_eq_all_cube_cutoffs hs hq, some_wing_iff_pair_below_lower_square hs]
  have hsum : (M-r)+(M+r) = 2*M := by omega
  have hb : M+r < (M-r)^2 ↔ 2*M < (M-r)^2+(M-r) := by omega
  rw [hb]

/-- Every eligible lower address is handled by the small-prime branch or the one square screen, on disjoint ranges. -/
theorem frame_iff_small_or_square {A M a q : ℕ} (hA : 0 < A) (hM : 3 ≤ M)
    (ha : 2 ≤ a ∧ a ≤ M) (hq : IsNextPrimeAboveCutoff (squareCutoff M) q) :
    a ∈ frameWinners A (2*M) ↔
      (a ≤ squareCutoff M ∧ a.Prime ∧ (2*M-a).Prime) ∨
      (squareCutoff M < a ∧ M-a ∈ squareHits (squareCutoff M) M q) := by
  rw [mem_frameWinners hA]
  have hwin : 2 ≤ a ∧ a ≤ 2*M/2 := by omega
  by_cases hsmall : a ≤ squareCutoff M
  · simp [hwin, ha.2, hsmall, Nat.not_lt.mpr hsmall]
  · have ht : 2 ≤ squareCutoff M := (le_squareCutoff_iff M 2).mpr (by omega)
    have hbal : 2*M < a^2+a := lt_of_not_ge fun h => hsmall ((le_squareCutoff_iff M a).mpr h)
    have ha3 : 3 ≤ M-(M-a) := by omega
    rw [single_square_screen_iff ha3 hq, show M-(M-a) = a by omega, show M+(M-a) = 2*M-a by omega]
    simp [hwin, ha.2, hsmall, lt_of_not_ge hsmall, hbal]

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
  apply (WaveActivation.midpointWaveActivation_iff_goldbachPrimePair (by omega)).mpr
  rcases hits M hlarge hres q hq with ⟨a, ha, hsmall, hl, hu⟩ | ⟨r, hr⟩
  · have hmem := (frame_iff_small_or_square (A := 1) (by decide) (by omega) ha hq).mpr (Or.inl ⟨hsmall, hl, hu⟩)
    exact (FlickerFTDMTransmission.frameWinners_nonempty_iff_goldbach (by decide : 0 < 1) _).mp ⟨a, hmem⟩
  · obtain ⟨G, _, _⟩ := goldbach_pair_of_square_hit hq hr
    exact ⟨G⟩

/-- A cleared destination radius with an old composite upper endpoint is a release on the native FTDM step. -/
theorem decoder_iff_release_on_advance {A N q M r : ℕ} (hA : 0 < A)
    (hq : IsNextPrimeAboveCutoff N q) (hw : r ∈ wingRadii (M+1) q) (hpos : 0 < r)
    (hold : ¬ (2*M-(M+1-r)).Prime) :
    clearsDecoder N (M+1) r ↔ M+1-r ∈ TwinGoldbachTransfer.released A (2*M) := by
  obtain ⟨hr, hlo, _, _⟩ := mem_wingRadii.mp hw
  have ha := hq.1.two_le.trans hlo
  rw [cube_floor_secant_wing_zero_obstruction hq hw, TwinGoldbachTransfer.mem_released hA]
  simp [ha, show M+1-r ≤ M by omega, hold, show 2*M-(M+1-r)+2 = M+1+r by omega]

/-- At target 52 both the midpoint and the complement of 3 are composite. -/
theorem target52_two_cutoffs :
    wingRadii 26 7 = {19} ∧ wingHits 5 26 7 = ∅ ∧ squareHits 5 26 7 = {3,15} ∧
      wingHits 7 26 11 = {3,15} ∧ squareCutoff 26 = 6 := by decide +kernel

/-- Relaxing the strict cube limit would admit (5,25). Skipping prime 5 would admit (7,25). -/
theorem cube_equality_and_skipped_source :
    secantProduct 15 10 = 5^3 ∧ clearsDecoder 3 15 10 ∧ ¬ (15+10).Prime ∧
      9 ∈ wingRadii 16 7 ∧ clearsDecoder 3 16 9 ∧ ¬ (16+9).Prime := by decide +kernel

section

set_option maxRecDepth 12000

private theorem next2053 : IsNextPrimeAboveCutoff 2047 2053 := by
  refine ⟨by decide +kernel, by decide, ?_⟩
  intro n hlo hhi hp
  interval_cases n <;> norm_num at hp

/-- The strict wing at E=4,194,314 yields a prime seed and its reflected prime partner. -/
theorem target4194314_cube_pair :
    ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair 4194314,
      G.p₁ = 2053 ∧ G.p₂ = 4192261 := by
  apply goldbach_pair_of_wing_hit (M := 2097157) (r := 2095104) next2053
  exact Finset.mem_filter.mpr ⟨mem_wingRadii.mpr (by decide +kernel),
    (oddDivisorCheck_iff (by decide)).mp (by decide +kernel)⟩

/-- At the next even target the same cutoff certifies a square-screen pair outside the whole strict wing. -/
theorem target4194316_square_pair :
    wingHits 2047 2097158 2053 = ∅ ∧
      ∃ G : limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair 4194316,
        G.p₁ = 2096867 ∧ G.p₂ = 2097449 := by
  have hfast : wingHits 2047 2097158 2053 =
      (wingRadii 2097158 2053).filter fun r => oddDivisorCheck 2047 2097158 r = true :=
    Finset.filter_congr fun _ h => (oddDivisorCheck_iff (mem_wingRadii.mp h).1).symm
  refine ⟨by rw [hfast]; decide +kernel, ?_⟩
  apply goldbach_pair_of_square_hit (M := 2097158) (r := 291) next2053
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), by decide +kernel⟩,
    (oddDivisorCheck_iff (by decide)).mp (by decide +kernel)⟩

end

end

end ExactFlickerTheorem.Goldbach.Research.CubeFloorSecantWing
