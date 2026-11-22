module

public import Topologies.Domains.SignedIntegerDomains
public import Topologies.SignedModularSignatures
public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import ExactSpecies.PseudoExactSpeciesDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.SignedRSC_CarrierBridge

@[expose] public section

open Topologies.Domains.SignedIntegerDomains
open Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactSpecies.PrimeEX.DehydratingPrimeEx
open ExactSpecies.PrimeEX.RehydratingPrimeEx
open ExactSpecies.RSC_canonicalDefinitions
open ExactSpecies.ExactSpecies_canonicalDefinitions
open ExactSpecies.PseudoExactSpeciesDefinitions

-- ============================================================================
-- SECTION 1: RULE 3 CARRIER-PRESERVING SIGNED RSC & PRIMEEX PROFILE
-- ============================================================================

/-- Complete signed Primary + PseudoPrime RSC carrier over `x : ℤ` (`R * S^2 * C^3`),
    retaining exact sign `∈ {-1, 0, +1}`, LPF-canonical prime-exponent signature, `(R, S, C)` core,
    `IndexedRSC5Tuple`, `ExactSpecies14`, and `PseudoSpecies9` with zero loss to untyped Boolean flags. -/
structure SignedRSCCarrier where
  point : SignedNatPoint
  lpfSignature : List CanonicalSourceRow
  rCore : ℕ
  sCore : ℕ
  cCore : ℕ
  indexedRSC : IndexedRSC5Tuple
  exactSpecies : ExactSpecies14
  pseudoSpecies : PseudoSpecies9
  deriving DecidableEq, Repr

/-- Canonical lift of any signed coordinate `x : ℤ` to its full Primary + PseudoPrime RSC profile. -/
def signedRSCCarrierOf (x : ℤ) : SignedRSCCarrier :=
  let pt := signedNatPointOfInt x
  let deh := dehydrateNat pt.mag
  { point := pt
    lpfSignature := lpfExactSignature pt.mag
    rCore := rehydrateR deh
    sCore := rehydrateS deh
    cCore := rehydrateC deh
    indexedRSC := indexedRSC5Of pt.mag
    exactSpecies := exactSpeciesOf pt.mag
    pseudoSpecies := pseudoSpeciesOf pt.mag }

/-- Exact signed rehydration: `x = sign * (R * S^2 * C^3)` for every nonzero `x : ℤ`. -/
theorem signedRSCCarrier_rehydrate_exact {x : ℤ} (hx : x ≠ 0) :
    let c := signedRSCCarrierOf x
    c.point.sign * ((c.rCore * c.sCore ^ 2 * c.cCore ^ 3 : ℕ) : ℤ) = x := by
  dsimp only [signedRSCCarrierOf]
  have hmag : 1 ≤ x.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  have hreh : rehydrateR (dehydrateNat x.natAbs) *
      rehydrateS (dehydrateNat x.natAbs) ^ 2 *
      rehydrateC (dehydrateNat x.natAbs) ^ 3 = x.natAbs :=
    rehydrateValue_dehydrateNat_eq hmag
  have hpt : (signedNatPointOfInt x).mag = x.natAbs := signedNatPoint_mag_eq_natAbs x
  rw [hpt, hreh]
  exact signedNatPoint_reconstruct x

/-- Reflection invariance of Primary & PseudoPrime species across `±x` (sign flips, RSC preserved). -/
theorem signedRSCCarrier_neg_species_invariant (x : ℤ) :
    (signedRSCCarrierOf (-x)).lpfSignature = (signedRSCCarrierOf x).lpfSignature ∧
    (signedRSCCarrierOf (-x)).rCore = (signedRSCCarrierOf x).rCore ∧
    (signedRSCCarrierOf (-x)).sCore = (signedRSCCarrierOf x).sCore ∧
    (signedRSCCarrierOf (-x)).cCore = (signedRSCCarrierOf x).cCore ∧
    (signedRSCCarrierOf (-x)).indexedRSC = (signedRSCCarrierOf x).indexedRSC ∧
    (signedRSCCarrierOf (-x)).exactSpecies = (signedRSCCarrierOf x).exactSpecies ∧
    (signedRSCCarrierOf (-x)).pseudoSpecies = (signedRSCCarrierOf x).pseudoSpecies := by
  dsimp only [signedRSCCarrierOf]
  rw [signedNatPoint_mag_eq_natAbs (-x), signedNatPoint_mag_eq_natAbs x, Int.natAbs_neg]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- SECTION 2: RULE 4 FINITE VALUATION STRATUM TELESCOPE & SQRT ACTIVE-OWNER GATE
-- ============================================================================

/-- Count of integers in `(L, U]` divisible by `d`. -/
def powerStrikeInterval (L U d : ℕ) : Finset ℕ :=
  (Finset.Ioc L U).filter (fun n => d ∣ n)

/-- Count of integers in `(L, U]` with exact `p`-adic valuation `eDepthExec n p = a`. -/
def exactValuationInterval (L U p a : ℕ) : Finset ℕ :=
  (Finset.Ioc L U).filter (fun n => eDepthExec n p = a)

private theorem card_Icc_one_dvd (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have hcard_Icc : (Finset.Icc 1 (N / d)).card = N / d := by simp [Nat.card_Icc]
  rw [← hcard_Icc]
  refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hIcc, hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, hN⟩ := Finset.mem_Icc.mp hIcc
    have hq_pos : 1 ≤ n / d := Nat.pos_of_ne_zero fun h0 => by
      have hmul := Nat.mul_div_cancel' hdvd
      rw [h0, mul_zero] at hmul; linarith
    exact Finset.mem_Icc.mpr ⟨hq_pos, Nat.div_le_div_right hN⟩
  · intro a ha b hb hEq
    have hda := (Finset.mem_filter.mp ha).2
    have hdb := (Finset.mem_filter.mp hb).2
    rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hEq]
  · intro k hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d k⟩
    · exact Nat.mul_pos hd hk1
    · exact le_trans (Nat.mul_le_mul_left d hkN) (Nat.mul_div_le N d)

/-- Exact floor-difference count of `d`-multiples inside `(L, U]`:
    `|{L < n ≤ U : d ∣ n}| = ⌊U / d⌋ - ⌊L / d⌋`. -/
theorem powerStrikeInterval_card_eq_floor_diff {L U d : ℕ} (hLU : L ≤ U) (hd : 0 < d) :
    (powerStrikeInterval L U d).card = U / d - L / d := by
  have hsplit : Finset.Icc 1 U = Finset.Icc 1 L ∪ Finset.Ioc L U := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · intro ⟨h1, hU⟩
      by_cases hL : n ≤ L
      · exact Or.inl ⟨h1, hL⟩
      · exact Or.inr ⟨Nat.lt_of_not_ge hL, hU⟩
    · rintro (⟨h1, hL⟩ | ⟨hL, hU⟩)
      · exact ⟨h1, le_trans hL hLU⟩
      · exact ⟨by linarith, hU⟩
  have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Ioc L U) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; linarith
  have heq : (Finset.Icc 1 U).filter (fun n => d ∣ n) =
      (Finset.Icc 1 L).filter (fun n => d ∣ n) ∪ powerStrikeInterval L U d := by
    unfold powerStrikeInterval
    rw [hsplit, Finset.filter_union]
  have hcard := congrArg Finset.card heq
  unfold powerStrikeInterval at hcard ⊢
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
    card_Icc_one_dvd U d hd, card_Icc_one_dvd L d hd] at hcard
  have hmono : L / d ≤ U / d := Nat.div_le_div_right hLU
  have hsub := Nat.sub_add_cancel hmono
  linarith

private theorem eDepthExec_eq_iff_pow_dvd {n p a : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    eDepthExec n p = a ↔ p ^ a ∣ n ∧ ¬ (p ^ (a + 1) ∣ n) := by
  obtain ⟨hd, hnd⟩ := eDepthExec_spec hn hp
  constructor
  · rintro rfl; exact ⟨hd, hnd⟩
  · rintro ⟨ha, hna⟩
    apply le_antisymm
    · by_contra hgt
      have hge : a + 1 ≤ eDepthExec n p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      exact hna (dvd_trans (Nat.pow_dvd_pow p hge) hd)
    · by_contra hlt
      have hge : eDepthExec n p + 1 ≤ a := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
      exact hnd (dvd_trans (Nat.pow_dvd_pow p hge) ha)

/-- **Exact Finite `p`-Adic Valuation Stratum Telescope (`Step93`/`Step225` Lift):**
    `|{L < n ≤ U : v_p(n) = a}| = (⌊U/p^a⌋ - ⌊L/p^a⌋) - (⌊U/p^{a+1}⌋ - ⌊L/p^{a+1}⌋)`. -/
theorem exactValuationInterval_card_eq_floor_difference {L U p a : ℕ}
    (hLU : L ≤ U) (hp : 2 ≤ p) :
    (exactValuationInterval L U p a).card =
      (U / p ^ a - L / p ^ a) - (U / p ^ (a + 1) - L / p ^ (a + 1)) := by
  have hp_pos : 0 < p := by linarith
  have hsub : powerStrikeInterval L U (p ^ (a + 1)) ⊆ powerStrikeInterval L U (p ^ a) := by
    intro n hn
    obtain ⟨hIoc, hd⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hIoc, dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ a)) hd⟩
  have hsdiff : powerStrikeInterval L U (p ^ a) \ powerStrikeInterval L U (p ^ (a + 1)) =
      exactValuationInterval L U p a := by
    ext n
    simp only [Finset.mem_sdiff, powerStrikeInterval, exactValuationInterval, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hIoc, ha⟩, hnot⟩
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hIoc).1; linarith
      have hna : ¬ (p ^ (a + 1) ∣ n) := fun h => hnot ⟨hIoc, h⟩
      exact ⟨hIoc, (eDepthExec_eq_iff_pow_dvd hn1 hp).mpr ⟨ha, hna⟩⟩
    · rintro ⟨hIoc, heq⟩
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hIoc).1; linarith
      obtain ⟨ha, hna⟩ := (eDepthExec_eq_iff_pow_dvd hn1 hp).mp heq
      exact ⟨⟨hIoc, ha⟩, fun h => hna h.2⟩
  rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    powerStrikeInterval_card_eq_floor_diff hLU (pow_pos hp_pos a),
    powerStrikeInterval_card_eq_floor_diff hLU (pow_pos hp_pos (a + 1))]

/-- **Rule 4 Deterministic `Nat.sqrt` Active-Owner Gate on `ℤ`:**
    Any prime (or divisor `q ≥ 2`) exceeding `Nat.sqrt x.natAbs` has valuation `≤ 1` in `x.natAbs`. -/
theorem signed_sqrt_active_owner_valuation_le_one {x : ℤ} {q : ℕ}
    (hx : x ≠ 0) (hq : 2 ≤ q) (hgt : Nat.sqrt x.natAbs < q) :
    eDepthExec x.natAbs q ≤ 1 := by
  have hn1 : 1 ≤ x.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hx)
  obtain ⟨hd, _⟩ := eDepthExec_spec hn1 hq
  by_contra hgt1
  have h2 : 2 ≤ eDepthExec x.natAbs q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1)
  have hq2_dvd : q ^ 2 ∣ x.natAbs := dvd_trans (Nat.pow_dvd_pow q h2) hd
  have hq2_le : q * q ≤ x.natAbs := by simpa [sq] using Nat.le_of_dvd hn1 hq2_dvd
  have hle_sqrt : q ≤ Nat.sqrt x.natAbs := Nat.le_sqrt.mpr hq2_le
  linarith

/-- **Rule 4 Finite `3^Ω` Depth Extinction on Screened Odd Coordinates in `ℤ`:**
    If `x : ℤ` is odd and `x.natAbs < 3^k`, then `bigOmega x.natAbs < k`. -/
theorem signed_odd_three_pow_bigOmega_extinction {x : ℤ} {k : ℕ}
    (hx_odd : x.natAbs % 2 = 1) (hlt : x.natAbs < 3 ^ k) :
    bigOmega x.natAbs < k := by
  have hn1 : 1 ≤ x.natAbs := by
    by_contra h0
    have hz : x.natAbs = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hx_odd; norm_num at hx_odd
  have hpow_le : 3 ^ bigOmega x.natAbs ≤ x.natAbs := by
    have hprod : ∏ p ∈ primeDivisorSupport x.natAbs, p ^ eDepthExec x.natAbs p = x.natAbs := by
      have h := rehydrateValue_dehydrateNat_eq hn1
      unfold rehydrateValue rehydrateR rehydrateS rehydrateC dehydrateNat at h
      dsimp only [primeSupportFinset] at h
      rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib] at h
      calc
        ∏ p ∈ primeDivisorSupport x.natAbs, p ^ eDepthExec x.natAbs p
          = ∏ p ∈ primeDivisorSupport x.natAbs,
              p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.linExp (eDepthExec x.natAbs p) *
                (p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp (eDepthExec x.natAbs p)) ^ 2 *
                (p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp (eDepthExec x.natAbs p)) ^ 3 := by
            refine Finset.prod_congr rfl fun p _ => ?_
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
              mul_comm (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp _) 2,
              mul_comm (ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp _) 3,
              (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity _).1]
        _ = x.natAbs := h
    calc 3 ^ bigOmega x.natAbs
        = ∏ p ∈ primeDivisorSupport x.natAbs, 3 ^ eDepthExec x.natAbs p := by
            unfold bigOmega; rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ p ∈ primeDivisorSupport x.natAbs, p ^ eDepthExec x.natAbs p := by
            refine Finset.prod_le_prod fun p hp => ?_
            obtain ⟨hpr, hdvd⟩ := (mem_primeDivisorSupport_iff hn1).mp hp
            have hp_ne2 : p ≠ 2 := fun h2 => by
              have := Nat.mod_eq_zero_of_dvd (h2 ▸ hdvd); linarith
            have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hpr.two_le hp_ne2.symm)
            exact Nat.pow_le_pow_left hp3 _
      _ = x.natAbs := hprod
  have hlt_pow : 3 ^ bigOmega x.natAbs < 3 ^ k := lt_of_le_of_lt hpow_le hlt
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp hlt_pow

end

#print axioms signedRSCCarrier_rehydrate_exact
#print axioms signedRSCCarrier_neg_species_invariant
#print axioms powerStrikeInterval_card_eq_floor_diff
#print axioms exactValuationInterval_card_eq_floor_difference
#print axioms signed_sqrt_active_owner_valuation_le_one
#print axioms signed_odd_three_pow_bigOmega_extinction

end ExactFlickerTheorem.ExactSpecies.SignedRSC_CarrierBridge
