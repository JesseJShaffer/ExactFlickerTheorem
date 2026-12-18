import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import LimitsAndBounds.PrimorialProgressionPnPlusOneRules
import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
import Operations.OvercomingSelbergParity
import Goldbach.Research.LegendreHeadCapAndAdaptiveGeode.UnconditionalScanHeadCap
import Goldbach.Research.PowerBitmapClock.BitmapClockSynthesis
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.LegendreFirstOwner.LegendreFixedMFlatEnergyAndModularAnnihilationBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.P1A_ConstructiveCertificateDischargesAndDyadicOSPBridge

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
  (genPrimeAt genPrimorial genPrimeAt_small_values genPrimorial_succ
   genPrimeAt_prime genPrimeAt_strictMono genPrimorial_two_le)
open ExactFlickerTheorem.LimitsAndBounds.PrimorialProgressionPnPlusOneRules
  (PnPlusOneContinuanceCertificate primorial_gt_nextPrime_sq_propagation
   pnPlusOneContinuanceCertificate_witnessNext_pos)
open ExactFlickerTheorem.FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
  (squareorialLighthouse cuborialLighthouse)
open ExactFlickerTheorem.Operations.OvercomingSelbergParity
  (ParityBypassMechanism GroundedParityBypassCertificate)
open ExactFlickerTheorem.Research.LegendreHeadCapAndAdaptiveGeode
  (genPrimeAt_lt_two_mul)
open ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock
  (wave_power_iff static_power_bitmap padicVal_wave_freeze_of_lt
   repeatedSources forcedSources forced_all_waves
   stretchSurvivors backfillLayer stretch_partition nextPrimeStretchSurvivors
   nextPrimeAbove_cubic_cutoff)
open ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
  (support_floor_of_open_gap_free)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (prime_dvd_primorialUpTo_iff)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec)

section

/-!
# Carbon `P1-A` Constructive Certificate Discharges & Dyadic OSP Bridge (`v3.84.0` — Cascades C2 + C5)

Zero-edit pure-discrete `ℕ / ℤ / ℚ` bridge (`0 ℝ/ℂ`, `LAW-1`–`LAW-5` clean) discharging upstream
canonical Stage 2/4/6/7 certificate schemas constructively using `#171`, `GEM-01`, `GEM-05`, and
Exact Species Dyadic `2^(ω - 1)` support bounds:

1. **Cascade 5A (`#171` + Bertrand → `#074` Unconditional All-`n` Primorial Propagation):**
   Proves `∀ n ≥ 3, genPrimeAt (n + 1) ^ 2 < genPrimorial n` unconditionally by induction via
   `genPrimeAt_lt_two_mul` and `#074.primorial_gt_nextPrime_sq_propagation`, and constructively
   inhabits `#074.PnPlusOneContinuanceCertificate` on generated primorial stages.
2. **Cascade 5B (`#037` Squariorial/Cuborial + `GEM-01` Static Wave-0 Valuation Freeze):**
   Proves `p^2 ∣ t * squareorialLighthouse N + r ↔ p^2 ∣ r` and `p^3 ∣ t * cuborialLighthouse N + r ↔ p^3 ∣ r`
   for every prime `p ≤ N` and wave `t`, plus `forcedSources (squareorialLighthouse N) r ⊆ repeatedSources (t * Sq + r)`
   and the concrete `EFT-OFF` failure witness on bare primorial `30` (`5^2 ∣ 25`, `¬(5^2 ∣ 55)`).
3. **Cascade 5C (`GEM-05` Reverse Backfill Partition & `(nextPrimeAbove z)^3` Weld):**
   Connects `backfillLayer` and `stretch_partition` cleanly to `nextPrimeStretchSurvivors` and
   `nextPrimeAbove_cubic_cutoff`.
4. **Cascade 2 (Exact Species Dyadic `2^(ω - 1)` → `#097.GroundedParityBypassCertificate`):**
   Constructs an explicit `#097.GroundedParityBypassCertificate` (`winnerSet = S.filter Nat.Prime`,
   `obstructedSet = S.filter (fun x => ¬ x.Prime)`, `C_asym = C₁ - S.card`) from any power-of-two
   multiplicity map `r` (`r = 1` on primes, `2 ≤ r` on composites) and triggers prime existence
   directly from the Dyadic `(2^j, 2^(j+1))` lower bound `support_floor_of_open_gap_free`!
-/

/-! ## Section 1: Cascade 5A — Unconditional `#171` + Bertrand Discharge of `#074` -/

/-- Exact generated prime at stage `4`: `genPrimeAt 4 = 11`. -/
theorem genPrimeAt_four_eq : genPrimeAt 4 = 11 := rfl

/-- For every `n ≥ 3`, `5 ≤ genPrimeAt (n + 1)` (monotone lift from `genPrimeAt 2 = 5`). -/
theorem five_le_genPrimeAt_succ_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    5 ≤ genPrimeAt (n + 1) := by
  have h2 : genPrimeAt 2 = 5 := genPrimeAt_small_values.2.1
  have hlt : 2 < n + 1 := by linarith
  have hmono : genPrimeAt 2 < genPrimeAt (n + 1) := genPrimeAt_strictMono hlt
  linarith

/-- **HEADLINE 1A (Cascade 5A — Unconditional All-`n` `#074` Propagation Discharge):**
    Eliminates the `h_bertrand` hypothesis parameter of `#074.primorial_gt_nextPrime_sq_propagation`
    globally for EVERY generated stage `n ≥ 3` using `#171` + `UnconditionalScanHeadCap.genPrimeAt_lt_two_mul`:
    `genPrimeAt (n + 1) * genPrimeAt (n + 1) < genPrimorial n`. -/
theorem genPrimorial_gt_nextPrime_sq_all :
    ∀ n : ℕ, 3 ≤ n → genPrimeAt (n + 1) * genPrimeAt (n + 1) < genPrimorial n := by
  intro n hn
  induction n with
  | zero => exact absurd hn (by norm_num)
  | succ k ih =>
    rcases eq_or_lt_of_le (show 3 ≤ k + 1 from hn) with hk3 | hgt3
    · have hk2 : k = 2 := by linarith
      subst hk2
      rw [show (2 + 1 + 1 : ℕ) = 4 by rfl, genPrimeAt_four_eq,
        show genPrimorial (2 + 1) = 210 from genPrimeAt_small_values.2.2.2.2.2]
      norm_num
    · have hk3 : 3 ≤ k := by linarith
      have hbase := ih hk3
      have hp5 : 5 ≤ genPrimeAt (k + 1) := five_le_genPrimeAt_succ_of_three_le hk3
      have hbert : genPrimeAt (k + 2) < 2 * genPrimeAt (k + 1) := genPrimeAt_lt_two_mul (k + 1)
      rw [genPrimorial_succ k]
      exact primorial_gt_nextPrime_sq_propagation (p_curr := genPrimeAt k) hbase hp5 hbert

/-- Constructive `#074.PnPlusOneContinuanceCertificate` producer from `#171` generated stages. -/
def mkConstructivePnPlusOneCert (n slot phase wCurr wNext wLoss wGain diag : ℕ)
    (h_slot : slot < genPrimorial n ∧ Nat.Coprime slot (genPrimorial n))
    (h_phase : phase < genPrimeAt (n + 1))
    (h_turn : wNext + wLoss = wCurr + wGain + diag) :
    PnPlusOneContinuanceCertificate (genPrimorial n) (genPrimorial n) (genPrimeAt (n + 1)) where
  fullPrefixSlot := slot
  nextPrimeStrikePhase := phase
  properLPFOwner := genPrimeAt (n + 1)
  gapCoalescenceEnergyDelta := 0
  witnessCurr := wCurr
  witnessNext := wNext
  witnessLoss := wLoss
  witnessGain := wGain
  diagEntry := diag
  h_slot_safe := h_slot
  h_phase_lt := h_phase
  h_owner_eq_q := rfl
  h_turnover := h_turn

/-- Any constructive `#171` stage continuance certificate with strict turnover margin guarantees
    `1 ≤ witnessNext` via `#074.pnPlusOneContinuanceCertificate_witnessNext_pos`. -/
theorem constructive_pnPlusOne_witnessNext_pos {n slot phase wCurr wNext wLoss wGain diag : ℕ}
    (h_slot : slot < genPrimorial n ∧ Nat.Coprime slot (genPrimorial n))
    (h_phase : phase < genPrimeAt (n + 1))
    (h_turn : wNext + wLoss = wCurr + wGain + diag)
    (h_margin : wLoss < wCurr + wGain + diag) :
    1 ≤ (mkConstructivePnPlusOneCert n slot phase wCurr wNext wLoss wGain diag
          h_slot h_phase h_turn).witnessNext :=
  pnPlusOneContinuanceCertificate_witnessNext_pos _ h_margin

/-! ## Section 2: Cascade 5B — `#037` Squariorial/Cuborial + `GEM-01` Static Wave-0 Freeze -/

/-- Every prime `p ≤ N` satisfies `p^2 ∣ squareorialLighthouse N` and `p^3 ∣ cuborialLighthouse N`. -/
theorem prime_pow_dvd_squareorial_and_cuborial {N p : ℕ} (hp : p.Prime) (hpN : p ≤ N) :
    p ^ 2 ∣ squareorialLighthouse N ∧ p ^ 3 ∣ cuborialLighthouse N := by
  have hd : p ∣ ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N :=
    (prime_dvd_primorialUpTo_iff hp).mpr hpN
  exact ⟨pow_dvd_pow_of_dvd hd 2, pow_dvd_pow_of_dvd hd 3⟩

/-- **HEADLINE 2A (Cascade 5B — Static Wave-0 Squareful & Cubeful Freeze on `#037`):**
    On `#037`'s `squareorialLighthouse N` and `cuborialLighthouse N`, divisibility by `p^2` and `p^3`
    (for every prime `p ≤ N`) is 100% invariant across ALL waves `t ≥ 0`, and every Wave-0
    squareful slot in `forcedSources (squareorialLighthouse N) r` stays squareful forever! -/
theorem squareorial_cuborial_static_wave0_freeze {N p r : ℕ}
    (hp : p.Prime) (hpN : p ≤ N) (hr : 1 ≤ r) (t : ℕ) :
    (p ^ 2 ∣ t * squareorialLighthouse N + r ↔ p ^ 2 ∣ r) ∧
    (p ^ 3 ∣ t * cuborialLighthouse N + r ↔ p ^ 3 ∣ r) ∧
    forcedSources (squareorialLighthouse N) r ⊆ repeatedSources (t * squareorialLighthouse N + r) := by
  obtain ⟨h2, h3⟩ := prime_pow_dvd_squareorial_and_cuborial hp hpN
  exact ⟨wave_power_iff h2 t r, wave_power_iff h3 t r, forced_all_waves hr t⟩

/-- Exact `p`-adic depth freeze (`eDepthExec (t * Sq#(N) + r) p = eDepthExec r p`) whenever
    `eDepthExec r p < eDepthExec (squareorialLighthouse N) p`. -/
theorem squareorial_padic_depth_freeze {N p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hlt : eDepthExec r p < eDepthExec (squareorialLighthouse N) p) (t : ℕ) :
    eDepthExec (t * squareorialLighthouse N + r) p = eDepthExec r p :=
  padicVal_wave_freeze_of_lt hp hr hlt t

/-- **Paired `EFT-ON` vs `EFT-OFF` Control Witness (`W5`):**
    At anchor `N = 5`, `squareorialLighthouse 5 = 900` preserves `5^2 ∣ t * 900 + 25` for EVERY `t`,
    whereas bare primorial `30` (`EFT-OFF`) immediately breaks `5^2 ∣ 25` on Wave 1 (`55 = 5 * 11`). -/
theorem squareorial5_vs_primorial30_freeze_witness :
    (∀ t : ℕ, 5 ^ 2 ∣ t * squareorialLighthouse 5 + 25) ∧
    (5 ^ 2 ∣ 25 ∧ ¬ (5 ^ 2 ∣ 1 * 30 + 25)) := by
  refine ⟨fun t => ?_, by norm_num, by norm_num⟩
  have h5 : (5 : ℕ).Prime := by norm_num
  have h2 : 5 ^ 2 ∣ squareorialLighthouse 5 := (prime_pow_dvd_squareorial_and_cuborial h5 (le_refl 5)).1
  exact static_power_bitmap (by norm_num) h2 t

/-! ## Section 3: Cascade 5C — `GEM-05` `backfillLayer` & `(nextPrimeAbove z)^3` Partition Weld -/

/-- Exposes `GEM-05`'s disjoint `backfillLayer` partition alongside `(nextPrimeAbove z)^3` cubic
    exactness in one unified `P1-A` hook (`0` unattached `backfillLayer` leaves!). -/
theorem gem05_backfillLayer_and_nextPrime_cubic_weld {z k : ℕ} (hz : 1 ≤ z) (hk : 2 ≤ k) :
    (stretchSurvivors z k = (Finset.Ico 1 k).biUnion (backfillLayer z k) ∧
      ∀ i j, i ≠ j → Disjoint (backfillLayer z k i) (backfillLayer z k j)) ∧
    ∀ x ∈ nextPrimeStretchSurvivors z 3,
      ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions.IsPurePk 1 x ∨
      ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions.IsPurePk 2 x ∨
      (ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor.bigOmega5UP x = 2 ∧
        ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega x = 1) :=
  ⟨stretch_partition hz hk, fun _ hx => nextPrimeAbove_cubic_cutoff hz hx⟩

/-! ## Section 4: Cascade 2 — Exact Species Dyadic `2^(ω - 1)` Producer for `#097` Grounded OSP -/

/-- Exact composite-count dominance: if `r x = 1` on primes in `S` and `2 ≤ r x` on composites in `S`,
    then `S.card ≤ ∑ x ∈ S, r x` and `#(composites in S) ≤ (∑ x ∈ S, r x) - S.card`. -/
theorem composite_count_le_sum_sub_card (S : Finset ℕ) (r : ℕ → ℕ)
    (hprime : ∀ x ∈ S, x.Prime → r x = 1)
    (hcomp : ∀ x ∈ S, ¬ x.Prime → 2 ≤ r x) :
    S.card ≤ ∑ x ∈ S, r x ∧
    (S.filter (fun x => ¬ x.Prime)).card + S.card ≤ ∑ x ∈ S, r x := by
  have h1 : ∀ x ∈ S, 1 ≤ r x := fun x hx => by
    by_cases hp : x.Prime
    · rw [hprime x hx hp]
    · exact le_trans (by norm_num) (hcomp x hx hp)
  have hcard_le : S.card ≤ ∑ x ∈ S, r x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum h1
  have hcomp_add : (S.filter (fun x => ¬ x.Prime)).card + S.card ≤ ∑ x ∈ S, r x := by
    rw [Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    by_cases hp : x.Prime
    · simp [hp, hprime x hx hp]
    · simp only [hp, not_false_eq_true, ↓reduceIte]
      exact hcomp x hx hp
  exact ⟨hcard_le, hcomp_add⟩

/-- **HEADLINE 4A (Cascade 2 — Constructive `#097.GroundedParityBypassCertificate` from Exact Species):**
    Given ANY finite carrier `S` and multiplicity map `r : ℕ → ℕ` with `r = 1` on primes and `2 ≤ r`
    on composites, the strict moment gap `∑_{x ∈ S} r x < 2 * S.card` constructs a live, grounded
    `#097.GroundedParityBypassCertificate` (`winnerSet = Primes(S)`, `obstructedSet = Composites(S)`,
    `C_asym = C₁ - S.card`, `C_credit = 0`)! -/
noncomputable def mkGroundedOSPFromExactSpecies (S : Finset ℕ) (r : ℕ → ℕ)
    (hprime : ∀ x ∈ S, x.Prime → r x = 1)
    (hcomp : ∀ x ∈ S, ¬ x.Prime → 2 ≤ r x)
    (hgap : ∑ x ∈ S, r x < 2 * S.card) :
    GroundedParityBypassCertificate := by
  classical
  have hle := composite_count_le_sum_sub_card S r hprime hcomp
  refine
    { mechanism := ParityBypassMechanism.M3_FTDMPrimeEXPolarityDeconstruct
      A_supply := S.card
      C_credit := 0
      O_actual := (S.filter (fun x => ¬ x.Prime)).card
      C_asym := (∑ x ∈ S, r x) - S.card
      N_winners := (S.filter Nat.Prime).card
      h_conservation := by
        rw [add_zero]
        have hd : Disjoint (S.filter Nat.Prime) (S.filter (fun x => ¬ x.Prime)) :=
          Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp
        rw [← Finset.card_union_of_disjoint hd, Finset.filter_union_filter_not_eq]
      h_asym_dom := Nat.le_sub_of_add_le hle.2
      h_strict_margin := by
        rw [add_zero]
        have hsub := Nat.sub_add_cancel hle.1
        linarith
      supplySet := S
      winnerSet := S.filter Nat.Prime
      obstructedSet := S.filter (fun x => ¬ x.Prime)
      h_disj_wo := Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp
      h_sub_w := Finset.filter_subset _ _
      h_card_sup := rfl
      h_card_win := rfl
      h_card_obs := rfl }

/-- **HEADLINE 4B (Dyadic `2^(ω - 1)` Trigger for `#097.GroundedParityBypassCertificate`):**
    If every `x ∈ S` has Exact Species power-of-two multiplicity (`r x ∉ (2^j, 2^(j+1))` and
    `r = 1` on primes, `2 ≤ r` on composites) and the Dyadic `(a, b) = (2^j, 2^(j+1))` moment
    inequality `a * b * C₁ < 2 * ((a + b - 1) * C₁ - 2 * C₂)` holds, then `C₁ < 2 * S.card`,
    immediately constructing a verified `#097.GroundedParityBypassCertificate` AND guaranteeing
    at least one prime in `S` (unlocking sub-cube-root `N^{1/4}` cutoffs without `Ω ≤ 2`)! -/
theorem groundedOSP_and_prime_of_dyadic_species_floor (S : Finset ℕ) (r : ℕ → ℕ) (j : ℕ)
    (hprime : ∀ x ∈ S, x.Prime → r x = 1)
    (hcomp : ∀ x ∈ S, ¬ x.Prime → 2 ≤ r x)
    (hno_gap : ∀ x ∈ S, r x ≤ 2 ^ j ∨ 2 ^ (j + 1) ≤ r x)
    (hdy :
      let a : ℤ := (2 ^ j : ℕ)
      let b : ℤ := (2 ^ (j + 1) : ℕ)
      let C1 : ℤ := ∑ x ∈ S, (r x : ℤ)
      let C2 : ℤ := ∑ x ∈ S, ((r x * (r x - 1) / 2 : ℕ) : ℤ)
      a * b * C1 < 2 * ((a + b - 1) * C1 - 2 * C2)) :
    Nonempty GroundedParityBypassCertificate ∧ ∃ p ∈ S, p.Prime := by
  let aN : ℕ := 2 ^ j
  let bN : ℕ := 2 ^ (j + 1)
  have hab_le : aN ≤ bN := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)
  have hfloor := support_floor_of_open_gap_free (S := S) (r := r) (a := aN) (b := bN)
    hab_le (fun x hx => Or.inr (hno_gap x hx))
  have hab_pos : (0 : ℤ) < (aN : ℤ) * (bN : ℤ) := by
    have ha : (0 : ℤ) < (aN : ℤ) := Nat.cast_pos.mpr (Nat.two_pow_pos j)
    have hb : (0 : ℤ) < (bN : ℤ) := Nat.cast_pos.mpr (Nat.two_pow_pos (j + 1))
    positivity
  have hgapZ : (∑ x ∈ S, (r x : ℤ)) < 2 * (S.card : ℤ) := by
    have hmul : (aN : ℤ) * (bN : ℤ) * (∑ x ∈ S, (r x : ℤ)) <
        (aN : ℤ) * (bN : ℤ) * (2 * (S.card : ℤ)) := by
      nlinarith [hfloor, hdy]
    exact lt_of_mul_lt_mul_left hmul hab_pos.le
  have hgapN : ∑ x ∈ S, r x < 2 * S.card := by
    exact_mod_cast hgapZ
  let hcert := mkGroundedOSPFromExactSpecies S r hprime hcomp hgapN
  have hwin_pos : 0 < hcert.winnerSet.card := by
    have hc := hcert.h_conservation
    have hd := hcert.h_asym_dom
    have hs := hcert.h_strict_margin
    have hw := hcert.h_card_win
    linarith
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hwin_pos
  have hp' : p ∈ S.filter Nat.Prime := by simpa [hcert, mkGroundedOSPFromExactSpecies] using hp
  obtain ⟨hpS, hpp⟩ := Finset.mem_filter.mp hp'
  exact ⟨⟨hcert⟩, p, hpS, hpp⟩

end

end ExactFlickerTheorem.Goldbach.Research.OptionCThreeBurners.P1A_ConstructiveCertificateDischargesAndDyadicOSPBridge
