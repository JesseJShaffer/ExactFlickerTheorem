module

public import Goldbach.Research.PairedContinuation.KuramaTails1To8MultiplicityTwoPassAndP38BandSplitBridge
public import Goldbach.Research.PairedContinuation.FlickerCosetStrideLockTiltedStripAndRoute2CoupledPvenBridge
public import Goldbach.Research.PairedContinuation.BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Pillar38Run49BormaR76V321MasterBundle

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion (minDiv)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (HeadRough)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge (physicalPAPASet)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreExactSpeciesAndOverlapCreditBridge
  (overlapCredit repeatedNoncubeSurvivors sqfreeTriprimeSurvivors)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTails1To8MultiplicityTwoPassAndP38BandSplitBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FlickerCosetStrideLockTiltedStripAndRoute2CoupledPvenBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge

@[expose] public section

/-! # Pillar 38 (`Run 49 + Borma Rounds 7.5–7.6` / `v3.21.0`) Pure-Discrete Master Bundle (`46-M3`)
Pure-discrete (`ℕ`/`ℤ`/`ℚ`, zero continuous or Stage-10 imports, zero forbidden tokens) summary
bundle across `46-M1a`, `46-M1b`, and `46-M1c` with separated peer receipts and explicit `false`
open-closure flags. -/

/-- **Pillar 38 (`Run 49 + Borma Rounds 7.5–7.6` / `v3.21.0`) Pure-Discrete Master Bundle (`46-M3`).** -/
def Pillar38MasterBundle : Prop :=
  -- `46-M1a`: `P38-PF01`, least-source star debits & `20-M2` `overlapCredit`, `R75-GUARD-SPAN-ALIAS`
  (∀ {N h_cut q_cut x p₁ p₂ : ℕ}, x ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N) → HeadRough h_cut x →
    N ^ 2 + 2 * N < h_cut * q_cut ^ 2 → Nat.Prime p₁ → Nat.Prime p₂ → p₁ ∣ x → p₂ ∣ x →
    q_cut ≤ p₁ → p₁ ≤ N → q_cut ≤ p₂ → p₂ ≤ N → p₁ = p₂) ∧
  (∀ {N q_cut x : ℕ}, x ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N) → N ^ 2 + 2 * N < q_cut ^ 3 →
    q_cut ≤ minDiv x → minDiv x ≤ N →
    Nat.Prime (x / minDiv x) ∧ N < x / minDiv x ∧ x = minDiv x * (x / minDiv x)) ∧
  (4003 * 4051 * 61667 = 1000000 ^ 2 + 1507051 ∧
    4003 * 4051 * 61667 ∈ Finset.Ioc (1000000 ^ 2) (1000000 ^ 2 + 2 * 1000000) ∧
    Nat.Prime 4003 ∧ Nat.Prime 4051 ∧ Nat.Prime 61667 ∧
    4001 < 4003 ∧ 4003 ≤ 4051 ∧ 4051 ≤ 31622 ∧ 31622 < 61667 ∧ 61667 ≤ 1000000 ∧
    ¬ Nat.Prime (4003 * 4051)) ∧
  (∀ Hits : Finset (ℕ × ℕ),
    (leastSourceNonOwnerDebits Hits).card =
      (∑ x ∈ Hits.image Prod.fst, ((Hits.filter (fun h => h.1 = x)).card - 1)) ∧
    Hits.card = (Hits.image Prod.fst).card + (leastSourceNonOwnerDebits Hits).card) ∧
  (∀ N z : ℕ, (leastSourceNonOwnerDebits (headAlignedHits N z)).card = overlapCredit N z) ∧
  (∀ N : ℕ, 1 ≤ N →
    (leastSourceNonOwnerDebits (headAlignedHits N (Nat.sqrt N))).card =
      (repeatedNoncubeSurvivors N (Nat.sqrt N)).card + 2 * (sqfreeTriprimeSurvivors N (Nat.sqrt N)).card) ∧
  (∀ {W L U : ℕ}, 0 < W → W < U - L →
    ∃ x ∈ Finset.Ioc L U, ∃ y ∈ Finset.Ioc L U, x < y ∧ x % W = y % W) ∧
  -- `46-M1b`: Cofactor-stride, tilted strip, deletion monotonicity, occupied coset, `R75-GUARD-AXIS-BOX`, `P37-D` jet
  FlickerCosetTiltedStripRoute2Bundle ∧
  (∀ (R : Finset ℕ) (W : ℕ), (∀ x ∈ R, x % W ∈ occupiedCoset R W) ∧
    (∀ q u : ℕ, q * u ∈ R → (q * u) % W ∈ occupiedCoset R W) ∧
    (∀ r ∈ occupiedCoset R W, ∃ x ∈ R, x % W = r)) ∧
  ((∀ q₁ q₂ L U : ℕ, 0 < q₁ → q₁ < q₂ → q₂ ≤ L → q₁ * q₁ ≤ U → q₁ * (L / q₂) < L ∧ U < q₂ * (U / q₁)) ∧
    Nat.Prime 5 ∧ Nat.Prime 7 ∧ ¬ Nat.Prime 6 ∧ 101 / 7 = 14 ∧ 120 / 5 = 24 ∧ 5 * 14 < 101 ∧ 120 < 7 * 24 ∧
    (Finset.Icc 5 7).card * (Finset.Icc 14 24).card = 33 ∧ (Finset.Icc 101 120).card = 20 ∧ 20 < 33) ∧
  ((∀ d : ℕ, |p37dDyadicJet d - (-2)| = 1 / (2 : ℚ) ^ d) ∧
    (-2 : ℚ) ≠ 0 ∧ (∀ ε : ℚ, 0 < ε → ∃ d : ℕ, |p37dDyadicJet d - (-2)| < ε)) ∧
  -- `46-M1c`: Bilateral M3 overlap, Bonferroni-2, diagonal credit, receipts & open flags
  (∀ E z : ℕ, bilatGood E z = physicalPAPASet (bilatCarrierV E z) E) ∧
  (∀ (V : Finset ℕ) (p : ℕ), Nat.Prime p → 2 < p → genPairHit V (· + 2) (p, p) = ∅) ∧
  (∀ a b : ℕ,
    Nat.choose (a * b) 2 = a * Nat.choose b 2 + b * Nat.choose a 2 + 2 * Nat.choose a 2 * Nat.choose b 2) ∧
  (∀ (V : Finset ℕ) (partner : ℕ → ℕ) (U z D : ℕ) (Q : Finset (ℕ × ℕ)),
    Q ⊆ genPairBank U z → genPairCollision V partner Q ≤ D →
    (∑ pq ∈ Q, (genPairHit V partner pq).card) - D ≤ (genCompMinus V U z ∩ genCompPlus V partner U z).card) ∧
  (∀ (E z p : ℕ), 2 ≤ z → Nat.Prime p → z < p → p ∣ E →
    ((bilatCarrierV E z).filter fun x => p ^ 2 ≤ x ∧ p ^ 2 ≤ E - x ∧ p ∣ x) ⊆
      bilatCompMinus E z ∩ bilatCompPlus E z) ∧
  (Nat.Prime 257 ∧ 257 ∣ 9999870 ∧ 9999870 = 2 * 257 * 19455) ∧
  (∀ (E z credit cm cp : ℕ),
    (bilatCompMinus E z).card ≤ cm → (bilatCompPlus E z).card ≤ cp →
    credit ≤ (bilatCompMinus E z ∩ bilatCompPlus E z).card →
    (bilatCarrierV E z).card + credit - cm - cp ≤ (bilatGood E z).card ∧
    (bilatCarrierV E z).card + credit - cm - cp ≤ (physicalPAPASet (bilatCarrierV E z) E).card ∧
    (cm + cp < (bilatCarrierV E z).card + credit → 0 < (bilatGood E z).card)) ∧
  (∀ (V : Finset ℕ) (U z credit cm cp : ℕ),
    (∀ x ∈ V, 2 ≤ x ∧ x ≤ U ∧ bilatHeadRough z x ∧ bilatHeadRough z (x + 2)) →
    (genCompMinus V (U + 2) z).card ≤ cm → (genCompPlus V (· + 2) (U + 2) z).card ≤ cp →
    credit ≤ (genCompMinus V (U + 2) z ∩ genCompPlus V (· + 2) (U + 2) z).card →
    V.card + credit - cm - cp ≤ (genGood V (· + 2)).card ∧
    (cm + cp < V.card + credit → 0 < (genGood V (· + 2)).card)) ∧
  Pillar38Run49TachikomaReceipt ∧
  Pillar38BormaRound75To76Receipt ∧
  BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge.uniform_all_N_legendre_closed = false ∧
  BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge.uniform_all_E_goldbach_closed = false

/-- Unconditional pure-discrete proof of `Pillar38MasterBundle`. -/
theorem pillar38_run49_borma_r76_v321_master_bundle : Pillar38MasterBundle :=
  ⟨curved_band_within_mult_zero, curved_band_lpf_pure_semiprime, p38_pf01_cross_band_triprime_witness,
   least_source_star_debit_balance, leastSourceNonOwnerDebits_eq_overlapCredit,
   leastSourceNonOwnerDebits_sqrt_eq_species, wide_shell_non_aliasing_span_guard,
   flicker_coset_tilted_strip_route2_bundle, occupiedCoset_projection, axis_box_phantom_area_control,
   ⟨fun d => (p37d_dyadic_newtonian_jet_exact.2.2.2.1 d).2.1,
    p37d_dyadic_newtonian_jet_exact.2.2.2.2.1, p37d_dyadic_newtonian_jet_exact.2.2.2.2.2.1⟩,
   bilatGood_eq_physicalPAPASet, twin_bilateral_diagonal_empty, bilateral_collision_split,
   bonferroni2_bilateral_overlap_lower, bilateral_target_divisor_diagonal_credit,
   organic_control_257_dvd_9999870, bilateral_m3_overlap_certified_floor,
   twin_m3_overlap_certified_floor, pillar38_run49_tachikoma_receipt,
   pillar38_borma_round75_to76_receipt, uniform_all_N_legendre_closed_eq_false,
   uniform_all_E_goldbach_closed_eq_false⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Pillar38Run49BormaR76V321MasterBundle
