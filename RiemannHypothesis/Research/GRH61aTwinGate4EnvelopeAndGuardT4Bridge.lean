module

public import RiemannHypothesis.Research.GRH61aTwinGate4Mod210TightBridge
public import RiemannHypothesis.Research.DistinctCharDeuringHeilbronnTightEngine

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.GRH61aTwinGate4EnvelopeAndGuardT4Bridge

open Complex Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.DeuringHeilbronnRepulsionAndHemisphereWidening
open ExactFlickerTheorem.RiemannHypothesis.Research.DistinctCharDeuringHeilbronnTightEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.GRH61aTwinGate4Mod210TightBridge
open ExactFlickerTheorem.TwinPrimes.TwinWaveFunctions
open ExactFlickerTheorem.TwinPrimes.TwinSegmentRelayAndBisection
open ExactFlickerTheorem.TwinPrimes.Research.PolignacFirstOwnerAndPhaseEnergy
open ExactFlickerTheorem.TwinPrimes.Research.Korial3SemiprimeBijectionAndWindowVariance
open ExactFlickerTheorem.TwinPrimes.Research.Gate23FubiniCancellationAndSubPoissonBounds
open ExactFlickerTheorem.TwinPrimes.Research.Gate3SlackAndGate4Korial3SiegelParity

@[expose] public section

/-!
# `GRH61a` Twin Gate 4 `G4-B` Envelope & `R6-GUARD-T4` Bridge

1. **Quantitative `G4-B` Heath-Brown / Buchstab / Mertens Envelope:**
   - `buchstabCapRatio := 2 * Real.log 2 / (1 + Real.log 2) < 1` (`0.818... < 1`),
     `2 * Real.log (3 / 2) < 1` (`0.8109... < 1`), and `(2442 / 1000 : ℝ) < critBrunTitchmarsh`
     (`(1 + Real.log 2) / Real.log 2 > 2.442 > 2`).
   - Explicit `G4-B` transfer & Mod-`210` (`mod210TwinAdmissible`) conditional clearance of
     `TwinGate4HeathBrownInterface` into `unbounded_twin_primes_of_twinGate4HeathBrownInterface`.
2. **Formal Guardrail `R6-GUARD-T4`:**
   - Exact pointwise damping threshold `Real.exp (-δ * (k / 2) * Real.log Q) < ε / 100 ↔ (2 / δ) * Real.log (100 / ε) / Real.log Q < k`.
   - At `Q = 10 ^ 12`, `ε = 10 ^ (-4 : ℤ)`, the `GRH61a` (`1/42`) width `w_42` requires `1162 < k_req < 1163`
     (`> 1000`), `dhWidth dhContractDistinct ε Q` requires `2964 < k_req < 2965` (`> 1000`), and even the
     saturation cap `δ = 1 / 42` gives threshold `42 > 12`, so `ε / 100 < Real.exp (-δ * (12 / 2) * Real.log Q)`
     for all three, certifying why bare pointwise damping is insufficient for `G4-A`.
-/

-- ============================================================================
-- SECTION 1: QUANTITATIVE `G4-B` HEATH-BROWN / BUCHSTAB / MERTENS ENVELOPE
-- ============================================================================

/-- Buchstab asymptotic two-arm cap ratio `2 log 2 / (1 + log 2)` (`≈ 0.818768 < 1`). -/
noncomputable def buchstabCapRatio : ℝ := 2 * Real.log 2 / (1 + Real.log 2)

/-- Critical Brun–Titchmarsh constant `(1 + log 2) / log 2` (`≈ 2.442695 > 2.442 > 2`). -/
noncomputable def critBrunTitchmarsh : ℝ := (1 + Real.log 2) / Real.log 2

/-- Mertens two-arm ceiling `2 * log (3 / 2) < 1` (`≈ 0.810930 < 1`). -/
theorem two_mul_log_three_halves_lt_one : 2 * Real.log (3 / 2 : ℝ) < 1 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_three_lt_d9, Real.log_two_gt_d9]

/-- Positivity `0 < Real.log 2` and strict Buchstab envelope `buchstabCapRatio < 1`. -/
theorem log_two_pos_and_buchstabCapRatio_lt_one : 0 < Real.log 2 ∧ buchstabCapRatio < 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcap : buchstabCapRatio < 1 := by
    unfold buchstabCapRatio
    rw [div_lt_one (by linarith)]
    linarith [Real.log_two_lt_d9]
  exact ⟨hlog2, hcap⟩

/-- Critical Brun–Titchmarsh constant strictly exceeds `2` and `2442 / 1000`. -/
theorem critBrunTitchmarsh_gt_two_and_gt_2442 :
    (2 : ℝ) < critBrunTitchmarsh ∧ (2442 / 1000 : ℝ) < critBrunTitchmarsh := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2442 : (2442 / 1000 : ℝ) < critBrunTitchmarsh := by
    unfold critBrunTitchmarsh
    rw [lt_div_iff₀ hlog2]
    linarith [Real.log_two_lt_d9]
  exact ⟨lt_trans (by norm_num) h2442, h2442⟩

/-- **Explicit `G4-B` Transfer Lemma:**
    Any finite `Korial-3` configuration satisfying `InertSmall_lo + InertSmall_hi ≤ C_BT * log (3 / 2) * |S_mm|`
    with `C_BT < 1 / log (3 / 2)` and `0 < S_mm.card` satisfies `InertSmall_lo + InertSmall_hi < S_mm.card`
    and clears `TwinGate4HeathBrownInterface`'s `InertSmall_lo + InertSmall_hi < L_mm + S_bothComp.card`
    whenever `L_mm ≤ S_mm.card ∧ S_mm.card ≤ L_mm + S_bothComp.card`. -/
theorem g4b_inertSmall_transfer
    (S_mm : Finset ℕ) (χ : ℕ → ℤ) (q hi L_mm : ℕ) {C_BT : ℝ}
    (hS_pos : 0 < S_mm.card)
    (hLmm : L_mm ≤ S_mm.card ∧
      S_mm.card ≤ L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card)
    (hCBT_lt : C_BT < 1 / Real.log (3 / 2 : ℝ))
    (h_bt :
      let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
      let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
      let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
      (InertSmall_lo + InertSmall_hi : ℝ) ≤ C_BT * Real.log (3 / 2 : ℝ) * (S_mm.card : ℝ)) :
    let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
    let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
    let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
    InertSmall_lo + InertSmall_hi < S_mm.card ∧
      InertSmall_lo + InertSmall_hi < L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card := by
  dsimp only at h_bt ⊢
  have hlog32_pos : (0 : ℝ) < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hcoeff_lt1 : C_BT * Real.log (3 / 2 : ℝ) < 1 := (lt_div_iff₀ hlog32_pos).mp hCBT_lt
  have hS_posR : (0 : ℝ) < (S_mm.card : ℝ) := by exact_mod_cast hS_pos
  have h_real_lt :
      ((∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1),
          ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card +
        ∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1),
          ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card : ℕ) : ℝ) <
        (S_mm.card : ℝ) := by
    calc _ ≤ C_BT * Real.log (3 / 2 : ℝ) * (S_mm.card : ℝ) := by rw [Nat.cast_add]; exact h_bt
      _ < 1 * (S_mm.card : ℝ) := mul_lt_mul_of_pos_right hcoeff_lt1 hS_posR
      _ = (S_mm.card : ℝ) := one_mul _
  have h_nat_lt :
      (∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1),
          ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card) +
        (∑ r ∈ (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1),
          ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card) <
        S_mm.card := by exact_mod_cast h_real_lt
  exact ⟨h_nat_lt, lt_of_lt_of_le h_nat_lt hLmm.2⟩

/-- Canonical `C_BT = 2` specialization of `g4b_inertSmall_transfer`. -/
theorem g4b_inertSmall_cbt2_clearance
    (S_mm : Finset ℕ) (χ : ℕ → ℤ) (q hi L_mm : ℕ)
    (hS_pos : 0 < S_mm.card)
    (hLmm : L_mm ≤ S_mm.card ∧
      S_mm.card ≤ L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card)
    (h_bt2 :
      let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
      let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
      let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
      (InertSmall_lo + InertSmall_hi : ℝ) ≤ (2 : ℝ) * Real.log (3 / 2 : ℝ) * (S_mm.card : ℝ)) :
    let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
    let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
    let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
    InertSmall_lo + InertSmall_hi < S_mm.card ∧
      InertSmall_lo + InertSmall_hi < L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card :=
  g4b_inertSmall_transfer S_mm χ q hi L_mm hS_pos hLmm
    ((lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))).mpr two_mul_log_three_halves_lt_one)
    h_bt2

/-- Mod-`210` (`15`-class) per-class clearance and exact twin survival from `G4-B` Mertens envelope + `G4-A`. -/
theorem g4b_mod210_fifteen_class_envelope_clearance
    (S_mm : Finset ℕ) {χ : ℕ → ℤ} {q hi L_mm : ℕ} {C_BT : ℝ}
    (hχ : IsDiscreteQuadChar χ) (hq11 : 11 ≤ q) (hhi : hi + 2 < q ^ 3)
    (hS_pos : 0 < S_mm.card)
    (hLmm : L_mm ≤ S_mm.card ∧
      S_mm.card ≤ L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card)
    (hCBT_lt : C_BT < 1 / Real.log (3 / 2 : ℝ))
    (hS : ∀ n ∈ S_mm, q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + 2) = -1 ∧
      ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2)))
    (hnosplit : ∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + 2) → Nat.Prime p → χ p ≠ 1)
    (h_bt :
      let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
      let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
      let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
      (InertSmall_lo + InertSmall_hi : ℝ) ≤ C_BT * Real.log (3 / 2 : ℝ) * (S_mm.card : ℝ)) :
    let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
    let S_cls : ℕ → Finset ℕ := fun c => S_mm.filter (fun n => n % 210 = c)
    let S_cls_both : ℕ → Finset ℕ := fun c => (S_cls c).filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))
    let InertSmall_cls_lo : ℕ → ℕ := fun c =>
      ∑ r ∈ P_inert_sq, (((S_cls c).filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
    let InertSmall_cls_hi : ℕ → ℕ := fun c =>
      ∑ r ∈ P_inert_sq, (((S_cls c).filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
    mod210TwinAdmissible.card = 15 ∧ (∀ n ∈ S_mm, n % 210 ∈ mod210TwinAdmissible) ∧
      (∃ c ∈ mod210TwinAdmissible, InertSmall_cls_lo c + InertSmall_cls_hi c < (S_cls c).card + (S_cls_both c).card) ∧
      (∃ n ∈ S_mm, Nat.Prime n ∧ Nat.Prime (n + 2)) := by
  dsimp only
  have hpart := gate4_korial3_mod210_fifteen_class_inertSmall_partition_and_pigeonhole S_mm hχ hq11 hhi hS
  have hG4B := (g4b_inertSmall_transfer S_mm χ q hi L_mm hS_pos hLmm hCBT_lt h_bt).2
  set S_cls : ℕ → Finset ℕ := fun c => S_mm.filter (fun n => n % 210 = c)
  set S_cls_both : ℕ → Finset ℕ := fun c => (S_cls c).filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))
  set P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
  set InertSmall_cls_lo : ℕ → ℕ := fun c =>
    ∑ r ∈ P_inert_sq, (((S_cls c).filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
  set InertSmall_cls_hi : ℕ → ℕ := fun c =>
    ∑ r ∈ P_inert_sq, (((S_cls c).filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
  have hsum_lt : (∑ c ∈ mod210TwinAdmissible, (InertSmall_cls_lo c + InertSmall_cls_hi c)) <
      ∑ c ∈ mod210TwinAdmissible, ((S_cls c).card + (S_cls_both c).card) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hpart.2.2.2.2.1, ← hpart.2.2.2.2.2.1, ← hpart.2.2.1, ← hpart.2.2.2.1]
    exact lt_of_lt_of_le hG4B (Nat.add_le_add_right hLmm.1 _)
  obtain ⟨c, hc_adm, hc_lt⟩ : ∃ c ∈ mod210TwinAdmissible,
      InertSmall_cls_lo c + InertSmall_cls_hi c < (S_cls c).card + (S_cls_both c).card := by
    by_contra hno; push Not at hno
    exact absurd (Finset.sum_le_sum fun c hc => hno c hc) (not_le_of_gt hsum_lt)
  obtain ⟨n, hn_cls, hpn, hpn2⟩ := hpart.2.2.2.2.2.2.1 hnosplit c hc_adm hc_lt
  exact ⟨mod210TwinAdmissible_card_eq_15, hpart.2.1, ⟨c, hc_adm, hc_lt⟩,
    ⟨n, (Finset.mem_filter.mp hn_cls).1, hpn, hpn2⟩⟩

/-- Conditional `TwinGate4HeathBrownInterface` assembly and `TP-∞` discharge once `G4-A` provides
    positive prime mass `L_mm > 0` and `G4-B` satisfies `C_BT < 1 / Real.log (3 / 2)`. -/
theorem twinGate4HeathBrownInterface_of_g4b_mertens_envelope {P_Siegel : Prop}
    (h_g4a_g4b : P_Siegel → ∀ H : ℕ,
      ∃ (Q N₁ : ℕ) (_ : NeZero N₁), 2 ≤ Q ∧ 2 ≤ N₁ ∧ N₁ ≤ Q ∧ ∃ (χ₁ : DirichletCharacter ℂ N₁) (β₁ : ℝ),
        χ₁.IsPrimitive ∧ χ₁ ^ 2 = 1 ∧ β₁ < 1 ∧ DirichletCharacter.LFunction χ₁ (β₁ : ℂ) = 0 ∧
        DeuringHeilbronnStripHypothesis dhContractDistinct Q χ₁ β₁ ∧
        ∃ (S_mm : Finset ℕ) (χ : ℕ → ℤ) (q hi L_mm : ℕ) (C_BT : ℝ),
          IsDiscreteQuadChar χ ∧ 11 ≤ q ∧ hi + 2 < q ^ 3 ∧ L_mm ≤ S_mm.card ∧ 0 < L_mm ∧
          S_mm.card ≤ L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card ∧
          C_BT < 1 / Real.log (3 / 2 : ℝ) ∧
          (∀ n ∈ S_mm, H < n ∧ q ^ 2 ≤ n ∧ n ≤ hi ∧ χ n = -1 ∧ χ (n + 2) = -1 ∧
            ∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ¬ (ℓ ∣ n) ∧ ¬ (ℓ ∣ (n + 2))) ∧
          (∀ p : ℕ, q ≤ p → p ≤ Nat.sqrt (hi + 2) → Nat.Prime p → χ p ≠ 1) ∧
          (let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
           let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
           let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
           (InertSmall_lo + InertSmall_hi : ℝ) ≤ C_BT * Real.log (3 / 2 : ℝ) * (S_mm.card : ℝ)))
    (h_no_siegel : ¬ P_Siegel → ∀ H : ℕ, ∃ (W lo hi q : ℕ) (L : List ℕ),
      H < lo ∧ 2 ≤ lo ∧ Nat.Prime q ∧ 5 ≤ q ∧ hi + 2 < q ^ 3 ∧ (∀ ℓ ∈ L, Nat.Prime ℓ ∧ 5 ≤ ℓ ∧ ℓ < q) ∧
      (∀ p : ℕ, Nat.Prime p → (p ∣ W ↔ p = 2 ∨ p = 3 ∨ p ∈ L)) ∧ (∀ ℓ : ℕ, ℓ < q → Nat.Prime ℓ → ℓ ∣ W) ∧
      foldT5AggregateDiscrepancy (korial3AnchorPrimes hi q) L (korial3RawCofactorRailAt lo hi) <
        ((foldT5Denom L : ℤ) * ((twinCandidates W lo hi).card : ℤ) -
          (foldT5Numer L : ℤ) * ((∑ p₁ ∈ korial3AnchorPrimes hi q, (korial3RawCofactorRailAt lo hi p₁).card : ℕ) : ℤ)) +
        (foldT5Denom L : ℤ) * ((korial3BilateralSemiprimes W lo hi q).card : ℤ)) :
    TwinGate4HeathBrownInterface P_Siegel ∧
      ((∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p) ∧ (∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ IsTwinPrimeSlot k)) := by
  have iface : TwinGate4HeathBrownInterface P_Siegel :=
    { siegel_g4_branch := fun hP H => by
        obtain ⟨Q, N₁, hNe, hQ, hN₁, hN₁Q, χ₁, β₁, h₁p, h₁2, hβ₁_lt, hβ₁_zero, hdh,
          S_mm, χ, q, hi, L_mm, C_BT, hχ, hq11, hhi, hLmm_le, hLmm_pos, hS_cov, hCBT_lt,
          hS, hnosplit, h_bt⟩ := h_g4a_g4b hP H
        have hG4B := (g4b_inertSmall_transfer S_mm χ q hi L_mm
          (lt_of_lt_of_le hLmm_pos hLmm_le) ⟨hLmm_le, hS_cov⟩ hCBT_lt h_bt).2
        exact ⟨Q, N₁, hNe, hQ, hN₁, hN₁Q, χ₁, β₁, h₁p, h₁2, hβ₁_lt, hβ₁_zero, hdh,
          S_mm, χ, q, hi, L_mm, hχ, hq11, hhi, hLmm_le, hLmm_pos, hS, hnosplit, hG4B⟩
      no_siegel_branch := h_no_siegel }
  exact ⟨iface, unbounded_twin_primes_of_twinGate4HeathBrownInterface iface⟩

-- ============================================================================
-- SECTION 2: FORMAL GUARDRAIL `R6-GUARD-T4` & `GRH61a` `k = 12` INSUFFICIENCY
-- ============================================================================

/-- **`R6-GUARD-T4` (Exact Pointwise Damping Threshold):**
    For any `0 < δ`, `1 < Q`, `0 < ε`, and `ε < 100`, pointwise damping `Q^{-δ k / 2} < ε / 100`
    holds iff `k > (2 / δ) * log (100 / ε) / log Q`. -/
theorem r6_guard_t4_pointwise_damping_threshold_iff
    {δ Q ε k : ℝ} (hδ : 0 < δ) (hQ : 1 < Q) (hε_pos : 0 < ε) (hε_lt : ε < 100) :
    Real.exp (-δ * (k / 2) * Real.log Q) < ε / 100 ↔
      (2 / δ) * Real.log (100 / ε) / Real.log Q < k := by
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ
  have : 0 < Real.log (100 / ε) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt)
  have hden_pos : 0 < δ / 2 * Real.log Q := mul_pos (by linarith) hlogQ_pos
  have hlog_eq : Real.log (ε / 100) = -Real.log (100 / ε) := by
    rw [← inv_div (100 : ℝ) ε, Real.log_inv]
  have hthresh_eq : (2 / δ) * Real.log (100 / ε) / Real.log Q = Real.log (100 / ε) / (δ / 2 * Real.log Q) := by
    field_simp [hδ.ne', hlogQ_pos.ne']
  rw [← Real.exp_log (div_pos hε_pos (by norm_num : (0 : ℝ) < 100)), Real.exp_lt_exp, hlog_eq,
    hthresh_eq, div_lt_iff₀ hden_pos,
    show -δ * (k / 2) * Real.log Q = -(k * (δ / 2 * Real.log Q)) by ring, neg_lt_neg_iff]

/-- Strict opposite-direction equivalence of `r6_guard_t4_pointwise_damping_threshold_iff`. -/
theorem r6_guard_t4_pointwise_damping_gt_iff
    {δ Q ε k : ℝ} (hδ : 0 < δ) (hQ : 1 < Q) (hε_pos : 0 < ε) (hε_lt : ε < 100) :
    ε / 100 < Real.exp (-δ * (k / 2) * Real.log Q) ↔
      k < (2 / δ) * Real.log (100 / ε) / Real.log Q := by
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ
  have : 0 < Real.log (100 / ε) := Real.log_pos ((one_lt_div hε_pos).mpr hε_lt)
  have hden_pos : 0 < δ / 2 * Real.log Q := mul_pos (by linarith) hlogQ_pos
  have hlog_eq : Real.log (ε / 100) = -Real.log (100 / ε) := by
    rw [← inv_div (100 : ℝ) ε, Real.log_inv]
  have hthresh_eq : (2 / δ) * Real.log (100 / ε) / Real.log Q = Real.log (100 / ε) / (δ / 2 * Real.log Q) := by
    field_simp [hδ.ne', hlogQ_pos.ne']
  rw [← Real.exp_log (div_pos hε_pos (by norm_num : (0 : ℝ) < 100)), Real.exp_lt_exp, hlog_eq,
    hthresh_eq, lt_div_iff₀ hden_pos,
    show -δ * (k / 2) * Real.log Q = -(k * (δ / 2 * Real.log Q)) by ring, neg_lt_neg_iff]

/-- **`R6-GUARD-T4` (`GRH61a` `Q = 10^12, ε = 10^{-4}` Pointwise Insufficiency at `k = 12`):**
    1. With the `GRH61a` (`1/42`) DH repulsion width `w_42 := min (1/42) ((1/129)/log(4Q) * log((1/400)/ε))`,
       the required exponent satisfies `1162 < k_req < 1163` (`> 1000`), so at `k = 12`, `ε / 100 < exp(-w_42 * 6 * log Q)`.
    2. With `dhWidth dhContractDistinct ε Q` (`1/43` contract), `2964 < k_req < 2965` (`> 1000`),
       so at `k = 12`, `ε / 100 < exp(-dhWidth dhContractDistinct ε Q * 6 * log Q)`.
    3. Even at the saturation cap `δ = 1 / 42`, the threshold is `42 > 12` (note `(2 / (1/42)) * log(100/ε) / log Q = 42`),
       so `ε / 100 < Real.exp (-(1 / 42 : ℝ) * (12 / 2 : ℝ) * Real.log ((10 : ℝ) ^ 12))` still holds. -/
theorem r6_guard_t4_grh61a_k12_insufficiency :
    let Q : ℝ := (10 : ℝ) ^ 12
    let ε : ℝ := (10 : ℝ) ^ (-4 : ℤ)
    let w_42 : ℝ := min (1 / 42 : ℝ) ((1 / 129 : ℝ) / Real.log (4 * Q) * Real.log ((1 / 400 : ℝ) / ε))
    let w_dist : ℝ := dhWidth dhContractDistinct ε Q
    (0 < w_42 ∧ w_42 ≤ 1 / 42 ∧
      1000 < (2 / w_42) * Real.log (100 / ε) / Real.log Q ∧
      1162 < (2 / w_42) * Real.log (100 / ε) / Real.log Q ∧
      (2 / w_42) * Real.log (100 / ε) / Real.log Q < 1163 ∧
      ε / 100 < Real.exp (-w_42 * (12 / 2 : ℝ) * Real.log Q)) ∧
    (0 < w_dist ∧
      1000 < (2 / w_dist) * Real.log (100 / ε) / Real.log Q ∧
      2964 < (2 / w_dist) * Real.log (100 / ε) / Real.log Q ∧
      (2 / w_dist) * Real.log (100 / ε) / Real.log Q < 2965 ∧
      ε / 100 < Real.exp (-w_dist * (12 / 2 : ℝ) * Real.log Q)) ∧
    ((2 / (1 / 42 : ℝ)) * Real.log (100 / ε) / Real.log Q = 42 ∧
      ε / 100 < Real.exp (-(1 / 42 : ℝ) * (12 / 2 : ℝ) * Real.log Q)) := by
  intro Q ε w_42 w_dist
  have hQ_gt1 : 1 < Q := by dsimp only [Q]; norm_num
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt100 : ε < 100 := by dsimp only [ε]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog_Q : Real.log Q = 12 * Real.log 10 := by
    dsimp only [Q]; rw [Real.log_pow]; norm_num
  have hlog_eps : Real.log (100 / ε) = 6 * Real.log 10 := by
    dsimp only [ε]
    rw [show (100 : ℝ) / (10 : ℝ) ^ (-4 : ℤ) = (10 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog4Q : Real.log (4 * Q) = 14 * Real.log 2 + 12 * Real.log 5 := by
    dsimp only [Q]
    rw [show 4 * (10 : ℝ) ^ 12 = (2 : ℝ) ^ (14 : ℕ) * (5 : ℝ) ^ (12 : ℕ) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hlog25 : Real.log ((1 / 400 : ℝ) / ε) = 2 * Real.log 5 := by
    dsimp only [ε]
    rw [show (1 / 400 : ℝ) / (10 : ℝ) ^ (-4 : ℤ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog125 : Real.log (dhContractDistinct.c₂ / ε) = 2 * Real.log 5 - Real.log 2 := by
    unfold dhContractDistinct; dsimp only [ε]
    rw [show (1 / 800 : ℝ) / (10 : ℝ) ^ (-4 : ℤ) = (5 : ℝ) ^ (2 : ℕ) / 2 by norm_num,
      Real.log_div (by positivity) (by norm_num), Real.log_pow]
    norm_num
  have h_ratio (δ : ℝ) (hδ0 : δ ≠ 0) :
      (2 / δ) * Real.log (100 / ε) / Real.log Q = 1 / δ := by
    rw [hlog_eps, hlog_Q]
    have h10 := hlog10_pos.ne'
    field_simp [hδ0, h10]; ring
  -- Part 1: w_42 (`1162 < k_req < 1163`)
  set rhs_42 : ℝ := (1 / 129 : ℝ) / Real.log (4 * Q) * Real.log ((1 / 400 : ℝ) / ε)
  have hrhs42_eq : rhs_42 = (2 * Real.log 5) / (129 * (14 * Real.log 2 + 12 * Real.log 5)) := by
    dsimp only [rhs_42]; rw [hlog4Q, hlog25]; field_simp
  have hrhs42_pos : 0 < rhs_42 := by rw [hrhs42_eq]; positivity
  have hrhs42_lt_1162 : rhs_42 < 1 / 1162 := by
    rw [hrhs42_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]
  have hrhs42_gt_1163 : 1 / 1163 < rhs_42 := by
    rw [hrhs42_eq, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
  have hw42_eq : w_42 = rhs_42 := min_eq_right (hrhs42_lt_1162.le.trans (by norm_num))
  have hw42_pos : 0 < w_42 := hw42_eq.symm ▸ hrhs42_pos
  have hk42_eq : (2 / w_42) * Real.log (100 / ε) / Real.log Q = 1 / w_42 := h_ratio w_42 hw42_pos.ne'
  have hk42_gt_1162 : 1162 < (2 / w_42) * Real.log (100 / ε) / Real.log Q := by
    rw [hk42_eq, lt_div_iff₀ hw42_pos, hw42_eq]
    linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 1162)).mp hrhs42_lt_1162]
  have hk42_lt_1163 : (2 / w_42) * Real.log (100 / ε) / Real.log Q < 1163 := by
    rw [hk42_eq, div_lt_iff₀ hw42_pos, hw42_eq]
    linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 1163)).mp hrhs42_gt_1163]
  have hdamp_w42_k12 : ε / 100 < Real.exp (-w_42 * (12 / 2 : ℝ) * Real.log Q) :=
    (r6_guard_t4_pointwise_damping_gt_iff hw42_pos hQ_gt1 hε_pos hε_lt100).mpr (by linarith)
  -- Part 2: dhWidth dhContractDistinct (`2964 < k_req < 2965`)
  set rhs_dist : ℝ := (dhContractDistinct.c₁ * Real.log (dhContractDistinct.c₂ / ε)) / Real.log (4 * Q)
  have hrhsdist_eq : rhs_dist = (2 * Real.log 5 - Real.log 2) / (258 * (14 * Real.log 2 + 12 * Real.log 5)) := by
    dsimp only [rhs_dist]; rw [hlog4Q, hlog125]; unfold dhContractDistinct; dsimp only; field_simp
  have hlog125_pos : 0 < 2 * Real.log 5 - Real.log 2 := by linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]
  have hrhsdist_pos : 0 < rhs_dist := by rw [hrhsdist_eq]; positivity
  have hrhsdist_lt_2964 : rhs_dist < 1 / 2964 := by
    rw [hrhsdist_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.log_five_lt_d9]
  have hrhsdist_gt_2965 : 1 / 2965 < rhs_dist := by
    rw [hrhsdist_eq, div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith [Real.log_two_lt_d9, Real.log_five_gt_d9]
  have hwdist_eq : w_dist = rhs_dist := by
    unfold w_dist dhWidth
    exact min_eq_right (hrhsdist_lt_2964.le.trans (by unfold dhContractDistinct; norm_num))
  have hwdist_pos : 0 < w_dist := hwdist_eq.symm ▸ hrhsdist_pos
  have hkdist_eq : (2 / w_dist) * Real.log (100 / ε) / Real.log Q = 1 / w_dist := h_ratio w_dist hwdist_pos.ne'
  have hkdist_gt_2964 : 2964 < (2 / w_dist) * Real.log (100 / ε) / Real.log Q := by
    rw [hkdist_eq, lt_div_iff₀ hwdist_pos, hwdist_eq]
    linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 2964)).mp hrhsdist_lt_2964]
  have hkdist_lt_2965 : (2 / w_dist) * Real.log (100 / ε) / Real.log Q < 2965 := by
    rw [hkdist_eq, div_lt_iff₀ hwdist_pos, hwdist_eq]
    linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 2965)).mp hrhsdist_gt_2965]
  have hdamp_dist_k12 : ε / 100 < Real.exp (-w_dist * (12 / 2 : ℝ) * Real.log Q) :=
    (r6_guard_t4_pointwise_damping_gt_iff hwdist_pos hQ_gt1 hε_pos hε_lt100).mpr (by linarith)
  -- Part 3: Saturation cap `δ = 1 / 42` (`threshold = 42 > 12`)
  have hcap42_eq : (2 / (1 / 42 : ℝ)) * Real.log (100 / ε) / Real.log Q = 42 := by
    rw [h_ratio (1 / 42) (by norm_num)]; norm_num
  have hdamp_cap42_k12 : ε / 100 < Real.exp (-(1 / 42 : ℝ) * (12 / 2 : ℝ) * Real.log Q) :=
    (r6_guard_t4_pointwise_damping_gt_iff (by norm_num) hQ_gt1 hε_pos hε_lt100).mpr (by rw [hcap42_eq]; norm_num)
  exact ⟨⟨hw42_pos, min_le_left _ _, by linarith, hk42_gt_1162, hk42_lt_1163, hdamp_w42_k12⟩,
    ⟨hwdist_pos, by linarith, hkdist_gt_2964, hkdist_lt_2965, hdamp_dist_k12⟩,
    hcap42_eq, hdamp_cap42_k12⟩

-- ============================================================================
-- SECTION 3: MASTER SUMMARY THEOREM
-- ============================================================================

/-- Master summary bundling the quantitative `G4-B` Heath-Brown/Buchstab/Mertens envelope,
    explicit `G4-B` + `mod210TwinAdmissible` conditional clearance of `TwinGate4HeathBrownInterface`,
    and the formal `R6-GUARD-T4` pointwise damping threshold & `k = 12` insufficiency guardrail. -/
theorem grh61a_twin_gate4_envelope_and_guard_t4_summary :
    (2 * Real.log (3 / 2 : ℝ) < 1 ∧ 0 < Real.log 2 ∧ buchstabCapRatio < 1 ∧
      (2 : ℝ) < critBrunTitchmarsh ∧ (2442 / 1000 : ℝ) < critBrunTitchmarsh) ∧
    (mod210TwinAdmissible.card = 15 ∧
      (∀ (S_mm : Finset ℕ) (χ : ℕ → ℤ) (q hi L_mm : ℕ) {C_BT : ℝ},
        0 < S_mm.card →
        L_mm ≤ S_mm.card ∧ S_mm.card ≤ L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card →
        C_BT < 1 / Real.log (3 / 2 : ℝ) →
        (let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
         let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
         let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
         (InertSmall_lo + InertSmall_hi : ℝ) ≤ C_BT * Real.log (3 / 2 : ℝ) * (S_mm.card : ℝ)) →
        (let P_inert_sq := (Finset.Icc q (Nat.sqrt (hi + 2))).filter (fun r => Nat.Prime r ∧ χ r = -1)
         let InertSmall_lo := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime n)).filter (fun n => n.minFac = r)).card
         let InertSmall_hi := ∑ r ∈ P_inert_sq, ((S_mm.filter (fun n => ¬ Nat.Prime (n + 2))).filter (fun n => (n + 2).minFac = r)).card
         InertSmall_lo + InertSmall_hi < L_mm + (S_mm.filter (fun n => ¬ Nat.Prime n ∧ ¬ Nat.Prime (n + 2))).card)) ∧
      (∀ {P_Siegel : Prop}, TwinGate4HeathBrownInterface P_Siegel →
        (∀ H : ℕ, ∃ p : ℕ, H < p ∧ TwinAt p) ∧ (∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ IsTwinPrimeSlot k))) ∧
    ((∀ {δ Q ε k : ℝ}, 0 < δ → 1 < Q → 0 < ε → ε < 100 →
        (Real.exp (-δ * (k / 2) * Real.log Q) < ε / 100 ↔
          (2 / δ) * Real.log (100 / ε) / Real.log Q < k)) ∧
      (let Q : ℝ := (10 : ℝ) ^ 12
       let ε : ℝ := (10 : ℝ) ^ (-4 : ℤ)
       let w_42 : ℝ := min (1 / 42 : ℝ) ((1 / 129 : ℝ) / Real.log (4 * Q) * Real.log ((1 / 400 : ℝ) / ε))
       1000 < (2 / w_42) * Real.log (100 / ε) / Real.log Q ∧
       1000 < (2 / dhWidth dhContractDistinct ε Q) * Real.log (100 / ε) / Real.log Q ∧
       ε / 100 < Real.exp (-w_42 * (12 / 2 : ℝ) * Real.log Q) ∧
       ε / 100 < Real.exp (-dhWidth dhContractDistinct ε Q * (12 / 2 : ℝ) * Real.log Q) ∧
       ε / 100 < Real.exp (-(1 / 42 : ℝ) * (12 / 2 : ℝ) * Real.log Q))) :=
  ⟨⟨two_mul_log_three_halves_lt_one, log_two_pos_and_buchstabCapRatio_lt_one.1,
      log_two_pos_and_buchstabCapRatio_lt_one.2, critBrunTitchmarsh_gt_two_and_gt_2442.1,
      critBrunTitchmarsh_gt_two_and_gt_2442.2⟩,
    ⟨mod210TwinAdmissible_card_eq_15,
      fun S_mm χ q hi L_mm _ hS_pos hLmm hCBT_lt h_bt =>
        (g4b_inertSmall_transfer S_mm χ q hi L_mm hS_pos hLmm hCBT_lt h_bt).2,
      fun iface => unbounded_twin_primes_of_twinGate4HeathBrownInterface iface⟩,
    ⟨fun hδ hQ hε hε100 => r6_guard_t4_pointwise_damping_threshold_iff hδ hQ hε hε100,
      ⟨r6_guard_t4_grh61a_k12_insufficiency.1.2.2.1,
        r6_guard_t4_grh61a_k12_insufficiency.2.1.2.1,
        r6_guard_t4_grh61a_k12_insufficiency.1.2.2.2.2.2,
        r6_guard_t4_grh61a_k12_insufficiency.2.1.2.2.2.2,
        r6_guard_t4_grh61a_k12_insufficiency.2.2.2⟩⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.GRH61aTwinGate4EnvelopeAndGuardT4Bridge
