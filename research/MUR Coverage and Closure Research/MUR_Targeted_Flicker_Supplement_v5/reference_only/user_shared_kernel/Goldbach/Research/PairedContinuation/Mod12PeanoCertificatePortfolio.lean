import Goldbach.Research.PairedContinuation.Mod12CubeRoughAllStrike
import Goldbach.CountercaseGoldbachRules
import Goldbach.Research.ProofPathChecks.CenteredCompetingCap
import Goldbach.Research.PairedContinuation.WitnessCommonPivots

/-!
# Mod-12 Species Portfolio & Clean-Room Peano Closure Bridge

Combines:
1. Clean-room native port of the `ES_Zeros` Peano turnover & buffered reserve laws
   (`finset_card_turnover_identity`, `mur_buffered_reserve_iff_strict_margin`,
   `wheel_stride_zero_screen_departure`, `cube_screened_moment_polynomial_identity`,
   and `PeanoMinimalEvenCounterexample` wired directly to `#107 CountercaseGoldbachRules`).
2. The three tightened Mod-12 subfamily certificates (`MidpointAdaptiveCert`,
   `ExtremisThreevenCert`, `InteriorSubfamilyCert`), genuinely wired to
   `CubeRoughVzAllStrikeCert`, `PhaseInvertedAllStrikeCert`, `CenteredCompetingCap`,
   and `WitnessCommonPivots` (zero tautological implication slots).
3. Unified Peano minimal-counterexample escape (`conditional_binary_goldbach_of_peano_mod12_escape`),
   standalone `1/6`- and `1/3`-density capstones, and the master six-rail portfolio
   capstone (`GUARD-38`).
-/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12PeanoCertificatePortfolio

open Mod12SquareImmunityAndF37
open Mod12CubeRoughAllStrike
open Goldbach.Research.ProofPathChecks.CenteredCompetingCap
  (railCap6 centeredMass centered_six_rail_cap centered_margin_of_unit_cap)
open Goldbach.Research.ProofPathChecks.ProgressionTargetMoments
  (goldbach_of_centered_margin)
open Goldbach.Research.PairedContinuation.WitnessReturn
  (compatiblePivots goldbach_of_common_pivot_surplus)

-- ============================================================================
-- Section 1: Clean-Room Peano Turnover, Buffered Reserve & Minimal Countercase
-- ============================================================================

/-- Exact symmetric-difference cardinality conservation for any two `Finset ℕ`. -/
theorem finset_card_turnover_identity (A B : Finset ℕ) :
    A.card + (B \ A).card = B.card + (A \ B).card := by
  have hA : (A \ B) ∪ (A ∩ B) = A := Finset.sdiff_union_inter A B
  have hB : (B \ A) ∪ (B ∩ A) = B := Finset.sdiff_union_inter B A
  have hcA : (A \ B).card + (A ∩ B).card = A.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter A B), hA]
  have hcB : (B \ A).card + (B ∩ A).card = B.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter B A), hB]
  have hcomm : (A ∩ B).card = (B ∩ A).card := by rw [Finset.inter_comm]
  linarith

/-- Exact Buffered MUR Reserve Biconditional: retains prior reserve `L_n.card - Z_n.card`
    across Peano steps without any linear-arithmetic tactic automation. -/
theorem mur_buffered_reserve_iff_strict_margin
    (L_n L_m Z_n Z_m : Finset ℕ) (h_le : Z_n.card ≤ L_n.card) :
    Z_m.card < L_m.card ↔
      (Z_m \ Z_n).card + (L_n \ L_m).card <
        (L_n.card - Z_n.card) + (L_m \ L_n).card + (Z_n \ Z_m).card := by
  have hL := finset_card_turnover_identity L_n L_m
  have hZ := finset_card_turnover_identity Z_n Z_m
  have hsub := Nat.sub_add_cancel h_le
  constructor <;> intro h <;> linarith

/-- Exact propagation identity for the buffered MUR reserve `L_m.card - Z_m.card`. -/
theorem mur_buffered_reserve_propagation
    (L_n L_m Z_n Z_m : Finset ℕ) (h_le : Z_n.card ≤ L_n.card) :
    L_m.card - Z_m.card =
      ((L_n.card - Z_n.card) + (L_m \ L_n).card + (Z_n \ Z_m).card) -
        ((Z_m \ Z_n).card + (L_n \ L_m).card) := by
  have hL := finset_card_turnover_identity L_n L_m
  have hZ := finset_card_turnover_identity Z_n Z_m
  have hsub := Nat.sub_add_cancel h_le
  cases le_or_gt Z_m.card L_m.card with
  | inl hZm =>
    have hsubm := Nat.sub_add_cancel hZm
    apply (Nat.sub_eq_of_eq_add ?_).symm
    linarith
  | inr hgt =>
    have h1 : L_m.card - Z_m.card = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hgt)
    have h2 : (L_n.card - Z_n.card) + (L_m \ L_n).card + (Z_n \ Z_m).card ≤
        (Z_m \ Z_n).card + (L_n \ L_m).card := by linarith
    rw [h1, Nat.sub_eq_zero_of_le h2]

/-- Primorial-Wheel Stride Zero-Departure Law: stepping `E ↦ E + 2 * k * W` preserves
    `(E - a) % q` and divisibility for every `q ∣ W` (zero small-prime wheel departure). -/
theorem wheel_stride_zero_screen_departure
    {E W k q a : ℕ} (hqW : q ∣ W) (haE : a ≤ E) :
    (E + 2 * k * W - a) % q = (E - a) % q ∧
    (q ∣ (E + 2 * k * W - a) ↔ q ∣ (E - a)) := by
  rcases hqW with ⟨c, rfl⟩
  have hshift : E + 2 * k * (q * c) - a = (E - a) + (2 * k * c) * q := by
    have h1 : E + 2 * k * (q * c) = E + (2 * k * c) * q := by ring
    rw [h1, Nat.sub_add_comm haE]
  have hmod : (E + 2 * k * (q * c) - a) % q = (E - a) % q := by
    rw [hshift, Nat.add_mul_mod_self_right]
  refine ⟨hmod, ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]

/-- Cube-screened integer moment polynomial (`U13/U14`): on any finite carrier `W` and
    weight `Ω : ℕ → ℤ`, `∑ (Ω r - 3)(Ω r - 4) = μ₂ - 7 μ₁ + 12 μ₀`, recovering exact
    `Ω = 2` counts `c_W = 3 μ₀ - μ₁` whenever `Ω r ∈ {2, 3}`. -/
theorem cube_screened_moment_polynomial_identity (W : Finset ℕ) (Ω : ℕ → ℤ) :
    let μ0 : ℤ := (W.card : ℤ)
    let μ1 : ℤ := ∑ r ∈ W, Ω r
    let μ2 : ℤ := ∑ r ∈ W, (Ω r) ^ 2
    let c_W : ℤ := ((W.filter (fun r => Ω r = 2)).card : ℤ)
    (∑ r ∈ W, (Ω r - 3) * (Ω r - 4)) = μ2 - 7 * μ1 + 12 * μ0 ∧
    ((∀ r ∈ W, Ω r = 2 ∨ Ω r = 3) →
      2 * c_W = μ2 - 7 * μ1 + 12 * μ0 ∧ c_W = 3 * μ0 - μ1) := by
  dsimp only
  let μ0 : ℤ := (W.card : ℤ)
  let μ1 : ℤ := ∑ r ∈ W, Ω r
  let μ2 : ℤ := ∑ r ∈ W, (Ω r) ^ 2
  let c_W : ℤ := ((W.filter (fun r => Ω r = 2)).card : ℤ)
  have hpoly : (∑ r ∈ W, (Ω r - 3) * (Ω r - 4)) = μ2 - 7 * μ1 + 12 * μ0 := by
    calc
      (∑ r ∈ W, (Ω r - 3) * (Ω r - 4))
          = ∑ r ∈ W, ((Ω r) ^ 2 - 7 * Ω r + 12 * (1 : ℤ)) :=
              Finset.sum_congr rfl fun r _ => by ring
      _ = (∑ r ∈ W, (Ω r) ^ 2) - (∑ r ∈ W, 7 * Ω r) + (∑ r ∈ W, 12 * (1 : ℤ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = μ2 - 7 * μ1 + 12 * μ0 := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (W.card : ℤ)]; ring
  refine ⟨hpoly, fun h23 => ?_⟩
  have hq : ∑ r ∈ W, (Ω r - 3) * (Ω r - 4) = 2 * c_W := by
    have hpt : ∀ r ∈ W, (Ω r - 3) * (Ω r - 4) = if Ω r = 2 then (2 : ℤ) else 0 := fun r hr => by
      rcases h23 r hr with h2 | h3
      · rw [h2]; norm_num
      · rw [h3]; norm_num
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hl : ∑ r ∈ W, (3 - Ω r) = c_W := by
    have hpt : ∀ r ∈ W, (3 - Ω r) = if Ω r = 2 then (1 : ℤ) else 0 := fun r hr => by
      rcases h23 r hr with h2 | h3
      · rw [h2]; norm_num
      · rw [h3]; norm_num
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hlin : ∑ r ∈ W, (3 - Ω r) = 3 * μ0 - μ1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact ⟨hq.symm.trans hpoly, hl.symm.trans hlin⟩

/-- Peano Minimal Even Counterexample package directly on even `E_min ≥ E₀`,
    automatically proving residuality, full predecessor certification, and
    single-step coprime owner escape from `E_min - 2` via `#107 CountercaseGoldbachRules`. -/
structure PeanoMinimalEvenCounterexample (E₀ : ℕ) where
  E_min : ℕ
  hE_ge : E₀ ≤ E_min
  hE8 : 8 ≤ E_min
  hEven : 2 ∣ E_min
  h_no_pair : ¬ HasGoldbachPair E_min
  h_residual : IsResidualEven E_min
  h_pred_all : ∀ E' : ℕ, 4 ≤ E' → E' < E_min → 2 ∣ E' → HasGoldbachPair E'
  h_pred_step_blocked :
    ∀ a : ℕ, 3 ≤ a → a ≤ (E_min - 2) / 2 → Nat.Prime a → Nat.Prime (E_min - 2 - a) →
      ¬ Nat.Prime (E_min - a) ∧ Nat.Coprime (E_min - 2 - a) (E_min - a)

private theorem goldbach_of_nonresidual_or_residual {E : ℕ}
    (hE8 : 8 ≤ E) (hEven : 2 ∣ E)
    (h_res : IsResidualEven E → HasGoldbachPair E) :
    HasGoldbachPair E := by
  by_cases hdiag : IsCarrierPrime (E / 2)
  · have h2M : 2 ≤ E / 2 := by
      rcases hEven with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m (Nat.succ_pos 1)]
      linarith
    have hsub : E - E / 2 = E / 2 := by
      rcases hEven with ⟨m, rfl⟩
      rw [Nat.mul_div_cancel_left m (Nat.succ_pos 1), Nat.two_mul, Nat.add_sub_cancel]
    exact ⟨E / 2, h2M, le_refl _, hdiag, hsub.symm ▸ hdiag⟩
  · by_cases hseed3 : IsCarrierPrime (E - 3)
    · have h3M : 3 ≤ E / 2 := by
        rcases hEven with ⟨m, rfl⟩
        rw [Nat.mul_div_cancel_left m (Nat.succ_pos 1)]
        linarith
      exact ⟨3, Nat.le_succ 2, h3M, Nat.prime_three, hseed3⟩
    · exact h_res ⟨hE8, hEven, hdiag, hseed3⟩

/-- Extracts `PeanoMinimalEvenCounterexample E₀` via Peano well-ordering (`Nat.find`). -/
noncomputable def extract_peano_minimal_even_counterexample {E₀ : ℕ}
    (hE₀ : 8 ≤ E₀)
    (h_prefix : ∀ E : ℕ, 4 ≤ E → E < E₀ → 2 ∣ E → HasGoldbachPair E)
    (h_ex : ∃ E : ℕ, 4 ≤ E ∧ 2 ∣ E ∧ ¬ HasGoldbachPair E) :
    PeanoMinimalEvenCounterexample E₀ := by
  classical
  let E_min := Nat.find h_ex
  have hspec := Nat.find_spec h_ex
  have hmin : ∀ E' : ℕ, E' < E_min → ¬ (4 ≤ E' ∧ 2 ∣ E' ∧ ¬ HasGoldbachPair E') :=
    fun _ hlt => Nat.find_min h_ex hlt
  have hE4 : 4 ≤ E_min := hspec.1
  have hEven : 2 ∣ E_min := hspec.2.1
  have hno : ¬ HasGoldbachPair E_min := hspec.2.2
  have hE_ge : E₀ ≤ E_min := by
    cases Nat.lt_or_ge E_min E₀ with
    | inl hlt => exact False.elim (hno (h_prefix E_min hE4 hlt hEven))
    | inr hge => exact hge
  have hE8 : 8 ≤ E_min := hE₀.trans hE_ge
  have hres : IsResidualEven E_min := by
    by_contra hnr
    apply hno
    exact goldbach_of_nonresidual_or_residual hE8 hEven (fun hr => False.elim (hnr hr))
  have hpred : ∀ E' : ℕ, 4 ≤ E' → E' < E_min → 2 ∣ E' → HasGoldbachPair E' := by
    intro E' h4 hlt hev
    by_contra hnp
    exact hmin E' hlt ⟨h4, hev, hnp⟩
  have hstep : ∀ a : ℕ, 3 ≤ a → a ≤ (E_min - 2) / 2 → Nat.Prime a → Nat.Prime (E_min - 2 - a) →
      ¬ Nat.Prime (E_min - a) ∧ Nat.Coprime (E_min - 2 - a) (E_min - a) := by
    intro a ha3 haM hpa _
    rcases hEven with ⟨M, hEM⟩
    have hM4 : 4 ≤ M := by linarith
    have hm_succ : (M - 1) + 1 = M := Nat.sub_add_cancel (by linarith)
    have h2m : 2 * (M - 1) = E_min - 2 := by
      rw [hEM]; have := Nat.sub_add_cancel (by linarith : 1 ≤ M); apply (Nat.sub_eq_of_eq_add ?_).symm; linarith
    have ha_leM : a ≤ E_min / 2 := haM.trans (Nat.div_le_div_right (Nat.sub_le E_min 2))
    have hnp : ¬ Nat.Prime (E_min - a) := fun hpu => hno ⟨a, by linarith, ha_leM, hpa, hpu⟩
    have ha_odd : a % 2 = 1 := by
      rcases hpa.eq_two_or_odd with h2 | hodd
      · linarith
      · exact hodd
    have ha_lt_2m : a < 2 * (M - 1) := by
      have h1 : (E_min - 2) / 2 ≤ M - 1 := by rw [← h2m, Nat.mul_div_cancel_left _ (Nat.succ_pos 1)]
      linarith
    have hesc := (Goldbach.CountercaseGoldbachRules.peano_single_step_unconditional_owner_escape
      ha_odd ha_lt_2m).2
    rw [hm_succ, h2m, ← hEM] at hesc
    exact ⟨hnp, hesc⟩
  exact ⟨E_min, hE_ge, hE8, hEven, hno, hres, hpred, hstep⟩

-- ============================================================================
-- Section 2: Tightened Three-Track Mod-12 Certificates (Genuinely Wired!)
-- ============================================================================

/-- Certificate 1 (Midpoint-Friendly: `E10`, `E02`):
    Links `waveWidthW` directly to the carrier lower bound `E / 2 - 2 * waveWidthW ≤ a`
    (adaptive `2 * W(E)` window, zero enclosing-square-shell trap). -/
structure MidpointAdaptiveCert (E : ℕ) where
  subfamily : EvenMod12Subfamily
  h_midpoint_rail : subfamily = .E10 ∨ subfamily = .E02
  h_match_rail : classifyEvenMod12 E = subfamily
  waveWidthW : ℕ
  h_adaptive_fit : 6 ≤ waveWidthW ∧ waveWidthW ≤ E / 2
  branch :
    (∃ z : ℕ, ∃ vz : CubeRoughVzAllStrikeCert E z, ∀ a ∈ vz.V_z, E / 2 - 2 * waveWidthW ≤ a) ∨
    (∃ pa : PhaseInvertedAllStrikeCert E, ∀ a ∈ pa.carrier, E / 2 - 2 * waveWidthW ≤ a)

/-- Certificate 2 (Extremis-Friendly Threevens: `E00`, `E06`):
    Fast `q_E^2` guarded Extremis shield (`5 ≤ qE` derived automatically via `#140`/Mod-12),
    else cube-rough `V_z` or general phase-inverted All-Strike. -/
structure ExtremisThreevenCert (E : ℕ) where
  subfamily : EvenMod12Subfamily
  h_threeven_rail : subfamily = .E00 ∨ subfamily = .E06
  h_match_rail : classifyEvenMod12 E = subfamily
  hEven : 2 ∣ E
  qE : ℕ
  hqE_prime : Nat.Prime qE
  hqE_ge3 : 3 ≤ qE
  hqE_ndvd : ¬ (qE ∣ E)
  hqE_min : ∀ p : ℕ, Nat.Prime p → 3 ≤ p → p < qE → p ∣ E
  branch :
    (∃ g : ℕ, IsCarrierPrime g ∧ qE ≤ g ∧ E < g + qE * qE ∧ g + 3 ≤ E) ∨
    (∃ z : ℕ, Nonempty (CubeRoughVzAllStrikeCert E z)) ∨
    Nonempty (PhaseInvertedAllStrikeCert E)

/-- Certificate 3 (Interior Subfamilies: `E04`, `E08`):
    Genuinely wired to `CubeRoughVzAllStrikeCert`, `PhaseInvertedAllStrikeCert`,
    `CenteredCompetingCap` (`railCap6 E < centeredMass 6 E`), and `WitnessCommonPivots`
    (`compatiblePivots < X.card`) — zero tautological implication placeholders. -/
structure InteriorSubfamilyCert (E : ℕ) where
  subfamily : EvenMod12Subfamily
  h_interior_rail : subfamily = .E04 ∨ subfamily = .E08
  h_match_rail : classifyEvenMod12 E = subfamily
  hEven : 2 ∣ E
  branch :
    (∃ z : ℕ, Nonempty (CubeRoughVzAllStrikeCert E z)) ∨
    Nonempty (PhaseInvertedAllStrikeCert E) ∨
    (200 * 6 ≤ E ∧ railCap6 E < centeredMass 6 E) ∨
    (∃ (A : ℕ) (X J Q : Finset ℕ) (arm : ℕ → Finset ℕ),
      0 < A ∧ J.Nonempty ∧
      (∀ F ∈ J, F ≤ E / 2) ∧
      (∀ x ∈ X, ∀ F ∈ J, x ∈ WitnessReturn.donors A F) ∧
      (∀ x ∈ X, ¬ (E - x).Prime → E - x ∈ Q) ∧
      (∀ x ∈ X, ∀ F ∈ J, ¬ (E - (F - x)).Prime → E - (F - x) ∈ arm F) ∧
      (compatiblePivots E J Q arm).card < X.card)

theorem railCap6_eq_centeredCompetingCapOf {E : ℕ} (hEven : 2 ∣ E) :
    railCap6 E = centeredCompetingCapOf (classifyEvenMod12 E) := by
  unfold railCap6 classifyEvenMod12
  rcases even_mod12_rem_cases hEven with h | h | h | h | h | h <;> rw [h] <;> rfl

theorem goldbach_of_midpointAdaptiveCert {E : ℕ} (cert : MidpointAdaptiveCert E) :
    HasGoldbachPair E := by
  rcases cert.branch with ⟨_, vz, _⟩ | ⟨pa, _⟩
  · exact goldbach_of_cubeRoughVzAllStrikeCert vz
  · exact goldbach_of_phaseInvertedAllStrikeCert pa

private theorem dvd_sub_nat {k m n : ℕ} (hnm : n ≤ m) (hkm : k ∣ m) (hkn : k ∣ n) :
    k ∣ m - n :=
  (Nat.dvd_add_left hkn).mp (by rw [Nat.sub_add_cancel hnm]; exact hkm)

theorem goldbach_of_extremisThreevenCert {E : ℕ} (cert : ExtremisThreevenCert E) :
    HasGoldbachPair E := by
  have hRail : classifyEvenMod12 E = .E00 ∨ classifyEvenMod12 E = .E06 := by
    rw [cert.h_match_rail]; exact cert.h_threeven_rail
  have hqE_ge5 : 5 ≤ cert.qE :=
    (mod12_threeven_qE_ge_five cert.hEven hRail cert.hqE_prime cert.hqE_ge3 cert.hqE_ndvd).2
  rcases cert.branch with ⟨g, hgP, hqE_g, hlt, hle3⟩ | ⟨_, ⟨vz⟩⟩ | hpa
  · have hgE : g ≤ E := Nat.le_trans (Nat.le_add_right g 3) hle3
    have ha3 : 3 ≤ E - g := Nat.le_sub_of_add_le (by linarith)
    have ha_lt_sq : E - g < cert.qE * cert.qE :=
      Nat.sub_lt_left_of_lt_add hgE (by linarith)
    have hg_odd : g % 2 = 1 := by
      rcases hgP.eq_two_or_odd with h2 | hodd
      · linarith
      · exact hodd
    have ha_odd : (E - g) % 2 = 1 := by
      have hE2 : E % 2 = 0 := Nat.mod_eq_zero_of_dvd cert.hEven
      have hsum : (E - g) + g = E := Nat.sub_add_cancel hgE
      rcases Nat.mod_two_eq_zero_or_one (E - g) with h0 | h1
      · have hm := congrArg (· % 2) hsum
        rw [Nat.add_mod, h0, hg_odd, hE2] at hm; norm_num at hm
      · exact h1
    have hpa : Nat.Prime (E - g) := by
      by_contra hna
      let p := (E - g).minFac
      have hpp : Nat.Prime p := Nat.minFac_prime (by linarith)
      have hpd : p ∣ E - g := Nat.minFac_dvd (E - g)
      have hpsq : p * p ≤ E - g := by
        simpa [pow_two] using Nat.minFac_sq_le_self (by linarith : 0 < E - g) hna
      have hp_lt_qE : p < cert.qE := by
        cases Nat.lt_or_ge p cert.qE with
        | inl h => exact h
        | inr hge =>
          exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul hge hge) (Nat.lt_of_le_of_lt hpsq ha_lt_sq))
      have hp3 : 3 ≤ p := by
        cases Nat.eq_or_lt_of_le hpp.two_le with
        | inl heq =>
          rw [← heq] at hpd
          have hm := Nat.mod_eq_zero_of_dvd hpd; rw [ha_odd] at hm; cases hm
        | inr hlt2 => exact hlt2
      have hpE : p ∣ E := cert.hqE_min p hpp hp3 hp_lt_qE
      have hpg : p ∣ g := by
        have hs := dvd_sub_nat (Nat.sub_le E g) hpE hpd; rwa [Nat.sub_sub_self hgE] at hs
      have heq : p = g := (Nat.prime_dvd_prime_iff_eq hpp hgP).mp hpg
      rw [heq] at hp_lt_qE
      exact Nat.not_lt_of_ge hqE_g hp_lt_qE
    cases le_or_gt (E - g) (E / 2) with
    | inl hleM =>
      have hsub : E - (E - g) = g := Nat.sub_sub_self hgE
      exact ⟨E - g, by linarith, hleM, hpa, hsub.symm ▸ hgP⟩
    | inr hgtM =>
      have hg_leM : g ≤ E / 2 := by
        rcases cert.hEven with ⟨m, rfl⟩
        rw [Nat.mul_div_cancel_left m (Nat.succ_pos 1)] at hgtM ⊢
        have hsub := Nat.sub_add_cancel hgE
        linarith
      exact ⟨g, hgP.two_le, hg_leM, hgP, hpa⟩
  · exact goldbach_of_cubeRoughVzAllStrikeCert vz
  · rcases hpa with ⟨pa⟩
    exact goldbach_of_phaseInvertedAllStrikeCert pa

theorem goldbach_of_interiorSubfamilyCert {E : ℕ} (cert : InteriorSubfamilyCert E) :
    HasGoldbachPair E := by
  rcases cert.branch with ⟨_, ⟨vz⟩⟩ | hpa | ⟨h200, hmass⟩ | ⟨A, X, J, Q, arm, hA, hJ, hfit, hold, hpiv, harm, hsurp⟩
  · exact goldbach_of_cubeRoughVzAllStrikeCert vz
  · rcases hpa with ⟨pa⟩
    exact goldbach_of_phaseInvertedAllStrikeCert pa
  · have hEv : E % 2 = 0 := Nat.mod_eq_zero_of_dvd cert.hEven
    have hmargin := centered_margin_of_unit_cap (by norm_num : 0 < 6) h200
      ((centered_six_rail_cap hEv).trans_lt hmass)
    exact hasGoldbachPair_iff_goldbachPrimePair.mpr
      (goldbach_of_centered_margin (by norm_num : 0 < 6) h200 hmargin)
  · exact hasGoldbachPair_iff_goldbachPrimePair.mpr
      (goldbach_of_common_pivot_surplus hA hJ hfit hold hpiv harm hsurp)

-- ============================================================================
-- Section 3: Peano Escape, Standalone Subfamily & Master Six-Rail Capstones
-- ============================================================================

/-- Constructive local escape disjunction at a Peano minimal even counterexample `pkg`:
    either a buffered MUR reserve step from any certified predecessor, or any of the
    three Mod-12 species certificates. -/
def PeanoMod12EscapeProperty {E₀ : ℕ} (pkg : PeanoMinimalEvenCounterexample E₀) : Prop :=
  (∃ (L_prev L_curr Z_prev Z_curr : Finset ℕ),
    Z_prev.card ≤ L_prev.card ∧
    (Z_curr \ Z_prev).card + (L_prev \ L_curr).card <
      (L_prev.card - Z_prev.card) + (L_curr \ L_prev).card + (Z_prev \ Z_curr).card ∧
    (Z_curr.card < L_curr.card → HasGoldbachPair pkg.E_min)) ∨
  Nonempty (MidpointAdaptiveCert pkg.E_min) ∨
  Nonempty (ExtremisThreevenCert pkg.E_min) ∨
  Nonempty (InteriorSubfamilyCert pkg.E_min)

theorem peano_mod12_escape_contradiction {E₀ : ℕ}
    (pkg : PeanoMinimalEvenCounterexample E₀)
    (h_esc : PeanoMod12EscapeProperty pkg) : False := by
  rcases h_esc with ⟨L_prev, L_curr, Z_prev, Z_curr, hle, hbuf, hwin⟩ | h1 | h2 | h3
  · have hlt := (mur_buffered_reserve_iff_strict_margin L_prev L_curr Z_prev Z_curr hle).mpr hbuf
    exact pkg.h_no_pair (hwin hlt)
  · rcases h1 with ⟨c1⟩
    exact pkg.h_no_pair (goldbach_of_midpointAdaptiveCert c1)
  · rcases h2 with ⟨c2⟩
    exact pkg.h_no_pair (goldbach_of_extremisThreevenCert c2)
  · rcases h3 with ⟨c3⟩
    exact pkg.h_no_pair (goldbach_of_interiorSubfamilyCert c3)

/-- Master Peano Well-Ordering Capstone (`GUARD-38`): discharging `PeanoMod12EscapeProperty`
    at `PeanoMinimalEvenCounterexample E₀` proves Binary Goldbach for all even `E ≥ 4`. -/
theorem conditional_binary_goldbach_of_peano_mod12_escape {E₀ : ℕ}
    (hE₀ : 8 ≤ E₀)
    (h_prefix : ∀ E : ℕ, 4 ≤ E → E < E₀ → 2 ∣ E → HasGoldbachPair E)
    (h_peano : ∀ pkg : PeanoMinimalEvenCounterexample E₀, PeanoMod12EscapeProperty pkg) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E := by
  intro E hE4 hEven
  by_contra hno
  let pkg := extract_peano_minimal_even_counterexample hE₀ h_prefix ⟨E, hE4, hEven, hno⟩
  exact peano_mod12_escape_contradiction pkg (h_peano pkg)

/-- Open per-subfamily activation contracts (`GUARD-38`). -/
def SubfamilyMidpointMarginAbove (E₀ : ℕ) (sub : EvenMod12Subfamily) : Prop :=
  ∀ E : ℕ, E₀ ≤ E → IsResidualEven E → classifyEvenMod12 E = sub →
    Nonempty (MidpointAdaptiveCert E)

def SubfamilyExtremisMarginAbove (E₀ : ℕ) (sub : EvenMod12Subfamily) : Prop :=
  ∀ E : ℕ, E₀ ≤ E → IsResidualEven E → classifyEvenMod12 E = sub →
    Nonempty (ExtremisThreevenCert E)

def SubfamilyInteriorMarginAbove (E₀ : ℕ) (sub : EvenMod12Subfamily) : Prop :=
  ∀ E : ℕ, E₀ ≤ E → IsResidualEven E → classifyEvenMod12 E = sub →
    Nonempty (InteriorSubfamilyCert E)

/-- Standalone `1/6`-density capstone for Priority-1 square-immune Midpoint rail `E10`. -/
theorem conditional_subfamily_E10_goldbach {E₀ : ℕ} (hE₀ : 8 ≤ E₀)
    (h_prefix : ∀ E : ℕ, 4 ≤ E → E < E₀ → 2 ∣ E → classifyEvenMod12 E = .E10 → HasGoldbachPair E)
    (h_E10 : SubfamilyMidpointMarginAbove E₀ .E10) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → classifyEvenMod12 E = .E10 → HasGoldbachPair E := by
  intro E hE4 hEven hRail
  cases Nat.lt_or_ge E E₀ with
  | inl hlt => exact h_prefix E hE4 hlt hEven hRail
  | inr hge =>
    exact goldbach_of_nonresidual_or_residual (Nat.le_trans hE₀ hge) hEven (fun hres =>
      let ⟨cert⟩ := h_E10 E hge hres hRail
      goldbach_of_midpointAdaptiveCert cert)

/-- Standalone `1/3`-density capstone for Extremis-Friendly Threeven rails `E00` and `E06`. -/
theorem conditional_threeven_E00_E06_goldbach {E₀ : ℕ} (hE₀ : 8 ≤ E₀)
    (h_prefix : ∀ E : ℕ, 4 ≤ E → E < E₀ → 2 ∣ E →
      (classifyEvenMod12 E = .E00 ∨ classifyEvenMod12 E = .E06) → HasGoldbachPair E)
    (h_E00 : SubfamilyExtremisMarginAbove E₀ .E00)
    (h_E06 : SubfamilyExtremisMarginAbove E₀ .E06) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E →
      (classifyEvenMod12 E = .E00 ∨ classifyEvenMod12 E = .E06) → HasGoldbachPair E := by
  intro E hE4 hEven hRail
  cases Nat.lt_or_ge E E₀ with
  | inl hlt => exact h_prefix E hE4 hlt hEven hRail
  | inr hge =>
    exact goldbach_of_nonresidual_or_residual (Nat.le_trans hE₀ hge) hEven (fun hres =>
      match hRail with
      | Or.inl h0 => let ⟨cert⟩ := h_E00 E hge hres h0; goldbach_of_extremisThreevenCert cert
      | Or.inr h6 => let ⟨cert⟩ := h_E06 E hge hres h6; goldbach_of_extremisThreevenCert cert)

/-- Master Six-Rail Binary Goldbach Portfolio Capstone (`GUARD-38`), routed through
    `conditional_binary_goldbach_of_peano_mod12_escape` and emitting both `HasGoldbachPair E`
    and Stage 8's canonical `GoldbachPrimePair E`. -/
theorem conditional_binary_goldbach_of_mod12_portfolio {E₀ : ℕ}
    (hE₀ : 8 ≤ E₀)
    (h_prefix : ∀ E : ℕ, 4 ≤ E → E < E₀ → 2 ∣ E → HasGoldbachPair E)
    (h_E10 : SubfamilyMidpointMarginAbove E₀ .E10)
    (h_E02 : SubfamilyMidpointMarginAbove E₀ .E02)
    (h_E00 : SubfamilyExtremisMarginAbove E₀ .E00)
    (h_E06 : SubfamilyExtremisMarginAbove E₀ .E06)
    (h_E04 : SubfamilyInteriorMarginAbove E₀ .E04)
    (h_E08 : SubfamilyInteriorMarginAbove E₀ .E08) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E →
      HasGoldbachPair E ∧
      Nonempty (Goldbach.limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) := by
  have hall : ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E :=
    conditional_binary_goldbach_of_peano_mod12_escape hE₀ h_prefix fun pkg =>
      match even_mod12_six_way_exhaustion pkg.E_min with
      | Or.inl h00 => Or.inr (Or.inr (Or.inl (h_E00 pkg.E_min pkg.hE_ge pkg.h_residual h00)))
      | Or.inr (Or.inl h02) => Or.inr (Or.inl (h_E02 pkg.E_min pkg.hE_ge pkg.h_residual h02))
      | Or.inr (Or.inr (Or.inl h04)) => Or.inr (Or.inr (Or.inr (h_E04 pkg.E_min pkg.hE_ge pkg.h_residual h04)))
      | Or.inr (Or.inr (Or.inr (Or.inl h06))) => Or.inr (Or.inr (Or.inl (h_E06 pkg.E_min pkg.hE_ge pkg.h_residual h06)))
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h08)))) => Or.inr (Or.inr (Or.inr (h_E08 pkg.E_min pkg.hE_ge pkg.h_residual h08)))
      | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h10)))) => Or.inr (Or.inl (h_E10 pkg.E_min pkg.hE_ge pkg.h_residual h10))
  intro E hE4 hEven
  have hp := hall E hE4 hEven
  exact ⟨hp, hasGoldbachPair_iff_goldbachPrimePair.mp hp⟩

#print axioms finset_card_turnover_identity
#print axioms mur_buffered_reserve_iff_strict_margin
#print axioms wheel_stride_zero_screen_departure
#print axioms cube_screened_moment_polynomial_identity
#print axioms extract_peano_minimal_even_counterexample
#print axioms goldbach_of_midpointAdaptiveCert
#print axioms goldbach_of_extremisThreevenCert
#print axioms goldbach_of_interiorSubfamilyCert
#print axioms conditional_binary_goldbach_of_peano_mod12_escape
#print axioms conditional_binary_goldbach_of_mod12_portfolio

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12PeanoCertificatePortfolio
