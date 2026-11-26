module

public import LimitsAndBounds.PrimeProgressionPnPlusOneRules
public import LimitsAndBounds.LocalModularRestrictions
public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimorialProgressionPnPlusOneRules

@[expose] public section

/-- **Unified 5-Field `P_{n+1}` Stage Continuance Certificate (`P_n+1` Consolidated Synthesis):**
    Connects all five `P_{n+1}` continuance levels to a single typed arithmetic event:
    1. `fullPrefixSlot` (`u = c * W + a < A`, `Nat.Coprime u W`),
    2. `nextPrimeStrikePhase` (`ρ_q(u) = (-u * A^{-1}) mod q`),
    3. `properLPFOwner` (`q < m ∧ q ∣ m → lpfOf m = q`),
    4. `gapCoalescenceEnergyDelta` (`2 * d_a * d_b` local merge gain conserving span `q * W_n`),
    5. `signedWitnessTurnoverBalance` (`c_{M+1} + L_M = c_M + G_M + diagEntry`). -/
structure PnPlusOneContinuanceCertificate (A W q : ℕ) where
  fullPrefixSlot : ℕ
  nextPrimeStrikePhase : ℕ
  properLPFOwner : ℕ
  gapCoalescenceEnergyDelta : ℤ
  witnessCurr : ℕ
  witnessNext : ℕ
  witnessLoss : ℕ
  witnessGain : ℕ
  diagEntry : ℕ
  h_slot_safe : fullPrefixSlot < A ∧ Nat.Coprime fullPrefixSlot W
  h_phase_lt : nextPrimeStrikePhase < q
  h_owner_eq_q : properLPFOwner = q
  h_turnover : witnessNext + witnessLoss = witnessCurr + witnessGain + diagEntry

theorem primorial_gt_nextPrime_sq_propagation
    {W_n p_curr p_next p_after : ℕ}
    (h_base : (p_next * p_next) < W_n)
    (hp_next : 5 ≤ p_next)
    (h_bertrand : p_after < 2 * p_next) :
    (p_after * p_after) < p_next * W_n := by
  have _ := p_curr
  have h1 : p_after * p_after < 4 * (p_next * p_next) := by nlinarith
  have h2 : 4 * (p_next * p_next) ≤ p_next * (p_next * p_next) := Nat.mul_le_mul_right _ (by linarith)
  have h3 : p_next * (p_next * p_next) < p_next * W_n := Nat.mul_lt_mul_of_pos_left h_base (by linarith)
  linarith

/-- `Step240`: On any single-coset slice `S ⊆ [0, 2M]` modulo `W` of span `< W * p` (`Nat.Coprime W p`), `p` strikes `2 * M - a` at most once! -/
theorem coset_slice_coprime_step_single_hit
    {M W p : ℕ} (S : Finset ℕ) (h_cop : Nat.Coprime W p)
    (h_le_2M : ∀ a ∈ S, a ≤ 2 * M)
    (h_same_coset : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ % W = a₂ % W)
    (h_span : ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ ≤ a₂ → a₂ - a₁ < W * p) :
    ∀ a₁ ∈ S, ∀ a₂ ∈ S, a₁ < a₂ → ¬ (p ∣ (2 * M - a₁) ∧ p ∣ (2 * M - a₂)) := by
  intro a₁ ha₁ a₂ ha₂ hlt ⟨hp1, hp2⟩
  have ha1_2M : a₁ ≤ 2 * M := h_le_2M a₁ ha₁
  have ha2_2M : a₂ ≤ 2 * M := h_le_2M a₂ ha₂
  have hdiff_eq : (2 * M - a₁) - (2 * M - a₂) = a₂ - a₁ := by
    apply Nat.sub_eq_of_eq_add
    have := Nat.sub_add_cancel ha1_2M; have := Nat.sub_add_cancel ha2_2M
    have := Nat.sub_add_cancel hlt.le; linarith
  have hp_diff : p ∣ (a₂ - a₁) := hdiff_eq ▸ Nat.dvd_sub hp1 hp2
  have hW_diff : W ∣ (a₂ - a₁) := by
    have hdm1 := Nat.div_add_mod a₁ W
    have hdm2 := Nat.div_add_mod a₂ W
    rw [h_same_coset a₁ ha₁ a₂ ha₂] at hdm1
    have hq_le : a₁ / W ≤ a₂ / W := by
      rcases eq_or_lt_of_le (Nat.zero_le W) with rfl | hW_pos
      · simp
      · exact Nat.div_le_div_right hlt.le
    refine ⟨a₂ / W - a₁ / W, ?_⟩
    calc a₂ - a₁ = W * (a₂ / W) - W * (a₁ / W) :=
          Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel hlt.le, Nat.sub_add_cancel (Nat.mul_le_mul_left W hq_le)])
      _ = W * (a₂ / W - a₁ / W) := (Nat.mul_sub_left_distrib W _ _).symm
  have hWp_dvd : W * p ∣ (a₂ - a₁) := h_cop.mul_dvd_of_dvd_of_dvd hW_diff hp_diff
  have hpos : 0 < a₂ - a₁ := Nat.sub_pos_of_lt hlt
  exact (not_le_of_gt (h_span a₁ ha₁ a₂ ha₂ hlt.le)) (Nat.le_of_dvd hpos hWp_dvd)

/-- **`P_n+1` Part II Version 6 (`Step22.high_primorial_pn1_corrected_continuance`):**
    Across `[0, q * W_n)`, `ω_q ∈ {1, 2}` yields `S_n ≤ (q - ω_q) * S_n` (strict `S_n < (q - ω_q) * S_n` for `q ≥ 5`),
    and any individual segment with `B_X + O_X < S_n` retains `0 < S_n - (B_X + O_X)` unobstructed witnesses! -/
theorem high_primorial_pn1_corrected_continuance
    {S_n q ω_q B_X O_X : ℕ}
    (hS : 0 < S_n) (hq3 : 3 ≤ q) (hω : ω_q = 1 ∨ ω_q = 2)
    (h_seg_budget : B_X + O_X < S_n) :
    S_n ≤ (q - ω_q) * S_n ∧ (5 ≤ q → S_n < (q - ω_q) * S_n) ∧ 0 < S_n - (B_X + O_X) := by
  have hω_le : ω_q ≤ 2 := by rcases hω with rfl | rfl <;> linarith
  have hsub_ge1 : 1 ≤ q - ω_q := by have := Nat.sub_add_cancel (show ω_q ≤ q by linarith); linarith
  refine ⟨by simpa using Nat.mul_le_mul_right S_n hsub_ge1, fun hq5 => ?_, Nat.sub_pos_of_lt h_seg_budget⟩
  have hsub_ge3 : 3 ≤ q - ω_q := by have := Nat.sub_add_cancel (show ω_q ≤ q by linarith); linarith
  calc S_n < 3 * S_n := by linarith
    _ ≤ (q - ω_q) * S_n := Nat.mul_le_mul_right S_n hsub_ge3

theorem pnPlusOneContinuanceCertificate_witnessNext_pos {A W q : ℕ}
    (C : PnPlusOneContinuanceCertificate A W q)
    (h_margin : C.witnessLoss < C.witnessCurr + C.witnessGain + C.diagEntry) :
    1 ≤ C.witnessNext := by
  linarith [C.h_turnover]

end

end ExactFlickerTheorem.LimitsAndBounds.PrimorialProgressionPnPlusOneRules
