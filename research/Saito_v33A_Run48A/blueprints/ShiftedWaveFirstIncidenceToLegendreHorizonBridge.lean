module
public import Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge
import Mathlib.Tactic.Linarith
set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShiftedWaveFirstIncidenceToLegendreHorizonBridge
open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge
@[expose] public section

-- A pairwise phase-compatible cap is a sound union cap on actual owners.
theorem pair_union_cap {X Y P Q : Finset ℕ} {C : ℕ}
    (hx : X ⊆ P) (hy : Y ⊆ Q) (hc : (P ∪ Q).card ≤ C) :
    (X ∪ Y).card ≤ C := by
  exact le_trans (Finset.card_le_card (Finset.union_subset_union hx hy)) hc

-- Each group contributes a cap valid for the SAME frame.
theorem grouped_cover_cap {I : Finset ℕ} {B : ℕ → Finset ℕ} {S : Finset ℕ}
    {cap : ℕ → ℕ} (hcover : S ⊆ I.biUnion B)
    (hc : ∀ i ∈ I, (B i).card ≤ cap i) : S.card ≤ ∑ i ∈ I, cap i :=
  le_trans (Finset.card_le_card hcover)
    (le_trans Finset.card_biUnion_le (Finset.sum_le_sum hc))

-- If a frame is dead, the first-owner groups must cover its translated slots.
theorem coupled_live_of_cap {A δ j : ℕ} {I : Finset ℕ}
    {B : ℕ → Finset ℕ} {cap : ℕ → ℕ}
    (hcover : waveIsDead A δ j → translatedCoset A δ ⊆ I.biUnion B)
    (hc : ∀ i ∈ I, (B i).card ≤ cap i)
    (hsmall : (∑ i ∈ I, cap i) < (translatedCoset A δ).card) :
    ¬ waveIsDead A δ j := by
  intro hd
  exact (not_lt_of_ge (grouped_cover_cap (hcover hd) hc)) hsmall

-- Intersect independent sound upper bounds, without negative arithmetic.
theorem three_cap_min {n a b c : ℕ} (ha : n ≤ a) (hb : n ≤ b) (hc : n ≤ c) :
    n ≤ min a (min b c) := le_min ha (le_min hb hc)

theorem coupled_lower_receiver {A δ Ladd Lcoup J U : ℕ}
    (ha : Ladd ≤ Lcoup) (hDead : waveIsDead A δ J)
    (hlive : ∀ j, Ladd ≤ j → j < Lcoup → ¬ waveIsDead A δ j)
    (hbase : Ladd ≤ J) (hu : J ≤ U) : Ladd ≤ Lcoup ∧ Lcoup ≤ J ∧ J ≤ U := by
  refine ⟨ha, ?_, hu⟩
  by_contra h
  exact hlive J hbase (Nat.lt_of_not_ge h) hDead

-- An occupied complete frame inside a square shell supplies a prime there.
theorem live_frame_to_legendre {N A δ j : ℕ}
    (hl : N*N < j*A+δ) (hu : (j+1)*A+δ ≤ (N+1)*(N+1))
    (hp : ∃ p ∈ waveInterval A δ j, Nat.Prime p) :
    ∃ p, Nat.Prime p ∧ N*N < p ∧ p < (N+1)*(N+1) := by
  obtain ⟨p, hmem, hprime⟩ := hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hmem
  exact ⟨p,hprime,lt_of_lt_of_le hl hlo,lt_of_lt_of_le hhi hu⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShiftedWaveFirstIncidenceToLegendreHorizonBridge
