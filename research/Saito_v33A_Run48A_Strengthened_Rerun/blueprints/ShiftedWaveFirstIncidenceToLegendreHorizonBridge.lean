module
public import Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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

-- Source event on the common physical frame axis, with square-onset guard.
def phaseSlotCovered (A δ B a j : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ ¬ q ∣ A ∧ q*q ≤ B ∧ q*q ≤ j*A+δ+a ∧ q ∣ j*A+δ+a

theorem dead_forces_slot_phase {A δ B a j : ℕ} (h2 : 2 ≤ j*A+δ)
    (ha : a ∈ translatedCoset A δ) (hB : j*A+δ+a ≤ B)
    (hd : waveIsDead A δ j) : phaseSlotCovered A δ B a j := by
  obtain ⟨haA,hcop⟩ := Finset.mem_filter.mp ha
  let x := j*A+δ+a
  let q := x.minFac
  have hxmem : x ∈ waveInterval A δ j := Finset.mem_Ico.mpr
    ⟨Nat.le_add_right _ a, by have ha_lt := Finset.mem_range.mp haA
                             have hm : (j+1)*A = j*A+A := by ring
                             dsimp [x]; linarith⟩
  have hnp := hd x hxmem
  have hx2 : 2 ≤ x := le_trans h2 (Nat.le_add_right _ a)
  have hqp : q.Prime := Nat.minFac_prime (by linarith)
  have hsq : q*q ≤ x := by have h := Nat.minFac_sq_le_self (by linarith) hnp; rwa [pow_two] at h
  have hn : ¬ q ∣ A := fun hqA => hqp.not_dvd_one (hcop.gcd_eq_one ▸
    Nat.dvd_gcd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hqA j)).mp
      (by rw [← add_assoc]; exact Nat.minFac_dvd x)) hqA)
  exact ⟨q,hqp,hn,le_trans hsq hB,hsq,Nat.minFac_dvd x⟩

-- A single uncovered chosen slot is enough; no need for a full slot census.
theorem selected_slot_band_live {A δ B j0 j1 : ℕ} {S : Finset ℕ}
    (hS : S ⊆ translatedCoset A δ)
    (h2 : ∀ j ∈ Finset.Icc j0 j1, 2 ≤ j*A+δ)
    (hB : ∀ j ∈ Finset.Icc j0 j1, ∀ a ∈ S, j*A+δ+a ≤ B)
    (hempty : ∀ j ∈ Finset.Icc j0 j1, ∃ a ∈ S, ¬ phaseSlotCovered A δ B a j) :
    ∀ j ∈ Finset.Icc j0 j1, ¬ waveIsDead A δ j := by
  intro j hj hd
  obtain ⟨a,ha,hn⟩ := hempty j hj
  exact hn (dead_forces_slot_phase (h2 j hj) (hS ha) (hB j hj a ha) hd)

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ShiftedWaveFirstIncidenceToLegendreHorizonBridge
