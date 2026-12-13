module
public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import Mathlib.Tactic.Linarith
set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTail9SelectedFrameBridge
@[expose] public section
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-- Draft: phase spacing strengthens a clipped difference-of-squares window. -/
theorem phase_clipped_midpoint_excludes_two {l u m a b g : ℤ}
    (ha : 0 ≤ a) (hg : 0 < g) (hstep : a + g ≤ b)
    (hlo : l ≤ m^2 - b^2) (hhi : m^2 - a^2 ≤ u)
    (hsep : u - l < 2*g*a + g^2) : False := by
  have hp := mul_nonneg (sub_nonneg.mpr hstep)
    (show 0 ≤ b+a+g from by linarith)
  nlinarith

/-- Draft: all middle owners force a large half-difference. -/
theorem middle_owner_half_difference {N q u : ℤ}
    (hN : 0 ≤ N) (hq : 0 < q) (hmid : 2*q ≤ N)
    (hprod : N^2 < q*u) : 3*N < 2*(u-q) := by
  have hu : 2*N < u := by
    by_contra h
    have hle : u ≤ 2*N := le_of_not_gt h
    have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt hq)
    have h2 := mul_le_mul_of_nonneg_right hmid hN
    nlinarith
  linarith

/-- Draft: local cover deficiency feeds the installed one-frame receiver.
    The cover producer remains a separate obligation. -/
theorem selected_frame_local_cap_receiver {N A δ j B K : ℕ}
    (S C : Finset ℕ) (hS : S ⊆ translatedCoset A δ)
    (h2 : 2 ≤ j*A+δ) (hB : (j+1)*A+δ ≤ B+1)
    (hcap : ∀ a ∈ S, phaseSlotCovered A δ B a j → a ∈ C)
    (hcard : C.card ≤ K) (hstrict : K < S.card)
    (hlo : N*N < j*A+δ) (hhi : (j+1)*A+δ ≤ (N+1)*(N+1)) :
    ∃ p : ℕ, Nat.Prime p ∧ N*N < p ∧ p < (N+1)*(N+1) := by
  apply live_frame_to_legendre hlo hhi
  intro hd
  have hsub : S ⊆ C := fun a ha =>
    hcap a ha (dead_forces_slot_phase h2 hB (hS ha) hd)
  exact (Nat.not_le_of_gt hstrict) (le_trans (Finset.card_le_card hsub) hcard)
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTail9SelectedFrameBridge
