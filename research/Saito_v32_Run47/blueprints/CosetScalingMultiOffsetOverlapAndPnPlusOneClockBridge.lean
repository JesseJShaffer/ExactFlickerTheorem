module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option autoImplicit false
namespace SaitoV32.CosetScalingMultiOffsetOverlapAndPnPlusOneClockBridge
open scoped BigOperators
@[expose] public section

-- W=2*w, w odd; a odd; split translation into its two parity classes.
theorem squareInvariant_even_translation (w a k : ℤ) :
    (4 * (2 * w)) ∣ (a + (2 * k) * (2 * w)) ^ 2 - a ^ 2 := by
  refine ⟨k * (a + 2 * k * w), ?_⟩; ring

theorem squareInvariant_odd_translation (v t k : ℤ) :
    (4 * (2 * (2 * v + 1))) ∣
      ((2 * t + 1) + (2 * k + 1) * (2 * (2 * v + 1))) ^ 2 - (2 * t + 1) ^ 2 := by
  refine ⟨(2 * k + 1) * (t + k * (2 * v + 1) + v + 1), ?_⟩; ring

theorem squareInvariant_4W (v t j : ℤ) :
    4 * (2 * (2 * v + 1)) ∣ ((2 * t + 1) + j * (2 * (2 * v + 1))) ^ 2 - (2 * t + 1) ^ 2 := by
  have he : 2 * (j / 2) + j % 2 = j := Int.mul_ediv_add_emod j 2
  have hl : 0 ≤ j % 2 := Int.emod_nonneg j (by norm_num)
  have hu : j % 2 < 2 := Int.emod_lt_of_pos j (by norm_num)
  rcases eq_or_lt_of_le hl with h0 | hpos
  · have hj : j = 2 * (j / 2) := by rw [← h0, add_zero] at he; exact he.symm
    rw [hj]; exact squareInvariant_even_translation (2*v+1) (2*t+1) (j/2)
  · have h1 : j % 2 = 1 := le_antisymm (Int.lt_add_one_iff.mp hu) (Int.add_one_le_iff.mpr hpos)
    have hj : j = 2 * (j / 2) + 1 := by rw [h1] at he; exact he.symm
    rw [hj]; exact squareInvariant_odd_translation v t (j/2)

-- Universal sharpness, not only a list of prime-power counterexamples.
theorem squareInvariant_maximal (m W : ℤ)
    (h1 : m ∣ (1 + W) ^ 2 - 1) (h2 : m ∣ (1 + 2 * W) ^ 2 - 1) : m ∣ 4 * W := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  refine ⟨4*k-l, ?_⟩
  calc 4 * W = 4 * ((1 + W)^2 - 1) - ((1 + 2*W)^2 - 1) := by ring
    _ = m * (4*k-l) := by rw [hk,hl]; ring

theorem squareInvariant_8W_control : ¬ (8 * 30 : ℕ) ∣ (1+2*30)^2-1 := by norm_num

theorem factorial_coset_address (W Gamma t c a : ℕ) :
    t * (Gamma * W) + c * W + a = (Gamma*t+c)*W+a := by ring

theorem factorial_coset_unique (W j a : ℕ) (hW : 0 < W) (ha : a < W) :
    (j*W+a)/W=j ∧ (j*W+a)%W=a := by
  rw [Nat.mul_add_div hW, Nat.div_eq_of_lt ha, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]

-- CRT-local factor receiver: nu counts distinct forbidden residues.
theorem local_overlap_card {p : ℕ} (H : Finset ℕ) (hH : H ⊆ Finset.range p) :
    ((Finset.range p) \ H).card = p - H.card := by
  rw [Finset.card_sdiff_of_subset hH, Finset.card_range]

theorem lifted_overlap_card (Gamma K : ℕ) :
    ((Finset.range Gamma).product (Finset.range K)).card = Gamma*K := by simp

theorem intervening_bridge_receiver (W A Gamma C q : ℕ) (h : A = Gamma*W) :
    C*q*A = (C*Gamma)*(q*W) := by rw [h]; ring

theorem affine_clock_cleared (W Gamma t c a : ℤ) :
    W*(Gamma*t+c)+a = t*(Gamma*W)+c*W+a := by ring

theorem translation_lock_divisibility (m A j h : ℤ) (hm : m ∣ A) : m ∣ j*A+h ↔ m ∣ h := by
  obtain ⟨k,hk⟩ := hm
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨l-j*k,?_⟩
    calc h = (j*A+h)-j*A := by ring
      _ = m*l-j*(m*k) := by rw [hl,hk]
      _ = m*(l-j*k) := by ring
  · rintro ⟨l,hl⟩; refine ⟨j*k+l,?_⟩; rw [hk,hl]; ring

theorem anchor_chain_negative_control : ¬ (72 : ℕ) ∣ 24 := by norm_num

theorem clock_120_7_1_control : (6*120+1 : ℕ)%7=0 ∧ (4*120+31 : ℕ)%7=0 ∧
    (2*120+61 : ℕ)%7=0 ∧ (91 : ℕ)%7=0 := by norm_num

theorem void_not_prime_control : (120+1 : ℕ)=11*11 ∧ (30+1 : ℕ)=31 := by norm_num
end
end SaitoV32.CosetScalingMultiOffsetOverlapAndPnPlusOneClockBridge
