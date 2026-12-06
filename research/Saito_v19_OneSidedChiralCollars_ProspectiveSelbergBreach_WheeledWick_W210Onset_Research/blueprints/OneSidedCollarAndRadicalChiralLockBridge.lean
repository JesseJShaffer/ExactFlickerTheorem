import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Saito.Run36.OneSidedChiral

theorem one_sided_collar_forbids_all_four_prime_matching_donors
    {N s a b c d : ℕ} (h₁ : a*b ≤ N) (h₂ : c*d ≤ N) (hs : N^2 < s) :
    s ≠ a*b*c*d := by
  intro e
  have h := Nat.mul_le_mul h₁ h₂
  rw [e, pow_two, Nat.mul_assoc (a*b) c d] at hs
  exact (not_lt_of_ge h) hs

theorem one_sided_collar_smooth_log_nonpositive {N s : ℕ}
    (h : N^2 < s) : (N^2 : ℕ) / (s : ℚ) - 1 ≤ 0 := by
  have hs : (0 : ℚ) < s := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) h)
  have he : ((N^2 : ℕ) : ℚ) ≤ s := by exact_mod_cast h.le
  exact sub_nonpos.mpr ((div_le_one hs).mpr he)

theorem radical_locked_coprime_equiv {m W M : ℕ}
    (support : ∀ p, Nat.Prime p → (p ∣ W ↔ p ∣ M)) :
    Nat.Coprime m W ↔ Nat.Coprime m M := by
  constructor
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hm hM
    have hboth := Nat.dvd_gcd hm ((support p hp).mpr hM)
    rw [show m.gcd W = 1 from h] at hboth
    exact hp.not_dvd_one hboth
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hm hW
    have hboth := Nat.dvd_gcd hm ((support p hp).mp hW)
    rw [show m.gcd M = 1 from h] at hboth
    exact hp.not_dvd_one hboth

theorem single_law_zero_prime_selberg_impossibility {P G S : ℚ}
    (hP : P=0) (hS : S ≤ 0) : (P+G+S)-G ≤ 0 := by
  linarith

end Saito.Run36.OneSidedChiral
