module

public import VaughanTypeTwoCarry
public import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Each consecutive block of a factorial can absorb one full smaller factorial. -/
theorem factorial_power_dvd_factorial (b n : ℕ) : b.factorial ^ n ∣ (b * n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Nat.mul_succ]
      exact (Nat.mul_dvd_mul ih (dvd_refl _)).trans
        (Nat.factorial_mul_factorial_dvd_factorial_add (b * n) b)

/-- The initial clear mask has a separate power budget on its factorial rung. -/
theorem vaughan_factorial_head_budget {Y k N m : ℕ}
    (hY : Y * Y ≤ k) (hN : k.factorial ≤ N) (hm : m ≤ Y) :
    Y.factorial ^ m ≤ N := by
  calc
    Y.factorial ^ m ≤ Y.factorial ^ Y := Nat.pow_le_pow_right (Nat.factorial_pos Y) hm
    _ ≤ (Y * Y).factorial := Nat.le_of_dvd (Nat.factorial_pos _) (factorial_power_dvd_factorial Y Y)
    _ ≤ k.factorial := Nat.factorial_le hY
    _ ≤ N := hN

/-- The first-owner label and its exact mask may stay on the same axis
with positive room at each of the three carry limits. -/
theorem vaughan_owner_mask_room {P Q M p d f eP eQ : ℚ}
    (hP : P ≤ 999 / 1000)
    (hMQ : Q ≤ 297 / 1000 ∨ M ≤ 997 / 1000 + P / 4)
    (hp : p ≤ 1 / 40000) (hd : d ≤ 1 / 1250) (hf : f ≤ 1 / 10000)
    (heP : 0 ≤ eP) (heQ : 0 ≤ eQ) (hattach : eP + eQ ≤ p + d + f) :
    P + eP ≤ 39997 / 40000 ∧
      (Q + eQ ≤ 11917 / 40000 ∨ M + eP + eQ ≤ 39917 / 40000 + (P + eP) / 4) := by
  refine ⟨by linarith, ?_⟩
  rcases hMQ with hQ | hM
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- Two successive logarithmic blocks use the same even degree. -/
theorem vaughan_owner_paired_degrees (h n : ℕ) :
    ∑ i ∈ Finset.range n, (3 : ℚ) * ((h : ℚ) + i) / (4 : ℚ) ^ i =
      4 * (h : ℚ) + 4 / 3 - (4 * (h : ℚ) + 4 * n + 4 / 3) / (4 : ℚ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
      field_simp
      ring

/-- The nonnegative factorial gap fits the stated normalized allowance. -/
theorem vaughan_owner_head_debit :
    (18 : ℚ) * (3 / 25) * (4 / (1 / 1250)) * (160 / 159) *
      ((3 / 4) ^ 14 / ((14 : ℕ).factorial : ℚ)) < 1 / 400000000 := by
  norm_num [Nat.factorial]

/-- This rank counts every factor occurrence, including repetitions. -/
theorem vaughan_large_owner_rank {N s : ℕ} {L : List ℕ}
    (hs : 0 < s) (hz : L.prod ≤ N) (hsrc : ∀ p ∈ L, N < p ^ s) :
    L.length < s := by
  have hprod : (N + 1) ^ L.length ≤ L.prod ^ s := by
    clear hz
    induction L with
    | nil => simp
    | cons p L ih =>
        have hp := Nat.succ_le_of_lt (hsrc p List.mem_cons_self)
        have ht := ih (fun q hq => hsrc q (List.mem_cons_of_mem _ hq))
        rw [List.prod_cons, List.length_cons, pow_succ, mul_pow, mul_comm (p ^ s)]
        exact Nat.mul_le_mul ht hp
  by_contra! h
  have hb := (Nat.pow_le_pow_right (Nat.succ_pos N) h).trans hprod
  exact (not_le_of_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self N) hs.ne'))
    (hb.trans (Nat.pow_le_pow_left hz s))

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
