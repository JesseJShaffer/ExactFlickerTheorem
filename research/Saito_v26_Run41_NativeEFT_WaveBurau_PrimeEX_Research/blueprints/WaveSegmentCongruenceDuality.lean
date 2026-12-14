module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Linarith.Frontend

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.WaveSegmentCongruenceDuality

@[expose] public section

private theorem above (n q : ℕ) (hq : 0 < q) : n < q * (n / q + 1) := by
  have hr := Nat.mod_lt n hq
  have he := Nat.mod_add_div n q
  nlinarith only [hr, he]

private theorem least_multiple {n q k : ℕ} (hq : 0 < q) (h : n < q * k) :
    n / q + 1 ≤ k := by
  exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hq).2 (by simpa [Nat.mul_comm] using h))

private theorem only_index {n L q k : ℕ} (hL : L < q)
    (lo : n < q * k) (hi : q * k ≤ n + L) : n / q + 1 = k := by
  have hq := lt_of_le_of_lt (Nat.zero_le L) hL
  apply Nat.le_antisymm (least_multiple hq lo)
  by_contra hn
  have grow := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (lt_of_not_ge hn))
  have base := above n q hq
  nlinarith only [grow, base, hi, hL]

private theorem remainder_hit (n L q : ℕ) (hl : L ≤ q) :
    q * (n / q + 1) ≤ n + L ↔ q - L ≤ n % q := by
  have hsub := Nat.sub_add_cancel hl
  have he := Nat.mod_add_div n q
  constructor
  · intro h
    nlinarith only [h, hsub, he]
  · intro h
    nlinarith only [h, hsub, he]

private theorem window_end (a L x : ℕ) (ha : 1 ≤ a) :
    x < a + L ↔ x ≤ a - 1 + L := by
  have he := Nat.sub_add_cancel ha
  have hh : a + L = (a - 1 + L) + 1 := by linarith only [he]
  rw [hh, Nat.lt_succ_iff]

theorem single_hit_congruence_iff (a L q : ℕ) (ha : 1 ≤ a) (hL : L < q) :
    (q * ((a - 1) / q + 1) < a + L ↔ q - L ≤ (a - 1) % q) := by
  rw [window_end a L _ ha]
  exact remainder_hit (a - 1) L q hL.le

theorem lifted_cofactor_hit_congruence_iff (a L q d : ℕ)
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hL : L < q) :
    (d ∣ ((a - 1) / q + 1) ∧ q * ((a - 1) / q + 1) < a + L) ↔
      d * q - L ≤ (a - 1) % (d * q) := by
  let n := a - 1
  have hq := lt_of_le_of_lt (Nat.zero_le L) hL
  have hqd : q ≤ d * q := by simpa using Nat.mul_le_mul_right q hd
  have hp := lt_of_lt_of_le hq hqd
  rw [window_end a L _ ha, ← remainder_hit n L (d * q) (hL.le.trans hqd)]
  change (d ∣ (n / q + 1) ∧ q * (n / q + 1) ≤ n + L) ↔
    d * q * (n / (d * q) + 1) ≤ n + L
  constructor
  · rintro ⟨⟨k, hk⟩, hit⟩
    have lift : d * q * k = q * (n / q + 1) := by rw [hk]; ac_rfl
    have lo : n < d * q * k := by
      rw [lift]
      exact above n q hq
    apply (Nat.mul_le_mul_left (d*q) (least_multiple hp lo)).trans
    rwa [lift]
  · intro hit
    let k := n / (d * q) + 1
    have factor : q * (d * k) = d * q * k := by ac_rfl
    have lo : n < q * (d * k) := by
      rw [factor]
      exact above n (d*q) hp
    have hi : q * (d * k) ≤ n + L := by rwa [factor]
    have eq := only_index hL lo hi
    refine ⟨⟨k, eq⟩, ?_⟩
    rw [eq]
    exact hi

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.WaveSegmentCongruenceDuality
