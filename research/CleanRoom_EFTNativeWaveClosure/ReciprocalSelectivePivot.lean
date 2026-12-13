module

public import ReciprocalLeastPairBalance

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_remainder_eq)

/-- Pay the chosen source band jointly and keep the two original
reciprocal reads outside the band, all on the original source set. -/
theorem selective_pivot_balance {S : Finset ℕ} {N q r : ℕ}
    (hq : q ∈ S) (hr : r ∈ S.erase q) (hpos : ∀ p ∈ S, 1 ≤ p)
    (hlo : N * N < ∏ p ∈ S, p) (hhi : (∏ p ∈ S, p) < (N + 1) * (N + 1))
    (chosen : ℕ → Bool) (w : ℕ → ℚ) :
    let T := (S.erase q).erase r
    let J := ∑ t ∈ T.powerset, (((-1 : ℚ) ^ t.card - (-1 : ℚ) ^ (T \ t).card) *
      (if (∏ p ∈ t, p) ≤ N ∧ N < q * (∏ p ∈ t, p) then 1 else 0))
    (∑ p ∈ S, w p *
      (fullShadowLow (S.erase p) (N / p) + shortReciprocalRead (S.erase p) (N / p))) =
      -(∑ p ∈ S.filter (fun p => chosen p), w p) * J +
      ∑ p ∈ S.filter (fun p => ¬ chosen p), w p *
        (fullShadowLow (S.erase p) (N / p) + shortReciprocalRead (S.erase p) (N / p)) := by
  dsimp only
  rw [← Finset.sum_filter_add_sum_filter_not (s := S) (p := fun p => chosen p)]
  congr 1
  have hf := least_pair_shadow_fold hq (hpos q hq) hr hlo hhi
  dsimp only at hf
  rw [← hf, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpS := (Finset.mem_filter.mp hp).1
  have hS' : (S.erase p).Nonempty := by
    by_cases eq : q = p
    · exact ⟨r, eq ▸ hr⟩
    · exact ⟨q, Finset.mem_erase.mpr ⟨eq, hq⟩⟩
  have hfactor : p * (∏ a ∈ S.erase p, a) = ∏ a ∈ S, a :=
    Finset.mul_prod_erase S id hpS
  have hrow := paired_frontier_eq_full_shadow hpS (hpos p hpS) hS' hlo hhi
  rw [paired_read_eq_neg_short_reads hS' (hpos p hpS) (hfactor ▸ hlo) (hfactor ▸ hhi)] at hrow
  rw [← hrow]
  ring

/-- The ordinary credit's exact missing logarithmic marks. This
holds for arbitrary additive weights on the short quotient. -/
theorem selective_pivot_weight {S : Finset ℕ} (B : ℕ) (w : ℕ → ℚ) :
    (∑ p ∈ S.filter (fun p => B < p), w p) =
      (∑ p ∈ S, w p) - (∑ p ∈ S.filter (fun p => p ≤ B), w p) := by
  have h := Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ B) w
  simp only [not_le] at h
  linarith

/-- A singleton marked divisor has nonnegative combined weight at
every cofactor depth, including its zero on a prime cofactor. -/
theorem selective_prime_mark_nonneg {w : ℚ} (hw : 0 ≤ w) (depth : ℕ) :
    0 ≤ w * (1 + (-1 : ℚ) ^ depth) := by
  apply mul_nonneg hw
  have h := neg_abs_le ((-1 : ℚ) ^ depth)
  rw [abs_pow] at h
  norm_num at h
  linarith

/-- Odd source spacing separates the exact quotient intervals of a
single contained frame, before any exceptional-set transfer. -/
theorem separated_prime_quotient_windows {N L H p q : ℕ}
    (hL : N * N ≤ L) (hH : H ≤ 2 * N) (hp : 0 < p) (hpN : p ≤ N)
    (hgap : p + 2 ≤ q) :
    (L + H) / q ≤ L / p := by
  have hq : 0 < q := (Nat.zero_lt_succ _).trans_le hgap
  have hprod : H * p ≤ L * 2 := by
    calc
      H * p ≤ (2 * N) * N := Nat.mul_le_mul hH hpN
      _ = (N * N) * 2 := by ring
      _ ≤ L * 2 := Nat.mul_le_mul_right 2 hL
  apply (Nat.le_div_iff_mul_le hp).mpr
  have hqdiv : ((L + H) / q) * q ≤ L + H := Nat.div_mul_le_self _ _
  have h := Nat.mul_le_mul_right p hqdiv
  have hnext : (L + H) * p ≤ L * q := calc
    _ = L * p + H * p := Nat.add_mul _ _ _
    _ ≤ L * p + L * 2 := Nat.add_le_add_left hprod _
    _ = L * (p + 2) := by ring
    _ ≤ L * q := Nat.mul_le_mul_left L hgap
  have hcut := h.trans hnext
  rw [mul_right_comm] at hcut
  exact Nat.le_of_mul_le_mul_right hcut hq

/-- Mark one source and recover a proper triprime from two distinct
prime quotient labels meeting the exact lower and upper square cuts. -/
theorem quotient_triprime_flicker_pair {N W t slot q r p x : ℕ}
    (hw : x = W * t + slot) (hx : x = (q * p) * r)
    (hp : p ≤ N) (hr : r ≤ N)
    (hlo : N * N < x) (hhi : x < (N + 1) * (N + 1)) :
    N < q * p ∧ N < q * r ∧
      bPulse (q * p) (W * t) slot = 1 ∧ x / (q * p) = r ∧ x % (q * p) = 0 := by
  have hqp : N < q * p := (square_shell_cofactor_gate (hx ▸ hlo) (hx ▸ hhi)).mp hr
  have hx' : x = (q * r) * p := hx.trans (by ring)
  have hqr : N < q * r := (square_shell_cofactor_gate (hx' ▸ hlo) (hx' ▸ hhi)).mp hp
  obtain ⟨hs, hu, hm, _⟩ :=
    reciprocal_crossing_flicker hw hx ((Nat.zero_le _).trans_lt hlo) hqp hhi
  exact ⟨hqp, hqr, hs, hu, hm⟩

/-- The first-axis product of the second and third labels stays within
the square cut on a quintet. Its next mask uses the same physical slot. -/
theorem selective_quintet_ordered_lift {N W t slot q r s u v a x : ℕ}
    (hq : 1 ≤ q) (hrs : 0 < r * s) (hsu : s ≤ u) (hrv : r ≤ v) (ha : 0 < a)
    (hw : x = W * t + slot) (hx : x = (q * (r * s)) * (u * v))
    (hlo : N * N < x) (hhi : x < (N + 1) * (N + 1)) :
    let P := r * s
    q * P ^ 2 ≤ x ∧ P ≤ N ∧
      bPulse (q * P) (W * t) slot = 1 ∧ x / (q * P) = u * v ∧
      x % (q * P * a) = q * P * ((u * v) % a) := by
  dsimp only
  have huv : r * s ≤ u * v := by
    rw [mul_comm u v]
    exact Nat.mul_le_mul hrv hsu
  have hsq : q * (r * s) ^ 2 ≤ x := by
    rw [hx, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul_left _ huv
  have hpN : r * s ≤ N := by
    by_contra! hp
    have hpower := Nat.pow_le_pow_left (Nat.succ_le_of_lt hp) 2
    rw [pow_two, pow_two] at hpower
    exact (not_le_of_gt hhi) (hpower.trans
      ((Nat.le_mul_of_pos_left _ hq).trans (by simpa only [pow_two] using hsq)))
  have hm : 0 < q * (r * s) := Nat.mul_pos hq hrs
  have hx0 : 1 ≤ x := (Nat.zero_le _).trans_lt hlo
  have hdiv : q * (r * s) ∣ x := ⟨u * v, hx⟩
  have he : x / (q * (r * s)) = u * v := by rw [hx, Nat.mul_div_cancel_left _ hm]
  have hrem : x % (q * (r * s)) = 0 := Nat.mod_eq_zero_of_dvd hdiv
  refine ⟨hsq, hpN, (bPulse_eq_one_iff_dvd hm (hw ▸ hx0)).mpr (hw ▸ hdiv), he, ?_⟩
  simpa only [hrem, he, zero_add, mul_comm a (q * (r * s))] using
    lifted_remainder_eq x (q * (r * s)) a hm ha

theorem ordered_quintet_box_reserve {a b : ℚ} (ha : a ≤ 19 / 50) (hclip : a + 2 * b ≤ 2) :
    (19 : ℚ) / 2000 ≤ 499 / 500 - 3 * b / 4 - a - 1 / 1000 := by
  linarith

/-- Of the two balanced arms, the smaller arm keeps all its labels on
the first axis, while the outer modulus still reads the original slot. -/
theorem selective_balanced_pair_axis {N W t slot q A B b x : ℕ}
    (hq : 0 < q) (hA : 0 < A) (hB : 0 < B) (hb : 0 < b)
    (hAN : A ≤ N) (hBN : B ≤ N) (hw : x = W * t + slot)
    (hx : x = (q * A) * B) (hlo : N * N < x) (hhi : x < (N + 1) * (N + 1)) :
    let P := min A B
    let C := max A B
    q * P ^ 2 ≤ x ∧ N < q * P ∧
      bPulse (q * P) (W * t) slot = 1 ∧ x / (q * P) = C ∧
      x % (b * (q * P)) = (q * P) * (C % b) := by
  dsimp only
  have hprod : x = (q * min A B) * max A B := by
    rcases le_total A B with h | h
    · simpa only [min_eq_left h, max_eq_right h] using hx
    · rw [min_eq_right h, max_eq_left h, hx]
      ring
  have hpulse : N < q * min A B :=
    (square_shell_cofactor_gate (hprod ▸ hlo) (hprod ▸ hhi)).mp (max_le hAN hBN)
  have hmod : 0 < q * min A B := Nat.mul_pos hq (lt_min hA hB)
  obtain ⟨hp, hc, hr, _⟩ :=
    reciprocal_crossing_flicker hw hprod ((Nat.zero_le _).trans_lt hlo) hpulse hhi
  have hsq : q * (min A B) ^ 2 ≤ x := by
    rw [hprod, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul_left _ ((min_le_left A B).trans (le_max_left A B))
  refine ⟨hsq, hpulse, hp, hc, ?_⟩
  simpa only [hr, hc, zero_add] using lifted_remainder_eq x (q * min A B) b hmod hb

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
