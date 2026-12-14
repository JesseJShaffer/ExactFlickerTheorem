module

public import HighPivotShortReciprocal
public import ReciprocalDepthMoment

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open PrimePulseGenerator.PrimePulseGeneratorSource (bPulse bPulse_eq_one_iff_dvd)

/-- Toggle one contributor in the reciprocal read. Each surviving face has
the distinguished contributor on its cofactor side. -/
theorem short_reciprocal_source_crossing {A : Finset ℕ} {B r : ℕ}
    (hr : r ∈ A) (hr1 : 1 ≤ r) :
    shortReciprocalRead A B =
      ∑ t ∈ (A.erase r).powerset,
        -((-1 : ℚ) ^ ((A.erase r) \ t).card) *
          (if (∏ p ∈ t, p) ≤ B ∧ B < r * (∏ p ∈ t, p) then 1 else 0) := by
  rw [short_reciprocal_read_sign, reciprocal_short_collar hr hr1]
  unfold shadowDivisorWeight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hcard : ((A.erase r) \ t).card + t.card + 1 = A.card := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp ht),
      Finset.card_erase_of_mem hr, Nat.sub_add_cancel]
    exact Finset.one_le_card.mpr ⟨r, hr⟩
  have hsquare : (-1 : ℚ) ^ t.card * (-1 : ℚ) ^ t.card = 1 := by
    rw [← mul_pow]
    norm_num
  have hsign : (-1 : ℚ) ^ A.card * (-1 : ℚ) ^ t.card =
      -((-1 : ℚ) ^ ((A.erase r) \ t).card) := by
    rw [← hcard, pow_succ, pow_add]
    calc
      _ = -((-1 : ℚ) ^ ((A.erase r) \ t).card) *
            ((-1 : ℚ) ^ t.card * (-1 : ℚ) ^ t.card) := by ring
      _ = _ := by rw [hsquare, mul_one]
  rw [← mul_assoc, hsign]

theorem reciprocal_source_crossing_mul_iff {N q d r : ℕ} (hq : 0 < q) :
    d ≤ N / q ∧ N / q < r * d ↔ q * d ≤ N ∧ N < (q * d) * r := by
  rw [Nat.le_div_iff_mul_le hq, Nat.div_lt_iff_lt_mul hq]
  simp only [mul_comm d q, show r * d * q = q * d * r by ring]

/-- Every prime of a surviving cofactor clears the local head given by the
actual marked divisor. The prime comparisons use the original floor. -/
theorem reciprocal_crossing_local_head {N m r p : ℕ}
    (hm : 0 < m) (hcross : N < m * r) (hleast : r ≤ p) : N / m < p := by
  apply (Nat.div_lt_iff_lt_mul hm).mpr
  rw [mul_comm p m]
  exact hcross.trans_le (Nat.mul_le_mul_left m hleast)

/-- A product above the short cutoff with a cofactor of the specified rank
forces an integer lower wall on its marked short divisor. -/
theorem reciprocal_crossing_power_wall {N m r u U k : ℕ}
    (hk : 0 < k) (hcross : N < m * r) (hdepth : r ^ k ≤ u) (hcap : m * u ≤ U) :
    N ^ k < m ^ (k - 1) * U := by
  refine (Nat.pow_lt_pow_left hcross (Nat.ne_of_gt hk)).trans_le ?_
  calc
    (m * r) ^ k = m ^ (k - 1) * (m * r ^ k) := by
      rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hk)]
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left m hdepth).trans hcap)

theorem reciprocal_crossing_rank_wall {P : Finset ℕ} {N m r U k : ℕ}
    (hk : 0 < k) (hr : 1 ≤ r) (hcross : N < m * r) (hcount : k ≤ P.card)
    (hleast : ∀ p ∈ P, r ≤ p) (hcap : m * (∏ p ∈ P, p) ≤ U) :
    N ^ k < m ^ (k - 1) * U := by
  have hconst : r ^ P.card ≤ ∏ p ∈ P, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod hleast
  exact reciprocal_crossing_power_wall hk hcross
    ((Nat.pow_le_pow_right hr hcount).trans hconst) hcap

/-- Read the transferred source and its reciprocal on the same physical
slot. The open square ceiling makes the new reciprocal short. -/
theorem reciprocal_crossing_flicker {W t s N x m r v : ℕ}
    (hw : x = W * t + s) (hx : x = (m * r) * v) (hlo : 0 < x)
    (hcross : N < m * r) (hhi : x < (N + 1) * (N + 1)) :
    bPulse (m * r) (W * t) s = 1 ∧ x / (m * r) = v ∧ x % (m * r) = 0 ∧ v ≤ N := by
  have hp : 0 < m * r := (Nat.zero_le N).trans_lt hcross
  have hd : m * r ∣ x := ⟨v, hx⟩
  have hwpos : 1 ≤ W * t + s := hw ▸ hlo
  refine ⟨(bPulse_eq_one_iff_dvd hp hwpos).mpr (hw ▸ hd), ?_,
    Nat.mod_eq_zero_of_dvd hd, ?_⟩
  · rw [hx, Nat.mul_div_cancel_left _ hp]
  · by_contra! hv
    have hc : (N + 1) * (N + 1) ≤ x := hx ▸ Nat.mul_le_mul hcross hv
    exact (not_le_of_gt hhi) hc

/-- A surviving singleton reciprocal can only accompany the pivot alone.
Every other short label would be at least the singleton above the cutoff. -/
theorem reciprocal_crossing_singleton_short {A t : Finset ℕ} {q N r x : ℕ}
    (ht : t ⊆ A) (hmin : ∀ p ∈ A, r ≤ p) (hpos : 0 < q)
    (hm : q * (∏ p ∈ t, p) ≤ N) (hx : x = (q * (∏ p ∈ t, p)) * r)
    (hlo : N * N < x) : t = ∅ := by
  have hr : N < r := by
    by_contra! hn
    exact (not_le_of_gt hlo) (hx ▸ Nat.mul_le_mul hm hn)
  refine Finset.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  have hprod : 0 < ∏ z ∈ t, z := Finset.prod_pos fun z hz =>
    (Nat.zero_le N).trans_lt (hr.trans_le (hmin z (ht hz)))
  have hp_le : p ≤ ∏ z ∈ t, z := Nat.le_of_dvd hprod (Finset.dvd_prod_of_mem id hp)
  have ht_le : (∏ z ∈ t, z) ≤ N :=
    (Nat.le_mul_of_pos_left _ hpos).trans hm
  exact (not_le_of_gt (hr.trans_le (hmin p (ht hp)))) (hp_le.trans ht_le)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
