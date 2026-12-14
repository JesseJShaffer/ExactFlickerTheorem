module

public import LimitsAndBounds.PrimeGaps.QuotientRayJointBlockFloor
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.TargetedWaveSegmentGeometry

@[expose] public section

/-!
# Targeted Wave-Segment Geometry, Masked-`U_6` Rank-8 Boundary Repair, and
# Cubic-Threshold Pure-Semiprime Species Collapse

Promotes the Saito v24 universal wave-segment geometry theorems, the exact rank-8
masked-`U_6` numerator boundary (`+35`) and `-35` repair, and the Saito v25 W3
cubic-threshold (`(N + 1)^2 ≤ (L + 1)^3`) pure-semiprime collapse into Stage 6.
-/

/-! ## Section 1: Universal Wave-Segment Geometry (Saito v24) -/

/-- Every open square shell `(N^2, (N + 1)^2]` contains a complete `W`-aligned wave
`[k * W, (k + 1) * W)` whenever `1 ≤ W ≤ N`. -/
theorem exists_complete_aligned_wave_in_shell (N W : ℕ) (pos : 1 ≤ W) (bound : W ≤ N) :
    ∃ k, N^2 < k*W ∧ (k+1)*W ≤ (N+1)^2 := by
  let t := N^2 / W
  have hdiv : t*W + N^2%W = N^2 := by rw [Nat.mul_comm t W]; exact Nat.div_add_mod (N^2) W
  have rem : N^2%W < W := Nat.mod_lt _ pos
  refine ⟨t+1, ?_, ?_⟩
  · calc N^2 = t*W + N^2%W := hdiv.symm
      _ < t*W + W := Nat.add_lt_add_left rem _
      _ = (t+1)*W := by rw [Nat.add_mul, Nat.one_mul]
  · have hfloor : t*W ≤ N^2 := Nat.div_mul_le_self _ _
    calc (t+1+1)*W = t*W + W + W := by simp only [Nat.add_mul, Nat.one_mul]
      _ ≤ N^2 + N + N := Nat.add_le_add (Nat.add_le_add hfloor bound) bound
      _ ≤ N^2 + N + N + 1 := Nat.le_succ _
      _ = (N+1)^2 := by
        simp only [pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_assoc]

private theorem no_ordered_second_hit {a L q x y : ℕ}
    (ax : a ≤ x) (yt : y < a+L) (large : L < q) (qx : q ∣ x) (qy : q ∣ y)
    (xy : x ≤ y) : x=y := by
  by_contra h
  have gap : 0 < y-x := Nat.sub_pos_of_lt (lt_of_le_of_ne xy h)
  have lower : q ≤ y-x := Nat.le_of_dvd gap (Nat.dvd_sub qy qx)
  have width : x+(y-x)=y := by rw [Nat.add_comm, Nat.sub_add_cancel xy]
  have lower' := Nat.add_le_add_left lower x
  have upper : y < x+q := lt_of_lt_of_le yt (Nat.add_le_add ax (Nat.le_of_lt large))
  rw [width] at lower'
  exact (Nat.not_le_of_gt upper) lower'

/-- Any divisor `q > L` hits a segment `[a, a + L)` at most once. -/
theorem single_hit_tail_at_most_one (a L q x y : ℕ)
    (ax : a ≤ x) (xt : x < a+L) (ay : a ≤ y) (yt : y < a+L)
    (large : L < q) (qx : q ∣ x) (qy : q ∣ y) : x=y := by
  rcases le_total x y with h|h
  · exact no_ordered_second_hit ax yt large qx qy h
  · exact (no_ordered_second_hit ay xt large qy qx h).symm

/-- Bilateral anchor-halo coprime immunity: if `p ∣ C` and `gcd(t, C) = 1`, then
`p` divides neither `C + t` nor `C - t` (when `t ≤ C`). -/
theorem anchor_halo_coprime_immunity (C t p : ℕ) (hp : p.Prime) (hC : p ∣ C)
    (cop : Nat.Coprime t C) : ¬ p ∣ C+t ∧ (t ≤ C → ¬ p ∣ C-t) := by
  have no : ¬ p ∣ t := fun hd => hp.not_dvd_one (cop ▸ Nat.dvd_gcd hd hC)
  constructor
  · intro hit
    have hsub : p ∣ C + t - C := Nat.dvd_sub hit hC
    rw [Nat.add_sub_cancel_left] at hsub
    exact no hsub
  · intro le hit
    apply no
    rw [← Nat.sub_sub_self le]
    exact Nat.dvd_sub hC hit

/-- Multi-survivor pigeonhole lower bound on a wave segment `U` after deleting hits `C_hit`. -/
theorem wave_segment_multi_survivor_pigeonhole (U C_hit : Finset ℕ) (D m : ℕ)
    (supply : D+m ≤ U.card) (debit : C_hit.card ≤ D) : m ≤ (U \ C_hit).card := by
  have coverage : U.card ≤ (U \ C_hit).card + C_hit.card := Finset.card_le_card_sdiff_add_card
  exact Nat.le_of_add_le_add_right (calc
    m+D = D+m := Nat.add_comm _ _
    _ ≤ U.card := supply
    _ ≤ (U \ C_hit).card + C_hit.card := coverage
    _ ≤ (U \ C_hit).card + D := Nat.add_le_add_left debit _)

/-! ## Section 2: Exact Rank-8 Masked-`U_6` Boundary & `-35` Repair -/

/-- Exact rank-8 value of the triangular `U_6` numerator: `u6RankNumeratorZ 8 = 35`. -/
theorem u6_rank8_eq_35 : QuotientRayJointBlockFloor.u6RankNumeratorZ 8 = 35 := rfl

/-- Exact rank-`≤ 8` lookup table for `u6RankNumeratorZ`: `(21, 0, 0, 0, 0, 1, 0, 0, 35)`. -/
theorem u6RankNumeratorZ_eq_of_le_eight (r : ℕ) (hr : r ≤ 8) :
    QuotientRayJointBlockFloor.u6RankNumeratorZ r =
      if r = 0 then (21 : ℤ) else if r = 5 then 1 else if r = 8 then 35 else 0 := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact u6_rank8_eq_35
  · rw [QuotientRayJointBlockFloor.u6RankNumeratorZ_eq_of_le_seven r (Nat.le_of_lt_succ hlt),
      ite_eq_right (Nat.ne_of_lt hlt)]

/-- Exact rank-`≤ 8` slot decomposition of summed `u6RankNumeratorZ` into rank-0, rank-5,
and rank-8 multiplicities (`21 * B_0 + B_5 + 35 * B_8`). -/
theorem u6_rank8_slot_decomposition (S : Finset ℕ) (rank : ℕ → ℕ)
    (hrank : ∀ k ∈ S, rank k ≤ 8) :
    (∑ k ∈ S, QuotientRayJointBlockFloor.u6RankNumeratorZ (rank k)) =
      21 * ((S.filter (fun k => rank k = 0)).card : ℤ) +
        ((S.filter (fun k => rank k = 5)).card : ℤ) +
        35 * ((S.filter (fun k => rank k = 8)).card : ℤ) := by
  have hsum :
      (∑ k ∈ S, QuotientRayJointBlockFloor.u6RankNumeratorZ (rank k)) =
        ∑ k ∈ S, ((if rank k = 0 then (21 : ℤ) else 0) +
          (if rank k = 5 then (1 : ℤ) else 0) + (if rank k = 8 then (35 : ℤ) else 0)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [u6RankNumeratorZ_eq_of_le_eight (rank k) (hrank k hk)]
    by_cases h0 : rank k = 0
    · simp [h0]
    · by_cases h5 : rank k = 5
      · simp [h5]
      · by_cases h8 : rank k = 8
        · simp [h8]
        · simp [h0, h5, h8]
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite, Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const]
  ring

/-- Subtracting the exact `35 * B_8` rank-8 charge restores exact per-source recovery `K`. -/
theorem masked_u6_rank9_repair (K B_5 B_8 : ℕ) (hB : B_5 < 21) :
    (21 * K + B_5 + 35 * B_8 - 35 * B_8) / 21 = K := by
  rw [Nat.add_sub_cancel]
  exact QuotientRayJointBlockFloor.masked_u6_exact_recovery K B_5 hB

/-- Single rank-8 slot overcharge counterexample: `(21 * 0 + 35) / 21 = 1 ≠ 0`. -/
theorem u6_rank8_single_source_overcharge_counterexample :
    (21 * 0 + 35) / 21 = 1 ∧ (21 * 0 + 35) / 21 ≠ 0 := by
  have h1 : (21 * 0 + 35) / 21 = 1 := by
    rw [show 21 * 0 + 35 = 21 * 1 + 14 by norm_num, Nat.mul_add_div (by norm_num : 0 < 21),
      Nat.div_eq_of_lt (by norm_num : 14 < 21), Nat.add_zero]
  exact ⟨h1, by rw [h1]; exact Nat.one_ne_zero⟩

/-! ## Section 3: Cubic-Threshold Pure-Semiprime Species Collapse (Saito v25 W3) -/

/-- No integer in the open Legendre shell `(N^2, (N + 1)^2)` is a perfect square. -/
theorem open_square_shell_no_perfect_square (N m : ℕ)
    (hlo : N^2 < m) (hhi : m < (N + 1)^2) : ∀ s : ℕ, m ≠ s^2 := by
  intro s hEq; subst hEq
  rcases le_or_gt s N with hle | hgt
  · exact Nat.not_le_of_gt hlo (Nat.pow_le_pow_left hle 2)
  · exact Nat.not_le_of_gt hhi (Nat.pow_le_pow_left (Nat.succ_le_of_lt hgt) 2)

/-- Above the cubic threshold `(N + 1)^2 ≤ (L + 1)^3`, every composite in `(N^2, (N + 1)^2)`
with `L < m.minFac` is a pure semiprime `m = m.minFac * r` with `m.minFac ≤ N < r` and `r.Prime`. -/
theorem cubic_threshold_composite_is_pure_semiprime (N L m : ℕ)
    (hlo : N^2 < m) (hhi : m < (N + 1)^2) (hcub : (N + 1)^2 ≤ (L + 1)^3)
    (hcomp : ¬ m.Prime) (hmin : L < m.minFac) :
    ∃ r : ℕ, m = m.minFac * r ∧ m.minFac ≤ N ∧ N < r ∧ r.Prime := by
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero fun h0 => by
    subst h0; rw [show (0 : ℕ)^2 = 0 by norm_num] at hlo
    rw [show (0 + 1 : ℕ)^2 = 1 by norm_num] at hhi
    exact Nat.not_lt_of_ge (Nat.le_of_lt_succ hhi) hlo
  set p := m.minFac
  have hp_sq : p^2 ≤ m := Nat.minFac_sq_le_self (lt_of_le_of_lt (Nat.zero_le _) hlo) hcomp
  have hp_le_N : p ≤ N := by
    by_contra hgt
    exact Nat.not_le_of_gt (lt_of_le_of_lt hp_sq hhi)
      (Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)) 2)
  let r := m / p
  have hr_eq : m = p * r := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hN_lt_r : N < r := by
    by_contra hle
    have hmul : m ≤ N^2 := by
      rw [hr_eq, pow_two]; exact Nat.mul_le_mul hp_le_N (Nat.le_of_not_lt hle)
    exact Nat.not_le_of_gt hlo hmul
  have hr_prime : r.Prime := by
    by_contra hrnp
    have hr1_lt : 1 < r := lt_of_le_of_lt hN1 hN_lt_r
    set q := r.minFac
    have hq_pr : q.Prime := Nat.minFac_prime (Nat.ne_of_gt hr1_lt)
    have hq_dvd_m : q ∣ m := dvd_trans (Nat.minFac_dvd r) ⟨p, hr_eq.trans (Nat.mul_comm p r)⟩
    have hq_sq : q^2 ≤ r := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hr1_lt) hrnp
    have hL1_le_p : L + 1 ≤ p := Nat.succ_le_of_lt hmin
    have hL1_le_q : L + 1 ≤ q := hL1_le_p.trans (Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd_m)
    have hcube : (L + 1)^3 ≤ m := by
      calc (L + 1)^3 = (L + 1) * (L + 1)^2 := by ring
        _ ≤ p * q^2 := Nat.mul_le_mul hL1_le_p (Nat.pow_le_pow_left hL1_le_q 2)
        _ ≤ p * r := Nat.mul_le_mul_left p hq_sq
        _ = m := hr_eq.symm
    exact Nat.not_le_of_gt (lt_of_lt_of_le hhi hcub) hcube
  exact ⟨r, hr_eq, hp_le_N, hN_lt_r, hr_prime⟩

private theorem card_filter_partition (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (S.filter P).card + (S.filter (fun n => ¬ P n)).card = S.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; by_cases hx : P x <;> simp [hx]

/-- Exact cubic-threshold prime recovery and single-owner semiprime injectivity on
`[a, a + L) ⊆ (N^2, (N + 1)^2)` with `(N + 1)^2 ≤ (L + 1)^3`. -/
theorem cubic_threshold_single_owner_exact_prime_recovery (a L N : ℕ)
    (hlo : N^2 < a) (hhi : a + L ≤ (N + 1)^2) (hcub : (N + 1)^2 ≤ (L + 1)^3) :
    let U := (Finset.Ico a (a + L)).filter (fun m => m < m.minFac^2 ∨ L < m.minFac)
    let C_hit := U.filter (fun m => ¬ m.Prime)
    U.card - C_hit.card = ((Finset.Ico a (a + L)).filter Nat.Prime).card ∧
      (∀ m ∈ C_hit, m.minFac ∈ Finset.Ioc L N ∧ (m / m.minFac).Prime ∧ N < m / m.minFac) ∧
      Set.InjOn Nat.minFac (C_hit : Set ℕ) := by
  dsimp only
  set U := (Finset.Ico a (a + L)).filter (fun m => m < m.minFac^2 ∨ L < m.minFac)
  set C_hit := U.filter (fun m => ¬ m.Prime)
  have hpr_eq : U.filter Nat.Prime = (Finset.Ico a (a + L)).filter Nat.Prime := by
    ext m; constructor
    · intro hm; obtain ⟨hmU, hmp⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmU).1, hmp⟩
    · intro hm; obtain ⟨hmI, hmp⟩ := Finset.mem_filter.mp hm
      have hsq_lt : m < m.minFac^2 := by
        rw [hmp.minFac_eq, pow_two]
        calc m = m * 1 := (Nat.mul_one m).symm
          _ < m * m := Nat.mul_lt_mul_of_pos_left hmp.one_lt hmp.pos
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmI, Or.inl hsq_lt⟩, hmp⟩
  have hcard : U.card - C_hit.card = ((Finset.Ico a (a + L)).filter Nat.Prime).card := by
    have hpart : (U.filter Nat.Prime).card + C_hit.card = U.card := card_filter_partition U Nat.Prime
    rw [← hpart, Nat.add_sub_cancel, hpr_eq]
  have hsemiprime :
      ∀ m ∈ C_hit, m.minFac ∈ Finset.Ioc L N ∧ (m / m.minFac).Prime ∧ N < m / m.minFac := by
    intro m hm
    obtain ⟨hmU, hmnp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmI, hmcond⟩ := Finset.mem_filter.mp hmU
    obtain ⟨ha_le, hm_lt⟩ := Finset.mem_Ico.mp hmI
    have hm_lo : N^2 < m := lt_of_lt_of_le hlo ha_le
    have hm_hi : m < (N + 1)^2 := lt_of_lt_of_le hm_lt hhi
    have hsq : m.minFac^2 ≤ m := Nat.minFac_sq_le_self (lt_of_le_of_lt (Nat.zero_le _) hm_lo) hmnp
    have hmin : L < m.minFac := hmcond.resolve_left (Nat.not_lt_of_ge hsq)
    obtain ⟨r, hr_eq, hp_le_N, hN_lt_r, hr_prime⟩ :=
      cubic_threshold_composite_is_pure_semiprime N L m hm_lo hm_hi hcub hmnp hmin
    have hr_div : m / m.minFac = r := by
      calc m / m.minFac = (m.minFac * r) / m.minFac := congrArg (· / m.minFac) hr_eq
        _ = r := Nat.mul_div_right r (lt_of_le_of_lt (Nat.zero_le L) hmin)
    exact ⟨Finset.mem_Ioc.mpr ⟨hmin, hp_le_N⟩, hr_div.symm ▸ hr_prime, hr_div.symm ▸ hN_lt_r⟩
  refine ⟨hcard, hsemiprime, ?_⟩
  intro x hx y hy hEq
  have hxC : x ∈ C_hit := Finset.mem_coe.mp hx
  have hyC : y ∈ C_hit := Finset.mem_coe.mp hy
  obtain ⟨ax, xt⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hxC).1).1
  obtain ⟨ay, yt⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hyC).1).1
  exact single_hit_tail_at_most_one a L x.minFac x y ax xt ay yt
    (Finset.mem_Ioc.mp (hsemiprime x hxC).1).1
    (Nat.minFac_dvd x) (by rw [hEq]; exact Nat.minFac_dvd y)

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.TargetedWaveSegmentGeometry
