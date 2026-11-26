module

public import Goldbach.limits.EvenToPrimeComplementRelationships
public import Operations.MUR.MURVariableWindowRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.limits.MidpointToPrimeComplementRelationships

@[expose] public section

/-- Strict sub-half odd lower-prime radius supply `{r ∈ [1, (M - 1) / 2] | 3 ≤ M - r ∧ Nat.Prime (M - r)}` (`Step253d`, excluding `M = 3, r = 1` where `M - r = 2` and `M + r = 4` even). -/
def subHalfLowerPrimeRadii (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((M - 1) / 2)).filter (fun r => 3 ≤ M - r ∧ Nat.Prime (M - r))

theorem mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime {M r : ℕ}
    (hr : r ∈ subHalfLowerPrimeRadii M) :
    2 * r < M ∧ Nat.Prime (M - r) ∧ Nat.Coprime M r ∧ Nat.Coprime (2 * M) (M + r) := by
  obtain ⟨hr_icc, hp3, hp_lo⟩ := Finset.mem_filter.mp hr
  obtain ⟨hr1, hr_hi⟩ := Finset.mem_Icc.mp hr_icc
  have hM4 : 4 ≤ M := by
    have hrM : r ≤ M := by
      by_contra hgt
      rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_ge hgt))] at hp3
      linarith
    linarith [Nat.sub_add_cancel hrM]
  have h2r_le : 2 * r ≤ M - 1 :=
    (Nat.mul_le_mul_left 2 hr_hi).trans (Nat.mul_div_le (M - 1) 2)
  have hM_sub : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
  have h2r_lt : 2 * r < M := by linarith
  have hcop_Mr : Nat.Coprime M r :=
    Operations.MUR.MURVariableWindowRules.sub_half_prime_lower_auto_coprime_zero_gcd hr1 h2r_lt hp_lo
  have hlo_odd : (M - r) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (M - r) with h0 | h1
    · exfalso
      have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_lo).mp (Nat.dvd_of_mod_eq_zero h0)
      linarith
    · exact h1
  have hhi_odd : (M + r) % 2 = 1 := by
    have hsum : M + r = (M - r) + 2 * r := by
      have hs := Nat.sub_add_cancel (by linarith : r ≤ M)
      linarith
    rw [hsum, Nat.add_mul_mod_self_left, hlo_odd]
  have hcop2 : Nat.Coprime 2 (M + r) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h2d => by
      rw [Nat.mod_eq_zero_of_dvd h2d] at hhi_odd; norm_num at hhi_odd
  have hcop_M_hi : Nat.Coprime M (M + r) :=
    (Nat.coprime_self_add_right (m := M) (n := r)).mpr hcop_Mr
  exact ⟨h2r_lt, hp_lo, hcop_Mr, hcop2.mul_left hcop_M_hi⟩

theorem subHalfLowerPrimeRadii_card_eq_upperHalf_lowerPrimes {M : ℕ} (hM : 6 ≤ M) :
    (subHalfLowerPrimeRadii M).card =
      ((Finset.Icc (M / 2 + 1) (M - 1)).filter Nat.Prime).card := by
  have hdiv2 := Nat.div_add_mod M 2
  have hsub1 : M - 1 + 1 = M := Nat.sub_add_cancel (by linarith)
  have h_bound_iff : ∀ r : ℕ, r ≤ M → (r ≤ (M - 1) / 2 ↔ M / 2 + 1 ≤ M - r) := by
    intro r hrM
    have hMr : M - r + r = M := Nat.sub_add_cancel hrM
    rcases Nat.mod_two_eq_zero_or_one M with hm0 | hm1
    · rw [hm0, add_zero] at hdiv2
      have hq3 : 3 ≤ M / 2 := by linarith
      have hq_sub : M / 2 - 1 + 1 = M / 2 := Nat.sub_add_cancel (by linarith)
      have hm1_eq : M - 1 = 1 + 2 * (M / 2 - 1) := by linarith
      have hd1 : (M - 1) / 2 = M / 2 - 1 := by
        rw [hm1_eq, Nat.add_mul_div_left 1 _ Nat.two_pos]; norm_num
      rw [hd1]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    · rw [hm1] at hdiv2
      have hm1_eq : M - 1 = 2 * (M / 2) := by linarith
      have hd1 : (M - 1) / 2 = M / 2 := by rw [hm1_eq, Nat.mul_div_right _ Nat.two_pos]
      rw [hd1]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
  refine Finset.card_bij (fun r _ => M - r) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr_icc, _, hp⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hr_hi⟩ := Finset.mem_Icc.mp hr_icc
    have hrM : r ≤ M := by
      have h2 := (Nat.mul_le_mul_left 2 hr_hi).trans (Nat.mul_div_le (M - 1) 2)
      linarith
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(h_bound_iff r hrM).mp hr_hi, ?_⟩, hp⟩
    have hMr := Nat.sub_add_cancel hrM
    linarith
  · intro r1 hr1 r2 hr2 heq
    have h1M : r1 ≤ M := by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr1).1).2
      have h2 := (Nat.mul_le_mul_left 2 h).trans (Nat.mul_div_le (M - 1) 2)
      linarith
    have h2M : r2 ≤ M := by
      have h := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr2).1).2
      have h2 := (Nat.mul_le_mul_left 2 h).trans (Nat.mul_div_le (M - 1) 2)
      linarith
    linarith [Nat.sub_add_cancel h1M, Nat.sub_add_cancel h2M]
  · intro p hp
    obtain ⟨hp_icc, hpp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Icc.mp hp_icc
    have hpM : p ≤ M := by linarith
    have hsub_inv : M - (M - p) = p := Nat.sub_sub_self hpM
    refine ⟨M - p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩, hsub_inv⟩
    · linarith [Nat.sub_add_cancel hpM]
    · apply (h_bound_iff (M - p) (Nat.sub_le M p)).mpr
      rwa [hsub_inv]
    · rw [hsub_inv]
      have hdiv_ge3 : 3 ≤ M / 2 := (Nat.le_div_iff_mul_le Nat.two_pos).mpr (by linarith)
      linarith
    · rwa [hsub_inv]

private theorem finset_card_sdiff_balance (A B : Finset ℕ) :
    A.card + (B \ A).card = B.card + (A \ B).card := by
  have hA : (A \ B).card + (A ∩ B).card = A.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : (B \ A).card + (B ∩ A).card = B.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  rw [Finset.inter_comm] at hB
  linarith

/-- **`P_n+1` Part II Version 13 (`Track A POST-S10-05` & `ESR6` — Consecutive-Prime-Anchor `K_min` Floor & Signed Witness Turnover):** -/
theorem consecutive_prime_anchor_kmin_and_esr6_turnover
    {p q t r M : ℕ} (hp3 : 3 ≤ p) (hp : Nat.Prime p)
    (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff p q)
    (_ht_pos : 0 < t) (ht_lt : p + t < q) (_hpM : p ≤ M) (_hMq : M < q) :
    ((r ≤ p + t ∧ 3 ≤ (p + t) - r ∧ Nat.Prime ((p + t) - r) ∧ Nat.Prime ((p + t) + r)) → t ≤ r) ∧
    ((Nat.Prime ((p + t) - t) ∧ Nat.Prime ((p + t) + t)) ↔ Nat.Prime (p + 2 * t)) ∧
    (let W := fun m : ℕ => (Finset.Icc 3 m).filter (fun a => Nat.Prime a ∧ Nat.Prime (2 * m - a))
     (M + 1 < q → (W (M + 1)).card + (W M \ W (M + 1)).card = (W M).card + (W (M + 1) \ W M).card) ∧
     (M + 1 = q → (W q).card + (W (q - 1) \ (W q).erase q).card =
       (W (q - 1)).card + ((W q).erase q \ W (q - 1)).card + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hr_le, _, hp_lo, _⟩
    by_contra hlt
    have hr_lt_t : r < t := Nat.lt_of_not_ge hlt
    have hsub : (p + t) - r + r = p + t := Nat.sub_add_cancel hr_le
    have h_gt_p : p < (p + t) - r := by linarith
    have h_lt_q : (p + t) - r < q := by linarith
    exact hq_next.2.2 ((p + t) - r) h_gt_p h_lt_q hp_lo
  · have h1 : (p + t) - t = p := Nat.add_sub_cancel p t
    have h2 : (p + t) + t = p + 2 * t := by ring
    rw [h1, h2]
    exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
  · dsimp only
    set W := fun m : ℕ => (Finset.Icc 3 m).filter (fun a => Nat.Prime a ∧ Nat.Prime (2 * m - a))
    refine ⟨fun _ => finset_card_sdiff_balance (W (M + 1)) (W M), fun _ => ?_⟩
    have hq3 : 3 ≤ q := le_trans hp3 (le_of_lt hq_next.2.1)
    have h2q_sub : 2 * q - q = q := by rw [two_mul, Nat.add_sub_cancel]
    have hq_mem : q ∈ W q :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, le_rfl⟩, hq_next.1, h2q_sub.symm ▸ hq_next.1⟩
    have herase_card : ((W q).erase q).card + 1 = (W q).card := Finset.card_erase_add_one hq_mem
    have hbal := finset_card_sdiff_balance ((W q).erase q) (W (q - 1))
    linarith

end
end ExactFlickerTheorem.Goldbach.limits.MidpointToPrimeComplementRelationships
