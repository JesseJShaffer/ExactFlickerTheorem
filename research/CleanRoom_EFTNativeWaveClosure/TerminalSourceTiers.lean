module

public import StaticPowerWave

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- The short labels alone can extinguish the prefix. The radical of
the entire row may be arbitrarily larger than the cutoff. -/
theorem clipped_radical_zero {S : Finset ℕ} {A : ℕ} (hp : ∀ p ∈ S, 0 < p)
    (hne : (S.filter (fun p => p ≤ A)).Nonempty)
    (hs : (∏ p ∈ S.filter (fun p => p ≤ A), p) ≤ A) :
    fullShadowLow S A = 0 := by
  rw [tier_shadow_restrict hp,fullShadowLow,← shadow_constant_zero hne 1]
  refine Finset.sum_congr rfl fun t ht => ?_
  have he := (Finset.prod_le_prod_of_subset_of_one_le (f := fun p : ℕ => p)
    (Finset.mem_powerset.mp ht) (fun p h _ => hp p (Finset.mem_filter.mp h).1)).trans hs
  simp [he]

theorem shared_mark_zero {K u c A C : ℕ} (hk : 0 < K) (hc : c ∈ singlePrimeMarks K u C)
    (ha : A ≤ C) (hb : ∀ p ∈ K.primeFactors, A < p)
    (hne : ((K*u).primeFactors.filter (fun p => p ≤ A)).Nonempty)
    (hs : (∏ p ∈ (K*u).primeFactors.filter (fun p => p ≤ A), p) ≤ A) :
    markedLow (u/c) A 0 = 0 ∧ markedHigh (u/c) A 0 = 0 := by
  have hpos (p : ℕ) (hp : p ∈ (K*u).primeFactors) := (Nat.mem_primeFactors.mp hp).1.pos
  obtain ⟨hl,hh⟩ := marked_shared_read hk hc ha hb (Nat.zero_le _)
  have hz : vaughanLow (K*u) A = 0 := clipped_radical_zero hpos hne hs
  have hzero : vaughanLow (K*u) 0 = 0 := by
    unfold vaughanLow shadowDivisorWeight
    refine Finset.sum_eq_zero fun t ht => ?_
    have h : 0 < ∏ p ∈ t, p :=
      Finset.prod_pos fun p h => hpos _ (Finset.mem_powerset.mp ht h)
    simp [h.ne']
  have huc : u ≠ c := by
    obtain ⟨p,hp⟩ := hne
    obtain ⟨hm,hpa⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm',hC,_⟩ := Finset.mem_filter.mp hc
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hm
    obtain ⟨hc',_,_⟩ := Nat.mem_primeFactors.mp hm'
    intro he
    rw [he] at hd
    rcases hp'.dvd_mul.mp hd with h|h
    · exact (hb _ (Nat.mem_primeFactors.mpr ⟨hp',h,hk.ne'⟩)).not_ge hpa
    · rw [(Nat.prime_dvd_prime_iff_eq hp' hc').mp h] at hpa
      exact hC.not_ge (hpa.trans ha)
  simp [hl,hh,hz,hzero,huc]

/-- Exact inversion uses the first omitted product A+1. It works at
every tier, including a non-squarefree physical address. -/
theorem tier_cut_reverse {S : Finset ℕ} (hn : S.Nonempty) (hp : ∀ p ∈ S, 0 < p)
    (A : ℕ) :
    fullShadowLow S A = -((-1 : ℚ)^S.card * fullShadowLow S ((∏ p ∈ S, p)/(A+1))) := by
  rw [full_shadow_low_neg_high hn,shadow_divisor_reverse]
  congr 2
  refine Finset.sum_congr rfl fun t ht => ?_
  have h := Finset.mem_powerset.mp ht
  have he : A < (∏ p ∈ S \ t, p) ↔ (∏ p ∈ t, p) ≤ (∏ p ∈ S, p)/(A+1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm _ (A+1)]
    conv_rhs => rhs; rw [← Finset.prod_sdiff h]
    exact (mul_le_mul_iff_left₀ (Finset.prod_pos fun p he => hp p (h he))).symm
  simp only [he]

/-- Split at any chosen source c, retaining the complete source sets. -/
theorem tier_cut_pivot {S : Finset ℕ} {c : ℕ} (hc : c ∈ S) (h : 0 < c) (A : ℕ) :
    fullShadowLow S A = fullShadowLow (S.erase c) A - fullShadowLow (S.erase c) (A/c) := by
  rw [fullShadowLow,shadow_divisor_weight_pivot hc,fullShadowLow,fullShadowLow]
  unfold shadowDivisorWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_sub,Nat.le_div_iff_mul_le h,mul_comm c]

/-- A shared upper square caps both reciprocal reads by the same A/c.
The shorter cutoff still retains all repeated-depth cases. -/
theorem tier_two_reciprocals {S : Finset ℕ} {c N : ℕ} (hc : c ∈ S)
    (hp : ∀ p ∈ S, 0 < p) (hn : (S.erase c).Nonempty)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    let H := S.erase c
    let T := H.filter (fun p => p ≤ N/c)
    let R := (∏ p ∈ H, p)/(N+1)
    R ≤ N/c ∧ fullShadowLow S N =
      -((-1 : ℚ)^H.card * fullShadowLow T R) - fullShadowLow T (N/c) := by
  intro H T R
  have hpos (p : ℕ) (h : p ∈ H) := hp p (Finset.mem_of_mem_erase h)
  have hr : R ≤ N/c := by
    rw [Nat.le_div_iff_mul_le (hp _ hc),mul_comm]
    apply Nat.le_of_lt_succ
    by_contra! he
    have h₁ := Nat.mul_le_mul he (le_refl (N+1))
    have h₂ : R*(N+1) ≤ (∏ p ∈ H, p) := Nat.div_mul_le_self _ _
    rw [mul_assoc] at h₁
    exact hu.not_ge (h₁.trans ((Nat.mul_le_mul_left c h₂).trans_eq (Finset.mul_prod_erase S id hc)))
  have hf : fullShadowLow H R = fullShadowLow T R := by
    rw [tier_shadow_restrict hpos, tier_shadow_restrict (S := T)
        (fun p h => hpos _ (Finset.mem_filter.mp h).1)]
    congr 1
    ext p
    simp only [T,Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans hr⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  refine ⟨hr,?_⟩
  rw [tier_cut_pivot hc (hp c hc),tier_cut_reverse hn hpos,hf,tier_shadow_restrict hpos]

/-- For a squarefree shell product, the two reads coincide on each
odd depth. A singleton retained label cannot create a positive sign. -/
theorem tier_odd_short_read {S : Finset ℕ} {c N : ℕ} (hc : c ∈ S)
    (hp : ∀ p ∈ S, 0 < p) (hn : (S.erase c).Nonempty) (he : Even (S.erase c).card)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    fullShadowLow S N = -2 * fullShadowLow ((S.erase c).filter fun p => p ≤ N/c) (N/c) := by
  have h := odd_full_shadow_midpoint_peel hc hn he hl hu
  have hh := tier_cut_pivot hc (hp c hc) N
  rw [tier_shadow_restrict (S := S.erase c) (fun p h => hp p (Finset.mem_of_mem_erase h))
    (N/c)] at hh
  linarith only [h,hh]

theorem tier_positive_requires_two {S : Finset ℕ} {c N : ℕ} (hc : c ∈ S)
    (hp : ∀ p ∈ S, 0 < p) (hn : (S.erase c).Nonempty) (he : Even (S.erase c).card)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1))
    (hs : 0 < fullShadowLow S N) :
    let T := (S.erase c).filter fun p => p ≤ N/c
    2 ≤ T.card ∧ N < c * (∏ p ∈ T, p) := by
  intro T
  have hneg : fullShadowLow T (N/c) < 0 := by
    rw [tier_odd_short_read hc hp hn he hl hu] at hs
    exact neg_of_mul_pos_right hs (by norm_num)
  have ht : T.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    rw [h] at hneg
    by_cases h₁ : 1 ≤ N/c <;> norm_num [fullShadowLow,shadowDivisorWeight,h₁] at hneg
  have hbig : N/c < (∏ p ∈ T, p) := by
    by_contra! hlo
    have hpr (p : ℕ) (h : p ∈ S.erase c) := hp p (Finset.mem_of_mem_erase h)
    have hz := clipped_radical_zero hpr ht hlo
    rw [tier_shadow_restrict hpr] at hz
    exact hneg.ne hz
  constructor
  · by_contra! h
    obtain ⟨p,heq⟩ := Finset.card_eq_one.mp (le_antisymm (Nat.le_of_lt_succ h)
      (Finset.one_le_card.mpr ht))
    have hm : p ∈ T := heq.symm ▸ Finset.mem_singleton_self p
    rw [heq,Finset.prod_singleton] at hbig
    exact hbig.not_ge (Finset.mem_filter.mp hm).2
  · rw [mul_comm,← not_le,← Nat.le_div_iff_mul_le (hp _ hc)]
    exact hbig.not_ge

/-- A whole bank above N. The first omitted product in the mirror
also lies below N/c. Any extra label kills both terms, without any
lower bound on the radical or restriction on its rank. -/
theorem tier_large_bank_read {S : Finset ℕ} {c N : ℕ} (hc : c ∈ S)
    (hp : ∀ p ∈ S, 0 < p) (hn : (S.erase c).Nonempty)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    let H := S.erase c
    let T := H.filter (fun p => p ≤ N/c)
    N < (∏ p ∈ H \ T, p) →
      fullShadowLow S N = if T = ∅ then -((-1 : ℚ)^H.card) - 1 else 0 := by
  intro H T hK
  let R := (∏ p ∈ H, p)/(N+1)
  have ht : T ⊆ H := Finset.filter_subset _ _
  have h₁ : (∏ p ∈ T, p) ≤ R := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ hK).trans_eq (Finset.prod_sdiff ht)
  obtain ⟨hr,h⟩ := tier_two_reciprocals hc hp hn hu
  have eval (M : ℕ) (hm : R ≤ M) :
      fullShadowLow T M = if T = ∅ then 1 else 0 := by
    rw [← full_shadow_clear_flag T]
    refine Finset.sum_congr rfl fun t h => ?_
    have hj : (∏ p ∈ t, p) ≤ M := le_trans
      (Finset.prod_le_prod_of_subset_of_one_le (Finset.mem_powerset.mp h)
        (fun p h _ => hp p (Finset.mem_of_mem_erase (ht h)))) (h₁.trans hm)
    simp only [hj,ite_true]
  change fullShadowLow S N = -((-1 : ℚ)^H.card * fullShadowLow T R) - fullShadowLow T (N/c) at h
  rw [h,eval R le_rfl,eval (N/c) hr]
  split <;> ring

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
