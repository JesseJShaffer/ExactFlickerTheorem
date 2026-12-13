module

public import ShortTerminalReflection

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Any label with a nonnegative near face certifies absence of a debit,
without deciding the parity of the support in advance. -/
theorem reciprocal_debit_floor {S : Finset ℕ} {N p : ℕ} (hp : p ∈ S) (hp0 : 0 < p)
    (ht : 1 < S.card) (hl : N*N < ∏ a ∈ S, a) (hu : (∏ a ∈ S, a) < (N+1)*(N+1)) :
    min 0 (reciprocalLabelRead S N p) ≤ -fullShadowLow S N / 2 := by
  rcases Nat.even_or_odd S.card with he|ho
  · rw [even_full_shadow_square_midpoint ⟨p,hp⟩ he hl hu,neg_zero,zero_div]
    exact min_le_left _ _
  · rw [odd_reciprocal_label hp hp0 ht ho hl hu]
    exact min_le_right _ _

theorem reciprocal_disagreement_zero {S : Finset ℕ} {N p q : ℕ}
    (hp : p ∈ S) (hp0 : 0 < p) (hq : q ∈ S) (hq0 : 0 < q)
    (ht : 1 < S.card) (hl : N*N < ∏ a ∈ S, a) (hu : (∏ a ∈ S, a) < (N+1)*(N+1))
    (h : reciprocalLabelRead S N p ≠ reciprocalLabelRead S N q) :
    fullShadowLow S N = 0 := by
  rcases Nat.even_or_odd S.card with he|ho
  · exact even_full_shadow_square_midpoint ⟨p,hp⟩ he hl hu
  · exact (h ((odd_reciprocal_label hp hp0 ht ho hl hu).symm.trans
      (odd_reciprocal_label hq hq0 ht ho hl hu))).elim

/-- All ranks. When every pair is long at the new cutoff, only the
empty mask and the eligible singleton masks contribute. -/
theorem short_shadow_below_pairs {A : Finset ℕ} {C : ℕ} (hc : 1 ≤ C)
    (hpos : ∀ a ∈ A, 1 ≤ a) (hpair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → C < a*b) :
    fullShadowLow A C = 1 - ((A.filter (fun p => p ≤ C)).card : ℚ) := by
  let f (t : Finset ℕ) := (-1 : ℚ)^t.card * if (∏ p ∈ t, p) ≤ C then 1 else 0
  let U := (A.filter (fun p => p ≤ C)).image (fun p => ({p} : Finset ℕ))
  have hem : ∅ ∉ U := by simp [U]
  have hu : U.card = (A.filter (fun p => p ≤ C)).card :=
    Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)
  have h1 : insert ∅ U ⊆ A.powerset := by
    intro t ht
    rcases Finset.mem_insert.mp ht with hh|hh
    · rw [hh]; exact Finset.empty_mem_powerset _
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hp).1)
  have h2 : ∀ t ∈ A.powerset, t ∉ insert ∅ U → f t = 0 := by
    intro t ht hn
    have hs := Finset.mem_powerset.mp ht
    have hm : C < ∏ p ∈ t, p := by
      rcases lt_trichotomy t.card 1 with h|h|h
      · have he := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h)
        exact (hn (he ▸ Finset.mem_insert_self _ _)).elim
      · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h
        rw [Finset.prod_singleton]
        by_contra! hh
        exact hn (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨p,Finset.mem_filter.mpr ⟨hs (Finset.mem_singleton_self _),hh⟩,rfl⟩))
      · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
        have hsub : ({a,b} : Finset ℕ) ⊆ t := by simp [Finset.insert_subset_iff,ha,hb]
        have hle : (∏ p ∈ ({a,b} : Finset ℕ), p) ≤ ∏ p ∈ t, p :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ => Nat.zero_le _)
            (fun _ hp _ => hpos _ (hs hp))
        rw [Finset.prod_pair hab] at hle
        exact (hpair a (hs ha) b (hs hb) hab).trans_le hle
    simp [f,hm.not_ge]
  have h3 : (∑ t ∈ U, f t) = ∑ _t ∈ U, (-1 : ℚ) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    simp [f,(Finset.mem_filter.mp hp).2]
  change ∑ t ∈ A.powerset, f t = _
  rw [← Finset.sum_subset h1 h2,Finset.sum_insert hem,h3,Finset.sum_const,hu]
  simp [f,hc,sub_eq_add_neg]

/-- The exact singleton formula also holds for arbitrarily many labels,
provided a pair cannot fit opposite p. -/
theorem reciprocal_singletons {S : Finset ℕ} {N p : ℕ}
    (hp : p ∈ S) (hp0 : 0 < p) (hpn : p ≤ N) (ht : 1 < S.card) (ho : Odd S.card)
    (hl : N*N < ∏ a ∈ S, a) (hu : (∏ a ∈ S, a) < (N+1)*(N+1))
    (hpos : ∀ a ∈ S.erase p, 1 ≤ a)
    (hpair : ∀ a ∈ S.erase p, ∀ b ∈ S.erase p, a ≠ b → N < p*(a*b)) :
    fullShadowLow S N = 2 * ((((S.erase p).filter (fun a => p*a ≤ N)).card : ℚ) - 1) := by
  have h1 : 1 ≤ N/p := (Nat.le_div_iff_mul_le hp0).mpr (by simpa using hpn)
  have hh : ∀ a ∈ S.erase p, ∀ b ∈ S.erase p, a ≠ b → N/p < a*b := by
    intro a ha b hb h
    rw [Nat.div_lt_iff_lt_mul hp0,mul_comm]
    exact hpair a ha b hb h
  have hm := odd_reciprocal_label hp hp0 ht ho hl hu
  rw [reciprocalLabelRead,short_shadow_below_pairs h1 hpos hh] at hm
  simp only [Nat.le_div_iff_mul_le hp0,mul_comm p] at hm ⊢
  linarith

/-- A long pair outside the greatest label cancels the whole read at
every rank above three. The largest label completes a dominant triple. -/
theorem reciprocal_long_pair_zero {A : Finset ℕ} {N p : ℕ}
    (ht : 3 ≤ A.card) (hpos : ∀ a ∈ A, 1 ≤ a) (hmax : ∀ a ∈ A, a < p)
    (hu : (∏ a ∈ insert p A, a) < (N+1)*(N+1))
    (hlong : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ N < a*b) :
    fullShadowLow (insert p A) N = 0 := by
  have hp : p ∉ A := fun h => (hmax p h).false
  have hpos' : ∀ a ∈ insert p A, 1 ≤ a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|h
    · obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < A.card by linarith)
      exact (hpos b hb).trans (hmax b hb).le
    · exact hpos a h
  have kill (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hab : a < b) (hl : N < a*b) :
      fullShadowLow (insert p A) N = 0 := by
    have hs : ({a,b,p} : Finset ℕ) ⊆ insert p A := by
      simp [Finset.insert_subset_iff,ha,hb]
    have hn : ({a,b,p} : Finset ℕ) ≠ insert p A := by
      intro h
      have hc := congrArg Finset.card h
      rw [Finset.card_insert_of_notMem hp] at hc
      have hc' : ({a,b,p} : Finset ℕ).card = 3 := by
        simp [hab.ne,(hmax a ha).ne,(hmax b hb).ne]
      linarith
    rw [triangle_wave_shadow hab (hmax b hb) hl hs hpos' hu,ite_eq_right hn]
  obtain ⟨a,ha,b,hb,hn,hl⟩ := hlong
  rcases lt_or_gt_of_ne hn with h|h
  · exact kill a b ha hb h hl
  · exact kill b a hb ha h (by rwa [mul_comm])

/-- A short opposite mask at the largest label leaves two long
complementary factors whenever exactly two labels were omitted. -/
theorem reciprocal_pair_complement {A t : Finset ℕ} {N p : ℕ}
    (hp : p ∉ A) (ht : t ⊆ A) (hc : (A \ t).card = 2)
    (hl : N*N < ∏ a ∈ insert p A, a) (hs : p * (∏ a ∈ t, a) ≤ N) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ N < a*b := by
  obtain ⟨a,b,hn,he⟩ := Finset.card_eq_two.mp hc
  have hm : ({a,b} : Finset ℕ) ⊆ A := he ▸ Finset.sdiff_subset
  refine ⟨a,hm (by simp),b,hm (by simp),hn,?_⟩
  have hx : (∏ i ∈ insert p A, i) = a*b * (p * ∏ i ∈ t, i) := by
    rw [Finset.prod_insert hp,← Finset.prod_sdiff ht,he,Finset.prod_pair hn]
    ring
  exact lt_of_not_ge fun h => hl.not_ge ((Nat.mul_le_mul h hs).trans' (le_of_eq hx))

/-- Five proper labels require just one pair veto followed by a count of
singletons opposite the greatest source. The rule includes all five-label
rows outside the two terminal banks. -/
theorem quintet_reciprocal_score {A : Finset ℕ} {N p : ℕ}
    (ht : A.card = 4) (hpos : ∀ a ∈ A, 1 ≤ a) (hmax : ∀ a ∈ A, a < p) (hpn : p ≤ N)
    (hl : N*N < ∏ a ∈ insert p A, a) (hu : (∏ a ∈ insert p A, a) < (N+1)*(N+1)) :
    fullShadowLow (insert p A) N =
      if ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ N < a*b then 0
      else 2 * (((A.filter (fun a => p*a ≤ N)).card : ℚ) - 1) := by
  split
  next h => exact reciprocal_long_pair_zero (by linarith) hpos hmax hu h
  next h =>
    have hp : p ∉ A := fun h => (hmax p h).false
    have h1 : 0 < p := by
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [ht]; norm_num : 0 < A.card)
      exact Nat.zero_lt_of_lt (hmax a ha)
    have hc : (insert p A).card = 5 := by rw [Finset.card_insert_of_notMem hp,ht]
    have ho : Odd (insert p A).card := ⟨2,hc⟩
    have hh : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → N < p*(a*b) := by
      intro a ha b hb hab
      have hs : ({a,b} : Finset ℕ) ⊆ A := by simp [Finset.insert_subset_iff,ha,hb]
      have hs' : (A \ {a,b}).card = 2 := by
        rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hs,ht]
        simp [hab]
      by_contra! hv
      exact h (reciprocal_pair_complement hp hs hs' hl (by rwa [Finset.prod_pair hab]))
    have hs := reciprocal_singletons (Finset.mem_insert_self p A) h1 hpn
      (by rw [hc]; norm_num) ho hl hu
    rw [Finset.erase_insert hp] at hs
    exact hs hpos hh

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
