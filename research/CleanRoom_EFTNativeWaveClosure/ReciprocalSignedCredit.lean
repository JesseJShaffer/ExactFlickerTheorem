module

public import ReciprocalShortAxisTail

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- A clipped positive least-pivot cell belongs to the physical
crossing, and exactly one transverse product is short. -/
theorem reciprocal_least_credit_clip {N x q r d v : ℕ}
    (hx : x = (q * d * r) * v) (hlo : N * N < x)
    (hhi : x < (N + 1) * (N + 1)) (hv : v ≤ N) (hrv : N < r * v) :
    q * d ≤ N ∧ N < q * d * r ∧
      ((q * v ≤ N ∧ N < r * d) ∨ (r * d ≤ N ∧ N < q * v)) := by
  have hfirst := reciprocal_shell_complement_short (hx ▸ hlo) (hx ▸ hhi)
  have ha : x = (q * d) * (r * v) := hx.trans (by ring)
  have hsecond := reciprocal_shell_complement_short (ha ▸ hlo) (ha ▸ hhi)
  have hs : x = (q * v) * (r * d) := hx.trans (by ring)
  exact ⟨hsecond.elim And.left (fun h => False.elim ((not_lt_of_ge h.1) hrv)),
    hfirst.elim (fun h => False.elim ((not_lt_of_ge hv) h.2)) And.right,
    reciprocal_shell_complement_short (hs ▸ hlo) (hs ▸ hhi)⟩

/-- On the short transverse branch the original source head increases
on both the marked quotient and the complementary triple. -/
theorem reciprocal_short_transverse_raised_head {N q r v : ℕ}
    {P : Finset ℕ} (hqv : q * v ≤ N) (hrv : N < r * v)
    (hr : ∀ p ∈ P, r ≤ p) :
    q < r ∧ ∀ p ∈ P, N < p * v := by
  refine ⟨lt_of_not_ge fun h => ?_, fun p hp => ?_⟩
  · exact (not_lt_of_ge (Nat.mul_le_mul_right v h |>.trans hqv)) hrv
  · exact hrv.trans_le (Nat.mul_le_mul_right v (hr p hp))

/-- The two crossed short factors at depth six have ranks two and three. -/
theorem reciprocal_six_short_rank_split {i j : ℕ} (hi : i ≤ 3) (hj : j ≤ 3)
    (hsum : i + j = 5) : (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by
  by_cases hit : i < 3
  · have hle := Nat.le_of_lt_succ hit
    left
    constructor <;> linarith only [hle, hj, hsum]
  · have heq : i = 3 := le_antisymm hi (not_lt.mp hit)
    exact Or.inr ⟨heq, by linarith only [heq, hsum]⟩

/-- The rectangular bank pays the least-pivot charge and its ordinary
companion as one weight, using the logarithmic labels supplied by the mark. -/
theorem reciprocal_six_fused_weight {a b c x : ℚ}
    (h : x = a + b + c) : a + b - c = 2 * (a + b) - x := by
  rw [h]
  ring

/-- Least-source ordering bounds the fused weight by the short triple's
logarithmic span. -/
theorem reciprocal_six_fused_upper {a b c x : ℚ}
    (hx : x = a + b + c) (ha : 3 * a ≤ b) :
    a + b - c ≤ 8 * b / 3 - x := by
  rw [reciprocal_six_fused_weight hx]
  linarith only [ha]

/-- The short triples of a six-source row are picked by its square clip. -/
def reciprocalSixShortTriples (S : Finset ℕ) (N : ℕ) : Finset (Finset ℕ) :=
  (S.powersetCard 3).filter (fun t => (∏ p ∈ t, p) ≤ N)

private theorem six_complement_clip {S t : Finset ℕ} {N : ℕ} (ht : t ⊆ S)
    (hlo : N * N < ∏ p ∈ S, p) (hhi : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    ((∏ p ∈ t, p) ≤ N ∧ N < ∏ p ∈ S \ t, p) ∨
      ((∏ p ∈ S \ t, p) ≤ N ∧ N < ∏ p ∈ t, p) := by
  have h : (∏ p ∈ S \ t, p) * (∏ p ∈ t, p) = ∏ p ∈ S, p := Finset.prod_sdiff ht
  apply reciprocal_shell_complement_short
  · rwa [mul_comm (∏ p ∈ t, p), h]
  · rwa [mul_comm (∏ p ∈ t, p), h]

theorem reciprocal_six_short_triples_card {S : Finset ℕ} {N : ℕ} (hc : S.card = 6)
    (hlo : N * N < ∏ p ∈ S, p) (hhi : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    (reciprocalSixShortTriples S N).card = 10 := by
  let long := (S.powersetCard 3).filter (fun t => ¬ (∏ p ∈ t, p) ≤ N)
  have hpart := (S.powersetCard 3).card_filter_add_card_filter_not
    (fun t => (∏ p ∈ t, p) ≤ N)
  have hsize {t : Finset ℕ} (ht : t ∈ S.powersetCard 3) : S \ t ∈ S.powersetCard 3 := by
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc, hcard]
  have hbij : (reciprocalSixShortTriples S N).card = long.card := by
    refine Finset.card_bij (fun t _ => S \ t) ?_ ?_ ?_
    · intro t ht
      obtain ⟨ht, hshort⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨hsize ht, ?_⟩
      have hg := six_complement_clip (Finset.mem_powersetCard.mp ht).1 hlo hhi
      exact hg.elim (fun h => not_le_of_gt h.2) (fun h => False.elim ((not_lt_of_ge hshort) h.2))
    · intro t ht u hu h
      have ht' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).1
      have hu' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu).1).1
      simpa only [Finset.sdiff_sdiff_eq_self ht', Finset.sdiff_sdiff_eq_self hu'] using
        congrArg (fun v => S \ v) h
    · intro t ht
      obtain ⟨ht, hlong⟩ := Finset.mem_filter.mp ht
      have hsub := (Finset.mem_powersetCard.mp ht).1
      have hg := six_complement_clip hsub hlo hhi
      have hshort := hg.elim (fun h => False.elim (hlong h.1)) And.left
      exact ⟨S \ t, Finset.mem_filter.mpr ⟨hsize ht, hshort⟩, Finset.sdiff_sdiff_eq_self hsub⟩
  change (reciprocalSixShortTriples S N).card + long.card = (S.powersetCard 3).card at hpart
  rw [← hbij, Finset.card_powersetCard, hc, show Nat.choose 6 3 = 20 from rfl] at hpart
  linarith only [hpart]

theorem reciprocal_six_pairs_below_clip {S t : Finset ℕ} {N b : ℕ}
    (hc : S.card = 6) (ht : t ∈ S.powersetCard 2) (hb : N < b ^ 4)
    (hhead : ∀ p ∈ S, b ≤ p)
    (hlo : N * N < ∏ p ∈ S, p) (hhi : (∏ p ∈ S, p) < (N + 1) * (N + 1)) :
    (∏ p ∈ t, p) ≤ N := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
  have hsize : (S \ t).card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc, hcard]
  have hbprod : b ^ 4 ≤ ∏ p ∈ S \ t, p := by
    rw [← hsize, ← Finset.prod_const]
    exact Finset.prod_le_prod fun p hp => hhead p (Finset.mem_sdiff.mp hp).1
  exact (six_complement_clip hsub hlo hhi).elim And.left
    (fun h => False.elim ((not_lt_of_ge h.1) (hb.trans_le hbprod)))

/-- Ten clipped triples turn four copies of the total label weight
into a centered sum on the placed three-source addresses. -/
theorem reciprocal_six_shifted_triple_debit {S : Finset ℕ} {N : ℕ}
    (hc : S.card = 6) (hlo : N * N < ∏ p ∈ S, p)
    (hhi : (∏ p ∈ S, p) < (N + 1) * (N + 1)) (w : ℕ → ℚ) :
    (∑ t ∈ reciprocalSixShortTriples S N, ∑ p ∈ t, w p) - 4 * (∑ p ∈ S, w p) ≤
      ∑ t ∈ reciprocalSixShortTriples S N,
        max 0 ((∑ p ∈ t, w p) - (2 / 5 : ℚ) * ∑ p ∈ S, w p) := by
  have hsum : (∑ t ∈ reciprocalSixShortTriples S N,
      ((∑ p ∈ t, w p) - (2 / 5 : ℚ) * (∑ p ∈ S, w p))) =
      (∑ t ∈ reciprocalSixShortTriples S N, ∑ p ∈ t, w p) - 4 * (∑ p ∈ S, w p) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      reciprocal_six_short_triples_card hc hlo hhi]
    ring
  rw [← hsum]
  exact Finset.sum_le_sum fun t _ => le_max_right _ _

private theorem six_pair_fiber {S : Finset ℕ} {p : ℕ} (hc : S.card = 6) (hp : p ∈ S) :
    ((S.powersetCard 2).filter (fun t => p ∈ t)).card = 5 := by
  have hsize : (S.erase p).card = 5 := by rw [Finset.card_erase_of_mem hp, hc]
  have hbij : ((S.powersetCard 2).filter (fun t => p ∈ t)).card =
      ((S.erase p).powersetCard 1).card := by
    refine Finset.card_bij (fun t _ => t.erase p) ?_ ?_ ?_
    · intro t ht
      obtain ⟨ht, hpt⟩ := Finset.mem_filter.mp ht
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
      refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem hpt, hcard]⟩
      intro z hz
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨hne, hsub hmem⟩
    · intro t ht u hu h
      have hpt := (Finset.mem_filter.mp ht).2
      have hpu := (Finset.mem_filter.mp hu).2
      simpa only [Finset.insert_erase hpt, Finset.insert_erase hpu] using congrArg (insert p) h
    · intro v hv
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hv
      have hnot : p ∉ v := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      refine ⟨insert p v, Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self p v⟩, ?_⟩
      · refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩
        exact Finset.insert_subset_iff.mpr ⟨hp, hsub.trans (Finset.erase_subset p S)⟩
      · exact Finset.erase_insert hnot
  rw [hbij, Finset.card_powersetCard, hsize]
  rfl

private theorem six_pair_weight {S : Finset ℕ} (hc : S.card = 6) (w : ℕ → ℚ) :
    (∑ t ∈ S.powersetCard 2, ∑ p ∈ t, w p) = 5 * ∑ p ∈ S, w p := by
  calc
    _ = ∑ t ∈ S.powersetCard 2, ∑ p ∈ S, if p ∈ t then w p else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp ht).1]
    _ = ∑ p ∈ S, ∑ t ∈ S.powersetCard 2, if p ∈ t then w p else 0 := Finset.sum_comm
    _ = ∑ p ∈ S, 5 * w p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, six_pair_fiber hc hp]
      norm_num
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- On a complete six-source row, the reciprocal signs reduce to the
conserved pair sum and the ten short triple weights. -/
theorem reciprocal_six_complete_short_weight {S : Finset ℕ} {N b : ℕ}
    (hc : S.card = 6) (hb : N < b ^ 4) (hhead : ∀ p ∈ S, b ≤ p)
    (hproper : ∀ p ∈ S, p ≤ N) (hlo : N * N < ∏ p ∈ S, p)
    (hhi : (∏ p ∈ S, p) < (N + 1) * (N + 1)) (w : ℕ → ℚ) :
    (∑ t ∈ S.powerset, (-1 : ℚ) ^ (S \ t).card *
      (if (∏ p ∈ t, p) ≤ N then ∑ p ∈ t, w p else 0)) =
      4 * (∑ p ∈ S, w p) - ∑ t ∈ reciprocalSixShortTriples S N, ∑ p ∈ t, w p := by
  have hbpos : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at hb
  let low (t : Finset ℕ) : ℚ := if (∏ p ∈ t, p) ≤ N then ∑ p ∈ t, w p else 0
  have large {t : Finset ℕ} (hsub : t ⊆ S) (hcard : 4 ≤ t.card) : low t = 0 := by
    have hp : b ^ t.card ≤ ∏ p ∈ t, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun p hp => hhead p (hsub hp)
    have hlong := hb.trans_le ((Nat.pow_le_pow_right hbpos hcard).trans hp)
    simp [low, not_le_of_gt hlong]
  have rank_sum (k : ℕ) :
      (∑ t ∈ S.powerset, if t.card = k then low t else 0) = ∑ t ∈ S.powersetCard k, low t := by
    rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  have hs : (∑ t ∈ S.powerset, (-1 : ℚ) ^ (S \ t).card * low t) =
      -(∑ t ∈ S.powersetCard 1, low t) + (∑ t ∈ S.powersetCard 2, low t) -
        (∑ t ∈ S.powersetCard 3, low t) := by
    rw [← rank_sum, ← rank_sum, ← rank_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hsub := Finset.mem_powerset.mp ht
    have htcard := (Finset.card_le_card hsub).trans hc.le
    have hfold := (Finset.card_sdiff_add_card_eq_card hsub).trans hc
    have hdiff : (S \ t).card = 6 - t.card := by rw [← hfold, Nat.add_sub_cancel]
    rw [hdiff]
    by_cases hzero : t = ∅
    · subst t
      by_cases hunit : 1 ≤ N <;> simp [low, hunit]
    have hnonzero : t.card ≠ 0 := fun h => hzero (Finset.card_eq_zero.mp h)
    interval_cases hcase : t.card
    all_goals
      first
      | solve | norm_num [hcase]
      | contradiction
      | have hlarge := large hsub (by linarith only [hcase] : 4 ≤ t.card)
        norm_num [hcase, hlarge]
  have hone : (∑ t ∈ S.powersetCard 1, low t) = ∑ p ∈ S, w p := by
    symm
    refine Finset.sum_bij (fun p _ => ({p} : Finset ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hp, by simp⟩
    · intro p _ z _ h
      simpa using h
    · intro t ht
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨p, hsub (by simp), rfl⟩
    · intro p hp
      simp [low, hproper p hp]
  have htwo : (∑ t ∈ S.powersetCard 2, low t) = 5 * (∑ p ∈ S, w p) := by
    rw [← six_pair_weight hc w]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp [low, reciprocal_six_pairs_below_clip hc ht hb hhead hlo hhi]
  have hthree : (∑ t ∈ S.powersetCard 3, low t) =
      ∑ t ∈ reciprocalSixShortTriples S N, ∑ p ∈ t, w p := by
    rw [reciprocalSixShortTriples, Finset.sum_filter]
  change (∑ t ∈ S.powerset, (-1 : ℚ) ^ (S \ t).card * low t) = _
  rw [hs, hone, htwo, hthree]
  ring

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
