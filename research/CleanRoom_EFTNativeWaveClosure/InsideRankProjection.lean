module

public import InsideTripleFold

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

/-- Prescribe which odd ranks to keep. The first rank never contributes. -/
def insideTarget (J k : ℕ) : ℚ := if 1 < k ∧ k < 2*J then 1 else 0

/-- Even indices solve the next odd rank equation. -/
def insideEdge (J n : ℕ) : ℚ :=
  if n = 0 then 1 else
  if Even n then
    (1 - insideTarget J (n+1) -
     ∑ i : Fin n, ((n+1).choose i.val : ℚ) * insideEdge J i.val) / (n+1:ℚ)
  else (insideTarget J n - 1) / 2
termination_by n
decreasing_by exact i.isLt

def insideMask (J : ℕ) : ℕ → ℕ → ℚ
  | 0, j => insideEdge J j
  | i+1, j => -insideMask J i j - insideMask J i (j+1)

/-- No condition on the rank of the third cofactor. -/
theorem inside_mask_step (J : ℕ) : threeStep (fun i j _ => insideMask J i j) := by
  intro i j k
  dsimp only
  rw [insideMask]
  ring

theorem inside_binomial_edge (J : ℕ) (S : Finset ℕ) :
    ∑ i ∈ Finset.range (S.card+1), (S.card.choose i : ℚ) * insideEdge J i =
      (-1:ℚ)^S.card * insideMask J S.card 0 := by
  have hh := three_split_eval (inside_mask_step J) S 0 0 0
  simp only [Nat.zero_add,insideMask] at hh
  rw [Finset.sum_powerset_apply_card] at hh
  simpa only [nsmul_eq_mul] using hh

theorem inside_odd_axis (J : ℕ) {S : Finset ℕ} (hs : Odd S.card) :
    insideMask J S.card 0 + insideMask J 0 S.card + insideMask J 0 0 =
      insideTarget J S.card := by
  have hb := inside_binomial_edge J S
  rw [hs.neg_one_pow,neg_one_mul] at hb
  have h0 : insideMask J 0 0 = 1 := by rw [insideMask,insideEdge,ite_eq_left rfl]
  rw [h0,insideMask]
  obtain ⟨n,hn⟩ := hs
  rw [hn] at hb ⊢
  rw [Finset.sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul] at hb
  by_cases h : 2*n = 0
  · rw [h] at hb ⊢
    norm_num [insideTarget,Finset.sum_range_one,show insideEdge J 0 = 1 by
      simpa [insideMask] using h0] at hb ⊢
    linarith
  · have even : Even (2*n) := even_two_mul n
    have hr : ((2*n:ℕ):ℚ)+1 ≠ 0 := by positivity
    have he := insideEdge.eq_1 J (2*n)
    rw [ite_eq_right h,ite_eq_left even,Fin.sum_univ_eq_sum_range (fun i =>
      (((2*n+1).choose i : ℚ) * insideEdge J i))] at he
    have he' := (eq_div_iff hr).mp he
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [hm] at hb he' ⊢
    rw [Finset.sum_range_succ,Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one] at hb
    linarith only [hb,he']

def insideRead (N J : ℕ) (S : Finset ℕ) : ℚ :=
  insideTriple S N (fun i j _ => insideMask J i j)

theorem inside_rank_projection (J : ℕ) {S : Finset ℕ} {N : ℕ} (hs : S.Nonempty)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    insideRead N J S = -fullShadowLow S N * insideTarget J S.card := by
  rw [insideRead,inside_triple_fold (inside_mask_step J) hs hl hu]
  rcases Nat.even_or_odd S.card with he|ho
  · rw [even_full_shadow_square_midpoint hs he hl hu]
    ring
  · rw [inside_odd_axis J ho]

private theorem inside_short_ends {S : Finset ℕ} {N : ℕ} (hn : 1 ≤ N)
    (hm : ∀ p ∈ S, p ≤ N) :
    shortLayer N 0 S = 1 ∧ shortLayer N 1 S = S.card := by
  have he : interiorMiddle N 1 S = S.powersetCard 1 := by
    unfold interiorMiddle
    apply Finset.filter_true_of_mem
    intro t ht
    obtain ⟨ha,hb⟩ := Finset.mem_powersetCard.mp ht
    obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hb
    simpa using hm p (Finset.singleton_subset_iff.mp ha)
  constructor
  · rw [short_layer_total, Finset.powersetCard_zero, Finset.sum_singleton,Finset.prod_empty,ite_eq_left hn]
  · rw [shortLayer,he,Finset.card_powersetCard,Nat.choose_one_right]

theorem inside_triprime_credit {N J : ℕ} {S : Finset ℕ} (hj : 3 ≤ J)
    (hc : S.card = 3) (hn : 1 ≤ N) (hm : ∀ p ∈ S, p ≤ N)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    insideRead N J S = 2 := by
  have ht : insideTarget J 3 = 1 := ite_eq_left (by constructor <;> linarith)
  have hs := Finset.card_pos.mp (show 0 < S.card by linarith)
  have h1 := short_layer_mirror (i := 1) (j := 2) hc hl hu
  have h0 := short_layer_mirror (i := 0) (j := 3) hc hl hu
  obtain ⟨ha,hb⟩ := inside_short_ends hn hm
  rw [inside_rank_projection J hs hl hu,short_layer_signs,hc,ht]
  rw [hc] at h1 h0 hb
  norm_num [Finset.sum_range_succ,Nat.choose] at h1 h0 hb ⊢
  linarith only [ha,hb,h1,h0]

/-- The five possible quintet credits are -6, -4, -2, 0, 2. -/
theorem inside_quintet_credit {N J : ℕ} {S : Finset ℕ} (hj : 3 ≤ J)
    (hc : S.card = 5) (hn : 1 ≤ N) (hm : ∀ p ∈ S, 0 < p ∧ p ≤ N)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    insideRead N J S = 2 * (shortLayer N 3 S - 3) ∧ shortLayer N 3 S ≤ 4 := by
  have ht : insideTarget J 5 = 1 := ite_eq_left (by constructor <;> linarith)
  have hs := Finset.card_pos.mp (show 0 < S.card by linarith)
  have h1 := short_layer_mirror (i := 1) (j := 4) hc hl hu
  have h0 := short_layer_mirror (i := 0) (j := 5) hc hl hu
  obtain ⟨ha,hb⟩ := inside_short_ends hn (fun p hp => (hm p hp).2)
  have h2 := shell_long_limit (j := 2) hc (fun p hp => (hm p hp).1) hl hu (by norm_num)
  rw [inside_rank_projection J hs hl hu,interior_upper_split (j := 2) hc hl hu,hc,ht]
  rw [hc] at h1 h0 hb
  norm_num [upperStripe,Finset.sum_range_succ,Nat.choose] at h1 h0 hb h2 ⊢
  constructor <;> linarith only [ha,hb,h1,h0,h2]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
