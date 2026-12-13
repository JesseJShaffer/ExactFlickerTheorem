module

public import PivotEarnedFaces

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


def pivotEarnedLower (S : Finset ℕ) (N J p q b : ℕ) : ℚ :=
  if S.card < 2*J ∧ Odd S.card then
    2 * (earnedEdge ((S.erase p).erase q) (N/p) q b -
      edgeCharge ((S.erase p).erase q) (N/p) q (-1))
  else 0

theorem pivot_earned_zero (S : Finset ℕ) (J q : ℕ) {N p : ℕ}
    (hp0 : 0 < p) (hpN : p ≤ N) :
    pivotEarnedLower S N J p q 0 = shortPivotLower S N J p q := by
  rw [pivotEarnedLower,earned_zero,pivot_empty_face q hp0 hpN,shortPivotLower]

theorem pivot_earned_mono (S : Finset ℕ) (N J p q : ℕ) {b c : ℕ} (h : b ≤ c) :
    pivotEarnedLower S N J p q b ≤ pivotEarnedLower S N J p q c := by
  unfold pivotEarnedLower
  split
  · have hc := earned_mono ((S.erase p).erase q) (N/p) q h
    linarith only [hc]
  · exact le_rfl

/-- Identity for the paired score with every positive face retained. -/
theorem pivot_full_edges {S : Finset ℕ} {p q N : ℕ} (J : ℕ)
    (hp : p ∈ S) (hq : q ∈ S.erase p) (hp0 : 0 < p) (hq0 : 0 < q)
    (hl : N*N < ∏ v ∈ S, v) (hu : (∏ v ∈ S, v) < (N+1)*(N+1)) :
    insideRead N J S = if S.card < 2*J ∧ Odd S.card then
      2 * (edgeCharge ((S.erase p).erase q) (N/p) q 1 -
        edgeCharge ((S.erase p).erase q) (N/p) q (-1)) else 0 := by
  rw [pivot_band_complete J hp hq hp0 hq0 hl hu,pivot_band_first N hq hp0 hq0,
    pivot_edge_read (N/p) hq hq0]

theorem pivot_earned_through {S : Finset ℕ} {p q N b : ℕ} (J : ℕ)
    (hp : p ∈ S) (hq : q ∈ S.erase p) (hp0 : 0 < p) (hq0 : 0 < q)
    (hmin : ∀ v ∈ (S.erase p).erase q, q ≤ v)
    (hmax : ∀ v ∈ (S.erase p).erase q, v ≤ p)
    (hl : N*N < ∏ v ∈ S, v) (hu : (∏ v ∈ S, v) < (N+1)*(N+1))
    (hb : Even b) (hk : S.card ≤ b+5) :
    pivotEarnedLower S N J p q b = insideRead N J S := by
  rw [pivot_full_edges J hp hq hp0 hq0 hl hu,pivotEarnedLower,
    earned_exact hp hq hp0 hq0 hmin hmax hl hb hk]

/-- Read the greatest label and the least remaining label from the placed source set. -/
def pivotRow (S : Finset ℕ) (N J b : ℕ) : ℚ :=
  if h : S.Nonempty then
    let p := S.max' h
    if g : (S.erase p).Nonempty then
      pivotEarnedLower S N J p ((S.erase p).min' g) b
    else 0
  else 0

theorem pivot_row_bounds {S : Finset ℕ} {N : ℕ} (J b : ℕ)
    (hs : S.Nonempty) (hk : 1 < S.card) (hv : ∀ p ∈ S, 0 < p)
    (hl : N*N < ∏ v ∈ S, v) (hu : (∏ v ∈ S, v) < (N+1)*(N+1)) :
    pivotRow S N J b ≤ insideRead N J S ∧
      (Even b → S.card ≤ b+5 → pivotRow S N J b = insideRead N J S) := by
  let p := S.max' hs
  have hp : p ∈ S := S.max'_mem hs
  have he : (S.erase p).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp]; exact Nat.sub_pos_of_lt hk)
  let q := (S.erase p).min' he
  have hq : q ∈ S.erase p := Finset.min'_mem _ he
  have hp0 := hv p hp
  have hq0 := hv q (Finset.mem_of_mem_erase hq)
  have hr : pivotRow S N J b = pivotEarnedLower S N J p q b := by
    rw [pivotRow,dite_eq_left hs]
    change (if g : (S.erase p).Nonempty then _ else _) = _
    rw [dite_eq_left he]
  rw [hr]
  constructor
  · rw [pivot_full_edges J hp hq hp0 hq0 hl hu,pivotEarnedLower]
    split
    · have hc := earned_cap ((S.erase p).erase q) (N/p) q b
      linarith only [hc]
    · exact le_rfl
  · exact pivot_earned_through J hp hq hp0 hq0
      (fun v h => Finset.min'_le _ _ (Finset.mem_of_mem_erase h))
      (fun v h => Finset.le_max' _ _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
      hl hu

def placedPivotRow (N J b x : ℕ) : ℚ :=
  let S := sharpFrontierSources N x
  if (∏ p ∈ S, p) = x then pivotRow S N J b else 0

theorem pivot_placed_floor {N x : ℕ} (J b : ℕ) (hn : 1 ≤ N)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    placedPivotRow N J b x ≤ placedInsideRead N J x (sharpFrontierSources N x) := by
  let S := sharpFrontierSources N x
  change (if (∏ p ∈ S, p) = x then pivotRow S N J b else 0) ≤ placedInsideRead N J x S
  rw [placedInsideRead]
  split
  · rename_i he
    have hv : ∀ p ∈ S, 0 < p := fun _ h => (Finset.mem_filter.mp h).2.1.pos
    have hk : 1 < S.card := by
      by_contra! h
      rcases S.eq_empty_or_nonempty with h'|h'
      · rw [h',Finset.prod_empty] at he
        nlinarith
      · have hg := le_antisymm h (Finset.card_pos.mpr h')
        obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hg
        have hm : p ∈ S := hp.symm ▸ Finset.mem_singleton_self p
        have hN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
        rw [hp,Finset.prod_singleton] at he
        nlinarith
    exact (pivot_row_bounds J b (Finset.card_pos.mp (Nat.zero_lt_of_lt hk)) hk hv
      (hl.trans_eq he.symm) (he.trans_lt hu)).1
  · exact le_rfl

/-- A lower prime count on every clipped set. The head is chosen by the set X.
Repeats keep their full physical correction. -/
theorem pivot_clipped_frame {N J : ℕ} (X : Finset ℕ) (b : ℕ)
    (hn : 1 ≤ N) (hj : 3 ≤ J) (hJ : Odd J)
    (hx : ∀ x ∈ X, N*N < x ∧ x < (N+1)*(N+1)) :
    (∑ t ∈ (pooledBank N).powerset, pooledCoefficient N J t *
        ((pooledHits X t).card:ℚ)) +
      (∑ x ∈ X, placedPivotRow N J b x) -
      (∑ x ∈ X, repeatSkin N x (sharpFrontierSources N x)) ≤
    ((X.filter Nat.Prime).card:ℚ) := by
  have h := inside_frame_floor X hn hj hJ hx
  have he := Finset.sum_le_sum (s := X) fun x hu =>
    pivot_placed_floor J b hn (hx x hu).1 (hx x hu).2
  linarith only [he,h]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
