module

public import LiftedOuterBank

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def liftedDue (N J a x : ℕ) : ℚ := dualPrice N J a x + 6*dualOuter N 4096 x

def liftedSurplus (N J a x : ℕ) : ℚ :=
  let R := liftedRest N (liftedCut N) x
  max (min R 0) (R-liftedDue N J a x)

theorem lifted_due_nonneg (N J a x : ℕ) :
    dualPrice N J a x ≤ liftedDue N J a x := by
  have hf := packed_sum_pos (N/4096) x
  unfold liftedDue dualOuter
  apply le_add_of_nonneg_right
  split <;> positivity

theorem lifted_receipt (N J a x : ℕ) :
    liftedRest N (liftedCut N) x ≤ liftedSurplus N J a x+liftedDue N J a x ∧
    liftedSurplus N J a x ≤ liftedRest N (liftedCut N) x := by
  have hf := (dual_nonneg N J a x).trans (lifted_due_nonneg N J a x)
  exact ⟨sub_le_iff_le_add.mp (le_max_right _ _),
    max_le (min_le_left _ _) (sub_le_self _ hf)⟩

theorem lifted_due_clip {N J a i : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hj : 3 ≤ J) (ha : 2*J+17 ≤ a) (hs : 2^(5*slotOctave J (1600*a)) ≤ N)
    (hi : i ∈ Finset.range N) :
    10000*(∑ j ∈ Finset.range N,liftedDue N J a (N*N+i+j+1)) ≤
      122*((↑N.factorial:ℚ)*N*N) := by
  simp only [liftedDue,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [dual_clip hn hj ha hs hi,dual_outer_clip (i:=i) hj ha hs]

theorem lifted_exterior_price {N J a x : ℕ} (hn : 5757600 ≤ Nat.log 2 N)
    (hN : 2 ≤ N) (hl : N*N < x) (hh : x < (N+1)*(N+1)) (hx : packedExterior N x) :
    liftedRest N (liftedCut N) x-liftedDue N J a x ≤ taperedDebit N N.factorial x-dualPrice N J a x := by
  obtain ⟨p,hp,hg⟩ := hx
  obtain ⟨hpr,⟨u,he⟩,_⟩ := Nat.mem_primeFactors.mp hp
  have hu : 0 < u := Nat.pos_of_mul_pos_left (show 0 < p*u by rw [← he]; exact Nat.zero_lt_of_lt hl)
  have hv : u ≤ N := by
    by_contra! h
    exact hh.not_ge ((Nat.mul_le_mul hg h).trans_eq he.symm)
  have ha := lifted_outer_bank hn le_rfl hpr hg hu hv
  rw [← he] at ha
  have hb := lifted_outer_labels (M:=4096) (by norm_num) hN hh hpr hg he hu hv
  unfold liftedRest liftedDue
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℚ) N.factorial),hb]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
