module

public import DualWitness

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def dualOuter (N M x : ℕ) : ℚ :=
  (N.factorial:ℚ)*(packedSum (N/M) x + if packedNear N M x then (M:ℚ)*N else 0)

def dualPrice (N J a x : ℕ) : ℚ :=
  (↑N.factorial:ℚ)*N*(repBase J a x+(repFlex N x+packedExtra x))+dualOuter N 4096 x

theorem dual_dominates {N J a x : ℕ} (hn : 2 ≤ N) (ha : 2*J+17 ≤ a)
    (hl : N*N < x) (hu : x < (N+1)*(N+1)) :
    packedPaid N J a x ≤ dualPrice N J a x :=
  (packed_paid_bound (show 0 < N by linarith) ha hl hu).trans
    (add_le_add le_rfl (packed_outer_bound (show 0 < 4096 by norm_num) hn hl hu))

theorem dual_available (N J a x : ℕ) :
    (N.factorial:ℚ)*(packedSum (N/4096) x + repBase J a x*N) ≤ dualPrice N J a x := by
  have hv := add_nonneg (rep_flex_nonneg N x) (packed_extra_nonneg x)
  have ht := mul_nonneg (by positivity : (0:ℚ)≤↑N.factorial*N) hv
  unfold dualPrice dualOuter
  split
  · linarith only [ht,show 0 ≤ (N.factorial:ℚ)*(4096*N) by positivity]
  linarith only [ht]

theorem dual_nonneg (N J a x : ℕ) : 0 ≤ dualPrice N J a x := by
  have hr : 0 ≤ repBase J a x := by unfold repBase; split <;> positivity
  have hs := packed_sum_pos (N/4096) x
  exact le_trans (by positivity) (dual_available N J a x)

def dualRest (N J a b : ℕ) (l : Bool) (x : ℕ) : ℚ :=
  let V := taperedDebit N N.factorial x
  min (packedRest N J a b l x) (max (min V 0) (V-dualPrice N J a x))

theorem dual_retention (N J a b : ℕ) (l : Bool) (x : ℕ) :
    min (taperedDebit N N.factorial x) 0 ≤ dualRest N J a b l x ∧
    dualRest N J a b l x ≤ packedRest N J a b l x := by
  refine ⟨le_min ?_ (le_max_left _ _),min_le_left _ _⟩
  unfold packedRest conductorRest
  split
  · exact le_rfl
  split
  · exact le_rfl
  exact min_le_left _ _

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
