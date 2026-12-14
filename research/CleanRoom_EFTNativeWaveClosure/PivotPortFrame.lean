module

public import PivotPortIdentity

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section


/-- Odd labels supply credit. Only this part can be omitted. -/
def portCap (N x b : ℕ) (t : Finset ℕ) : ℚ :=
  if Odd t.card ∧ b < t.card then 0 else portPrice N x t

theorem port_cap_dominates (N x b : ℕ) (t : Finset ℕ) :
    portPrice N x t ≤ portCap N x b t := by
  rw [portCap]
  split
  next h =>
    simp only [portPrice,h.1.neg_one_pow]
    split <;> norm_num
  next => exact le_rfl

def portColumn (N : ℕ) (X : Finset ℕ) (t : Finset ℕ) (w : ℕ → Finset ℕ → ℚ) : ℚ :=
  (if (∏ p ∈ t, p) ≤ N then (-1:ℚ)^t.card else 0) * (pooledHits X t).card -
    ∑ x ∈ pooledHits X t, w x t

theorem port_swap (N : ℕ) (X : Finset ℕ) (w : ℕ → Finset ℕ → ℚ)
    (hl : ∀ x ∈ X, N*N < x) :
    (∑ t ∈ (pooledBank N).powerset, portColumn N X t w) =
    ∑ x ∈ X, (fullShadowLow (sharpFrontierSources N x) N -
      ∑ t ∈ (sharpFrontierSources N x).powerset, w x t) := by
  let fee (x : ℕ) (t : Finset ℕ) : ℚ :=
    (-1:ℚ)^t.card * (if (∏ p ∈ t, p) ≤ N then 1 else 0) - w x t
  have he (t : Finset ℕ) : portColumn N X t w =
      ∑ x ∈ X, if (∏ p ∈ t, p) ∣ x then fee x t else 0 := by
    rw [← Finset.sum_filter]
    change portColumn N X t w = ∑ x ∈ pooledHits X t, fee x t
    unfold fee portColumn
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    split <;> ring
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hh : ((pooledBank N).powerset.filter fun t => (∏ p ∈ t, p) ∣ x) =
      (sharpFrontierSources N x).powerset := by
    ext t
    rw [Finset.mem_filter]
    exact ⟨fun h => (port_short_label (hl x hx) h.1).mp h.2,fun h => by
      have ht : t ∈ (pooledBank N).powerset := Finset.mem_powerset.mpr (by
        intro p hp
        obtain ⟨hm,hp'⟩ := Finset.mem_filter.mp (Finset.mem_powerset.mp h hp)
        exact Finset.mem_filter.mpr ⟨hm,hp'.1⟩)
      exact ⟨ht,(port_short_label (hl x hx) ht).mpr h⟩⟩
  rw [← Finset.sum_filter,hh]
  simp only [fee,fullShadowLow,shadowDivisorWeight,Finset.sum_sub_distrib]

/-- The physical prime count on any clipped frame. Even the correction
has only short labels and can be read from the two cofactor heads. -/
theorem port_frame_exact {N : ℕ} (X : Finset ℕ) (hn : 1 ≤ N)
    (hx : ∀ x ∈ X, N*N < x ∧ x < (N+1)*(N+1)) :
    (∑ t ∈ (pooledBank N).powerset, portColumn N X t (portPrice N)) =
    ((X.filter Nat.Prime).card:ℚ) := by
  rw [port_swap N X _ (fun x h => (hx x h).1)]
  have hh : ((X.filter Nat.Prime).card:ℚ) =
      ∑ x ∈ X, if x.Prime then (1:ℚ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [hh]
  exact Finset.sum_congr rfl fun x h => port_signed_row hn (hx x h).1 (hx x h).2

theorem port_frame_floor {N : ℕ} (X : Finset ℕ) (b : ℕ) (hn : 1 ≤ N)
    (hx : ∀ x ∈ X, N*N < x ∧ x < (N+1)*(N+1)) :
    (∑ t ∈ (pooledBank N).powerset, portColumn N X t (fun x => portCap N x b)) ≤
    ((X.filter Nat.Prime).card:ℚ) := by
  rw [← port_frame_exact X hn hx]
  refine Finset.sum_le_sum fun t _ => ?_
  unfold portColumn
  have he := Finset.sum_le_sum (s := pooledHits X t)
    (fun x _ => port_cap_dominates N x b t)
  linarith only [he]

/-- Passing an active gate forces a full order gap for every
prime label of the short product. -/
theorem port_order_gap {t : Finset ℕ} {N u j : ℕ}
    (ht : t ∈ (pooledBank N).powerset)
    (hn : 1 ≤ N) (hl : N*N < (∏ p ∈ t, p)*u)
    (hg : portGate N (∏ p ∈ t, p) u) (hj : 0 < j) (hc : j ≤ t.card) :
    N^j < (∏ p ∈ t, p)^(j+1) ∧ u.minFac^(j+2) < (∏ p ∈ t, p)*u := by
  have hm : ∀ p ∈ t, p.Prime :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hp)).2
  have hp : 0 < ∏ p ∈ t, p := Finset.prod_pos fun p h => (hm p h).pos
  apply port_rank_wall hn hp hl hg hj
  have hle : (∏ p ∈ t, p).minFac ^ t.card ≤ ∏ p ∈ t, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p h =>
      Nat.minFac_le_of_dvd (hm p h).two_le (Finset.dvd_prod_of_mem id h)
  have hpos := (Nat.zero_le _).trans_lt hg.2.2
  exact (Nat.pow_lt_pow_left hg.2.2 hj.ne').trans_le ((Nat.pow_le_pow_right hpos hc).trans hle)

theorem port_omission_support {t : Finset ℕ} {N u : ℕ}
    (ht : t ∈ (pooledBank N).powerset) (hn : 1 ≤ N) (hl : N*N < (∏ p ∈ t, p)*u)
    (hg : portGate N (∏ p ∈ t, p) u) (ho : Odd t.card) (hc : 3 < t.card) :
    N^5 < (∏ p ∈ t, p)^6 ∧ u.minFac^7 < (∏ p ∈ t, p)*u := by
  obtain ⟨i,hi⟩ := ho
  have hj : 2 ≤ i := by linarith
  exact port_order_gap ht hn hl hg (j := 5) (by norm_num) (by linarith)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
