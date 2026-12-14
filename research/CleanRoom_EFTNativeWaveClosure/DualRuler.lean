module

public import DualPair

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem dual_stride {N q d e : ℕ} (hn : 0 < N) (hq : 0 < q)
    (hd : 0 < d) (hle : d ≤ e) : slotBond N q e ≤ slotBond N q d := by
  have he := hd.trans_le hle
  have hh := slot_bond_mono (d:=d*e) (Nat.mul_pos hd hn) hq (Nat.mul_pos hd he)
    (Nat.mul_le_mul_right N hle)
  unfold slotBond at hh
  rw [slotG_scale N e hd,mul_left_comm q d,slotG_scale N (q*e) hd,
    mul_comm d e,slotG_scale N d he,show d*(q*e)=e*(q*d) by ac_rfl,slotG_scale N (q*d) he] at hh
  exact hh

def dualMultiplicity (n i : ℕ) : ℚ :=
  (i.factorial:ℚ)*(n-i).factorial

theorem dual_multiplier {i n : ℕ} (hi : 0 < i) :
    (i:ℚ)*dualMultiplicity (n-1) (i-1) = dualMultiplicity n i := by
  have h : n-1-(i-1)=n-i := by
    rw [Nat.sub_sub, Nat.add_sub_of_le hi]
  have hf := Nat.factorial_succ (i-1)
  rw [Nat.sub_add_cancel hi] at hf
  unfold dualMultiplicity
  rw [h,hf,Nat.cast_mul,mul_assoc]

def dualChains (T : Finset ℕ) (f : ℕ → ℚ) : ℚ :=
  ∑ t ∈ T.powerset,dualMultiplicity T.card t.card*f (rayProduct t)

theorem dual_lift_one {T : Finset ℕ} {p : ℕ} (hp : p ∈ T) (f : ℕ → ℚ) :
    dualChains (T.erase p) (fun d => f (p*d)) =
    ∑ t ∈ T.powerset, if p ∈ t then
      dualMultiplicity (T.card-1) (t.card-1)*f (rayProduct t) else 0 := by
  rw [dualChains,← Finset.sum_filter]
  refine Finset.sum_bij' (fun s _ => insert p s) (fun t _ => t.erase p) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp
      ((Finset.mem_powerset.mp hs).trans (Finset.erase_subset _ _))),Finset.mem_insert_self _ _⟩
  · intro t ht
    obtain ⟨ht,_⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_powerset.mpr (Finset.erase_subset_erase p (Finset.mem_powerset.mp ht))
  · intro s hs
    exact Finset.erase_insert (fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hs h)).1 rfl)
  · exact fun _ ht => Finset.insert_erase (Finset.mem_filter.mp ht).2
  intro s hs
  have hn : p ∉ s := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hs h)).1 rfl
  rw [Finset.card_erase_of_mem hp,Finset.card_insert_of_notMem hn,Nat.add_sub_cancel,
    rayProduct,rayProduct,Finset.prod_insert hn]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
