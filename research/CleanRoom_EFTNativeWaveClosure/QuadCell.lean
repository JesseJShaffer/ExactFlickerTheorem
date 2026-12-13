module

public import QuadMean

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def quadCell (N q x : ℕ) : ℚ :=
  slotBond N q 1 / ((q:ℚ)*(slotH (N/q)-1)^2) * quadRay (N/q) q x

def quadBank (N Q x : ℕ) : ℚ :=
  ∑ q ∈ rungPrimes Q,quadCell N q x

def quadRest (N Q x : ℕ) : ℚ :=
  taperedDebit N N.factorial x - (N.factorial:ℚ)*N*quadBank N Q x

theorem quad_uniform_cell {N q : ℕ} (hn : 0 < N) (hq : 0 < q) (hh : 2 ≤ N/q)
    (hs : 105 ≤ slotH (N/q)-1) (L : ℕ) :
    phaseTriangle L N (quadCell N q) ≤
      893/432*(N:ℚ)^2 * (slotCenter N q / q) / (slotH (N/q)-1) := by
  let h := N/q
  have hv := lifted_height hh
  have hu := quad_triangle_upper hq (show 0<h by unfold h;linarith) (Nat.mul_div_le N q) L
  have he : phaseTriangle L N (quadCell N q) =
      slotBond N q 1 / ((q:ℚ)*(slotH h-1)^2) * phaseTriangle L N (quadRay h q) := by
    simp only [phaseTriangle,quadCell,Finset.mul_sum,h]
  have hw := dual_bond_pos hn hq (show 0<1 by norm_num)
  have hd := sub_nonneg.mp (slot_center_range hn hq (show 0<1 by norm_num)
    (by rw [mul_one]; nlinarith [Nat.mul_div_le N q])).1
  have hb : 2*(slotH h-1)+7/2 ≤ 893/432*(slotH h-1) := by unfold h; linarith only [hs]
  rw [he]
  calc
    _ ≤ slotBond N q 1 / ((q:ℚ)*(slotH h-1)^2) * (893/432*(slotH h-1)*(N:ℚ)^2) :=
      mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right hb (by positivity)))
        (by positivity)
    _ = 893/432*(N:ℚ)^2 * (slotBond N q 1 / q) / (slotH h-1) := by
      change 0 < slotH h-1 at hv
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hd (Nat.cast_nonneg _)) (by positivity)) hv.le


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
