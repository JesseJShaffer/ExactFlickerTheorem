module

public import TangentResidue

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def tangentHit (f : ℕ) (x : ℤ) : ℚ := if (f:ℤ) ∣ x then 1 else 0

theorem tangent_hit_cycle {f : ℕ} (hf : 0<f) (g : ℕ) :
    (∑ i ∈ Finset.range (f*g), tangentHit f i) = (g:ℚ) := by
  let S := (Finset.range (f*g)).filter fun i : ℕ => (f:ℤ)∣(i:ℤ)
  have he : S = (Finset.range g).image (fun j => f*j) := by
    ext i
    simp only [S,Finset.mem_filter,Finset.mem_range,Int.natCast_dvd_natCast,Finset.mem_image]
    constructor
    · rintro ⟨hl,j,rfl⟩
      exact ⟨j,lt_of_mul_lt_mul_left hl (Nat.zero_le _),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hj hf,dvd_mul_right _ _⟩
  have hh : S.card=g := by
    rw [he,Finset.card_image_of_injective _ (fun i j e => Nat.eq_of_mul_eq_mul_left hf e),
      Finset.card_range]
  unfold tangentHit
  rw [← Finset.sum_filter,Finset.sum_const]
  change S.card • (1:ℚ) = g
  simp [hh]

theorem tangent_hit_slot {m f : ℕ} (hm : 0<m) (hd : f∣m) (x : ℤ) :
    tangentHit f x = tangentHit f (tangentSlot m x) := by
  unfold tangentHit
  rw [tangent_slot_cast hm]
  have hh : (f:ℤ) ∣ (m:ℤ) := by exact_mod_cast hd
  simp only [Int.dvd_iff_emod_eq_zero,Int.emod_emod_of_dvd x hh]

def tangentCell (a b c d f g : ℕ) (P U : ℤ) (i j : ℕ) : ℚ :=
  tangentHit f (tangentX b d P i j)*tangentHit g (tangentY a c U i j)

theorem tangent_cycle {a b c d f g : ℕ} (he : a*d=b*c+1)
    (hf : 0<f) (hg : 0<g) (P U : ℤ) :
    (∑ i ∈ Finset.range (f*g),∑ j ∈ Finset.range (f*g),
      tangentCell a b c d f g P U i j) = (f:ℚ)*g := by
  let m := f*g
  let E := Finset.range m ×ˢ Finset.range m
  let H (z : ℕ × ℕ) := tangentHit f z.1*tangentHit g z.2
  let F (z : ℕ × ℕ) := tangentCell a b c d f g P U z.1 z.2
  have hm : 0<m := Nat.mul_pos hf hg
  have ht : Set.MapsTo (tangentRotate a b c d m P U) (↑E) (↑E) := fun _ _ =>
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (tangent_slot_lt hm _),
      Finset.mem_range.mpr (tangent_slot_lt hm _)⟩
  have hi := tangent_rotate_inj he hm P U
  have hs : (∑ z∈E,F z) = ∑ z∈E,H z := by
    refine Finset.sum_nbij _ ht hi (Finset.surjOn_of_injOn_of_card_le _ ht hi le_rfl)
      (fun z _ => ?_)
    exact congrArg₂ (· * ·) (tangent_hit_slot hm (dvd_mul_right f g) _)
      (tangent_hit_slot hm (dvd_mul_left g f) _)
  rw [Finset.sum_product,Finset.sum_product] at hs
  refine hs.trans ?_
  dsimp only [H,m]
  simp only [← Finset.mul_sum,← Finset.sum_mul,tangent_hit_cycle hf]
  rw [mul_comm f g,tangent_hit_cycle hg,mul_comm]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
