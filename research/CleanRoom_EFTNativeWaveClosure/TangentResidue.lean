module

public import TangentExceptions

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def tangentX (b d : ℕ) (P : ℤ) (i j : ℕ) : ℤ := P+d*(i:ℤ)-b*(j:ℤ)
def tangentY (a c : ℕ) (U : ℤ) (i j : ℕ) : ℤ := U+a*(j:ℤ)-c*(i:ℤ)

theorem tangent_inverse {a b c d : ℕ} (h : a*d=b*c+1) (P U : ℤ) (i j : ℕ) :
    (a:ℤ)*tangentX b d P i j+b*tangentY a c U i j=a*P+b*U+i ∧
    (c:ℤ)*tangentX b d P i j+d*tangentY a c U i j=c*P+d*U+j := by
  have hw : (a:ℤ)*d=b*(c:ℤ)+1 := by exact_mod_cast h
  unfold tangentX tangentY
  constructor
  · linear_combination (i:ℤ)*hw
  · linear_combination (j:ℤ)*hw

def tangentSlot (m : ℕ) (x : ℤ) := (x%(m:ℤ)).toNat

theorem tangent_slot_cast {m : ℕ} (hm : 0<m) (x : ℤ) :
    (tangentSlot m x:ℤ) = x%m := Int.toNat_of_nonneg
      (Int.emod_nonneg x (by exact_mod_cast hm.ne'))

theorem tangent_slot_lt {m : ℕ} (hm : 0<m) (x : ℤ) :
    tangentSlot m x < m := by
  have he := Int.emod_lt x (show (m:ℤ)≠0 by exact_mod_cast hm.ne')
  rw [← tangent_slot_cast hm,Int.natAbs_natCast] at he
  exact_mod_cast he

theorem tangent_slot_eq {m : ℕ} (hm : 0<m) {x y : ℤ}
    (h : tangentSlot m x = tangentSlot m y) : x ≡ y [ZMOD (m:ℤ)] := by
  change x%(m:ℤ)=y%(m:ℤ)
  rw [← tangent_slot_cast hm,← tangent_slot_cast hm,h]

theorem tangent_cancel_offset {i j m : ℕ} {x : ℤ} (hi : i<m) (hj : j<m)
    (h : x+i ≡ x+j [ZMOD (m:ℤ)]) : i=j := by
  have hu := h.sub (Int.ModEq.refl x)
  rw [add_sub_cancel_left,add_sub_cancel_left] at hu
  change (i:ℤ)%m=(j:ℤ)%m at hu
  rw [← Int.natCast_emod,← Int.natCast_emod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hu
  exact_mod_cast hu

def tangentRotate (a b c d m : ℕ) (P U : ℤ) (z : ℕ × ℕ) :=
  (tangentSlot m (tangentX b d P z.1 z.2),tangentSlot m (tangentY a c U z.1 z.2))

theorem tangent_rotate_inj {a b c d m : ℕ} (he : a*d=b*c+1)
    (hm : 0<m) (P U : ℤ) : Set.InjOn (tangentRotate a b c d m P U)
      (↑(Finset.range m ×ˢ Finset.range m) : Set (ℕ × ℕ)) := by
  rintro ⟨i,j⟩ hi ⟨k,l⟩ hk huv
  simp only [Finset.mem_coe,Finset.mem_product,Finset.mem_range] at hi hk
  obtain ⟨hx,hy⟩ := Prod.mk.inj huv
  have f := tangent_slot_eq hm hx
  have g := tangent_slot_eq hm hy
  dsimp only at f g
  have h1 := (f.mul_left a).add (g.mul_left b)
  have h2 := (f.mul_left c).add (g.mul_left d)
  rw [(tangent_inverse he P U i j).1,(tangent_inverse he P U k l).1] at h1
  rw [(tangent_inverse he P U i j).2,(tangent_inverse he P U k l).2] at h2
  exact Prod.ext (tangent_cancel_offset hi.1 hk.1 h1) (tangent_cancel_offset hi.2 hk.2 h2)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
