module

public import TangentPrice

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def tangentPos (a b p u : ℕ) (z : ℕ × ℕ) :=
  a*z.1+b*(z.2-u)+6*a-a*p

def tangentMark (a b c d p u : ℕ) (z : ℕ × ℕ) :=
  (tangentPos a b p u z,tangentPos c d p u z)

theorem tangent_pos {p u q t a b : ℕ} (ha : 0<a)
    (h : a*q+b*t ≤ a*p+6*a ∧ a*p ≤ a*q+b*t+6*a) :
    tangentPos a b p u (q,u+t)<13*a ∧
    (tangentPos a b p u (q,u+t):ℤ)=a*(q:ℤ)+b*(t:ℤ)+6*a-a*(p:ℤ) := by
  simp only [tangentPos,Nat.add_sub_cancel_left]
  have hs := Nat.sub_add_cancel h.2
  constructor
  · linarith only [ha,h.1,hs]
  · rw [Nat.cast_sub h.2]
    push_cast
    rfl

theorem tangent_placed {p u a b c d N T : ℕ} (hx : tangentPair N p u)
    (hf : tangentFace T p u a b c d) (hn : T^4 ≤ N)
    {z : ℕ × ℕ} (hy : tangentPair N z.1 z.2) (hl : u≤z.2) (hr : z.2<u+a*c) :
    let w := tangentMark a b c d p u z
    w ∈ Finset.range (13*a) ×ˢ Finset.range (13*c) ∧
    tangentX b d ((p:ℤ)-6) w.1 w.2 = z.1 ∧ tangentY a c u w.1 w.2 = z.2 := by
  obtain ⟨q,v⟩ := z
  dsimp only at hy hl hr ⊢
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  have hs := tangent_box hx hy (by linarith only [hr] : t≤a*c) hn hf
  have h1 := tangent_pos (u:=u) hf.1 hs.1
  have h2 := tangent_pos (u:=u) hf.2.1 hs.2
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1.1,Finset.mem_range.mpr h2.1⟩,?_⟩
  have had : (a:ℤ)*d=b*(c:ℤ)+1 := by exact_mod_cast hf.2.2.2.2.2.2.2.1
  dsimp only [tangentMark,tangentX,tangentY]
  rw [h1.2,h2.2,Nat.cast_add]
  constructor
  · linear_combination ((q:ℤ)+6-p)*had
  · linear_combination (t:ℤ)*had

theorem tangent_mask_map {a b c d p u D : ℕ} {S : Finset (ℕ × ℕ)}
    (hh : 1≤D)
    (hp : ∀ z∈S, z.1.Prime ∧ D<z.1 ∧ z.2.Prime ∧ D<z.2)
    (hf : ∀ z∈S,
                  let w := tangentMark a b c d p u z
                  w ∈ Finset.range (13*a) ×ˢ Finset.range (13*c) ∧
                  tangentX b d ((p:ℤ)-6) w.1 w.2 = z.1 ∧ tangentY a c u w.1 w.2 = z.2) :
    (S.card:ℚ) ≤ tangentSum (13*a) (13*c) (tangentPlane D a b c d ((p:ℤ)-6) u) := by
  let F (w : ℕ × ℕ) := tangentPlane D a b c d ((p:ℤ)-6) u w.1 w.2
  let I := Finset.range (13*a) ×ˢ Finset.range (13*c)
  have hi : Set.InjOn (tangentMark a b c d p u) ↑S := by
    intro z hz y hy h
    have h1 := (hf z hz).2
    rw [h] at h1
    have h2 := (hf y hy).2
    exact Prod.ext (Int.ofNat_inj.mp (h1.1.symm.trans h2.1))
      (Int.ofNat_inj.mp (h1.2.symm.trans h2.2))
  have hw : (∑ _∈S,(1:ℚ)) ≤ ∑ w∈I,F w := by
    refine Finset.sum_le_sum_of_injOn _ hi ?_ ?_ ?_
    · exact Finset.image_subset_iff.mpr fun z hz => (hf z hz).1
    · intro z hz
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hp z hz
      unfold F tangentPlane
      rw [(hf z hz).2.1,(hf z hz).2.2,tangent_mask_one h₁ hh h₂,tangent_mask_one h₃ hh h₄]
      norm_num
    · intro w _ _
      unfold F tangentPlane
      rw [tangent_mask_square,tangent_mask_square]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [Finset.sum_product] at hw
  simpa only [F,tangentSum,Finset.sum_const,nsmul_eq_mul,mul_one] using hw

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
