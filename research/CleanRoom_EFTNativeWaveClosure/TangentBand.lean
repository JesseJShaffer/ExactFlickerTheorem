module

public import TangentShort

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def tangentCluster (N : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ S, tangentPair N x.1 x.2

theorem tangent_short_card {S : Finset (ℕ × ℕ)} {N T a b : ℕ} (hn : T^4≤N)
    (ht : 0<T) (hx : tangentCluster N S) (ha : a≤T)
    (hs : ∀ x ∈ S,tangentShort T x.1 x.2 a b) :
    T*S.card ≤ 2100*N := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨x,hm,hl⟩ := Finset.exists_min_image S Prod.snd h
  let Y := 1024*N/T
  let V := Finset.Icc x.2 (x.2+Y)
  have hc : S.card ≤ (V ×ˢ Finset.range 2).card := by
    refine Finset.card_le_card_of_injOn (fun z => (z.2,z.1%2)) ?_ ?_
    · intro z hz
      have h₀ := hl z hz
      have h₁ := tangent_short_span hn (hx x hm) (hx z hz) h₀ ha (hs x hm) (hs z hz)
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h₀,?_⟩,
        Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))⟩
      have hw : z.2-x.2 ≤ Y := (Nat.le_div_iff_mul_le ht).mpr (by
        linarith only [h₁,congrArg (fun w => T*w) (Nat.sub_add_cancel h₀)])
      exact (Nat.sub_le_iff_le_add'.mp hw)
    · rintro ⟨p,u⟩ hp ⟨q,v⟩ hq eq
      change (u,p%2) = (v,q%2) at eq
      obtain ⟨rfl,he⟩ := Prod.mk.inj eq
      obtain ⟨_,_,_,_,hu,_,pl,pr⟩ := hx (p,u) hp
      obtain ⟨_,_,_,_,_,_,ql,qr⟩ := hx (q,u) hq
      dsimp only at hu pl pr ql qr
      have hu' := Nat.zero_lt_of_lt hu
      have h₁ : p < q+2 :=
        lt_of_mul_lt_mul_right (by linarith : p*u < (q+2)*u) (Nat.zero_le _)
      have h₂ : q < p+2 :=
        lt_of_mul_lt_mul_right (by linarith : q*u < (p+2)*u) (Nat.zero_le _)
      have hw : p/2=q/2 := by
        rcases lt_trichotomy (p/2) (q/2) with h|h|h
        · linarith only [he,h₂,Nat.mod_add_div p 2,Nat.mod_add_div q 2,h]
        · exact h
        · linarith only [he,h₁,Nat.mod_add_div p 2,Nat.mod_add_div q 2,h]
      exact Prod.ext (by dsimp; linarith only [hw,he,Nat.mod_add_div p 2,Nat.mod_add_div q 2]) rfl
  rw [Finset.card_product,Finset.card_range,Nat.card_Icc] at hc
  rw [show x.2+Y+1-x.2=Y+1 by rw [Nat.add_assoc,Nat.add_sub_cancel_left]] at hc
  have hv : T ≤ N := (Nat.le_self_pow (by norm_num : 4≠0) T).trans hn
  linarith only [Nat.mul_le_mul_left T hc,hv,show T*Y≤1024*N from Nat.mul_div_le _ _]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
