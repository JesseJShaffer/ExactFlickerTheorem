module

public import TangentArc

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



def tangentShort (T p u a b : ℕ) : Prop :=
  0 < b ∧ T*(a*p) ≤ T*(b*u)+2*u ∧ T*(b*u) ≤ T*(a*p)+2*u

instance tangentShortDec (T p u a b : ℕ) : Decidable (tangentShort T p u a b) := by
  unfold tangentShort
  infer_instance

theorem tangent_small_axis {T p u N a b c : ℕ} (hx : tangentPair N p u)
    (ht : 16384 ≤ T) (ha : 0<a) (hc : T ≤ 2*c)
    (he : c*(a*p) ≤ c*(b*u)+u) (hf : c*(b*u) ≤ c*(a*p)+u) :
    tangentShort T p u a b := by
  have h1 : T*(a*p) ≤ T*(b*u)+2*u := by
    rcases le_total (a*p) (b*u) with h|h
    · exact (Nat.mul_le_mul_left T h).trans (Nat.le_add_right _ _)
    linarith only [he,Nat.mul_le_mul_left (2*c-T) h, Nat.sub_add_cancel hc,
      Nat.mul_le_mul_right (a*p-b*u) hc, Nat.sub_add_cancel h,
      congrArg (fun z => z*T) (Nat.sub_add_cancel h),
      congrArg (fun z => z*(2*c)) (Nat.sub_add_cancel h)]
  have h2 : T*(b*u) ≤ T*(a*p)+2*u := by
    rcases le_total (b*u) (a*p) with h|h
    · exact (Nat.mul_le_mul_left T h).trans (Nat.le_add_right _ _)
    linarith only [hf,Nat.mul_le_mul_right (b*u-a*p) hc,
      congrArg (fun z => z*T) (Nat.sub_add_cancel h),
      congrArg (fun z => z*(2*c)) (Nat.sub_add_cancel h)]
  refine ⟨Nat.pos_of_ne_zero fun h => ?_,h1,h2⟩
  obtain ⟨_,_,hp,_,_,hu,_⟩ := hx
  subst b
  linarith only [h1,hp,hu,Nat.mul_le_mul ht (Nat.le_mul_of_pos_left p ha)]

theorem tangent_choice {N p u T G : ℕ} (hx : tangentPair N p u)
    (ht : 16384≤T) (hg : 2*G≤T)
    (he : ∀ a<G, ∀ b<G, ¬ tangentShort T p u a b) :
    ∃ a b c d,tangentFace T p u a b c d ∧ G≤a ∧ G≤c := by
  have hu := hx.2.2.2.1.trans hx.2.2.2.2.1.le
  obtain ⟨a,b,c,d,hf⟩ := tangent_face_exists (show 0<T by linarith) hu
  have hm := tangent_face_error hf
  refine ⟨a,b,c,d,hf,?_⟩
  obtain ⟨ha,hc,hb,hd,_,_,hs,_,hx',hy'⟩ := hf
  constructor
  · exact le_of_not_gt fun h => he a h b (hb.trans_lt h)
      (tangent_small_axis hx ht ha (by linarith) hm.1
        ((Nat.mul_le_mul_left c hx').trans (Nat.le_add_right _ _)))
  · exact le_of_not_gt fun h => he c h d (hd.trans_lt h)
      (tangent_small_axis hx ht hc (by linarith)
        ((Nat.mul_le_mul_left a hy').trans (Nat.le_add_right _ _)) hm.2)

theorem tangent_short_span {N p u q v T a b : ℕ} (hn : T^4≤N)
    (hx : tangentPair N p u) (hy : tangentPair N q v)
    (h : u≤v) (ha : a≤T) (he : tangentShort T p u a b)
    (hf : tangentShort T q v a b) :
    T*v ≤ T*u + 1024*N := by
  have hb := he.1
  have hu := hx.2.2.2.2.2.1
  have hv := hy.2.2.2.2.2.1
  have hs : T*a ≤ N := (Nat.mul_le_mul_left T ha).trans
    ((Nat.le_mul_self (T*T)).trans (by rwa [show T*T*(T*T)=T^4 by ring]))
  have hm : T*(b*v) ≤ T*(b*u)+1024*N := by
    linarith only [he.2.1,hf.2.2,hu,hv,hs,
      Nat.mul_le_mul_left (T*a) (tangent_short hx hy h)]
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
  linarith only [hm,Nat.mul_le_mul_left T (Nat.le_mul_of_pos_left w hb)]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
