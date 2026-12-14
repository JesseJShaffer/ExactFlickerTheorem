module

public import TangentBracket

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



theorem tangent_short {N p u q v : ℕ} (hx : tangentPair N p u)
    (hy : tangentPair N q v) (h : u≤v) : q ≤ p+2 := by
  obtain ⟨_,_,_,_,hu,_,hl,_⟩ := hx
  obtain ⟨_,_,_,_,_,_,_,hr⟩ := hy
  exact le_of_mul_le_mul_right (by linarith only [Nat.mul_le_mul_left q h,hu,hl,hr] : q*u ≤ (p+2)*u) (Nat.zero_lt_of_lt hu)

theorem tangent_arc {N p u q t B : ℕ} (hx : tangentPair N p u)
    (hy : tangentPair N q (u+t)) (ht : t ≤ B) (hb : B*B ≤ N) :
    q*u+p*t ≤ p*u+5*u ∧ p*u ≤ q*u+p*t+5*u := by
  have hq := tangent_short hx hy (Nat.le_add_right _ _)
  obtain ⟨_,_,_,_,hu,_,hl,hr⟩ := hx
  obtain ⟨_,_,_,he,_,_,hl',hr'⟩ := hy
  have hp : p ≤ q+t+2 := le_of_mul_le_mul_right
    (by linarith only [hu,hr,hl',Nat.mul_le_mul_right t (he.trans hu.le)] :
      p*u ≤ (q+t+2)*u) (Nat.zero_lt_of_lt hu)
  have hs := (Nat.mul_le_mul ht ht).trans hb
  have ht' : t ≤ N := (Nat.le_mul_self _).trans hs
  constructor <;> linarith only [hu,hl,hr,hl',hr',Nat.mul_le_mul_right t hp,
    Nat.mul_le_mul_right t hq,hs,ht']

theorem tangent_axis {u p q t a b c : ℕ} (hu : 0<u) (ht : t≤a*c)
    (hs : q*u+p*t ≤ p*u+5*u ∧ p*u ≤ q*u+p*t+5*u)
    (ha : c*(a*p) ≤ c*(b*u)+u) (hb : c*(b*u) ≤ c*(a*p)+u) (hc : 0<c) :
    a*q+b*t ≤ a*p+6*a ∧ a*p ≤ a*q+b*t+6*a := by
  have hh := Nat.mul_le_mul_right u ht
  have hw := Nat.mul_pos hc hu
  constructor
  · apply le_of_mul_le_mul_right _ hw
    linarith only [hh,Nat.mul_le_mul_right t hb,Nat.mul_le_mul_left (a*c) hs.1]
  · apply le_of_mul_le_mul_right _ hw
    linarith only [hh,Nat.mul_le_mul_right t ha,Nat.mul_le_mul_left (a*c) hs.2]

theorem tangent_box {N p u q t a b c d T : ℕ} (hx : tangentPair N p u)
    (hy : tangentPair N q (u+t)) (ht : t ≤ a*c) (hn : T^4 ≤ N)
    (hf : tangentFace T p u a b c d) :
    (a*q+b*t ≤ a*p+6*a ∧ a*p ≤ a*q+b*t+6*a) ∧
    (c*q+d*t ≤ c*p+6*c ∧ c*p ≤ c*q+d*t+6*c) := by
  have he := tangent_face_error hf
  obtain ⟨ha,hc,_,_,hl,hr,_,_,hy',hz⟩ := hf
  have hu := Nat.zero_lt_of_lt hx.2.2.2.2.1
  have hv := Nat.mul_le_mul hl hr
  have hs := tangent_arc hx hy ht ((Nat.mul_le_mul hv hv).trans (by
    rwa [show T*T*(T*T)=T^4 by ring]))
  exact ⟨tangent_axis hu ht hs he.1 ((Nat.mul_le_mul_left c hy').trans (Nat.le_add_right _ _)) hc,
    tangent_axis hu (by rwa [Nat.mul_comm c a]) hs
      ((Nat.mul_le_mul_left a hz).trans (Nat.le_add_right _ _)) he.2 ha⟩

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
