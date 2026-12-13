module

public import QuadShape

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- The late terminal as an ordered physical pair. -/
def tangentPair (N p u : ℕ) : Prop :=
  p.Prime ∧ u.Prime ∧ N < 64*p ∧ p ≤ N ∧ N < u ∧ u ≤ 128*N ∧
  N*N < p*u ∧ p*u ≤ N*N+2*N

def tangentFace (T p u a b c d : ℕ) : Prop :=
  0<a ∧ 0<c ∧ b≤a ∧ d≤c ∧ a≤T ∧ c≤T ∧ T<a+c ∧
  a*d=b*c+1 ∧ b*u≤a*p ∧ c*p≤d*u

private theorem tangent_refine (T p u : ℕ) (k : ℕ) {a b c d : ℕ}
    (ha : 0<a) (hc : 0<c) (hb : b≤a) (hd : d≤c) (hl : a≤T) (hr : c≤T)
    (hx : a*d=b*c+1) (hy : b*u≤a*p) (hz : c*p≤d*u) (hk : T<k+a+c) :
    ∃ A B C D, tangentFace T p u A B C D := by
  induction k generalizing a b c d with
  | zero => exact ⟨a,b,c,d,ha,hc,hb,hd,hl,hr,by linarith,hx,hy,hz⟩
  | succ k ih =>
    rcases lt_or_ge T (a+c) with ht|ht
    · exact ⟨a,b,c,d,ha,hc,hb,hd,hl,hr,ht,hx,hy,hz⟩
    have hh := Nat.add_le_add hb hd
    rcases le_total ((b+d)*u) ((a+c)*p) with h|h
    · exact ih (Nat.add_pos_left ha c) hc hh hd ht hr
        (by linarith only [hx]) h hz (by linarith)
    · exact ih ha (Nat.add_pos_left ha c) hb hh hl ht
        (by linarith only [hx]) hy h (by linarith)

theorem tangent_face_exists {T p u : ℕ} (ht : 0<T) (hp : p≤u) :
    ∃ a b c d, tangentFace T p u a b c d :=
  tangent_refine T p u T (a:=1) (b:=0) (c:=1) (d:=1) Nat.zero_lt_one Nat.zero_lt_one
    (Nat.zero_le _) le_rfl ht ht rfl (by simp) (by simpa) (by linarith)

theorem tangent_face_error {T p u a b c d : ℕ} (hf : tangentFace T p u a b c d) :
    c*(a*p) ≤ c*(b*u)+u ∧ a*(d*u) ≤ a*(c*p)+u := by
  obtain ⟨_,_,_,_,_,_,_,hx,hy,hz⟩ := hf
  constructor <;> linarith only [Nat.mul_le_mul_left a hz,Nat.mul_le_mul_left c hy,
    congrArg (fun z => z*u) hx]

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
