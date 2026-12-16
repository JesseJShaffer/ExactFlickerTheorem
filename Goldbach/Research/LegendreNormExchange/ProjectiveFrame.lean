import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
variable {p r : ℕ} {x y : ℤ}

/-- Affine classes 0 through p−1 and infinity p. The signed determinant
pair used below puts the two split directions at 0 and infinity. -/
def projectiveDirection (p : ℕ) (x y : ℤ) : ℕ :=
  if (p:ℤ) ∣ y then p else ((x*Int.gcdB p y) % (p:ℤ)).toNat

theorem projective_affine (hp : p.Prime) (hy : ¬(p:ℤ) ∣ y) :
    projectiveDirection p x y < p ∧
    (p:ℤ) ∣ x-y*(projectiveDirection p x y:ℤ) := by
  have h0 : (0:ℤ)<p := by exact_mod_cast hp.pos
  have h1 : Int.gcd p y = 1 := by
    change Nat.gcd (p:ℤ).natAbs y.natAbs = 1
    rw [Int.natAbs_natCast]
    exact hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hy)
  have h2 := Int.gcd_eq_gcd_ab p y
  rw [h1,Nat.cast_one] at h2
  rw [projectiveDirection,ite_eq_right hy]
  have hn := Int.emod_nonneg (x*Int.gcdB p y) h0.ne'
  refine ⟨(Int.toNat_lt hn).mpr (Int.emod_lt_of_pos _ h0),?_⟩
  rw [Int.toNat_of_nonneg hn,show x-y*(x*Int.gcdB p y%(p:ℤ)) =
    p*(x*Int.gcdA p y)+y*(x*Int.gcdB p y-x*Int.gcdB p y%(p:ℤ)) by
      linear_combination x*h2]
  exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right Int.dvd_self_sub_emod _)

theorem projective_poles (hp : p.Prime) (x y : ℤ) :
    projectiveDirection p x y ≤ p ∧ ((projectiveDirection p x y = 0 ∨
      projectiveDirection p x y = p) ↔ (p:ℤ) ∣ x ∨ (p:ℤ) ∣ y) := by
  by_cases hy : (p:ℤ) ∣ y
  · simp [projectiveDirection,hy]
  obtain ⟨hl,hd⟩ := projective_affine (x:=x) hp hy
  refine ⟨hl.le,?_⟩
  rw [or_iff_left hl.ne,or_iff_left hy]
  constructor
  · intro hz
    simpa [hz] using hd
  intro hx
  have h := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ((dvd_sub_right hx).mp hd)
  exact Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.mp (h.resolve_left hy)) hl

def projectiveComb (p r : ℕ) := wOrth (p+1) r 0 + wOrth (p+1) r p

theorem projective_comb_read (hp : 0<p) (hr : r≤p) :
    projectiveComb p r = if r=0 ∨ r=p then (p:ℤ)-1 else -2 := by
  rw [projectiveComb,wOrth,wOrth,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr),
    Nat.zero_mod,Nat.mod_eq_of_lt (Nat.lt_succ_self p),Nat.cast_add,Nat.cast_one]
  by_cases h0 : r=0
  · simp only [h0,ne_of_lt hp,ite_true,true_or,ite_false]
    ring
  by_cases h1 : r=p <;> simp only [h0,h1,ite_false,ite_true,or_true,false_or,hp.ne'] <;> ring

theorem projective_frame (p : ℤ) :
    2*(p-1)+(p-1)*(-2)=0 ∧
    2*(p-1)^2+(p-1)*(-2)^2 = 2*(p+1)*(p-1) := by
  obtain ⟨hz,hd,hc⟩ := fdm_carrier_frame_identities (p+1)
  constructor
  · linear_combination 2*hz
  linear_combination 2*hd + 2*hc

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
