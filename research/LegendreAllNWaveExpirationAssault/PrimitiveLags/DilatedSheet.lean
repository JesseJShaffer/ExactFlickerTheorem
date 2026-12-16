import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N p : ℕ} {v w : ℕ × ℕ}

/-- All coordinate pairs with a common divisor. The label may be composite. -/
def dilatedSheet (N p : ℕ) : Finset (ℕ × ℕ) :=
  (range (N+1) ×ˢ range (N+1)).filter fun c =>
    c.1<c.2 ∧ c.1^2+c.2^2 ∈ shellSet N ∧ p ∣ c.1 ∧ p ∣ c.2

theorem dilated_read (h : v ∈ dilatedSheet N p) :
    v.1 < v.2 ∧ v.2 ≤ N ∧ N*N < v.1^2+v.2^2 ∧ v.1^2+v.2^2 ≤ N*N+2*N ∧
      p ∣ v.1 ∧ p ∣ v.2 := by
  obtain ⟨hb,hl,hu,h1,h2⟩ := mem_filter.mp h
  exact ⟨hl,Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hb).2),
    (mem_Ioc.mp hu).1,(mem_Ioc.mp hu).2,h1,h2⟩

theorem dilated_turn (hv : v ∈ dilatedSheet N p) (hw : w ∈ dilatedSheet N p)
    (hp : 4 ≤ p) (ha : v.1 ≤ w.1) : w.2 ≤ v.2 := by
  obtain ⟨h1,_,h3,_,_,h5⟩ := dilated_read hv
  obtain ⟨_,_,_,h4,_,h6⟩ := dilated_read hw
  by_contra! h
  have hb : v.2+p ≤ w.2 := by
    linarith only [Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub h6 h5),
      Nat.sub_add_cancel h.le]
  have hm : N ≤ 2*v.2 := by
    by_contra! e
    nlinarith only [h3,Nat.pow_le_pow_left h1.le 2,Nat.pow_le_pow_left e.le 2,
      Nat.zero_le (v.2^2)]
  have hh : v.2+4 ≤ w.2 := by linarith only [hp,hb]
  nlinarith only [h3,h4,hm,Nat.pow_le_pow_left ha 2,Nat.pow_le_pow_left hh 2,Nat.zero_le v.2]

theorem dilated_injective (hp : 4 ≤ p) :
    Set.InjOn (fun z : ℕ × ℕ => z.1) ↑(dilatedSheet N p) := by
  intro v hv w hw he
  exact Prod.ext he (le_antisymm (dilated_turn hw hv hp (le_of_eq he.symm))
    (dilated_turn hv hw hp (le_of_eq he)))

def lagPlace (N : ℕ) (v : ℕ × ℕ) := v.1+(N-v.2)

theorem lag_place_le (hv : v ∈ dilatedSheet N p) : lagPlace N v ≤ N := by
  obtain ⟨ha,hb,_⟩ := dilated_read hv
  exact (Nat.add_le_add_right ha.le (N-v.2)).trans_eq (Nat.add_sub_of_le hb)

theorem lag_place_shift (hv : v ∈ dilatedSheet N p) (hw : w ∈ dilatedSheet N p)
    {i j : ℕ} (hi : v.1+p*i=w.1) (hj : w.2+p*j=v.2) :
    lagPlace N v + p*(i+j) = lagPlace N w := by
  unfold lagPlace
  linarith only [hi,hj,Nat.sub_add_cancel (dilated_read hv).2.1,
    Nat.sub_add_cancel (dilated_read hw).2.1]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
