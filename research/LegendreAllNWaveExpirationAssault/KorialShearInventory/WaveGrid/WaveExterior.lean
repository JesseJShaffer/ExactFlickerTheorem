import WaveRadii
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open CubicRSCTrapezoidGrammar
variable {y z R x d e : ℕ}

/-- An ordered rectangle with unequal screens. Either square boundary is allowed. -/
def exteriorDigit (z y R x d : ℕ) : Prop :=
  z < d ∧ d ≤ x/d ∧ d ∣ x ∧ waveGate y R d ∧ isZRough z (x/d)

instance instExteriorDigit (z y R x d : ℕ) : Decidable (exteriorDigit z y R x d) := by
  unfold exteriorDigit
  infer_instance

theorem exterior_long_prime (hz : 1 ≤ z) (hx : x < (z+1)^3)
    (hd : exteriorDigit z y R x d) : (x/d).Prime := by
  have hd1 := hz.trans_lt hd.1
  have hu := hd1.trans_le hd.2.1
  have he := Nat.mul_div_cancel' hd.2.2.1
  by_contra hn
  have hh : (z+1)^2 ≤ x/d :=
    (Nat.pow_le_pow_left (show z+1 ≤ (x/d).minFac from above_head hu hd.2.2.2.2) 2).trans
      (Nat.minFac_sq_le_self (by linarith) hn)
  exact hx.not_ge (by rw [← he,pow_succ']
                      exact Nat.mul_le_mul hd.1 hh)

theorem exterior_unique (hz : 1 ≤ z) (hx : x < (z+1)^3)
    (hd : exteriorDigit z y R x d) (he : exteriorDigit z y R x e) : d=e := by
  have hd' := Nat.mul_div_cancel' hd.2.2.1
  have he' := Nat.mul_div_cancel' he.2.2.1
  have hu := exterior_long_prime hz hx hd
  have hv := exterior_long_prime hz hx he
  have hl : x/d ∣ e*(x/e) := he'.symm ▸ (show x/d ∣ x from ⟨d,by rw [mul_comm,hd']⟩)
  rcases hu.dvd_mul.mp hl with h | h
  · have hed := Nat.le_of_dvd (Nat.zero_le z |>.trans_lt he.1) h
    have hde := hd.2.1.trans hed
    have hge := hed.trans he.2.1
    exact le_antisymm hde (le_of_not_gt fun heq =>
      (Nat.mul_lt_mul_of_lt_of_le heq hge hv.pos).ne (hd'.trans he'.symm))
  · have hq := (Nat.prime_dvd_prime_iff_eq hu hv).mp h
    rw [hq] at hd'
    exact Nat.eq_of_mul_eq_mul_right hv.pos (hd'.trans he'.symm)

theorem exterior_misses_prime (hz : 1 ≤ z) (hd : exteriorDigit z y R x d) : ¬x.Prime := by
  have hh := hz.trans_lt hd.1
  exact (Nat.mul_div_cancel' hd.2.2.1) ▸ Nat.not_prime_mul hh.ne' (hh.trans_le hd.2.1).ne'

theorem exterior_small_prime (hz : 1 ≤ z) (hd : exteriorDigit z y R x d)
    (hx : x < (z+1)^3) : isZRough z x ↔ d.Prime := by
  have he := Nat.mul_div_cancel' hd.2.2.1
  have hh := hz.trans_lt hd.1
  constructor
  · intro h
    exact (factor_forced hh (hh.trans_le hd.2.1) (by rwa [he]) (by rw [he]; exact h)).1
  · intro hp
    exact he ▸ bilateral_read.mpr ⟨(waveGate_prime (R := 0) hp hd.1).1,hd.2.2.2.2⟩

theorem exterior_covered (hy : y ≤ z) (h1 : 1 < x) (hx : isZRough z x) (hc : ¬x.Prime) :
    exteriorDigit z y R x x.minFac := by
  have hz := above_head h1 hx
  have hp := Nat.minFac_prime h1.ne'
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  exact ⟨hz,Nat.minFac_le_div (by linarith) hc,Nat.minFac_dvd x,
    waveGate_prime hp (hy.trans_lt hz),
    (bilateral_read.mp (show isZRough z (x.minFac*(x/x.minFac)) by rwa [he])).2⟩

theorem exterior_wrong_factor (hz : 1 ≤ z) (hy : 2 ≤ y)
    (ht : x.sqrt < (y+1)^3) (hx : x < (z+1)^3)
    (hd : exteriorDigit z y R x d) (hm : ¬isZRough z x) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ y < p ∧ p+2*R < q ∧ p*q = d ∧
      (x/d).Prime ∧ p*q*(x/d) = x := by
  have hs : d ≤ x.sqrt := Nat.le_sqrt.mpr
    ((Nat.mul_le_mul_left _ hd.2.1).trans_eq (Nat.mul_div_cancel' hd.2.2.1))
  obtain ⟨p,q,hp,hq,h1,h2,rfl⟩ := waveGate_composite (hz.trans_lt hd.1)
    (mt (exterior_small_prime hz hd hx).mpr hm) hy (hs.trans_lt ht) hd.2.2.2.1
  exact ⟨p,q,hp,hq,h1,h2,rfl,exterior_long_prime hz hx hd,Nat.mul_div_cancel' hd.2.2.1⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
