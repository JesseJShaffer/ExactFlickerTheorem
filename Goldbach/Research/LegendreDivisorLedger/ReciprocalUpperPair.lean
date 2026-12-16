import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

variable {x y z N p q : ℕ}

theorem upper_residual_iff (hx : x ∈ shellSet N) :
    p ∈ upperBand z x ↔ p.Prime ∧ p ≤ N ∧ p ∣ x / bankPart z x := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have he := Nat.mul_div_cancel' (bank_dvd z hx1)
  rw [upperBand,mem_filter,proper_read_on_shell hx]
  constructor
  · rintro ⟨⟨hp,hn,hd⟩,hz⟩
    rw [← he] at hd
    exact ⟨hp,hn,(hp.dvd_mul.mp hd).resolve_left fun h =>
      hz.not_ge ((bank_support hx1 hp).mp h).2⟩
  · rintro ⟨hp,hn,hd⟩
    exact ⟨⟨hp,hn,he ▸ dvd_mul_of_dvd_right hd _⟩,
      above_bank_iff.mp (bank_residual_clear z hx1) p hp hd⟩

theorem bank_above_root (hx : x ∈ shellSet N) (he : N < (z+1)^2)
    (hd : N < bankPart z x) (hs : bankPart z x < x) :
    upperBand z x = {x / bankPart z x} := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have ha := Nat.mul_div_cancel' (bank_dvd z hx1)
  have hN := (reciprocal_shell_cut (d := x / bankPart z x) (by rwa [mul_comm,ha])).mpr hd
  have hp := bank_residual_prime hx1 (ha.symm.trans_lt
    (Nat.mul_lt_mul_of_pos_left (hN.trans_lt he) (Nat.one_le_of_lt hd)))
  have hpr := hp.resolve_left fun h => hs.ne (by simpa only [h,mul_one] using ha)
  ext p
  rw [upper_residual_iff hx,mem_singleton]
  exact ⟨fun ⟨pp,_,h⟩ => (Nat.prime_dvd_prime_iff_eq pp hpr).mp h,
    by rintro rfl; exact ⟨hpr,hN,dvd_refl _⟩⟩

/-- If an upper label survives above a nonunit short lower product,
    the latter is one prime. The other two factors are also prime,
    including the case of a repeated upper label. -/
theorem short_bank_upper_pair (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3)
    (hd : 1 < bankPart z x) (hn : bankPart z x ≤ N) (hp : p ∈ upperBand z x) :
    (bankPart z x).Prime ∧ y < bankPart z x ∧ bankPart z x ≤ z ∧
    ∃ q, q.Prime ∧ z < q ∧ q ≤ N ∧ x / bankPart z x = p*q ∧
      upperBand z x = {p,q} := by
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  let D := bankPart z x
  let v := x/D
  have hdiv := bank_dvd z hx1
  have hd1 : 0 < D := Nat.pos_of_dvd_of_pos hdiv hx1
  have ha : D*v = x := Nat.mul_div_cancel' hdiv
  have hv := (reciprocal_shell_cut (show D*v ∈ shellSet N by rwa [ha])).mp hn
  have hr : isZRough y D := fun a hm h => hc a hm (h.trans hdiv)
  have hD : y < D := (above_head hd hr).trans_le (Nat.minFac_le hd1)
  have hz := (mem_filter.mp hp).2
  obtain ⟨pp,hpn,dp⟩ := (upper_residual_iff hx).mp hp
  obtain ⟨q,hq⟩ : p ∣ v := dp
  have hq1 : 1 < q := lt_of_not_ge fun h =>
    hv.not_ge (hq.le.trans ((Nat.mul_le_mul hpn h).trans (by simp)))
  have hvx : v ≤ x := (Nat.le_mul_of_pos_left v hd1).trans ha.le
  have hrz : isZRough z v := bank_residual_clear z hx1
  have pq := (factor_forced pp.one_lt hq1 (hq.symm.trans_lt (hvx.trans_lt hu))
    (hq ▸ hrz)).2
  have hqz := above_bank_iff.mp hrz q pq (hq ▸ dvd_mul_left _ _)
  have hqn := (reciprocal_shell_cut (d := q) (u := D*p) (N := N)
    (by rw [mul_comm, mul_assoc,← hq,ha]; exact hx)).mpr (he.trans_le (Nat.mul_le_mul hD hz))
  have hpr : D.Prime := by
    by_contra h
    have hb := (Nat.pow_le_pow_left (show y+1 ≤ D.minFac from above_head hd hr) 2).trans
      (Nat.minFac_sq_le_self hd1 h)
    have hr' := Nat.mul_le_mul hb (Nat.mul_le_mul hz hqz)
    rw [← hq,ha,← sq,← mul_pow] at hr'
    exact (show N*N+2*N < (N+1)^2 by nlinarith).not_ge
      (((Nat.pow_le_pow_left he 2).trans hr').trans (mem_Ioc.mp hx).2)
  refine ⟨hpr,hD,((bank_support hx1 hpr).mp (dvd_refl D)).2,q,pq,hqz,hqn,hq,?_⟩
  ext a
  rw [upper_residual_iff hx,mem_insert,mem_singleton]
  change (a.Prime ∧ a ≤ N ∧ a ∣ v) ↔ _
  rw [hq]
  constructor
  · rintro ⟨pr,_,h⟩
    exact (pr.dvd_mul.mp h).imp (Nat.prime_dvd_prime_iff_eq pr pp).mp
      (Nat.prime_dvd_prime_iff_eq pr pq).mp
  · rintro (rfl | rfl)
    · exact ⟨pp,hpn,dvd_mul_right _ _⟩
    · exact ⟨pq,hqn,dvd_mul_left _ _⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
