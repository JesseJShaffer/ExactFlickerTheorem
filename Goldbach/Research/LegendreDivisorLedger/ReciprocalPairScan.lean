import Goldbach.Research.LegendreDivisorLedger.ReciprocalUpperPair
import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open PrimePulseGenerator.PrimePulseGeneratorSource

variable {N x y z b p q : ℕ}

/-- Screen the low side of the reciprocal hyperbola with integer pulses only. -/
def shortDoors (z b v : ℕ) :=
  (Ioc z (min b v.sqrt)).filter fun p => 1 < p ∧ bPulse p 0 v = 1

/-- A repeated upper factor occupies one column. -/
def pairRead (z b v : ℕ) := (shortDoors z b v).biUnion fun p => {p,v/p}

theorem short_door_iff {v : ℕ} (hv : 1 ≤ v) :
    p ∈ shortDoors z b v ↔ z < p ∧ p ≤ b ∧ p*p ≤ v ∧ 1 < p ∧ p ∣ v := by
  rw [shortDoors,mem_filter,mem_Ioc,le_min_iff,Nat.le_sqrt]
  constructor
  · rintro ⟨⟨hz,hb,hs⟩,hp,hh⟩
    exact ⟨hz,hb,hs,hp,by simpa using (bPulse_eq_one_iff_dvd
      (Nat.one_le_of_lt hp) (show 1 ≤ 0+v by simpa using hv)).mp hh⟩
  · rintro ⟨hz,hb,hs,hp,hh⟩
    exact ⟨⟨hz,hb,hs⟩,hp,(bPulse_eq_one_iff_dvd (Nat.one_le_of_lt hp)
      (by simpa using hv)).mpr (by simpa using hh)⟩

theorem short_door_upper (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3) (hd : 1 < bankPart z x)
    (h : p ∈ shortDoors z b (x / bankPart z x)) :
    p ∈ upperBand z x := by
  let D := bankPart z x
  let v := x/D
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hD := bank_dvd z hx1
  have ha : D*v = x := Nat.mul_div_cancel' hD
  have hv : 1 ≤ v := Nat.pos_of_mul_pos_left (ha.symm ▸ hx1 : 0 < D*v)
  obtain ⟨hz,_,hs,hp,hh⟩ := (short_door_iff hv).mp h
  obtain ⟨u,heq⟩ := hh
  have hpu : p ≤ u := Nat.le_of_mul_le_mul_left (hs.trans_eq heq) (Nat.one_le_of_lt hp)
  have hDy : y < D := (above_head hd (show isZRough y D from fun a hm hf =>
    hc a hm (hf.trans hD))).trans_le (Nat.minFac_le (Nat.one_le_of_lt hd))
  have hhn := he.trans_le (Nat.mul_le_mul hDy (hz.trans_le hpu))
  have hb := (reciprocal_shell_cut (d := p) (u := D*u) (N := N)
    (by rw [mul_left_comm,← heq,ha]; exact hx)).mpr hhn
  have hr : isZRough z v := bank_residual_clear z hx1
  have hvx : v ≤ x := (Nat.le_mul_of_pos_left v (Nat.one_le_of_lt hd)).trans ha.le
  have hpr := (factor_forced hp (hp.trans_le hpu) (heq.symm.trans_lt (hvx.trans_lt hu))
    (heq ▸ hr)).1
  exact (upper_residual_iff hx).mpr ⟨hpr,hb,show p ∣ v by rw [heq]; exact dvd_mul_right _ _⟩

theorem pair_read_complete_at_hit (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3)
    (hd : 1 < bankPart z x) (hn : bankPart z x ≤ N)
    (h : p ∈ shortDoors z b (x / bankPart z x)) :
    {p,(x / bankPart z x)/p} = upperBand z x := by
  have hp := short_door_upper hx hc he hu hd h
  obtain ⟨_,_,_,q,_,_,_,hq,ht⟩ := short_bank_upper_pair hx hc he hu hd hn hp
  rw [hq,Nat.mul_div_cancel_left _ ((upper_residual_iff hx).mp hp).1.pos,ht]

theorem short_pair_missed (hx : x ∈ shellSet N) (hc : isZRough y x)
    (he : N < (y+1)*(z+1)) (hu : x < (z+1)^3)
    (hd : 1 < bankPart z x) (hn : bankPart z x ≤ N)
    (hp : p ∈ upperBand z x) (hm : (shortDoors z b (x / bankPart z x)) = ∅) :
    (bankPart z x).Prime ∧ y < bankPart z x ∧ bankPart z x ≤ z ∧
    bankPart z x * (b+1)^2 ≤ x ∧ b < p ∧
    ∃ q, q.Prime ∧ b < q ∧ q ≤ N ∧ x = bankPart z x * (p*q) ∧
      upperBand z x = {p,q} := by
  let v := x / bankPart z x
  have ha : bankPart z x*v = x := Nat.mul_div_cancel' (bank_dvd z
    (Nat.one_le_of_lt (mem_Ioc.mp hx).1))
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hv : 1 ≤ v := Nat.pos_of_mul_pos_left (ha.symm ▸ hx1 : 0 < bankPart z x*v)
  obtain ⟨hD,hDy,hDz,q,pq,hzq,hNq,hv',hset⟩ := short_bank_upper_pair hx hc he hu hd hn hp
  have hmin : b < min p q := by
    by_contra! h
    have ht : min p q ∈ shortDoors z b v := by
      rw [short_door_iff hv]
      change v = p*q at hv'
      rw [hv']
      have pp := ((upper_residual_iff hx).mp hp).1
      refine ⟨lt_min (mem_filter.mp hp).2 hzq,h,Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _),
        lt_min pp.one_lt pq.one_lt,?_⟩
      rcases le_total p q with h'|h'
      · rw [min_eq_left h']; exact dvd_mul_right _ _
      · rw [min_eq_right h']; exact dvd_mul_left _ _
    exact notMem_empty _ (hm ▸ ht)
  obtain ⟨hb,hb'⟩ := lt_min_iff.mp hmin
  change v = p*q at hv'
  rw [hv'] at ha
  refine ⟨hD,hDy,hDz,?_,hb,q,pq,hb',hNq,ha.symm,hset⟩
  rw [sq]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hb')).trans ha.le

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
