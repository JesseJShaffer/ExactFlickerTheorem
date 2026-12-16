import Goldbach.Research.LegendreCubicShear.FixedColumnCompensation
import Goldbach.Research.LegendreCubicShear.CubeTick
import Goldbach.Research.LegendreCubicShear.CrossingBalance
import Goldbach.Research.LegendreCubicShear.MovingDigitRead
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {N t x : ℕ}

theorem cube_prior_owner (hp : 5 ≤ t+1) (hc : (t+1)^3 ∈ shellSet N)
    (hx : x ∈ screenedColumn N (t+1)) (hm : x.minFac ≤ t) :
    (∃ u : ℕ, u.Prime ∧ t+1 < u ∧ u ≤ N ∧ x = x.minFac*(t+1)*u) ∧
    x ∈ crossingRows N t 2 ∧ x ∈ crossingRows N (t+1) 1 := by
  obtain ⟨hw,hs,_,hn⟩ := cube_tick_bounds hp hc
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  have he := (mem_filter.mp ha).1
  obtain ⟨hl,hu⟩ := mem_Ioc.mp he
  have mp := Nat.minFac_prime (show 1 < x from (shell_bounds he).1).ne'
  have pp := cleared_digit_prime ha hd (by linarith) hn
  have hco := (Nat.coprime_primes mp pp).mpr (Nat.lt_succ_of_le hm).ne
  obtain ⟨u,hu'⟩ := hco.mul_dvd_of_dvd_of_dvd (Nat.minFac_dvd x) hd
  have hlt : t+1 < u := by
    by_contra! h
    have h' := Nat.mul_le_mul (Nat.mul_le_mul_right (t+1) hm) h
    rw [← hu'] at h'
    nlinarith only [hw,hl,h',(mem_Ioc.mp hc).2]
  have hmt : N+1 ≤ x.minFac*(t+1) :=
    (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul ((row_iff_min he).mp ha) hs)
  have hle : u ≤ N := by
    by_contra! h
    have h' := Nat.mul_le_mul hmt (show N+1 ≤ u from h)
    rw [←hu'] at h'
    nlinarith only [hu,h']
  have ud : u ∣ x := ⟨_,hu'.trans (mul_comm ..)⟩
  have h1 := row_exit_iff.mpr ⟨he,(row_iff_min he).mp ha,hm⟩
  have h2 := row_exit_iff.mpr ⟨he,(row_iff_min he).mp ha,hm.trans t.le_succ⟩
  have hs' := Nat.le_of_lt_succ hs
  have ht := digit_tick he hn
  simp only [hd, ↓reduceIte] at ht
  have hu1 : u ∈ placedDigits N x (t+1) N := (placed_digit_iff he).mpr ⟨hlt,hle,ud⟩
  have hu2 := card_pos.mpr ⟨u,hu1⟩
  have hcap := upper_two_digits h1 hs'
  exact ⟨⟨u,cleared_digit_prime ha ud (by linarith) hle,hlt,hle,hu'⟩,
    mem_filter.mpr ⟨h1, by linarith⟩,mem_filter.mpr ⟨h2, by linarith⟩⟩

theorem cube_owner_partition (hp : 5 ≤ t+1) (hc : (t+1)^3 ∈ shellSet N)
    (hx : x ∈ screenedColumn N (t+1)) :
    (x.minFac = t+1 ∧ x ∈ crossingRows N (t+1) 0) ∨
    (x.minFac ≤ t ∧ x ∈ crossingRows N t 2 ∧ x ∈ crossingRows N (t+1) 1) := by
  by_cases hm : x.minFac ≤ t
  · exact Or.inr ⟨hm,(cube_prior_owner hp hc hx hm).2⟩
  obtain ⟨hw,hs,_,hn⟩ := cube_tick_bounds hp hc
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  have he := (mem_filter.mp ha).1
  have heq := le_antisymm (Nat.minFac_le_of_dvd (show 1 < t+1 by linarith) hd)
    (Nat.succ_le_of_lt (not_le.mp hm))
  have hex := row_exit_iff.mpr ⟨he,not_le.mp hm,heq.le⟩
  have hz := no_extra_on_exit (Nat.le_of_lt_succ hs)
    (by nlinarith only [hw,(mem_Ioc.mp hc).1]) hex
  have h1 := (placed_digit_iff he).mpr ⟨not_le.mp hm,heq.le.trans hn,Nat.minFac_dvd x⟩
  have ht := digit_tick he hn
  simp only [hd, ↓reduceIte] at ht
  have hv := card_erase_add_one h1
  rw [hz,card_empty] at hv
  exact Or.inl ⟨heq,mem_filter.mpr ⟨row_exit_iff.mpr
    ⟨he,(row_iff_min he).mp ha,heq.le⟩,by linarith⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
