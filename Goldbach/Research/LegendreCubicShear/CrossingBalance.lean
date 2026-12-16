import Goldbach.Research.LegendreCubicShear.MovingDigitRead
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {N x t a b d : ℕ}

def crossingRows (N t j : ℕ) :=
  (headRows N N.sqrt \ headRows N t).filter fun x => (placedDigits N x t N).card = j

theorem cleared_digit_prime (hx : x ∈ headRows N N.sqrt) (hd : d ∣ x)
    (h1 : 1 < d) (hn : d ≤ N) : d.Prime := by
  by_contra hp
  have hr := (mem_filter.mp hx).2
  have hrd : isZRough N.sqrt d := fun q hq he => hr q hq (he.trans hd)
  apply (above_head h1 hrd).not_ge
  exact Nat.le_sqrt.mpr (by simpa only [sq] using
    (Nat.minFac_sq_le_self (Nat.zero_lt_of_lt h1) hp).trans hn)

theorem upper_two_digits (he : x ∈ headRows N N.sqrt \ headRows N t) (ht : N.sqrt ≤ t) : (placedDigits N x t N).card ≤ 2 := by
  have hx := (mem_sdiff.mp he).1
  have hs := (mem_filter.mp hx).1
  have hd {d} (h : d ∈ placedDigits N x t N) : t < d ∧ d.Prime ∧ d ∣ x := by
    obtain ⟨ha,hb,hc⟩ := (placed_digit_iff hs).mp h
    have h1 : 1 ≤ N.sqrt := Nat.le_sqrt.mpr (by simpa only [one_mul] using (Nat.succ_le_of_lt ((Nat.zero_le t).trans_lt ha)).trans hb)
    exact ⟨ha,cleared_digit_prime hx hc ((h1.trans ht).trans_lt ha) hb,hc⟩
  by_contra! h
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := two_lt_card.mp h
  obtain ⟨pl,pp,pd⟩ := hd hp
  obtain ⟨ql,qp,qd⟩ := hd hq
  obtain ⟨rl,rp,rd⟩ := hd hr
  have h1 := ((Nat.coprime_primes pp qp).mpr hpq).mul_dvd_of_dvd_of_dvd pd qd
  have h2 := ((Nat.coprime_primes pp rp).mpr hpr).mul_left
    ((Nat.coprime_primes qp rp).mpr hqr)
  obtain ⟨_,hm,htm⟩ := row_exit_iff.mp he
  have hmp := Nat.minFac_prime (show x ≠ 1 from (show 1 < x from (shell_bounds hs).1).ne')
  have co {a : ℕ} (pa : a.Prime) (ha : t < a) :=
    (Nat.coprime_primes hmp pa).mpr (htm.trans_lt ha).ne
  have hc := ((co pp pl).mul_right (co qp ql)).mul_right (co rp rl)
  have h3 := Nat.le_of_dvd (Nat.zero_lt_of_lt (mem_Ioc.mp hs).1)
    (hc.mul_dvd_of_dvd_of_dvd (Nat.minFac_dvd x) (h2.mul_dvd_of_dvd_of_dvd h1 rd))
  have hv : N+1 ≤ (N.sqrt+1)*(N.sqrt+1) := Nat.lt_succ_sqrt N
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hm (ht.trans_lt pl))
    (Nat.mul_le_mul (ht.trans_lt ql) (ht.trans_lt rl))
  nlinarith only [Nat.mul_le_mul hv hv,h4,h3,(mem_Ioc.mp hs).2]

theorem removed_value (ht : N.sqrt ≤ t) :
    ∑ x ∈ headRows N N.sqrt \ headRows N t, (1 - ((placedDigits N x t N).card : ℤ)) =
      (crossingRows N t 0).card - ((crossingRows N t 2).card : ℤ) := by
  unfold crossingRows
  rw [← sum_boole, ← sum_boole, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro x hx
  have hc := upper_two_digits hx ht
  generalize (placedDigits N x t N).card = m at hc ⊢
  interval_cases m <;> norm_num

theorem joint_crossing_read (ht : N.sqrt ≤ t) :
    movingRead N t = ((headRows N N.sqrt).card : ℤ) -
        (∑ x ∈ headRows N N.sqrt, ((placedDigits N x t N).card : ℤ)) -
        ((crossingRows N t 0).card - ((crossingRows N t 2).card : ℤ)) := by
  have he := sum_sdiff (row_subset (N:=N) ht)
    (f:=fun x => (1:ℤ) - (placedDigits N x t N).card)
  rw [removed_value ht] at he
  rw [sum_sub_distrib (s:=headRows N N.sqrt),sum_const,nsmul_eq_mul,mul_one] at he
  unfold movingRead
  exact eq_sub_of_add_eq' he

theorem shell_prime_crossing_balance (N : ℕ) :
    (((shellSet N).filter Nat.Prime).card : ℤ) =
      ((headRows N N.sqrt).card : ℤ) - bilateralGrid N N.sqrt N -
        ((crossingRows N (gridRoot N) 0).card - ((crossingRows N (gridRoot N) 2).card : ℤ)) := by
  have h : N.sqrt ≤ gridRoot N := outer_cut_ge N
  have he := joint_crossing_read h
  rw [moving_grid_terminal] at he
  rw [← grid_load_read]
  exact he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
