import AnalyticOwnerDividend
import AnalyticFaceDividend
import AnalyticLateCost
import AnalyticSurvivingOwners
import PureOwnerFold
import OwnerDividendColumns
import StablePrimeRanks
import OwnerPairs
import RankRulerSchedule
import Topologies.Domains.ExactExponentDomains_PrimeEx
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx

theorem dividend_short_ranks {N : ℕ} {v : ℕ × ℕ}
    (hl : 568000 ≤ Nat.log 2 N) (hv : v ∈ pureOwners N (rankRuler N)) :
    (((shortFaces v).erase 1).card:ℝ) * (bankExponent N*N) ≤
      12*rowDividend N (rankRuler N) v := by
  rw [rowDividend]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (short_faces_proper hv)
      (fun d _ _ => dividend_nonneg _ _ d)) (by norm_num : (0:ℝ) ≤ 12))
  rw [←nsmul_eq_mul,←sum_const,mul_sum]
  exact sum_le_sum fun d hd => short_dividend hl hv (short_faces_proper hv hd)
    (short_face_limit hv (mem_erase.mp hd).2)

theorem short_rank_pays_price {N : ℕ} {v : ℕ × ℕ}
    (hl : 568000 ≤ Nat.log 2 N) (hv : v ∈ pureOwners N (rankRuler N))
    (hr : 27 ≤ bigOmega (pairAddress v)) :
    24*(Nat.log 2 N+2) ≤ ((shortFaces v).erase 1).card*bankExponent N := by
  have hh := (Nat.pow_le_pow_right (by norm_num : 0 < 2) hr).trans
    (pure_short_faces hv).symm.le
  have ht : (shortFaces v).card ≤ ((shortFaces v).erase 1).card+1 := by
    by_cases h : 1 ∈ shortFaces v
    · exact (card_erase_add_one h).symm.le
    rw [erase_eq_of_notMem h]
    exact Nat.le_succ _
  have ha : 30000000 ≤ ((shortFaces v).erase 1).card := by linarith only [hh,ht]
  linarith only [Nat.mul_le_mul_right (bankExponent N) ha,(bank_scale hl).2,hl]

/-- Each pure rank >= 27 exterior address can be paid separately.
It retains the sign of every additional column available on that same address. -/
theorem high_owner_nonpos {N : ℕ} {v : ℕ × ℕ} (hl : 568000 ≤ Nat.log 2 N)
    (hv : v ∈ pureOwners N (rankRuler N)) (hr : 27 ≤ bigOmega (pairAddress v)) :
    logHold N v - rowDividend N (rankRuler N) v ≤ 0 := by
  have hn : 2 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have hu := log_hold_bound hn (mem_filter.mp (mem_sdiff.mp hv).1).1
  have ht : (24:ℝ)*(Nat.log 2 N+2) ≤
      (((shortFaces v).erase 1).card:ℝ)*bankExponent N := by
    exact_mod_cast short_rank_pays_price hl hv hr
  linarith only [hu,dividend_short_ranks hl hv,
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) N)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
