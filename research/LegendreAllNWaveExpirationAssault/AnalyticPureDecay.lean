import AnalyticShortPacking
import AnalyticLateCost
import AnalyticSurvivingOwners
import StablePrimeRanks
import OwnerPairs
import RankRulerSchedule
import Topologies.Domains.ExactExponentDomains_PrimeEx
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx

def ranksFrom (N k : ℕ) :=
  (pureOwners N (rankRuler N)).filter (fun v => k ≤ bigOmega (pairAddress v))

theorem geometric_rank_count {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) (k : ℕ) :
    (bankExponent N)^2 * (2^k*(ranksFrom N k).card) ≤ 240*N*(Nat.log 2 N+1) := by
  apply le_trans _ (pure_exponential_bill hl)
  refine Nat.mul_le_mul_left _ ?_
  have he : 2^k*(ranksFrom N k).card = ∑ _v ∈ ranksFrom N k, (2:ℕ)^k :=
    by simp [mul_comm]
  rw [he]
  have hsub : ranksFrom N k ⊆ pureOwners N (rankRuler N) := filter_subset ..
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  exact sum_le_sum fun v hv => Nat.pow_le_pow_right (by norm_num) (mem_filter.mp hv).2

theorem geometric_num_cost {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) (k : ℕ) :
    2^k*((ranksFrom N k).card * (2*N*(Nat.log 2 N+2))) ≤ 2^50*N^2 := by
  have hw := (bank_scale hl).2
  have hd : Nat.log 2 N+2 ≤ 1200000*bankExponent N := by linarith only [hw,hl]
  have ha : 480*(Nat.log 2 N+1)*(Nat.log 2 N+2) ≤ 2^50*(bankExponent N)^2 := by
    have hb := Nat.mul_le_mul (hw.trans (show 1136000*bankExponent N ≤ 1200000*bankExponent N
      from Nat.mul_le_mul_right _ (by norm_num))) hd
    linarith only [hb,Nat.zero_le ((bankExponent N)^2)]
  have hf := Nat.mul_le_mul_right (2*N*(Nat.log 2 N+2)) (geometric_rank_count hl k)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < bankExponent N by
    unfold bankExponent;positivity) 2)
  linarith only [hf,Nat.mul_le_mul_right (N^2) ha]

/-- Uniform in k. Holds remain attached to the #088 exterior prime, and
only pure P-k cells are being removed from the owner side. -/
theorem geometric_log_hold {N : ℕ} (hl : 568000 ≤ Nat.log 2 N) (k : ℕ) :
    (2:ℝ)^k * (∑ v ∈ ranksFrom N k, logHold N v) ≤ 2^50*(N:ℝ)^2 := by
  have hn : 2 ≤ N := by linarith only [hl,Nat.log_le_self 2 N]
  have he : ∑ v ∈ ranksFrom N k, logHold N v ≤
      (ranksFrom N k).card*(2*(N:ℝ)*(Nat.log 2 N+2)) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun v hv => log_hold_bound hn
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).1
  apply (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^k)).trans
  exact_mod_cast geometric_num_cost hl k

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
