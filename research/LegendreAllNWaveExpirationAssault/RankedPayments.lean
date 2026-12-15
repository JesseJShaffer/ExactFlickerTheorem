import RankStrikeLift
import ExponentialOwnerRank
import OwnerPairs
import PowerTailPayment
import EarlierRankSigns
import EarlierClipCharge
import Topologies.Domains.ExactExponentDomains_PrimeEx
import LimitsAndBounds.GPFownershipRules
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules

def deepRows (N m r : ℕ) := (rankedPairs N m).filter fun v => r < bigOmega (pairAddress v)

theorem depth_at_pair {N r : ℕ} {v : ℕ × ℕ} (h : v ∈ ownerPairs N) :
    r < bigOmega (pairAddress v) ↔ r ≤ bigOmega (v.2+1) := by
  rw [pairAddress,bigOmega_mul_prime_gpf (paid_pair_spec h).2.1 (Nat.succ_pos _)]
  exact Nat.lt_succ_iff

theorem depth_charge (N m r : ℕ) :
    2^r*(deepRows N m r).card ≤ rankTotal N m := by
  have hs : deepRows N m r ⊆ rankedPairs N m := filter_subset _ _
  rw [mul_comm,←smul_eq_mul,←sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => Nat.zero_le _)
  apply sum_le_sum
  intro v hv
  exact Nat.pow_le_pow_right (by norm_num : 0<2)
    ((depth_at_pair (ranked_in_owner (hs hv))).mp (mem_filter.mp hv).2)

theorem indexed_owner_payment {W m r N : ℕ} {a : ℕ → ℤ} (hn : 2 ≤ N)
    (hw : ∀ j, 2 ≤ j → |a j| ≤ (W:ℤ)) :
    (2:ℤ)^r*∑ v ∈ deepRows N m r, |paidPair N a v| ≤
      (rankTotal N m:ℤ)*(40*((Nat.log 2 N:ℤ)+1)*(↑(N/3)*W)) := by
  have hp : (0:ℤ) ≤ 2^r := by positivity
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun v hv =>
    paid_magnitude hn (hw _ (paid_pair_spec (ranked_in_owner (mem_filter.mp hv).1)).2.2.1)
      (ranked_in_owner (mem_filter.mp hv).1)) hp) ?_
  rw [sum_const,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast depth_charge N m r) (by positivity)

theorem depth_correction_cost {N W : ℕ} (hn : 2 ≤ N) (hw : 30 ∣ W) (r : ℕ) :
    (2:ℤ)^r*∑ v ∈ deepRows N 2 r, |paidPair N (earlierCorrection W) v| ≤
      720*N*((Nat.log 2 N:ℤ)+1)^3*↑(N/3)*W := by
  have h : (rankTotal N 2:ℤ) ≤ 18*N*((Nat.log 2 N:ℤ)+1)^2 := by
    exact_mod_cast owner_rank_total (Nat.lt_pow_succ_log_self (by norm_num : 1<2) N)
  exact (indexed_owner_payment hn (fun _ hj => correction_magnitude hw hj)).trans
    ((mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq (by ring)))

theorem unit_mark_forces_seven {j : ℕ} (hj : 2 ≤ j) (hc : j.Coprime 30) :
    7 ≤ j.minFac := by
  have hp := Nat.minFac_prime (show j ≠ 1 by linarith)
  have h : ¬ j.minFac ∣ 30 := fun h =>
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd j) h hc
  by_contra! hl
  have hh := hp.two_le
  generalize j.minFac = k at *
  interval_cases k <;> norm_num at h
  norm_num at hp

theorem outside_seven {N J : ℕ} {v : ℕ × ℕ} (hv : v ∈ ownerPairs N)
    (hh : v ∉ rankedPairs N 7) : paidPair N (clipMark J) v ≤ 0 := by
  have hj := (paid_pair_spec hv).2.2.1
  have hc : ¬ (v.2+1).Coprime 30 := fun h =>
    hh (mem_filter.mpr ⟨hv,unit_mark_forces_seven hj h⟩)
  rw [paidPair]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  rw [clipMark,earlier_mark_form hj,ite_eq_right hc]
  split_ifs <;> norm_num

theorem depth_positive_cost {N J : ℕ} (hn : 2 ≤ N) (r : ℕ) :
    5*(2:ℤ)^r*∑ v ∈ deepRows N 7 r, |paidPair N (clipMark J) v| ≤
      1120*N*((Nat.log 2 N:ℤ)+1)^2*↑(N/3) := by
  have h : 5*(rankTotal N 7:ℤ) ≤ 28*N*((Nat.log 2 N:ℤ)+1) := by
    exact_mod_cast positive_rank_total (Nat.lt_pow_succ_log_self (by norm_num : 1<2) N)
  have hw (j : ℕ) (hj : 2 ≤ j) : |clipMark J j| ≤ ((1:ℕ):ℤ) := by
    rw [clipMark,earlier_mark_form hj]
    split_ifs <;> norm_num
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (indexed_owner_payment hn hw)
    (by norm_num : (0:ℤ) ≤ 5)).trans ?_
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq (by push_cast;ring))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
