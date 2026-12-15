import RankedReferenceCells
import ExponentialOwnerRank
import RankedPayments
import RankStrikeLift
import RankStepPrice
import PowerTailPayment
import RulerTransfer
import OwnerPairs
import EarlierLabelCells
import Topologies.Domains.ExactExponentDomains_PrimeEx
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx

def upperOwners (N s : ℕ) := (ownerPairs N).filter (fun v => s ≤ rankStep (pairAddress v))

def lowerBill (N s : ℕ) (a : ℕ → ℤ) :=
  (∑ v ∈ ownerPairs N \ upperOwners N s, paidPair N a v) -
    ∑ v ∈ earlierPairs N \ upperRanks N s, 29*(heldTime N v.1 v.2:ℤ)*a (v.2+1)

theorem upper_owner_in_depth (N s : ℕ) : upperOwners N s ⊆ deepRows N 2 s := by
  intro v hv
  obtain ⟨h,hs⟩ := mem_filter.mp hv
  have hj := (paid_pair_spec h).2.2.1
  have ht : 2 ≤ (v.2+1).minFac := (Nat.minFac_prime (by linarith : v.2+1 ≠ 1)).two_le
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨h,ht⟩,?_⟩
  have hp : 0 < bigOmega (pairAddress v) := (depth_at_pair h).mpr (Nat.zero_le _)
  unfold rankStep at hs
  have hh := (Nat.le_div_iff_mul_le (by norm_num : 0<90)).mp hs
  linarith only [hp,hh,Nat.sub_le (19*bigOmega (pairAddress v)) 25]

theorem common_bill_error {N W : ℕ} (hn : 2 ≤ N) (s : ℕ) {a : ℕ → ℤ}
    (hw : ∀ j, 2 ≤ j → |a j| ≤ (W:ℤ)) :
    (2:ℤ)^s * |earlierBill N a - lowerBill N s a| ≤
      1242*N*↑(N/3)*W*((Nat.log 2 N:ℤ)+1)^3 := by
  have h : (rankTotal N 2:ℤ) ≤ 18*N*((Nat.log 2 N:ℤ)+1)^2 := by
    exact_mod_cast owner_rank_total (Nat.lt_pow_succ_log_self (by norm_num : 1<2) N)
  have hb : (2:ℤ)^s*∑ v ∈ upperOwners N s, |paidPair N a v| ≤
      720*N*↑(N/3)*W*((Nat.log 2 N:ℤ)+1)^3 := by
    apply (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (upper_owner_in_depth N s) (fun _ _ _ => abs_nonneg _))
      (by positivity : (0:ℤ) ≤ 2^s)).trans
    exact (indexed_owner_payment hn hw).trans
      ((mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq (by ring)))
  have he := upper_ranks_grid (s:=s) (Nat.lt_pow_succ_log_self (by norm_num : 1<2) N) hw
  simp only [Nat.cast_succ] at he
  have hs : upperOwners N s ⊆ ownerPairs N := filter_subset _ _
  have ht : upperRanks N s ⊆ earlierPairs N := filter_subset _ _
  rw [owner_split,paidOwners,pairGrid,lowerBill,mul_sum,←sum_sdiff hs,←sum_sdiff ht]
  simp only [←mul_assoc (29:ℤ)]
  rw [show ∀ a b c d : ℤ, a+b-(c+d)-(a-c)=b-d from fun _ _ _ _ => by ring]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity : (0:ℤ) ≤ 2^s)).trans
  rw [mul_add]
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℤ) ≤ 2^s))
    (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℤ) ≤ 2^s))) ?_
  linarith only [hb,he]

theorem signed_ruler_tail {N W : ℕ} (hn : 2 ≤ N) (hw : 30 ∣ W) (s : ℕ) :
    (2:ℤ)^s * |earlierBill N (earlierCorrection W) - lowerBill N s (earlierCorrection W)| ≤
      1242*N*↑(N/3)*W*((Nat.log 2 N:ℤ)+1)^3 :=
  common_bill_error hn s fun _ hj => correction_magnitude hw hj

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
