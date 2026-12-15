import ShellRankGrid
import RankStepPrice
import LowerFactorRank
import OwnerPairs
import EarlierLabelCells
import ChargedColumns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset



theorem all_pair_spec {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ earlierPairs N) :
    2 ≤ v.2+1 ∧ v.2+1 ≤ N ∧ pairAddress v ∈ Ioc (N*N) (N*N+2*N) := by
  obtain ⟨hb,hi⟩ := mem_filter.mp hv
  obtain ⟨ht,hv⟩ := (mem_filter.mp hi).2
  have hm := mem_Ioc.mp hv
  exact ⟨by linarith,mem_range.mp (mem_product.mp hb).2,mem_Ioc.mpr
    ⟨(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp hm.1,
      (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp hm.2⟩⟩

theorem pair_rank_sum {N k : ℕ} (hn : N < 2^k) :
    (∑ v ∈ earlierPairs N, 2^rankStep (pairAddress v)) ≤ 18*N*k^3 := by
  rw [←sum_fiberwise_of_maps_to' (fun _ h => (all_pair_spec h).2.2) (fun x => 2^rankStep x)]
  refine le_trans ?_ (shell_rank_total hn)
  apply sum_le_sum
  intro x hx
  have h : 0 < x := (Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1
  rw [sum_const,smul_eq_mul,mul_comm]
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun v => v.2+1)
  · intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    have hd : v.2+1 ∣ x := he ▸ (show v.2+1 ∣ pairAddress v from dvd_mul_left _ _)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,h.ne'⟩,(all_pair_spec hv).2.1⟩
  · intro v hv w hw he
    have h1 := (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm
    rw [pairAddress,pairAddress,show v.2+1=w.2+1 from he] at h1
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) h1) (Nat.succ.inj he)

def upperRanks (N s : ℕ) := (earlierPairs N).filter (fun v => s ≤ rankStep (pairAddress v))

theorem upper_ranks_size {N k : ℕ} (hn : N < 2^k) (s : ℕ) :
    2^s*(upperRanks N s).card ≤ 18*N*k^3 := by
  have hs : upperRanks N s ⊆ earlierPairs N := filter_subset _ _
  rw [mul_comm,←smul_eq_mul,←sum_const]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans
    (pair_rank_sum hn))
  exact sum_le_sum fun _ hv => Nat.pow_le_pow_right (by norm_num : 0<2) (mem_filter.mp hv).2

theorem upper_ranks_grid {N k W s : ℕ} (hn : N < 2^k)
    {a : ℕ → ℤ} (hw : ∀ j, 2 ≤ j → |a j| ≤ (W:ℤ)) :
    (2:ℤ)^s * ∑ v ∈ upperRanks N s,
      |29*(heldTime N v.1 v.2:ℤ)*a (v.2+1)| ≤ 522*N*↑(N/3)*W*k^3 := by
  have h : (2:ℤ)^s*(upperRanks N s).card ≤ 18*N*(k:ℤ)^3 := by
    exact_mod_cast upper_ranks_size hn s
  refine le_trans (b:=(2:ℤ)^s*∑ _ ∈ upperRanks N s, 29*(↑(N/3):ℤ)*W) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun v hv => ?_
    have hs := (all_pair_spec (mem_filter.mp hv).1).1
    have hb : heldTime N v.1 v.2 ≤ N/3 := (card_filter_le _ _).trans (card_range _).le
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 29*(heldTime N v.1 v.2:ℤ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hb) (by norm_num))
      (hw _ hs) (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq (by ring))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
