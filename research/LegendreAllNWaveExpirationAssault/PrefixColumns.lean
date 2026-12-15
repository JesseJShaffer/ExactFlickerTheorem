import PrefixOwnerCost
import OwnerReserve
import ChargedColumns
import AddressTent
import ExactCarryArea
import GridCharge
import OrderedPayments
import ExteriorGrid
import OwnerPrice
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.JhObstruction.JhMarkRelay
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset FirstWave PrimePulseGenerator.FactorialPrimorialGeneratorSource
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

def cutExcess (N K : ℕ) : ℤ :=
  ∑ i ∈ range K, levelMark i * ∑ s ∈ range (N/3),
    ∑ p ∈ markedColumn (N*N+s) (2*N-N/3) (i+1), (exteriorWeight N p - 29)

theorem cut_recovery (N K : ℕ) :
    cutExcess N K + flatGrid K (N*N) (2*N-N/3) (N/3) =
    ∑ s ∈ range (N/3), (ownerClip N K (N*N+s+(2*N-N/3)) - ownerClip N K (N*N+s)) := by
  let H := 2*N-N/3
  have h (x : ℕ) :
      ownerClip N K (x+H) - ownerClip N K x =
      ∑ i ∈ range K, levelMark i * ∑ p ∈ markedColumn x H (i+1), exteriorWeight N p := by
    rw [ownerClip,ownerClip,←sum_sub_distrib]
    trans ∑ p ∈ oldExterior N, ∑ i ∈ range K,
      if p ∈ markedColumn x H (i+1) then levelMark i*(ownerPrice p:ℤ) else 0
    · refine sum_congr rfl fun p hp => ?_
      rw [←mul_sub,marked_cut (exterior_source hp).2.2.pos,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp [mul_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [exteriorWeight,mul_sum,mul_ite,mul_zero]
    rw [←sum_filter,←sum_filter]
    congr 1
    ext p
    simp [and_comm]
  dsimp [H] at h
  apply eq_sub_iff_add_eq.mp
  simp only [h,flatGrid,cutExcess]
  rw [sum_comm (s := range (N/3)),mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul,←Nat.cast_sum,
    marked_area (Nat.succ_pos i),←mul_sum]
  ring

theorem prefix_force {N B C K : ℕ} (hn : 2^50 ≤ N) (hd : ¬ShellPrime N)
    (hb : N ≤ B) (hc : primorialUpTo B ≤ 2^C)
    (hk : K ≤ N) (hy : shellTop N < (K+1)*(B+1)) :
    (43*(N:ℤ)-20-20*C-↑(2*N-N/3))*↑(N/3) <
      cutExcess N K + flatGrid K (N*N) (2*N-N/3) (N/3) := by
  let H := 2*N-N/3
  have hp : (range (N/3)).Nonempty :=
    ⟨0,mem_range.mpr ((Nat.le_div_iff_mul_le (by norm_num : 0 < 3)).mpr (by linarith))⟩
  rw [cut_recovery,mul_comm _ (↑(N/3):ℤ),←nsmul_eq_mul]
  conv_lhs => rw [←card_range (N/3),←sum_const]
  apply sum_lt_sum_of_nonempty hp
  intro s hs
  rw [card_range]
  have hs' := (mem_range.mp hs).le
  have hl := Nat.mul_div_le N 3
  have hh : H+N/3 = 2*N := Nat.sub_add_cancel (by linarith)
  have hx : N*N ≤ N*N+s := Nat.le_add_right _ _
  have hu : N*N+s+H ≤ shellTop N := by linarith [shell_top_eval N]
  have hz := extended_reserve (by linarith) hd hx hu (.inr ⟨hn,by linarith⟩) hb hc
  rw [Nat.add_sub_cancel_left] at hz
  have hs'' := le_trans (le_abs_self _) (owner_clip_loss hk (Nat.le_add_right _ H) (hu.trans_lt hy))
  have he : 3*(N:ℤ) < (↑(3*N/20):ℤ)*20+20 := by
    have h := (Nat.div_lt_iff_lt_mul (by norm_num : 0<20)).mp (Nat.lt_succ_self (3*N/20))
    have hh : 3*N < 3*N/20*20+20 := by linarith only [h]
    exact_mod_cast hh
  unfold H at hz hs''
  linarith only [he,hz,hs'']


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
