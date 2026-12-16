import AxisAnchor
import AxisBound
import AxisCover
import AxisStage
import AxisLabels
import SourceBalance
import SignedPolarity
import ContactRounding
import Goldbach.Research.JhObstruction.JhM6Frontier
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave
variable {n t k W L U P V A : ℕ}

def tipRate (n k : ℕ) : ℚ := 64/(15*(k:ℚ)) + 12*((n:ℚ)+4)/axisHeight n

theorem full_tip_charge (hn : 32768 ≤ n) (hk : 1 ≤ k)
    (hw : axisRoom n k) (ht : t ∈ freshGaps n 2) :
    let W := genPrimorial n
    axialContacts W (t*W-1) ((t+2)*W-1) (axisStart n) (t*W).sqrt ≤
      2*(W.totient:ℚ)*tipRate n k := by
  intro W
  let A := axisHeight n
  have ha : 3 ≤ A := by have := axis_height_bound n; unfold A; linarith
  have hw0 : 0 < W := Nat.two_pos.trans_le (genPrimorial_two_le n)
  have hp : W ≤ axisStart n * A^3 := axis_start (by linarith : 2 ≤ A) (axis_room_small hw)
  have he := axis_stage_end ht
  obtain ⟨hs,hl⟩ := stage_square_window ht
  have h1 : t*W-1 ≤ (t+2)*W-1 := by rw [← hl]; exact Nat.le_add_right _ _
  have hv : (t*W).sqrt ≤ axisStart n * 2^(4*(n+4)) := by
    refine ((Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp
      (hs.trans (h1.trans he))).trans ?_
    rw [Nat.mul_comm 4,pow_mul]
    refine (Nat.mul_le_mul_left _ hp).trans ?_
    change A * (axisStart n * A^3) ≤ axisStart n * A^4
    exact le_of_eq (by ring)
  have ha' : n+2 ≤ A := (Nat.add_le_add_left (by norm_num : 2 ≤ 4) n).trans
    (axis_height_bound n).le
  have hφ : W ≤ W.totient*A := (prefix_linear_loss hn).trans (Nat.mul_le_mul_left _ ha')
  have hc : 16*W.divisors.card ≤ A^2 := by
    rw [(anchor_inventory n).2]; exact anchor_deep n
  refine (axis_consecutive ha (Nat.mul_pos hk (by positivity : 0 < n+4))
    (rfl : 4^(k*(n+4)) = axisDepth n k) (anchor_inventory n).1 hw0 hc hw hφ hs he hl hp hv).trans_eq ?_
  rw [tipRate,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  have hf : (n:ℚ)+4 ≠ 0 := by positivity
  have h3 : (4:ℚ)*((n:ℚ)+4)*((16/15)/(k*((n:ℚ)+4))) = 64/(15*k) := by
    rw [div_mul_eq_div_div,← mul_div_assoc,mul_comm (4*((n:ℚ)+4)) _]
    field_simp
    ring
  linear_combination 2*(W.totient:ℚ)*h3

theorem tip_rounding (hn : 32768 ≤ n) :
    (2:ℚ)^(n+1)*axisStart n ≤
      2*((genPrimorial n).totient:ℚ)*(((n:ℚ)+4)/axisHeight n) := by
  have ha : 0 < axisHeight n := Nat.zero_lt_of_lt (axis_height_bound n)
  rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr ha)]
  suffices h : 2^(n+1)*axisStart n*axisHeight n ≤ 2*(genPrimorial n).totient*(n+4) by exact_mod_cast h
  have he : 2^(n+1) ≤ axisHeight n := Nat.pow_le_pow_right Nat.two_pos (by linarith)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)).trans ?_
  rw [mul_right_comm,← sq]
  exact (Nat.mul_div_le _ _).trans ((prefix_linear_loss hn).trans
    (Nat.mul_le_mul (by linarith) (by linarith)))

theorem source_sweep (hn : 32768 ≤ n) (hk : 1 ≤ k)
    (hw : axisRoom n k) (ht : t ∈ freshGaps n 2) :
    2*((genPrimorial n).totient:ℚ) *
      (1-sourceRate n t-64/(15*k)-13*((n:ℚ)+4)/axisHeight n) ≤ -(sourceSum n t:ℚ) := by
  have hs := axial_paid_total (show 3 ≤ n by linarith) ht (axisStart n)
  have he := full_tip_charge hn hk hw ht
  dsimp only [tipRate] at he hs
  have hr := tip_rounding hn
  simp only [div_eq_mul_inv] at hr he hs ⊢
  linarith only [hr,he,hs]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
