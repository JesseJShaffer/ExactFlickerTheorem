import WaveTerminalPacking
import WaveStageMass
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant
import Goldbach.Research.LegendreTail98LargeLcmAndBlockPure.LcmCollisionGroupingAndLambda2Weights

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag LegendreTail98LargeLcmAndBlockPure
open ArithmeticFunction ArithmeticFunction.Moebius Park01Legendre942
variable {n c d e : ℕ}

/-- The two supports can represent m with a short leg precisely when m
    has a divisor in the clipped reciprocal interval. -/
def waveShortAxis (n c m : ℕ) :=
  m.divisors.filter fun d => genPrimeAt (n+1)*d ≤ c ∧ m ≤ c*d

def waveTopLabels (n c : ℕ) (S : Finset ℕ) :=
  (cap2LcmImage (cap2SetSelbergSupport n c)).filter
    (fun m => scanY n 2 < m ∧ ((waveShortAxis n c m).card ≤ 1 ∨ ∀ a ∈ waveShortAxis n c m, Nat.Prime a) ∧
      waveShortAxis n c m ⊆ S)

theorem wave_top_by_size {m : ℕ} (S : Finset ℕ) (hq : genPrimeAt (n+1)*scanY n 2 ≤ c^2)
    (hm : m ∈ cap2LcmImage (cap2SetSelbergSupport n c)) (ht : c^2 < genPrimeAt (n+1)*m) :
    m ∈ waveTopLabels n c S := by
  have he : waveShortAxis n c m = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro a ha
    obtain ⟨_,hl,hr⟩ := mem_filter.mp ha
    apply ht.not_ge
    rw [pow_two]
    exact (Nat.mul_le_mul_left _ hr).trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hl)
  exact mem_filter.mpr ⟨hm,lt_of_not_ge (fun h =>
    ht.not_ge ((Nat.mul_le_mul_left _ h).trans hq)),by simp [he]⟩

theorem wave_axis_reduction (hc : 1 ≤ c) (hd : d ∈ cap2SetSelbergSupport n c)
    (he : e ∈ cap2SetSelbergSupport n c) (hg : d.gcd e ≠ 1) :
    d/(d.gcd e) ∈ waveShortAxis n c (d.lcm e) := by
  have hs := cap2Set_quadSupport n c hc
  have hh := hs.closed (Nat.gcd_dvd_left d e) hd
  have hr := (wave_support_pulse hh).2.resolve_left hg
  have hm : d.lcm e = e*(d/(d.gcd e)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left _ (support_pos hs hd))
    rw [Nat.gcd_mul_lcm,mul_left_comm (d.gcd e),Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),mul_comm]
  have h0 := Nat.lcm_pos (support_pos hs hd) (support_pos hs he)
  rw [hm] at h0 ⊢
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,h0.ne'⟩,
    (Nat.mul_le_mul_right _ hr).trans ?_,Nat.mul_le_mul_right _ (mem_Icc.mp (mem_filter.mp he).1).2⟩
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)]
  exact (mem_Icc.mp (mem_filter.mp hd).1).2

theorem wave_axis_member {S : Finset ℕ} (hc : 1 ≤ c) (hd : d ∈ cap2SetSelbergSupport n c)
    (he : e ∈ cap2SetSelbergSupport n c) (hl : waveShortAxis n c (d.lcm e) ⊆ S) :
    d ∈ waveTerminal n c ∪ S := by
  rcases lt_or_ge c (genPrimeAt (n+1)*d) with h|h
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hd,h⟩))
  have hs := cap2Set_quadSupport n c hc
  have h0 := support_pos hs hd
  have h1 := support_pos hs he
  refine mem_union.mpr (Or.inr (hl (mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨Nat.dvd_lcm_left _ _,(Nat.lcm_pos h0 h1).ne'⟩,h,?_⟩)))
  rw [mul_comm c]
  exact (Nat.lcm_le_mul h0 h1).trans (Nat.mul_le_mul_left _ (mem_Icc.mp (mem_filter.mp he).1).2)

/-- A shared prime would put two stripped axes into the short interval.
    Equal stripped axes would put the whole label back below the head. -/
theorem wave_terminal_axes {S : Finset ℕ} (hc : c ∈ Icc 1 (scanY n 2))
    (hd : d ∈ cap2SetSelbergSupport n c) (he : e ∈ cap2SetSelbergSupport n c)
    (hl : d.lcm e ∈ waveTopLabels n c S) (hu : (waveShortAxis n c (d.lcm e)).card ≤ 1) :
    d.lcm e = d*e ∧ d ∈ waveTerminal n c ∪ S ∧ e ∈ waveTerminal n c ∪ S := by
  obtain ⟨_,hy,_,hs⟩ := mem_filter.mp hl
  obtain ⟨hc,hc'⟩ := mem_Icc.mp hc
  refine ⟨?_,wave_axis_member hc hd he hs,wave_axis_member hc he hd (by rw [Nat.lcm_comm]; exact hs)⟩
  have h1 : d.gcd e = 1 := by
    by_contra h
    have hr := wave_axis_reduction hc he hd (by rw [Nat.gcd_comm]; exact h)
    rw [Nat.gcd_comm e,Nat.lcm_comm e] at hr
    have hh := card_le_one.mp hu _ (wave_axis_reduction hc hd he h) _ hr
    have hv := congrArg (fun v => d.gcd e * v) hh
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at hv
    rw [← hv,Nat.lcm_self] at hy
    exact hy.not_ge ((mem_Icc.mp (mem_filter.mp hd).1).2.trans hc')
  have hm := Nat.gcd_mul_lcm d e
  rwa [h1,one_mul] at hm

theorem wave_terminal_best (hc : 1 ≤ c) (hd : d ∈ waveTerminal n c) :
    let D := cap2SetSelbergSupport n c
    |best D idQ d| / (d:ℚ) = (1/kernelG idQ d) / totalG D idQ := by
  intro D
  have hs := cap2Set_quadSupport n c hc
  have hi : d ∈ D := (mem_filter.mp hd).1
  have hp := hs.good _ hi
  have hg := totalG_pos hs
  have hu := best_column hs hi
  rw [column,← sum_filter,wave_terminal_single hd,sum_singleton] at hu
  have he := congrArg (fun z : ℚ => |z|) hu
  have hv := hs.pos _ (support_pos hs hi)
  have hm : |(ArithmeticFunction.moebius d:ℚ)| = 1 := by
    exact_mod_cast abs_moebius_eq_one_of_squarefree (hs.free d hi)
  simp only [abs_div,abs_of_pos hv,abs_of_pos hp,abs_of_pos hg,hm] at he
  rw [div_right_comm]
  simpa only [D,idQ,ArithmeticFunction.natCoe_apply,ArithmeticFunction.id_apply] using he

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
