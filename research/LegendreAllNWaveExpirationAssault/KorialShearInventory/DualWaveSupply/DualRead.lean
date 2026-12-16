import SurfaceSources
import WaveScanScale
import Goldbach.Research.JhObstruction.JhBoard
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.JhObstruction.JhM6Frontier
import Goldbach.Research.Park01Legendre942.LegendreShellPowerfulAndGeodeBridge
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion FirstWave Park01Legendre942
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n t x p a b d c : ℕ}

noncomputable def laneSquare (n c x : ℕ) :=
  let D := cap2SetSelbergSupport n c
  (scanWeight D (best D idQ) x)^2

/-- The zero-source payment uses the least divisor and the post-bank
    sources. It does not query the primality of the physical address. -/
def quietStrike (n x : ℕ) : Prop :=
  x.minFac ≤ scanY n 2 ∧ (afterBank n x).card = 0

instance instQuietStrike (n x : ℕ) : Decidable (quietStrike n x) := by
  unfold quietStrike
  infer_instance

theorem lane_range (hn : 3 ≤ n) (ht : t ∈ freshGaps n 2)
    (hx : x ∈ board (genPrimorial n) t 2) : 2 ≤ x ∧ scanY n 2 < x := by
  have hs := (wave_head_le_cut n).trans_lt (wave_cut_before hn ht (mem_Ico.mp (mem_filter.mp hx).1).1)
  exact ⟨((genPrimeAt_prime _).two_le.trans (wave_next_head hn)).trans hs.le,hs⟩

theorem lane_prime_weight (hc : c ∈ Icc 1 (scanY n 2)) (hx : scanY n 2 < x)
    (hp : x.Prime) : laneSquare n c x = 1 := by
  have hs := cap2Set_quadSupport n c (mem_Icc.mp hc).1
  have he : (cap2SetSelbergSupport n c).filter (· ∣ x) = {1} := by
    ext m
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hm,hd⟩
      have lt := (mem_Icc.mp (mem_filter.mp hm).1).2.trans_lt ((mem_Icc.mp hc).2.trans_lt hx)
      exact (hp.eq_one_or_self_of_dvd _ hd).resolve_right lt.ne
    · rintro rfl
      exact ⟨hs.unit,one_dvd _⟩
  simp only [laneSquare,scanWeight,he,sum_singleton,best_unit hs,one_pow]

theorem after_bank_empty (hp : x.Prime) (n : ℕ) : (afterBank n x).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨pp,_,hd,hq⟩ := mem_after_bank.mp hi
  have he := (Nat.prime_dvd_prime_iff_eq pp hp).mp hd
  rw [he] at hq
  exact (show x < x*x by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos).not_ge hq

theorem quiet_or_prime (h : 2 ≤ x) (he : (afterBank n x).card = 0) :
    quietStrike n x ∨ x.Prime := by
  by_cases hp : x.Prime
  · exact Or.inr hp
  refine Or.inl ⟨le_of_not_gt ?_,he⟩
  intro hx
  have h0 := Nat.minFac_sq_le_self (lt_of_lt_of_le (by norm_num : 0 < 2) h) hp
  rw [sq] at h0
  have hf := Nat.minFac_prime (show x ≠ 1 by linarith)
  exact (card_pos.mpr ⟨x.minFac,mem_after_bank.mpr ⟨hf,hx,Nat.minFac_dvd x,h0⟩⟩).ne' he

theorem lane_square_balance (hc : c ∈ Icc 1 (scanY n 2))
    (hx : 2 ≤ x) (hy : scanY n 2 < x) :
    laneSquare n c x + ((afterBank n x).card - 1 : ℕ) * laneSquare n c x =
      (if x.Prime then (1:ℚ) else 0) + (if quietStrike n x then laneSquare n c x else 0)
      + ((afterBank n x).card:ℚ) * laneSquare n c x := by
  by_cases hp : x.Prime
  · have hq : ¬ quietStrike n x := fun h => hy.not_ge (hp.minFac_eq ▸ h.1)
    simp [hp,hq,lane_prime_weight hc hy hp,after_bank_empty hp]
  by_cases he : (afterBank n x).card = 0
  · simp [he,(quiet_or_prime hx he).resolve_right hp,hp]
  have hq : ¬ quietStrike n x := fun h => he h.2
  rw [ite_eq_right hp,ite_eq_right hq,Nat.cast_sub (Nat.pos_of_ne_zero he)]
  push_cast
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
