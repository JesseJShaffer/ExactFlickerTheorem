import WaveTerminalMass
import WaveTerminalPacking
import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
import Goldbach.Research.LegendreQuadMajorantAndSqfreeDepth.PureRatSelbergCap2SetBridge
import Goldbach.Research.GoldbachO1GreedyDualOffDiag.PureRatSelbergQuadFormMajorant

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LegendreQuadMajorantAndSqfreeDepth GoldbachO1GreedyDualOffDiag
variable {n c j p : ℕ}

theorem clock_terminal_cap (hn : 256 ≤ n) (c : ℕ) :
    totalG (waveTerminal n c) idQ ≤ 32/15 := by
  by_cases hc : 1 ≤ c
  · have hp : 16 ≤ (genPrimeAt (n+1)).sqrt := Nat.le_sqrt.mpr
      ((show 16*16 ≤ n+1 by linarith).trans (genPrimeAt_strictMono.id_le _))
    have hk : (16:ℚ) ≤ (genPrimeAt (n+1)).sqrt := by exact_mod_cast hp
    have hs := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 15)
      (show 15 ≤ ((genPrimeAt (n+1)).sqrt:ℚ)-1 by linarith only [hk])
    linarith only [wave_terminal_mass (by linarith : 3 ≤ n) hc,hs]
  have he : waveTerminal n c = ∅ := eq_empty_iff_forall_notMem.mpr fun _ h =>
    hc (le_trans (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).1
      (mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1).2)
  norm_num [he,totalG]

/-- The bound applies also to the smaller supports left after removing any
    common factor. The top interval and the recursive interval are disjoint. -/
theorem clock_strip_mass (hn : 256 ≤ n) (hj : p ≤ genPrimeAt (n+1)^j)
    {A : Finset ℕ} (hD : A ⊆ cap2SetSelbergSupport n c)
    (hA : ∀ m ∈ A, c < p*m) :
    totalG A idQ ≤ 32/15*(j:ℚ) := by
  induction j generalizing p c A with
  | zero =>
    have he : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro m hm
      have ht := (mem_Icc.mp (mem_filter.mp (hD hm)).1).2
      exact (hA _ hm).not_ge ((Nat.mul_le_mul_right m hj).trans (by simpa using ht))
    simp [he,totalG]
  | succ j ih =>
    let q := genPrimeAt (n+1)
    have hq : 0 < q := (genPrimeAt_prime _).pos
    have ht : totalG (A.filter fun m => c < q*m) idQ ≤ 32/15 := by
      refine le_trans ?_ (clock_terminal_cap hn c)
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        exact mem_filter.mpr ⟨hD (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
      · intro m _ _
        rw [kernelG_id_eq_totient]
        positivity
    have hrest : totalG (A.filter fun m => ¬ c < q*m) idQ ≤ 32/15*(j:ℚ) := by
      apply ih (c := c/q) (p := q^j) le_rfl
      · intro m hm
        obtain ⟨hi,hb⟩ := mem_filter.mp hm
        obtain ⟨hu,he⟩ := mem_filter.mp (hD hi)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hu).1,
          (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact le_of_not_gt hb)⟩,he⟩
      · intro m hm
        rw [Nat.div_lt_iff_lt_mul hq,mul_right_comm]
        exact (hA _ (mem_filter.mp hm).1).trans_le (Nat.mul_le_mul_right _
          (show p ≤ q^j*q by simpa [pow_succ] using hj))
    have he := sum_filter_add_sum_filter_not A (fun m => c < q*m) (fun m => 1/kernelG idQ m)
    unfold totalG at *
    rw [← he,Nat.cast_succ]
    linarith only [ht,hrest]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
