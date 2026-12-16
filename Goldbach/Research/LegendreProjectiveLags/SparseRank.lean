import Goldbach.Research.LegendreNormExchange.ChartContacts
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreConicPairs.PairReceiver
import Goldbach.Research.LegendreConicPairs.ConicProduct
import Goldbach.Research.LegendreConicPairs.ParentSigns
import Topologies.Domains.ExactExponentDomains_PrimeEx
import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N x t : ℕ}

theorem screened_rank_bound (hx : x ∈ conicScreen N N.sqrt) :
    x.primeFactors.card ≤ 3 := by
  obtain ⟨hr,hs⟩ := mem_filter.mp hx
  obtain ⟨hl,hh⟩ := mem_Ioc.mp (mem_filter.mp hr).1
  have h0 : 1 ≤ x := Nat.one_le_of_lt hl
  have hu : x < (N.sqrt+1)^4 := by
    rw [show 4=2*2 by rfl,pow_mul]
    exact (show x < (N+1)^2 by nlinarith only [hh]).trans_le
      (Nat.pow_le_pow_left (Nat.lt_succ_sqrt' N) 2)
  have hv := (clock_bounds h0).trans_lt (power_stretch_reverse_backfill_omega_lt h0 hs hu)
  have he : x.primeFactors = primeDivisorSupport x := by
    ext p
    rw [mem_primeDivisorSupport_iff h0,Nat.mem_primeFactors]
    simp [Nat.ne_of_gt h0]
  rw [he]
  exact Nat.le_of_lt_succ hv

theorem screened_cell_bound (hx : x ∈ conicScreen N N.sqrt) :
    (fullCells N x).card ≤ 4 := by
  have hg := full_copies (mem_filter.mp hx).1
  have ht : 2^x.primeFactors.card ≤ (2:ℕ)^3 :=
    Nat.pow_le_pow_right Nat.two_pos (screened_rank_bound hx)
  unfold signedCopies at hg
  split at hg <;> linarith only [hg,ht]

theorem chart_rank_total (N t : ℕ) :
    ∑ p ∈ gapPrimes N.sqrt N, chartContact N t N.sqrt p ≤ 3 * chartSupply N t N.sqrt := by
  rw [chartSupply,mul_sum]
  unfold chartContact
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  have h := (mem_filter.mp hx).1
  have h0 := Nat.ne_of_gt (Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1).1)
  have hsub : ((gapPrimes N.sqrt N).filter (· ∣ x)) ⊆ x.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,h0⟩
  have hc := (card_le_card hsub).trans (screened_rank_bound h)
  rw [←mul_sum,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have he (p : ℕ) (hp : p ∈ gapPrimes N.sqrt N) :
      (PrimePulseGenerator.PrimePulseGeneratorSource.bPulse p 0 x:ℚ) = if p ∣ x then 1 else 0 := by
    rw [chart_contact_pulse h (mem_filter.mp hp).2.pos]
    split <;> simp
  rw [sum_congr rfl he,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
