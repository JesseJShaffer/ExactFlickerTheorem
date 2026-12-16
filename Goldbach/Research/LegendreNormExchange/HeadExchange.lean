import Goldbach.Research.LegendreNormExchange.ChartHead
import Goldbach.Research.LegendreNormExchange.ChartContacts
import Goldbach.Research.LegendreNormExchange.ChartRate
import Goldbach.Research.LegendreNormExchange.ProjectiveChart
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreNormExchange.ExchangePrime
import Goldbach.Research.LegendreNormExchange.ExchangeSlice
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreNormExchange.NormPivot
import Goldbach.Research.LegendreConicPairs.ParentRails
import Goldbach.Research.LegendreGammaSigns.RailContent
import PrimePulseGenerator.PrimePulseGeneratorSource
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.LegendreReciprocalTurnover.TurnTiles
import ExactSpecies.FourRailPrimeSpecies

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar ExactSpecies.FourRailPrimeSpecies
open PrimePulseGenerator.PrimePulseGeneratorSource
variable {N t p s u : ℕ} {a b : ℤ}

/-- The cofactor clears exactly the earlier primes. The owner may strike again. -/
def headTile (N t p : ℕ) :=
  (reciprocalTile N 6 p).filter fun u => isZRough (p-1) u ∧ otherRail (p*u) = t

theorem head_tile_read (hp : p.Prime) :
    u ∈ headTile N t p ↔ p*u ∈ chartRows N t (p-1) := by
  have hs : isZRough (p-1) p := by
    intro q hq hd
    obtain ⟨hi,hq⟩ := mem_filter.mp hq
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    exact (Nat.sub_lt hp.pos (by norm_num : 0 < 1)).not_ge (he ▸ (mem_Icc.mp hi).2)
  simp only [headTile,chartRows,mem_filter,tile_read hp.pos,conicScreen,bilateral_read,
    hs,true_and,railRows]
  rw [←Nat.coprime_mul_iff_left]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨⟨⟨h1,rough_purePk_mod12_rail_determined_by_factors h2⟩,h3⟩,h4⟩
  rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
  exact ⟨⟨h1,rail_six_unit h2⟩,h3,h4⟩

theorem head_exchange_contact (N : ℕ) (hp : p.Prime) (hg : 3<p)
    (h : normPivot p (railShift t) a b) :
    chartContact N t (p-1) p =
      ∑ u ∈ headTile N t p, ((exchangeSlice N p u (railShift t) a b).card:ℚ) := by
  have hs (x : ℕ) (hx : x ∈ chartRows N t (p-1)) :
      ((fullCells N x).card:ℚ)*(bPulse p 0 x:ℚ) =
        if p ∣ x then ((fullCells N x).card:ℚ) else 0 := by
    rw [chart_contact_pulse (mem_filter.mp hx).1 hp.pos]
    split <;> simp
  rw [chartContact,sum_congr rfl hs,←sum_filter]
  symm
  refine sum_bij' (fun u _ => p*u) (fun x _ => x/p) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hu => mem_filter.mpr ⟨(head_tile_read hp).mp hu,dvd_mul_right ..⟩
  · intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    rwa [head_tile_read hp,Nat.mul_div_cancel' hd]
  · exact fun _ _ => Nat.mul_div_cancel_left _ hp.pos
  · exact fun _ hx => Nat.mul_div_cancel' (mem_filter.mp hx).2
  intro u hu
  obtain ⟨hs,he⟩ := mem_filter.mp ((head_tile_read hp).mp hu)
  have hk : railShift (p*u)=railShift t := he ▸ exchange_shift.symm
  exact_mod_cast exchange_slice_card hp hg (mem_filter.mp (mem_filter.mp hs).1).1 hk h

theorem head_comb_exchange (N : ℕ) (hp : p.Prime) (hg : 3<p)
    (ht : p%12=1 ∨ p%12=t) (h : normPivot p (railShift t) a b) :
    chartLoss N t p = (∑ u ∈ headTile N t p,
      ((exchangeSlice N p u (railShift t) a b).card:ℚ)) -
      chartRateAt t p * chartSupply N t (p-1) := by
  rw [comb_head_exact N hp hg ht h,comb_contact_exact _ _ hp hg ht h,
    head_exchange_contact N hp hg h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
