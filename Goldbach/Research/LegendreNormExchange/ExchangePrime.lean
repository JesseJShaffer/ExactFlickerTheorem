import Goldbach.Research.LegendreNormExchange.ChartContacts
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreConicPairs.PairTiles
import Goldbach.Research.LegendreConicPairs.ParentRails
import Goldbach.Research.LegendreConicPairs.ConicProduct
import Goldbach.Research.LegendreNormExchange.NormPivot
import Goldbach.Research.LegendreNormExchange.ExchangeSlice
import Goldbach.Research.LegendreGammaSigns.AffineSlope
import Goldbach.Research.LegendreConicPairs.ChartCharacters
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Topologies.PrimeModularSignatures

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Topologies.PrimeModularSignatures
variable {N p u x t : ℕ} {a b : ℤ}

theorem exchange_shift {x : ℕ} : railShift (otherRail x) = railShift x := by
  unfold otherRail
  split
  · rename_i h; norm_num [railShift,h]
  simp [railShift]

theorem exchange_form (ht : t ∈ chartLabels) :
    t%12 ∈ mod12UnitRailsFinset ∧ otherRail t=t := by
  simp only [chartLabels,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> norm_num [mod12UnitRailsFinset,otherRail]

theorem exchange_exists (ht : t ∈ chartLabels) (hp : p.Prime) (hg : 3<p)
    (hr : p%12=1 ∨ p%12=t) : ∃ a b, normPivot p (railShift t) a b := by
  apply pivot_exists hp hg
  · unfold railShift
    split_ifs <;> simp
  apply (source_rail_iff (exchange_form ht).1 hp hg).mpr
  rwa [railAccept,(exchange_form ht).2]

def exchangeTile (N t p : ℕ) := (conicTile N p).filter fun u => otherRail (p*u)=t

theorem exchange_tile_read (hp : p ∈ gapPrimes N.sqrt N) :
    u ∈ exchangeTile N t p ↔ p*u ∈ chartRows N t N.sqrt := by
  rw [exchangeTile,chartRows,mem_filter,mem_filter,conic_tile_read hp]

theorem exchange_tile_count (hp : p ∈ gapPrimes N.sqrt N) (t : ℕ) :
    chartContact N t N.sqrt p =
      ∑ u ∈ exchangeTile N t p, ((fullCells N (p*u)).card:ℚ) := by
  have h0 := (mem_filter.mp hp).2.pos
  have hs (x : ℕ) (hx : x ∈ chartRows N t N.sqrt) :
      ((fullCells N x).card:ℚ)*↑(PrimePulseGenerator.PrimePulseGeneratorSource.bPulse p 0 x) =
        if p ∣ x then ((fullCells N x).card:ℚ) else 0 := by
    rw [chart_contact_pulse (mem_filter.mp hx).1 h0]
    split <;> simp
  rw [chartContact,sum_congr rfl hs,←sum_filter]
  refine sum_bij' (fun x _ => x/p) (fun u _ => p*u) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h,hd⟩ := mem_filter.mp hx
    rwa [exchange_tile_read hp,Nat.mul_div_cancel' hd]
  · exact fun u hu => mem_filter.mpr ⟨(exchange_tile_read hp).mp hu,dvd_mul_right p _⟩
  · exact fun _ hx => Nat.mul_div_cancel' (mem_filter.mp hx).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ h0
  intro x hx
  rw [Nat.mul_div_cancel' (mem_filter.mp hx).2]

theorem exchange_contact_zero (hp : p ∈ gapPrimes N.sqrt N)
    (hn : ¬(p%12=1 ∨ p%12=t)) : chartContact N t N.sqrt p=0 := by
  rw [exchange_tile_count hp]
  apply sum_eq_zero
  intro u hu
  obtain ⟨hs,he⟩ := mem_filter.mp ((exchange_tile_read hp).mp hu)
  obtain ⟨hi,_⟩ := mem_filter.mp hs
  have h0 : 0 < p*u := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hi).1).1
  have hz : (fullCells N (p*u)).card=0 := by
    by_contra hh
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hh)
    have h := (parent_sign_read hi).mp (mem_filter.mpr ⟨hi,v,mem_filter.mp hv⟩)
      p (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,dvd_mul_right ..,h0.ne'⟩)
    exact hn (by rwa [railAccept,he] at h)
  simp [hz]

theorem exchange_contact (hp : p ∈ gapPrimes N.sqrt N) (hg : 3<p)
    (hf : normPivot p (railShift t) a b) :
    chartContact N t N.sqrt p =
      ∑ u ∈ exchangeTile N t p, ((exchangeSlice N p u (railShift t) a b).card:ℚ) := by
  rw [exchange_tile_count hp]
  refine sum_congr rfl (fun u hu => ?_)
  obtain ⟨hs,he⟩ := mem_filter.mp ((exchange_tile_read hp).mp hu)
  have hk : railShift (p*u) = railShift t := he ▸ exchange_shift.symm
  rw [exchange_slice_card (mem_filter.mp hp).2 hg (mem_filter.mp (mem_filter.mp hs).1).1 hk hf]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
