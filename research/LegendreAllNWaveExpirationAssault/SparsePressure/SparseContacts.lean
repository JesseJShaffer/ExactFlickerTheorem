import SparseRank
import AxisBound
import ChartContacts
import ChartCharacters
import PairTiles
import ArcMultiplicity
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalTurnover.TurnTiles
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
variable {N P p t : ℕ}

def sparseSources (N t : ℕ) := (gapPrimes N.sqrt N).filter fun p : ℕ =>
  2*chartSupply N t N.sqrt < (p:ℚ)+1

def sparseContacts (N : ℕ) :=
  ∑ t ∈ chartLabels, ∑ p ∈ sparseSources N t, chartContact N t N.sqrt p

theorem contact_nonneg (N t p : ℕ) : 0 ≤ chartContact N t N.sqrt p :=
  sum_nonneg fun _ _ => by positivity

theorem sparse_one_rail (N t P : ℕ) :
    ∑ p ∈ sparseSources N t, chartContact N t N.sqrt p ≤
      (3:ℚ)/2*P + ∑ p ∈ gapPrimes N.sqrt N with P<p, chartContact N t N.sqrt p := by
  by_cases hl : 2*chartSupply N t N.sqrt < (P:ℚ)+1
  · have hm : 2*chartSupply N t N.sqrt ≤ (P:ℚ) := by
      unfold chartSupply at hl ⊢
      rw [←Nat.cast_sum] at hl ⊢
      have hh : 2*(∑ x ∈ chartRows N t N.sqrt, (fullCells N x).card) < P+1 := by
        exact_mod_cast hl
      exact_mod_cast Nat.le_of_lt_succ hh
    refine le_trans ?_ ((chart_rank_total N t).trans ?_)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ => contact_nonneg N t p)
    apply le_add_of_le_of_nonneg
    · linarith only [hm]
    exact sum_nonneg fun _ _ => contact_nonneg ..
  refine le_add_of_nonneg_of_le (by positivity)
    (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => contact_nonneg ..)
  intro p hp
  obtain ⟨hi,hu⟩ := mem_filter.mp hp
  have he : (P:ℚ) < p := by linarith only [hl,hu]
  exact mem_filter.mpr ⟨hi,by exact_mod_cast he⟩

theorem contact_all_charts (hp : p ∈ gapPrimes N.sqrt N) :
    ∑ t ∈ chartLabels, chartContact N t N.sqrt p =
      ∑ u ∈ conicTile N p, ((fullCells N (p*u)).card:ℚ) := by
  have h0 := (mem_filter.mp hp).2.pos
  have hs (x : ℕ) (hx : x ∈ conicScreen N N.sqrt) :
      ((fullCells N x).card:ℚ)*↑(PrimePulseGenerator.PrimePulseGeneratorSource.bPulse p 0 x) =
        if p ∣ x then ((fullCells N x).card:ℚ) else 0 := by
    rw [chart_contact_pulse hx h0]
    split <;> simp
  unfold chartContact
  rw [chart_disjoint_sum,sum_congr rfl hs,←sum_filter]
  refine sum_bij' (fun x _ => x/p) (fun u _ => p*u) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h,hd⟩ := mem_filter.mp hx
    rwa [conic_tile_read hp,Nat.mul_div_cancel' hd]
  · exact fun u hu => mem_filter.mpr ⟨(conic_tile_read hp).mp hu,dvd_mul_right p _⟩
  · exact fun _ hx => Nat.mul_div_cancel' (mem_filter.mp hx).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ h0
  intro x hx
  rw [Nat.mul_div_cancel' (mem_filter.mp hx).2]

theorem sparse_fitted_price (N P : ℕ) : sparseContacts N ≤
    (9:ℚ)/2*P + 4*axialContacts N.sqrt.factorial (N^2) (N^2+2*N) P N := by
  refine (sum_le_sum (s:=chartLabels) fun t _ => sparse_one_rail N t P).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,show chartLabels.card=3 by
    norm_num [chartLabels],show ((3:ℕ):ℚ)*(3/2*P) = 9/2*P by push_cast; ring]
  apply add_le_add_right
  rw [sum_comm,axialContacts,mul_sum]
  have he : ((gapPrimes N.sqrt N).filter (P<·)) ⊆ ((Ioc P N).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hh,(mem_Ioc.mp hi).2⟩,hp⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg he (fun p _ _ => by positivity))
  refine sum_le_sum fun p hp => ?_
  have hi := (mem_filter.mp hp).1
  rw [contact_all_charts hi,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=conicTile N p) ?_ (fun u _ _ => by positivity))
  · exact sum_le_sum fun u hu => by
      rw [mul_one]; exact_mod_cast screened_cell_bound ((conic_tile_read hi).mp hu)
  intro u hu
  obtain ⟨hu,hs⟩ := mem_filter.mp hu
  apply mem_filter.mpr
  refine ⟨by rw [sq]; exact (mem_filter.mp hu).1, Nat.coprime_of_dvd ?_⟩
  intro q hq hd hf
  exact (above_bank_iff.mp hs q hq hd).not_ge (hq.dvd_factorial.mp hf)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
