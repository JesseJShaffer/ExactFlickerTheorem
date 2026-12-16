import ProjectiveToll
import SparseRank
import SparseContacts
import SparseSpace
import SparseBand
import AxisBound
import ChartContacts
import ChartCharacters
import PairTiles
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
variable {N g j : ℕ}

theorem projective_above (N P : ℕ) :
    ∑ t ∈ chartLabels, ∑ p ∈ gapPrimes N.sqrt N with P<p, chartContact N t N.sqrt p ≤
      4*axialContacts N.sqrt.factorial (N^2) (N^2+2*N) P N := by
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


theorem projective_both (N P : ℕ) :
    projectiveToll N ≤ (9:ℚ)/2*(P+1) + 4*axialContacts N.sqrt.factorial (N^2) (N^2+2*N) P N := by
  have step (t : ℕ) :
      ∑ p ∈ gapPrimes N.sqrt N,
        projectiveWeight (chartSupply N t N.sqrt) p * chartContact N t N.sqrt p ≤
        (3:ℚ)/2*(P+1) + ∑ p ∈ gapPrimes N.sqrt N with P<p, chartContact N t N.sqrt p := by
    rw [←sum_filter_add_sum_filter_not (gapPrimes N.sqrt N) (· ≤ P)]
    apply add_le_add (projective_small ..)
    simp only [not_le]
    exact sum_le_sum fun p _ => mul_le_of_le_one_left (contact_nonneg ..)
      (projective_weight_unit ..).2
  refine (sum_le_sum (s:=chartLabels) fun t _ => step t).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,show chartLabels.card=3 by norm_num [chartLabels]]
  apply add_le_add _ (projective_above ..)
  push_cast
  linarith

theorem projective_shared_price (hj : 2 ≤ j) (hg : g=2^j) (hn : (4^g)^64 ≤ N) :
    projectiveToll N ≤ (40*(j:ℚ)+25)*N/(g:ℚ)^2 := by
  have hg4 : 4 ≤ g := hg ▸ Nat.pow_le_pow_right Nat.two_pos hj
  have hs := sparse_start hg4 rfl hn
  have h : N ≤ N/g^2 * 2^(2*j+1) := by
    rw [pow_succ' (2:ℕ) (2*j),mul_comm 2 j,pow_mul,←hg]
    exact hs
  have hb := sparse_band_total hg4 rfl hn hs (le_refl _) h
  have h0 : 0 < (g:ℚ) := by exact_mod_cast (by linarith : 0 < g)
  have hP : ((N/g^2:ℕ):ℚ) ≤ N/(g:ℚ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self N (g^2)
  have hv : (9:ℚ) ≤ ((N/g^2:ℕ):ℚ) := by
    have h1 := (sparse_room hg4 rfl).1
    have h2 : 9 ≤ (4^g)^2 := (show 9 ≤ 4^g by linarith).trans (Nat.le_self_pow (by norm_num) _)
    exact_mod_cast h2.trans ((Nat.le_mul_of_pos_right _ (by linarith : 0<g)).trans
      (sparse_axis_width hg4 rfl hn hs))
  have hl : 9/2*(((N/g^2:ℕ):ℚ)+1) ≤ 5*(N/(g:ℚ)^2) := by linarith
  refine (projective_both N (N/g^2)).trans ((add_le_add hl
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℚ)≤4))).trans_eq ?_)
  push_cast
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
