import AnalyticClipSupports
import SupportCombs

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
noncomputable section
variable {P : Finset ℕ} {p : ℕ}

def railSlope (P : Finset ℕ) := ∑ p ∈ P, Real.log p / p

def railEdge (L : ℝ) (p : ℕ) (S : Finset ℕ) :=
  if p ∈ S then 0 else railDrop L p S * (Real.log p - railDrop L p S) / p

def railFlow (P : Finset ℕ) (L : ℝ) :=
  railArea P (fun S => railTop L S ^ 2) -
    ∑ p ∈ P, railArea (P.erase p) (fun S => railDrop L p S ^ 2) / p

theorem rail_drop_pos (p : ℕ) (L : ℝ) (S : Finset ℕ) :
    0 ≤ railDrop L p S :=
  le_min (Real.log_natCast_nonneg _) (le_max_right ..)

theorem rail_edge_pos (p : ℕ) (L : ℝ) (S : Finset ℕ) : 0 ≤ railEdge L p S := by
  unfold railEdge
  split
  · exact le_rfl
  exact div_nonneg (mul_nonneg (rail_drop_pos ..)
    (sub_nonneg.mpr (min_le_left _ _))) (Nat.cast_nonneg _)

theorem rail_strike_transfer (h : primeRails P) (hp : p ∈ P) (L : ℝ) :
    railArea (P.erase p) (fun S => railDrop L p S ^ 2) / p =
      railArea P (fun S => railTop L S * (Real.log p / p -
        (if p ∈ S then Real.log p else 0)) - railEdge L p S) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast (h p hp).one_lt
  have h0 : (p:ℝ) ≠ 0 := by linarith
  have he : (p:ℝ)-1 ≠ 0 := by linarith
  rw [rail_area_split hp,railArea,railArea,div_eq_mul_inv,sum_mul,←sum_add_distrib]
  refine sum_congr rfl fun S hs => ?_
  have hn : p ∉ S := fun hh => notMem_erase _ _ (mem_powerset.mp hs hh)
  simp only [rail_mass_insert (h _ hp) hn,rail_top_insert hn,railEdge,hn,
    mem_insert_self,ite_false,ite_true]
  field_simp
  ring

theorem rail_flow_exact (h : primeRails P) (L : ℝ) :
    railFlow P L = railArea P (fun S => railTop L S*(L-railSlope P) +
      ∑ p ∈ P, railEdge L p S) := by
  unfold railFlow
  rw [sum_congr rfl (fun p hp => rail_strike_transfer h hp L)]
  simp only [railArea]
  rw [sum_comm (s:=P),←sum_sub_distrib]
  refine sum_congr rfl fun S hs => ?_
  rw [←mul_sum,←mul_sub,sum_sub_distrib,←mul_sum,sum_sub_distrib,←sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (mem_powerset.mp hs)]
  change _ * (railTop L S ^ 2 - (railTop L S * (railSlope P - railLog S) - _)) = _
  unfold railTop
  rcases le_total (L-railLog S) 0 with ha|ha
  · rw [max_eq_right ha]
    ring
  rw [max_eq_left ha]
  ring

end
end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
