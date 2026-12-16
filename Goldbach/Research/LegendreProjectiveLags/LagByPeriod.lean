import Goldbach.Research.LegendreProjectiveLags.LagIndex
import Goldbach.Research.LegendreProjectiveLags.LagShift
import Goldbach.Research.LegendreProjectiveLags.LagTranspose
import Goldbach.Research.LegendreProjectiveLags.ContactGram
import Goldbach.Research.LegendreNormExchange.ChartContacts
import Goldbach.Research.LegendreConicPairs.ChartCharacters
import Goldbach.Research.LegendreConicPairs.ArcMultiplicity
import Goldbach.Research.LegendreProjectiveLags.SparseRank
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b t p x y k P L : ℕ}

theorem contact_nonneg (N t p : ℕ) : 0 ≤ chartContact N t N.sqrt p :=
  sum_nonneg fun _ _ => by positivity

theorem chart_mass_nn (N t s : ℕ) : 0 ≤ chartSupply N t s :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

def lagSources (N P : ℕ) := (gapPrimes N.sqrt N).filter (· ≤ P)

def lagColumn (N t p : ℕ) :=
  denseWeight (chartSupply N t N.sqrt) p * lagMark N t p

def lagSlice (N t P k : ℕ) :=
  ∑ p ∈ lagSources N P, denseWeight (chartSupply N t N.sqrt) p * (2 * shiftMark N t p k)

def lagExposed (N P L : ℕ) :=
  ∑ k ∈ lagTimes N with L < k, ∑ t ∈ chartLabels, lagSlice N t P k

def lagSubtotal (N P : ℕ) :=
  ∑ t ∈ chartLabels, ∑ p ∈ lagSources N P, lagColumn N t p

theorem lag_reorder (N P : ℕ) :
    lagSubtotal N P = ∑ k ∈ lagTimes N, ∑ t ∈ chartLabels, lagSlice N t P k := by
  rw [lagSubtotal,sum_comm (s:=lagTimes N)]
  refine sum_congr rfl fun t _ => ?_
  rw [show (∑ k ∈ lagTimes N, lagSlice N t P k) = _ from sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [lagColumn,lag_shift_exact (mem_filter.mp hp).1,mul_sum,mul_sum]

theorem common_by_lag (N : ℕ) :
    commonPrice N = ∑ k ∈ lagTimes N, ∑ t ∈ chartLabels, lagSlice N t N k := by
  rw [←lag_reorder,←lag_transpose,lagSubtotal,lagSources,lagPrice]
  simp only [filter_true_of_mem (show ∀ p ∈ gapPrimes N.sqrt N, p ≤ N from fun p h =>
    (mem_Ioc.mp (mem_filter.mp h).1).2),lagColumn]

theorem shift_mark_cap (hp : 0<p) (N t k : ℕ) :
    shiftMark N t p k ≤ 4 * chartContact N t N.sqrt p := by
  rw [shiftMark,chart_contact_count N t hp,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show lagStarts N t p k ⊆ markedChart N t p from filter_subset ..) (fun _ _ _ => by positivity))
  refine sum_le_sum fun x h => ?_
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast screened_cell_bound (mem_filter.mp (mem_filter.mp (mem_filter.mp h).2).1).1

theorem dense_weight_cap (hp : p ≤ P) {F : ℚ} (hf : 0 ≤ F) :
    denseWeight F p ≤ ((P:ℚ)+1)/(2*F) := by
  unfold denseWeight
  split
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hp 1) (by positivity)
  exact div_nonneg (by positivity) (by positivity)

theorem dense_weight_nn (p : ℕ) {F : ℚ} (hf : 0 ≤ F) :
    0 ≤ denseWeight F p := by unfold denseWeight; split <;> positivity

/-- For a fixed positive shift there is at most one forward partner
per first endpoint. This bound has no minimum chart mass hypothesis. -/
theorem lag_slice_limit (N t P k : ℕ) :
    lagSlice N t P k ≤ 12*((P:ℚ)+1) := by
  let F := chartSupply N t N.sqrt
  have hf : 0 ≤ F := chart_mass_nn ..
  have hh : (∑ p ∈ lagSources N P, chartContact N t N.sqrt p) ≤ 3*F :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => contact_nonneg ..)).trans
      (chart_rank_total ..)
  calc
    _ ≤ ((P:ℚ)+1)/(2*F) * (8*∑ p ∈ lagSources N P, chartContact N t N.sqrt p) := by
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun p h => ?_
      obtain ⟨hp,ht⟩ := mem_filter.mp h
      have hp0 := (mem_filter.mp hp).2.pos
      exact mul_le_mul (dense_weight_cap ht hf) (by linarith only [shift_mark_cap hp0 N t k])
        (by unfold shiftMark; positivity) (by positivity)
    _ ≤ ((P:ℚ)+1)/(2*F) * (8*(3*F)) := by gcongr
    _ ≤ _ := by
      rcases hf.eq_or_lt with h|h
      · rw [←h]; simp; positivity
      apply le_of_eq
      field_simp
      ring

theorem lag_slice_total (N P k : ℕ) :
    ∑ t ∈ chartLabels, lagSlice N t P k ≤ 36*((P:ℚ)+1) := by
  have h := sum_le_sum (s:=chartLabels) fun t _ => lag_slice_limit N t P k
  simpa only [sum_const,nsmul_eq_mul,show chartLabels.card = 3 by norm_num [chartLabels],
    ←mul_assoc,show ((3:ℕ):ℚ)*12=36 by norm_num] using h

theorem lag_clip (N P L : ℕ) :
    lagSubtotal N P ≤ lagExposed N P L + 36*L*((P:ℚ)+1) := by
  rw [lag_reorder,←sum_filter_add_sum_filter_not _ (L<·),lagExposed,add_le_add_iff_left]
  have he : ((lagTimes N).filter (fun k => ¬ L<k)).card ≤ L := by
    apply le_trans _ (show (Ioc 0 L).card ≤ L by simp)
    exact card_le_card (fun _ h => mem_Ioc.mpr
      ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,le_of_not_gt (mem_filter.mp h).2⟩)
  refine (sum_le_sum fun k _ => lag_slice_total N P k).trans ?_
  rw [sum_const,nsmul_eq_mul,←mul_assoc,mul_comm _ (36:ℚ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he)
    (by norm_num)) (by positivity)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
