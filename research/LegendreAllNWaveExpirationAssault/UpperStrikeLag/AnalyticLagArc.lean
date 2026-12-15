import AnalyticInternalCost
import AnalyticInternalScale
import AnalyticInternalRoom
import AnalyticClippedAxis
import AnalyticLogSlot
import AnalyticPrimeArc
import AnalyticPivotRates
import AnalyticArcSpectrum

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset

variable {N U F d e x y H L : ℕ}

theorem shorten_axis {D R V A : ℕ} (h : axisRoom A N D R V) (hu : U ≤ N) :
    axisRoom A U D R V := by
  obtain ⟨a,b,c,f,g,m,k⟩ := h
  exact ⟨a,b,c,f,g,(Nat.mul_le_mul_left _ (Nat.sqrt_le_sqrt hu)).trans m,
    (Nat.add_le_add hu (Nat.sqrt_le_sqrt hu)).trans k⟩

/-- Cut the prime axis at any earlier stop. The square phase keeps
    the original lower endpoint and the same modulus room. -/
theorem lag_arc_prefix (hf : 2 ≤ F) (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F) (ha : N/F^3 ≤ U) (hu : U ≤ N)
    (hx : N*N ≤ x) (hx' : x ≤ 2*N*N) (hy : N*N ≤ y) (hy' : y ≤ 2*N*N) :
    let S := (Ioc (N/F^3) U).filter Nat.Prime
    (F:ℝ)^4*|arcRead S sourceRate ((x:ℝ)/d) - arcRead S sourceRate ((y:ℝ)/d)| ≤
      76*((Nat.log 2 N:ℝ)+2)*N*sourceRate N := by
  intro S
  have hn := (Nat.pow_le_pow_right (show 0 < F by linarith)
    (show 3 ≤ e by linarith)).trans hs
  obtain ⟨h1,h2⟩ := inside_grid_cap hf hn hd hd' hx hx'
  obtain ⟨h3,h4⟩ := inside_grid_cap hf hn hd hd' hy hy'
  have hh := source_arc_bound (B:=F^4) (m:=F^12)
    (shorten_axis (internal_label_room hf he hs) hu)
    (by rw [←pow_mul]) ha (by rw [←pow_mul])
    (by positivity) (by rw [←pow_add]) h1 h2 h3 h4
  rw [←Nat.cast_pow]
  refine hh.trans (mul_le_mul ?_ (source_rate_mono hu) (source_rate_nonneg _) (by positivity))
  have hl := Nat.log_mono_right (b:=2) (Nat.div_le_self N (F^3))
  have ht := Nat.mul_le_mul (Nat.add_le_add_right hl 2) (Nat.mul_div_le N (F^3))
  exact_mod_cast (show 18*(4*F^3)*(Nat.log 2 (N/F^3)+2)*(N/F^3)+4*U ≤
    76*(Nat.log 2 N+2)*N by nlinarith only [ht,hu,Nat.zero_le (Nat.log 2 N*N),Nat.zero_le N])

theorem lag_prefix_error (hf : 2 ≤ F) (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F) (ha : N/F^3 ≤ U) (hu : U ≤ N) (hh : H+L ≤ 2*N) :
    let S := (Ioc (N/F^3) U).filter Nat.Prime
    (F:ℝ)^2 * |∑ p ∈ S, slotCharge (N*N) H L d p*Real.log p| ≤
      76*((Nat.log 2 N:ℝ)+2)*N*sourceRate N := by
  intro S
  have hn : 2 ≤ N := hf.trans ((Nat.le_self_pow (by linarith : e ≠ 0) F).trans hs)
  have hp : N*N+H+L ≤ 2*N*N := by nlinarith only [hh,Nat.mul_le_mul_right N hn]
  have h1 := lag_arc_prefix (x:=N*N+H+L) (y:=N*N+H) hf he hs hd hd' ha hu
    (by linarith only [Nat.zero_le H,Nat.zero_le L]) hp (Nat.le_add_right ..)
    ((Nat.le_add_right ..).trans hp)
  have h2 := lag_arc_prefix (x:=N*N+L) (y:=N*N) hf he hs hd hd' ha hu (Nat.le_add_right ..)
    (by linarith only [hp,Nat.zero_le H]) le_rfl
    ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 2)).trans_eq (mul_assoc 2 N N).symm)
  have hz : ∀ p ∈ S, 0 < p := fun p hp' => (mem_filter.mp hp').2.pos
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [mul_left_comm,show ∀ t : ℝ, 2*|t| = |2*t| from fun t => by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)],
    source_arc_charge S hz _ _ _ d hd,abs_mul,abs_of_nonneg (sq_nonneg _),←mul_assoc]
  have hd0 : (d:ℝ)^2 ≤ (F:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hd' 2
  have hb : (F:ℝ)^2*(d:ℝ)^2 ≤ (F:ℝ)^4 :=
    (mul_le_mul_of_nonneg_left hd0 (sq_nonneg _)).trans_eq (by ring)
  refine (mul_le_mul hb (abs_sub ..) (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_add]
  exact (add_le_add h1 h2).trans_eq (by rw [two_mul])

theorem lag_suffix_error (hf : 2 ≤ F) (he : 2840 ≤ e) (hs : F^e ≤ N)
    (hd : 1 ≤ d) (hd' : d ≤ F) (ha : N/F^3 ≤ U) (hu : U ≤ N) (hh : H+L ≤ 2*N) :
    (F:ℝ)^2 * |∑ p ∈ (Ioc U N).filter Nat.Prime, slotCharge (N*N) H L d p*Real.log p| ≤
      152*((Nat.log 2 N:ℝ)+2)*N*sourceRate N := by
  have h := internal_source_error hf he hs hd hd' hh
  have h' := lag_prefix_error hf he hs hd hd' ha hu hh
  dsimp only at h h'
  rw [←Ioc_union_Ioc_eq_Ioc ha hu,filter_union,
    sum_union ((Ioc_disjoint_Ioc_of_le le_rfl).mono (filter_subset ..) (filter_subset ..))] at h
  generalize (∑ p ∈ (Ioc (N/F^3) U).filter Nat.Prime, slotCharge (N*N) H L d p*Real.log p) = a at h h'
  generalize (∑ p ∈ (Ioc U N).filter Nat.Prime, slotCharge (N*N) H L d p*Real.log p) = c at h ⊢
  have hh' : |c| ≤ |a+c| + |a| := by
    simpa using (abs_sub (a+c) a)
  linarith only [h,h',mul_le_mul_of_nonneg_left hh' (sq_nonneg (F:ℝ))]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
