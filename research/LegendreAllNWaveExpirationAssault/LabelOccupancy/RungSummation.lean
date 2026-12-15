import RungWeight

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
variable {s a d : ℕ} {S : Finset ℕ}

def octaveRate (a d : ℕ) : ℚ :=
  2/(a:ℚ) + ∑ i ∈ range d, 1/((a:ℚ)+i)

def octaveGap (a d : ℕ) (t : ℕ) : ℚ :=
  ((a:ℚ)+d-Nat.log 2 (t+1))*(1/t)

theorem octave_rate_step (ha : 0 < a) (d : ℕ) :
    ((a:ℚ)+d)*octaveRate a (d+1) = ((a:ℚ)+d)*octaveRate a d + 1 := by
  rw [octaveRate,octaveRate,sum_range_succ,←add_assoc,mul_add,
    mul_one_div_cancel (by positivity : (a:ℚ)+d ≠ 0)]

theorem outside_octave (hs : 2^a ≤ s) {t : ℕ} (ht : 2^d*s ≤ t) :
    octaveGap a d t ≤ 0 := by
  have h1 : 2^(a+d) ≤ t+1 := by
    rw [add_comm,pow_add]
    exact ((Nat.mul_le_mul_left _ hs).trans ht).trans t.le_succ
  have h2 : (a:ℚ)+d ≤ Nat.log 2 (t+1) := by
    exact_mod_cast Nat.le_log_of_pow_le (by norm_num) h1
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2) (by positivity)

/-- Sum the bit charges by parts. The common two-unit primorial cost
enters at the first rung only. -/
theorem octave_key_budget (ha : 0 < a) (hs : 2^a ≤ s)
    (hr : S ⊆ Ico s (2^d*s)) (hp : ∀ t ∈ S, (t+1).Prime) :
    (s:ℚ)*(∑ t ∈ S, (1:ℚ)/t) ≤ (s+1:ℚ)*octaveRate a d ∧
    (s:ℚ)*(∑ t ∈ S, octaveGap a d t) + (s+1:ℚ)*(d+2) ≤
      (s+1:ℚ)*((a:ℚ)+d)*octaveRate a d := by
  induction d generalizing S with
  | zero =>
    have he : S = ∅ := by simpa using hr
    rw [he,sum_empty,sum_empty,octaveRate]
    simp only [range_zero,sum_empty,add_zero,mul_zero,Nat.cast_zero,zero_add]
    refine ⟨by positivity,?_⟩
    rw [mul_assoc,mul_div_cancel₀ _ (by positivity : (a:ℚ) ≠ 0)]
  | succ d ih =>
    let T := S.filter fun t => t < 2^d*s
    have hT : T ⊆ Ico s (2^d*s) := fun t ht => mem_Ico.mpr
      ⟨(mem_Ico.mp (hr (mem_filter.mp ht).1)).1,(mem_filter.mp ht).2⟩
    have h0 := (ih hT fun _ h => hp _ (mem_filter.mp h).1).2
    have hx : ∑ t ∈ S, octaveGap a d t ≤ ∑ t ∈ T, octaveGap a d t := by
      rw [←sum_sdiff (filter_subset (fun t => t < 2^d*s) S)]
      apply add_le_of_nonpos_left
      refine sum_nonpos fun t ht => outside_octave hs (le_of_not_gt ?_)
      exact fun he => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,he⟩)
    have h1 := (add_le_add_left (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg s))
      ((s+1:ℚ)*(d+2))).trans h0
    have h2 := valued_rung_bound (fun t => Nat.log 2 (t+1))
      (fun t _ => Nat.pow_log_le_self _ (Nat.succ_ne_zero t))
      ((Nat.two_pow_pos a).trans_le hs) hr hp (le_refl _)
    have h3 := congrArg (fun q => ((s:ℚ)+1)*q) (octave_rate_step ha d)
    have h4 : (s:ℚ)*(∑ t ∈ S, (1:ℚ)/t) ≤ (s+1:ℚ)*octaveRate a (d+1) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (a:ℚ)+d)
      simp only [octaveGap,sub_mul,sum_sub_distrib,←mul_sum] at h1
      push_cast at h2
      linarith only [h1,h2,h3]
    refine ⟨h4,?_⟩
    have he : ∑ t ∈ S, octaveGap a (d+1) t =
        (∑ t ∈ S, octaveGap a d t) + ∑ t ∈ S, (1:ℚ)/t := by
      rw [←sum_add_distrib]
      exact sum_congr rfl fun t _ => by unfold octaveGap; push_cast; ring
    rw [he,Nat.cast_add,Nat.cast_one]
    linarith only [h1,h4,h3]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
