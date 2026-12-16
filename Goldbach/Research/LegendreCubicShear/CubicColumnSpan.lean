import Goldbach.Research.LegendreCubicShear.CubicEndpointShear
import Goldbach.Research.CubicRSC.NearSqrtSliceWidening
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.OperationalBlockSums

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {N p u v h : ℕ}

theorem column_endpoints (hp : 0 < p) :
    u ∈ oddColumn N p ↔ p*u ∈ shellSet N ∧ Odd u := by
  simp only [oddColumn,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hp,
    Nat.le_div_iff_mul_le hp,shellSet,Nat.odd_iff,mul_comm p u]

theorem column_cube_chart (hp : p.Prime) (ho : p ≠ 2) (hle : p ≤ N)
    (hu : u ∈ oddColumn N p) :
    ∃ r, u = p+2*r ∧ p*u = trapezoidSum r (r+p) ∧
      p*u + 2*p*x2HalfSum p = p^3 + 2*p*r := by
  obtain ⟨hx,hou⟩ := (column_endpoints hp.pos).mp hu
  have hl : p ≤ u := le_of_not_gt fun hh =>
    (mem_Ioc.mp hx).1.not_ge (Nat.mul_le_mul hle (hh.le.trans hle))
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two ho
  obtain ⟨b,hb⟩ := hou
  have he : u = p+2*(b-a) := by
    linarith [Nat.sub_add_cancel (show a ≤ b by linarith)]
  refine ⟨b-a,he,?_,?_⟩
  · rw [translated_trapezoid,he]
  · rw [he,← translated_trapezoid,translated_cube hp]

/-- Both ends are actual placements, so equality at the open square is excluded. -/
theorem odd_column_separation (hp : 0 < p) (hu : u ∈ oddColumn N p)
    (hv : u + 2*h ∈ oddColumn N p) : p*h < N := by
  have h₁ := (mem_Ioc.mp ((column_endpoints hp).mp hu).1).1
  have h₂ := (mem_Ioc.mp ((column_endpoints hp).mp hv).1).2
  nlinarith only [h₁,h₂]

theorem column_radius_bound (hp : 0 < p) (hh : N ≤ p*(h+1)) :
    (oddColumn N p).card ≤ h+1 := by
  rcases (oddColumn N p).eq_empty_or_nonempty with he|hne
  · simp [he]
  let a := (oddColumn N p).min' hne
  have ha : a ∈ oddColumn N p := min'_mem _ _
  have ex (u : ℕ) (hu : u ∈ oddColumn N p) : ∃ i, u = a+2*i ∧ i ≤ h := by
    have hl : a ≤ u := min'_le _ _ hu
    obtain ⟨b,hb⟩ := ((column_endpoints hp).mp ha).2
    obtain ⟨c,hc⟩ := ((column_endpoints hp).mp hu).2
    have he : u = a+2*(c-b) := by
      linarith [Nat.sub_add_cancel (show b ≤ c by linarith)]
    refine ⟨c-b,he,le_of_not_gt fun ho => ?_⟩
    rw [he] at hu
    exact (odd_column_separation hp ha hu).not_ge (hh.trans (Nat.mul_le_mul_left _ ho))
  have hsub : oddColumn N p ⊆ (range (h+1)).image (fun i => a+2*i) := by
    intro u hu
    obtain ⟨i,hi,hle⟩ := ex u hu
    exact mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hle), hi.symm⟩
  exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq (card_range _)))

theorem cube_crossing_column_cap (hp : 0 < p) (hl : N*N < p^3) :
    (oddColumn N p).card ≤ p.sqrt + 1 := by
  apply column_radius_bound hp
  apply le_of_not_gt
  intro h
  have hh : p < (p.sqrt+1)*(p.sqrt+1) := Nat.lt_succ_sqrt p
  have he : p^3 ≤ p*(p.sqrt+1)*(p*(p.sqrt+1)) := by
    nlinarith only [Nat.mul_le_mul_left (p*p) hh.le]
  exact hl.not_ge (he.trans (Nat.mul_le_mul h.le h.le))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
