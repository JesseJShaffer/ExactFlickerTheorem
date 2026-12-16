import PowerFaces
import PowerQuintet
import PowerBands
import PowerSlope
import PowerPhase
import PowerTip
import PowerZero

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {x N p q : ℕ} {S : Finset ℕ}
variable {b : ℕ}

/-- Seventh-order cutoff, with arbitrary exponents attached to each source. -/
theorem seventh_excess_shape (hn : 30 ≤ N) (hb : N*N+2*N < (b+1)^7)
    (hx : x ∈ headRows N b) (he : 1 < |powerContrast N x|) :
    (lowPowers N x).card = 5 ∧ (highPowers N x).card = 0 ∧
    -5 ≤ powerContrast N x ∧ powerContrast N x ≤ 1 := by
  have hi := (mem_filter.mp hx).1
  have h2 : 2 ≤ x := by nlinarith only [hn,(mem_Ioc.mp hi).1]
  obtain ⟨m,hm⟩ := power_excess_odd hi h2 he
  have ht := power_slope_wall (by norm_num) hb hx
  have h1 : 1 ≤ m := Nat.pos_of_ne_zero fun hv => he.not_ge
    (one_low_no_excess hi (by simpa [hv] using hm))
  rcases eq_or_ne m 1 with hv|hv
  · have hh : (lowPowers N x).card = 3 := by norm_num [hm,hv]
    have hu : (highPowers N x).card = 1 := by
      by_contra hl
      have hz : (highPowers N x).card = 0 := by
        rcases lt_or_gt_of_ne hl with hc|hc
        · exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hc)
        linarith
      have hs := three_blocks_need_upper hn hi (by rw [←whole_power_split,hh,hz])
      exact hs.ne hz.symm
    exact absurd (three_low_one_high hi hh hu) he.not_ge
  have h3 : 2 ≤ m := lt_of_le_of_ne h1 hv.symm
  have h5 : (lowPowers N x).card = 5 := by
    have he : m ≤ 2 := le_of_not_gt (fun h => by linarith only [h,ht,hm])
    norm_num [hm,le_antisymm he h3]
  have h0 : (highPowers N x).card = 0 := by linarith only [h5,ht]
  exact ⟨h5,h0,five_excess hi h5 h0⟩

theorem seventh_excess_values (hn : 30 ≤ N) (hb : N*N+2*N < (b+1)^7)
    (hx : x ∈ headRows N b) (he : 1 < |powerContrast N x|) :
    powerContrast N x = -3 ∨ powerContrast N x = -5 := by
  obtain ⟨hl,_,ha,hc⟩ := seventh_excess_shape hn hb hx he
  have hw : 2 ≤ smallOmega x := by
    rw [←whole_power_split,hl]
    exact
      (by norm_num : 2 ≤ 5).trans (Nat.le_add_right _ _)
  obtain ⟨t,ht⟩ := signed_phase_even (mem_filter.mp hx).1 hw
  have hd : powerContrast N x = 1 - (t+t) := by rw [powerContrast,ht]
  have hv : powerContrast N x < -1 := by
    rcases lt_abs.mp he with ha|ha <;> linarith
  rcases le_or_gt t 2 with h|h
  · have hi : 1 < t := by linarith
    left; linarith
  right; linarith

/-- An integral polynomial in one signed read detects the one-source
    population. Odd pure powers must still be removed. -/
theorem seventh_quartic (hn : 30 ≤ N) (hb : N*N+2*N < (b+1)^7)
    (hx : x ∈ headRows N b) :
    let D := powerContrast N x
    (1-D^2)*(D+3)*(D+5) = if smallOmega x = 1 then 15 else 0 := by
  dsimp only
  have hi := (mem_filter.mp hx).1
  have h2 : 2 ≤ x := by nlinarith only [hn,(mem_Ioc.mp hi).1]
  by_cases h : smallOmega x = 1
  · rw [ite_eq_left h,(contrast_zero_iff_single_source hi h2).mpr h]
    norm_num
  rw [ite_eq_right h]
  rcases le_or_gt |powerContrast N x| 1 with he|he
  · have ha := Int.one_le_abs (mt (contrast_zero_iff_single_source hi h2).mp h)
    rw [←sq_abs,le_antisymm he ha]
    ring
  rcases seventh_excess_values hn hb hx he with he'|he' <;> rw [he'] <;> norm_num

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
