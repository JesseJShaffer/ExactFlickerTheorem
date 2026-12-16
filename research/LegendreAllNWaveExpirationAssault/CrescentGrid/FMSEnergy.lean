import FMSContrast
import FifthPressure
import Goldbach.Research.LegendreBilateralRead.BilateralReadout

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x : ℕ}

def doubleZeroRows (N b : ℕ) :=
  (headRows N b).filter (fun x => lowRead N b x = 1 ∧ highRead N x = 1)

def contrastEnergy (N b : ℕ) : ℤ := ∑ x ∈ headRows N b, fmsContrast N b x ^ 2

/-- A three-valued read with just one exceptional species. -/
theorem contrast_energy_digit (hn : 30 ≤ N) (hx : x ∈ headRows N (fifthMark N)) :
    let b := fifthMark N
    fmsContrast N b x ^ 2 + (if x.Prime then 1 else 0 : ℤ) +
        (if lowRead N b x = 1 ∧ highRead N x = 1 then 1 else 0 : ℤ) = 1 := by
  obtain ⟨hc,hp⟩ := fms_contrast_cases hn hx
  simp only [fmsContrast,←hp]
  rcases hc with (h|h)|⟨h,g⟩|⟨h,g,_⟩
  · have ht : ¬ (highRead N x+1 = 1 ∧ highRead N x = 1) := by rintro ⟨a,b⟩; linarith
    rw [h,ite_eq_right ht]
    simp
  · have ht : ¬ (lowRead N (fifthMark N) x = 1 ∧ lowRead N (fifthMark N) x+1 = 1) := by
      rintro ⟨a,b⟩; linarith
    rw [h,ite_eq_right ht]
    simp
  · simp [h,g]
  · simp [h,g]

theorem contrast_third_order (hn : 30 ≤ N) (hx : x ∈ headRows N (fifthMark N)) :
    let b := fifthMark N
    (1 - fmsContrast N b x^2) * (1 - (highRead N x:ℤ)) =
      if x.Prime then 1 else 0 := by
  obtain ⟨hc,hp⟩ := fms_contrast_cases hn hx
  simp only [fmsContrast,←hp]
  rcases hc with (h|h)|⟨h,g⟩|⟨h,g,_⟩
  · simp [h]
  · simp [h]
  · simp [h,g]
  · simp [h,g]

theorem contrast_energy_exact (hn : 30 ≤ N) :
    let b := fifthMark N
    contrastEnergy N b + ((shellSet N).filter Nat.Prime).card +
      (doubleZeroRows N b).card = (headRows N b).card := by
  intro b
  have h : b ≤ N := (fifth_scales hn).2.1.trans (grid_root_le N)
  have hp : (headRows N b).filter Nat.Prime = (shellSet N).filter Nat.Prime := by
    ext x
    simp only [headRows,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun he => ⟨⟨he.1,prime_clears_cut he.1 he.2 h⟩,he.2⟩⟩
  have hc := sum_congr rfl (fun _ hx => contrast_energy_digit hn hx)
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_boole,hp,sum_const,nsmul_eq_mul,mul_one] at hc
  exact hc

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
