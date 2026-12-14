module

public import Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
public import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
public import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
  (headClearPred cofactorClearSet)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
  (shellTop)
open ExactFlickerTheorem.PrimePulseGenerator.PrimePulseGeneratorSource
  (bPulse bPulse_eq_one_iff_dvd)

/-- The quotient carry over one physical address is exactly the native
arithmetic Flicker pulse at that address. -/
theorem adjacent_quotient_exact_pulse {m q : ℕ} (hm : 1 ≤ m) :
    m / q = (m - 1) / q + bPulse q (m - 1) 1 := by
  unfold bPulse
  have pred : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [pred]
  exact (Nat.add_sub_of_le (Nat.div_le_div_right (Nat.sub_le m 1))).symm

/-- The only possible quotient gap between consecutive square shells is
the pulse at the excluded upper square. -/
theorem square_boundary_quotient_carry (N q : ℕ) :
    ((N + 1) * (N + 1)) / q =
      (shellTop N) / q + bPulse q (shellTop N) 1 := by
  simpa only [shellTop] using
    (adjacent_quotient_exact_pulse (m := (N + 1) * (N + 1)) (q := q)
      (by nlinarith))

/-- For a prime source, the square-boundary carry fires precisely when
that source divides the next shell index. -/
theorem square_boundary_pulse_iff_index_divisor {N p : ℕ} (hp : p.Prime) :
    bPulse p (shellTop N) 1 = 1 ↔ p ∣ N + 1 := by
  have boundary : shellTop N + 1 = (N + 1) * (N + 1) := by
    unfold shellTop
    exact Nat.sub_add_cancel (by nlinarith)
  have pulse := bPulse_eq_one_iff_dvd (q := p) (p := shellTop N) (d := 1)
    hp.pos (Nat.succ_le_succ (Nat.zero_le (shellTop N)))
  constructor
  · intro h
    have pd : p ∣ (N + 1) * (N + 1) := boundary ▸ pulse.mp h
    exact (hp.dvd_mul.mp pd).elim id id
  · intro h
    apply pulse.mpr
    rw [boundary]
    exact dvd_mul_of_dvd_left h (N + 1)

/-- A composite shell-index step can change the same-source quotient count.
The source bank is unchanged: the physical quotient clip moves. -/
theorem cofactor_count_changes_at_composite_step :
    ¬ Nat.Prime 12 ∧
    (cofactorClearSet 11 5 11).card = 1 ∧
    (cofactorClearSet 12 5 11).card = 0 := by
  have clear13 : headClearPred 5 13 := by
    intro p hp hle dvd
    have hp2 := hp.two_le
    interval_cases p <;> norm_num at *
  have not12 : ¬ headClearPred 5 12 := by
    intro h
    exact h 2 (by norm_num) (by norm_num) (by norm_num)
  have not14 : ¬ headClearPred 5 14 := by
    intro h
    exact h 2 (by norm_num) (by norm_num) (by norm_num)
  have not15 : ¬ headClearPred 5 15 := by
    intro h
    exact h 3 (by norm_num) (by norm_num) (by norm_num)
  have first : cofactorClearSet 11 5 11 = {13} := by
    ext u
    constructor
    · intro hu
      obtain ⟨hI, clear⟩ := Finset.mem_filter.mp hu
      obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hI
      norm_num [cofactorClearSet] at lo hi
      interval_cases u
      · exact False.elim (not12 clear)
      · simp
    · intro hu
      have eq := Finset.mem_singleton.mp hu
      subst u
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by norm_num [cofactorClearSet], by norm_num [cofactorClearSet]⟩,
          clear13⟩
  have second : cofactorClearSet 12 5 11 = ∅ := by
    ext u
    constructor
    · intro hu
      obtain ⟨hI, clear⟩ := Finset.mem_filter.mp hu
      obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hI
      norm_num [cofactorClearSet] at lo hi
      interval_cases u
      · exact False.elim (not14 clear)
      · exact False.elim (not15 clear)
    · intro hu
      simp at hu
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [first]
    simp
  · rw [second]
    simp

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
