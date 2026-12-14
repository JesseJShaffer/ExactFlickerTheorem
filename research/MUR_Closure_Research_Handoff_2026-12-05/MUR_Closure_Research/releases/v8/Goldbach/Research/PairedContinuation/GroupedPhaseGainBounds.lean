module

public import Goldbach.Research.PairedContinuation.GroupedCreditAdmission
public import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators

noncomputable section

/-- Count a phase predicate at its original physical starting address. -/
def phaseWindowCount (f : ℕ → Prop) (a n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun i => f (a + i))).card

def phaseCycleLower (f : ℕ → Prop) (a P n : ℕ) : ℕ :=
  (n / P) * phaseWindowCount f a P +
    (phaseWindowCount f a P - (P - n % P))

def phaseCycleUpper (f : ℕ → Prop) (a P n : ℕ) : ℕ :=
  (n / P) * phaseWindowCount f a P + min (n % P) (phaseWindowCount f a P)

theorem phaseWindowCount_zero (f : ℕ → Prop) (a : ℕ) : phaseWindowCount f a 0 = 0 := by
  classical
  simp [phaseWindowCount]

theorem phaseWindowCount_le_length (f : ℕ → Prop) (a n : ℕ) :
    phaseWindowCount f a n ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)

theorem phaseWindowCount_mono_length (f : ℕ → Prop) (a : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    phaseWindowCount f a m ≤ phaseWindowCount f a n := by
  classical
  apply Finset.card_le_card
  intro i hi
  obtain ⟨him, hf⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr ((Finset.mem_range.mp him).trans_le hmn), hf⟩

theorem phaseWindowCount_add (f : ℕ → Prop) (a m n : ℕ) :
    phaseWindowCount f a (m + n) = phaseWindowCount f a m + phaseWindowCount f (a + m) n := by
  classical
  simp only [phaseWindowCount, ← Nat.count_eq_card_filter_range]
  rw [Nat.count_add]
  simp only [Nat.add_assoc]

/-- The omitted suffix has at most its physical length. -/
theorem phaseWindowCount_tail_lower (f : ℕ → Prop) (a P h : ℕ) (hh : h ≤ P) :
    phaseWindowCount f a P - (P - h) ≤ phaseWindowCount f a h := by
  have hsplit := phaseWindowCount_add f a h (P - h)
  rw [Nat.add_sub_of_le hh] at hsplit
  have hlen := phaseWindowCount_le_length f (a + h) (P - h)
  apply Nat.sub_le_of_le_add
  linarith

theorem phaseWindowCount_period_split (f : ℕ → Prop) (a P n : ℕ)
    (hf : Function.Periodic f P) :
    phaseWindowCount f a n =
      (n / P) * phaseWindowCount f a P + phaseWindowCount f a (n % P) := by
  classical
  exact grouped_periodic_original_phase_count f P a n hf

/-- Full cycles and the sharp length-only prefix bounds retain the original phase. -/
theorem phaseWindowCount_cycle_bounds (f : ℕ → Prop) (a P n : ℕ)
    (hP : 0 < P) (hf : Function.Periodic f P) :
    phaseCycleLower f a P n ≤ phaseWindowCount f a n ∧
      phaseWindowCount f a n ≤ phaseCycleUpper f a P n := by
  rw [phaseWindowCount_period_split f a P n hf]
  have hh : n % P ≤ P := (Nat.mod_lt n hP).le
  exact ⟨Nat.add_le_add_left (phaseWindowCount_tail_lower f a P (n % P) hh) _,
    Nat.add_le_add_left
      (le_min (phaseWindowCount_le_length f a (n % P))
        (phaseWindowCount_mono_length f a hh)) _⟩

/-- A grouped phase row with a finite collection of remaining strikes. -/
def phaseVetoFloor (f : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (T : Finset ℕ) (a n : ℕ) : ℕ :=
  phaseWindowCount f a n - ∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a n

/-- Each remaining source keeps its own sufficient period. -/
def phaseMixedPeriodBound (f : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (T : Finset ℕ) (a P n : ℕ) (period : ℕ → ℕ) : ℕ :=
  phaseCycleLower f a P n - ∑ t ∈ T, phaseCycleUpper (fun k => f k ∧ hit t k) a (period t) n

theorem phaseVetoFloor_mixed_period_bound (f : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (T : Finset ℕ) (a P n : ℕ) (period : ℕ → ℕ)
    (hP : 0 < P) (hf : Function.Periodic f P)
    (hperiod : ∀ t ∈ T, 0 < period t)
    (hhit : ∀ t ∈ T, Function.Periodic (fun k => f k ∧ hit t k) (period t)) :
    phaseMixedPeriodBound f hit T a P n period ≤ phaseVetoFloor f hit T a n := by
  have hg := (phaseWindowCount_cycle_bounds f a P n hP hf).1
  have hv : (∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a n) ≤
      ∑ t ∈ T, phaseCycleUpper (fun k => f k ∧ hit t k) a (period t) n := by
    exact Finset.sum_le_sum fun t ht =>
      (phaseWindowCount_cycle_bounds _ a (period t) n (hperiod t ht) (hhit t ht)).2
  exact (Nat.sub_le_sub_right hg _).trans (Nat.sub_le_sub_left hv _)

/-- The exact mixed-period identity exposes every original-phase remainder separately. -/
theorem phaseVetoFloor_mixed_period_exact (f : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (T : Finset ℕ) (a P n : ℕ) (period : ℕ → ℕ)
    (hf : Function.Periodic f P)
    (hhit : ∀ t ∈ T, Function.Periodic (fun k => f k ∧ hit t k) (period t)) :
    phaseVetoFloor f hit T a n =
      ((n / P) * phaseWindowCount f a P + phaseWindowCount f a (n % P)) -
        ∑ t ∈ T, ((n / period t) * phaseWindowCount (fun k => f k ∧ hit t k) a (period t) +
          phaseWindowCount (fun k => f k ∧ hit t k) a (n % period t)) := by
  unfold phaseVetoFloor
  rw [phaseWindowCount_period_split f a P n hf]
  congr 1
  exact Finset.sum_congr rfl fun t ht =>
    phaseWindowCount_period_split _ a (period t) n (hhit t ht)

/-- A complete grouping removes the remaining-veto subtraction exactly. -/
theorem phaseMixedPeriodBound_empty (f : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (a P n : ℕ) (period : ℕ → ℕ) :
    phaseMixedPeriodBound f hit ∅ a P n period = phaseCycleLower f a P n := by
  simp [phaseMixedPeriodBound]

theorem phaseMixedPeriodBound_zero_length (f : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (T : Finset ℕ) (a P : ℕ) (period : ℕ → ℕ) :
    phaseMixedPeriodBound f hit T a P 0 period = 0 := by
  have hle := phaseWindowCount_le_length f a P
  simp [phaseMixedPeriodBound, phaseCycleLower, Nat.sub_eq_zero_of_le hle]

/-- This is the existing physical floor expressed in its clipped cofactor phase window. -/
theorem physical_grouped_floor_eq_phase_floor (E L U p r : ℕ) (S B : Finset ℕ)
    (hp : p.Prime) (hE : r * r ≤ E) (hUE : U ≤ E) (hB : B ⊆ earlierPrimeSources r) :
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    groupedAdmissionFloor (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
      (earlierPrimeSources r) B (fun t k => t ∣ E - p * k) =
        phaseVetoFloor (groupedPhaseMask E p r S (earlierPrimeSources p) B)
          (fun t k => (p * k) % t = E % t) (earlierPrimeSources r \ B) a n := by
  classical
  dsimp only
  have hG := congrArg Finset.card (grouped_physical_window_eq E L U p r S B hp hE hUE hB)
  rw [grouped_Icc_eq_length_window, grouped_window_card_eq_offsets] at hG
  unfold groupedAdmissionFloor phaseVetoFloor
  rw [hG]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [grouped_physical_veto_window_eq E L U p r t S B hp hE hUE hB,
    grouped_Icc_eq_length_window, grouped_window_card_eq_offsets]
  unfold phaseWindowCount
  congr 1
  ext i
  simp only [Finset.mem_filter]

/-- A directly usable lower bound with no positive-margin premise. -/
theorem physical_grouped_floor_ge_mixed_period_bound (E L U p r P : ℕ)
    (S B : Finset ℕ) (hp : p.Prime) (hE : r * r ≤ E) (hUE : U ≤ E)
    (hB : B ⊆ earlierPrimeSources r) (hP : 0 < P) (h12 : 12 ∣ P) (hr : r ∣ P)
    (hL : ∀ t ∈ earlierPrimeSources p, t ∣ P) (hBP : ∀ t ∈ B, t ∣ P) :
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    phaseMixedPeriodBound (groupedPhaseMask E p r S (earlierPrimeSources p) B)
      (fun t k => (p * k) % t = E % t) (earlierPrimeSources r \ B) a P n
        (Nat.lcm P) ≤
      groupedAdmissionFloor (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
        (earlierPrimeSources r) B (fun t k => t ∣ E - p * k) := by
  dsimp only
  rw [physical_grouped_floor_eq_phase_floor E L U p r S B hp hE hUE hB]
  apply phaseVetoFloor_mixed_period_bound
  · exact hP
  · exact groupedPhaseMask_periodic E p r P S (earlierPrimeSources p) B h12 hr hL hBP
  · intro t ht
    have htprime := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2
    exact Nat.lcm_pos hP htprime.pos
  · intro t _
    have hbase := Nat.dvd_lcm_left P t
    exact groupedPhaseMask_veto_periodic E p r (Nat.lcm P t) t S (earlierPrimeSources p) B
      (h12.trans hbase) (hr.trans hbase) (fun u hu => (hL u hu).trans hbase)
      (fun u hu => (hBP u hu).trans hbase) (Nat.dvd_lcm_right P t)

theorem physical_grouped_floor_exact_mixed_periods (E L U p r P : ℕ)
    (S B : Finset ℕ) (hp : p.Prime) (hE : r * r ≤ E) (hUE : U ≤ E)
    (hB : B ⊆ earlierPrimeSources r) (h12 : 12 ∣ P) (hr : r ∣ P)
    (hL : ∀ t ∈ earlierPrimeSources p, t ∣ P) (hBP : ∀ t ∈ B, t ∣ P) :
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    let f := groupedPhaseMask E p r S (earlierPrimeSources p) B
    groupedAdmissionFloor (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
      (earlierPrimeSources r) B (fun t k => t ∣ E - p * k) =
        ((n / P) * phaseWindowCount f a P + phaseWindowCount f a (n % P)) -
          ∑ t ∈ earlierPrimeSources r \ B,
            ((n / Nat.lcm P t) * phaseWindowCount (fun k => f k ∧ (p * k) % t = E % t) a (Nat.lcm P t) +
              phaseWindowCount (fun k => f k ∧ (p * k) % t = E % t) a (n % Nat.lcm P t)) := by
  dsimp only
  rw [physical_grouped_floor_eq_phase_floor E L U p r S B hp hE hUE hB]
  apply phaseVetoFloor_mixed_period_exact
  · exact groupedPhaseMask_periodic E p r P S (earlierPrimeSources p) B h12 hr hL hBP
  · intro t _
    have hbase := Nat.dvd_lcm_left P t
    exact groupedPhaseMask_veto_periodic E p r (Nat.lcm P t) t S (earlierPrimeSources p) B
      (h12.trans hbase) (hr.trans hbase) (fun u hu => (hL u hu).trans hbase)
      (fun u hu => (hBP u hu).trans hbase) (Nat.dvd_lcm_right P t)

/-- An empty clipped reciprocal interval contributes no grouped gain. -/
theorem physical_grouped_floor_zero_of_empty_clip (E L U p r : ℕ) (S B : Finset ℕ)
    (hp : p.Prime) (hE : r * r ≤ E) (hUE : U ≤ E) (hB : B ⊆ earlierPrimeSources r)
    (hempty : groupedCofactorUpper E U p r < groupedCofactorLower L p) :
    groupedAdmissionFloor (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
      (earlierPrimeSources r) B (fun t k => t ∣ E - p * k) = 0 := by
  classical
  unfold groupedAdmissionFloor
  rw [grouped_physical_window_eq E L U p r S B hp hE hUE hB,
    Finset.Icc_eq_empty_of_lt hempty]
  simp

/-- Common-period comparison is useful only when its complete-cycle mass is favorable. -/
theorem phaseVetoFloor_common_period_exact (f : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (T : Finset ℕ) (a P n : ℕ) (hf : Function.Periodic f P)
    (hhit : ∀ t ∈ T, Function.Periodic (fun k => f k ∧ hit t k) P) :
    phaseVetoFloor f hit T a n =
      ((n / P) * phaseWindowCount f a P + phaseWindowCount f a (n % P)) -
        ((n / P) * (∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a P) +
          ∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a (n % P)) := by
  rw [phaseVetoFloor_mixed_period_exact f hit T a P n (fun _ => P) hf hhit,
    Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem scaled_surplus_sub (c A V g h : ℕ) (hVA : V ≤ A) :
    (c * A + g) - (c * V + h) = (c * (A - V) + g) - h := by
  have hmul := congrArg (fun x => c * x) (Nat.add_sub_of_le hVA)
  rw [Nat.mul_add] at hmul
  have hnum : c * A + g = c * V + (c * (A - V) + g) := by
    rw [← hmul, Nat.add_assoc]
  rw [hnum, Nat.add_sub_add_left]

/-- A nonnegative period surplus scales exactly; the signed tail remains explicit. -/
theorem phaseVetoFloor_common_period_surplus (f : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (T : Finset ℕ) (a P n : ℕ) (hf : Function.Periodic f P)
    (hhit : ∀ t ∈ T, Function.Periodic (fun k => f k ∧ hit t k) P)
    (hsurplus : (∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a P) ≤
      phaseWindowCount f a P) :
    phaseVetoFloor f hit T a n =
      ((n / P) * (phaseWindowCount f a P -
        ∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a P) +
          phaseWindowCount f a (n % P)) -
            ∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a (n % P) := by
  rw [phaseVetoFloor_common_period_exact f hit T a P n hf hhit]
  exact scaled_surplus_sub _ _ _ _ _ hsurplus

theorem phaseVetoFloor_common_period_positive_iff (f : ℕ → Prop)
    (hit : ℕ → ℕ → Prop) (T : Finset ℕ) (a P n : ℕ)
    (hf : Function.Periodic f P)
    (hhit : ∀ t ∈ T, Function.Periodic (fun k => f k ∧ hit t k) P)
    (hsurplus : (∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a P) ≤
      phaseWindowCount f a P) :
    0 < phaseVetoFloor f hit T a n ↔
      (∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a (n % P)) <
        (n / P) * (phaseWindowCount f a P -
          ∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a P) +
            phaseWindowCount f a (n % P) := by
  rw [phaseVetoFloor_common_period_surplus f hit T a P n hf hhit hsurplus,
    Nat.sub_pos_iff_lt]

/-- A nonpositive complete-cycle surplus leaves at most the original-phase tail. -/
theorem phaseVetoFloor_le_tail_of_period_defect (f : ℕ → Prop) (hit : ℕ → ℕ → Prop)
    (T : Finset ℕ) (a P n : ℕ) (hf : Function.Periodic f P)
    (hhit : ∀ t ∈ T, Function.Periodic (fun k => f k ∧ hit t k) P)
    (hdefect : phaseWindowCount f a P ≤
      ∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a P) :
    phaseVetoFloor f hit T a n ≤ phaseWindowCount f a (n % P) := by
  rw [phaseVetoFloor_common_period_exact f hit T a P n hf hhit]
  have hmul := Nat.mul_le_mul_left (n / P) hdefect
  apply Nat.sub_le_of_le_add
  calc
    _ ≤ (n / P) * (∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a P) +
        phaseWindowCount f a (n % P) := Nat.add_le_add_right hmul _
    _ ≤ ((n / P) * (∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a P) +
        ∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a (n % P)) +
          phaseWindowCount f a (n % P) := Nat.add_le_add_right (Nat.le_add_right _ _) _
    _ = _ := Nat.add_comm _ _

/-- A strict period defect exhausts the finite tail after sufficiently many cycles. -/
theorem phaseVetoFloor_zero_of_strict_period_defect (f : ℕ → Prop)
    (hit : ℕ → ℕ → Prop) (T : Finset ℕ) (a P n : ℕ)
    (hf : Function.Periodic f P)
    (hhit : ∀ t ∈ T, Function.Periodic (fun k => f k ∧ hit t k) P)
    (hdefect : phaseWindowCount f a P <
      ∑ t ∈ T, phaseWindowCount (fun k => f k ∧ hit t k) a P)
    (hcycles : P ≤ n / P) (hP : 0 < P) : phaseVetoFloor f hit T a n = 0 := by
  rw [phaseVetoFloor_common_period_exact f hit T a P n hf hhit]
  apply Nat.sub_eq_zero_of_le
  have hmul := Nat.mul_le_mul_left (n / P) (Nat.succ_le_of_lt hdefect)
  have htail := (phaseWindowCount_le_length f a (n % P)).trans (Nat.mod_lt n hP).le
  rw [Nat.mul_succ] at hmul
  exact (Nat.add_le_add_left (htail.trans hcycles) _).trans
    (hmul.trans (Nat.le_add_right _ _))

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
