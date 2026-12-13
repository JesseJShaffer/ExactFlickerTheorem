module

public import Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge
public import Goldbach.Research.PairedContinuation.Rewire1BankScaleAndFlickerRulerBridge
public import Goldbach.Research.PairedContinuation.ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge
public import Topologies.EuclideanFractionSignatures

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open NewtonianAtomAndKorialRadixWitnessBridge
open ZeroOracleShadowWeaveAndKorialCalculusBridge (b_pulse_z)
open GCircuitDiodeAndRationalWeierstrassBridge
open Rewire1BankScaleAndFlickerRulerBridge
open ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge

/-- The last active Newtonian rung equals the exact all-base anchor index.
The physical depth at any individual slot may be smaller. -/
theorem newton_height_anchor {U p : ℕ} (hU : 2 ≤ U) (hp : 2 ≤ p) :
    eMaxExec U p = anchorLog (radixAnchor p (le_trans (by norm_num : 1 ≤ 2) hp)) U ∧
    p ^ eMaxExec U p ≤ U ∧ U < p ^ (eMaxExec U p + 1) := by
  have hu : 1 ≤ U := by linarith
  have h := (pex_sixField_reconstruct_compositeBase_and_ownerExpFiber hu hp
    (by norm_num : 2 ≤ 2) hU).2.2.2.2.2.2
  have h' := radixAnchor_all_base_scale_invariance hp hu 0
  refine ⟨le_antisymm ?_ ?_, h.1, h.2.1⟩
  · by_contra! hgt
    exact h'.2.1.not_ge ((Nat.pow_le_pow_right (by linarith : 0 < p) hgt).trans h.1)
  · by_contra! hgt
    exact h.2.1.not_ge ((Nat.pow_le_pow_right (by linarith : 0 < p) hgt).trans h'.1)

/-- The same inclusive endpoint truncates the two factorials in a segment. -/
theorem newton_factorial_top {X U p : ℕ} (hX : X ≤ U) (hU : 2 ≤ U) (hp : p.Prime) :
    (eDepthExec X.factorial p : ℤ) =
      ∑ j ∈ Finset.Icc 1 (eMaxExec U p), (X : ℤ) / (additiveRung p j : ℤ) := by
  rw [atom_factorial_sum hp X, Nat.cast_sum]
  calc
    _ = ∑ i ∈ Finset.range X, ∑ j ∈ Finset.Icc 1 (eMaxExec U p),
        b_pulse_z (1+i) (additiveRung p j) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 : 1 ≤ 1+i := Nat.le_add_right _ _
      have hle : 1+i ≤ U := by linarith [Finset.mem_range.mp hi]
      have he : eDepthExec (1+i) p ≤ eMaxExec U p := by
        by_contra! hgt
        exact (newton_height_anchor hU hp.two_le).2.2.not_ge
          ((Nat.pow_le_pow_right hp.pos hgt).trans
            ((Nat.le_of_dvd h1 (eDepthExec_spec h1 hp.two_le).1).trans hle))
      rw [atom_depth_sum h1 hp.two_le, min_eq_right he]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      let f := fun n : ℕ => (n : ℤ) / (additiveRung p j : ℤ)
      have step (i : ℕ) : b_pulse_z (1+i) (additiveRung p j) = f (i+1) - f i := by
        simp [b_pulse_z, f, Nat.add_comm 1 i]
      simp only [step, Finset.sum_range_sub]
      simp [f]

theorem newton_factorial_shell {L U p : ℕ} (hLU : L ≤ U) (hU : 2 ≤ U) (hp : p.Prime) :
    (eDepthExec U.factorial p : ℤ) - eDepthExec L.factorial p =
      ∑ j ∈ Finset.Icc 1 (eMaxExec U p),
        ((U : ℤ) / (additiveRung p j : ℤ) - (L : ℤ) / (additiveRung p j : ℤ)) := by
  rw [newton_factorial_top le_rfl hU hp, newton_factorial_top hLU hU hp,
    Finset.sum_sub_distrib]

/-- Any rational interval endpoint for each prime's log can be carried
linearly, before rounding the final weighted charge. -/
theorem newton_weighted_shell {L U : ℕ} (hLU : L ≤ U) (hU : 2 ≤ U)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (w : ℕ → ℚ) :
    (∑ p ∈ S, w p * (((eDepthExec U.factorial p : ℤ) - eDepthExec L.factorial p : ℤ) : ℚ)) =
      ∑ p ∈ S, w p * ((∑ j ∈ Finset.Icc 1 (eMaxExec U p),
        ((U : ℤ) / (additiveRung p j : ℤ) - (L : ℤ) / (additiveRung p j : ℤ))) : ℤ) := by
  exact Finset.sum_congr rfl fun p hp => by rw [newton_factorial_shell hLU hU (hS p hp)]

/-- The factorial pincer on the actual rung has width ≤ 2/N.
The primorial index gives a separate lower bound on the rung. -/
theorem native_euler_rung_resolution {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    ∃ h : 0 < flog N, plog N + 1 ≤ flog N ∧
      (flog N).factorial ≤ N ∧ N < (flog N + 1).factorial ∧
      pincerWidthQ (eulerTailPincer a (flog N) h) =
        Rat.divInt 1 (((flog N * (flog N).factorial : ℕ) : ℤ)) ∧
      N < 2 * (flog N * (flog N).factorial) := by
  have hsep := plog_lt_flog hN
  have h : 0 < flog N := by linarith
  have hpair : (flog N).factorial ≤ N ∧ N < (flog N + 1).factorial := by
    unfold flog anchorLog
    simp only [Nat.ne_of_gt hN, ↓reduceIte, factorialAnchor_prod]
    set S := (Finset.range (N+2)).filter (fun k => k.factorial ≤ N)
    have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by linarith), by simpa using hN⟩⟩
    rw [dite_eq_left hne]
    have hm := Finset.max'_mem S hne
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_filter.mp hm
    have htop : S.max' hne ≤ N := by
      have hbound : S.max' hne ≤ (S.max' hne).factorial := Nat.self_le_factorial _
      exact hbound.trans hm₂
    refine ⟨hm₂, ?_⟩
    by_contra! hbad
    have hlt := Finset.le_max' S (S.max' hne + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), hbad⟩)
    exact Nat.not_succ_le_self _ hlt
  refine ⟨h, hsep, hpair.1, hpair.2, (ef25_factorial_tail_pincer a _ h).2, ?_⟩
  apply lt_of_lt_of_le hpair.2
  rw [Nat.factorial_succ, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by linarith)

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
