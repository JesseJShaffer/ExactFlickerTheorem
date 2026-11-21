# FiberSpace periodic phases and Dirichlet characters

Research verification, 21 November 2026. The three blocks below are the exact Lean sources checked in isolation. The first compiles on both project pins. The second imports the original FiberSpace phase theorem on Lean 4.35.0-rc3. The third imports the current kernel’s external strike count on Lean 4.36.0. The kernel source used for that import matches the working tree byte for byte. [Findings and scope](../FiberSpace_ESRH_Research_Inventory_2026-11-21.md)

To replay, put the first block and the matching project block into a fresh directory using the filenames below. Use a separate directory for each Lean version. From the owning Lake environment, add that directory to `LEAN_PATH`, then run `lean -j1 -DautoImplicit=false -DwarningAsError=true -o Name.olean Name.lean` there for each file in order with the corresponding name. On both pins `#print axioms` for every public theorem below returned `propext`, `Classical.choice`, and `Quot.sound`.

## PeriodicContinuation.lean

```lean
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators
namespace PhaseInventory

theorem complex_residue_sum_zero {p : ℕ} [NeZero p] (f : ℕ → ℤ)
    (h : ∑ a ∈ Finset.range p, f a = 0) :
    ∑ a : ZMod p, (f a.val : ℂ) = 0 := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
      change (∑ a : Fin (k + 1), (f a.val : ℂ)) = 0
      rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => (f a : ℂ)) (k + 1)]
      exact_mod_cast h

noncomputable def resonant (p : ℕ) (a : ZMod p) : ℂ :=
  (if a = 0 then (p : ℂ) else 0) - 1

theorem resonant_zeta {p : ℕ} [NeZero p] {s : ℂ} (hs : s ≠ 1) :
    ZMod.LFunction (resonant p) s = ((p : ℂ) ^ (1 - s) - 1) * riemannZeta s := by
  classical
  let H := fun a : ZMod p => HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s
  have hone : ZMod.LFunction (fun _ : ZMod p => (1 : ℂ)) s = riemannZeta s := by
    simpa [HurwitzZeta.expZeta_zero] using
      (ZMod.LFunction_stdAddChar_eq_expZeta (0 : ZMod p) s (Or.inr hs))
  have hc : (p : ℂ)^(-s) * ∑ a : ZMod p, H a = riemannZeta s := by
    simpa only [ZMod.LFunction, one_mul, H] using hone
  have hsum : (∑ a : ZMod p, resonant p a * H a) =
      (p : ℂ) * riemannZeta s - ∑ a : ZMod p, H a := by
    simp [resonant, sub_mul, Finset.sum_sub_distrib, ite_mul, H, HurwitzZeta.hurwitzZeta_zero]
  change (p : ℂ)^(-s) * (∑ a : ZMod p, resonant p a * H a) = _
  rw [hsum, mul_sub, hc, sub_eq_add_neg (1 : ℂ) s,
    Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (NeZero.ne p))]
  rw [Complex.cpow_one]
  ring

theorem resonant_zero_iff {p : ℕ} [NeZero p] (hp : 1 < p) {s : ℂ} (hs : s.re < 1) :
    ZMod.LFunction (resonant p) s = 0 ↔ riemannZeta s = 0 := by
  have h₁ : s ≠ 1 := fun h => by simp only [h, Complex.one_re, lt_self_iff_false] at hs
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hnorm : 1 < ‖(p : ℂ)^(1-s)‖ := by
    change 1 < ‖((p : ℝ) : ℂ) ^ (1-s)‖
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans zero_lt_one hpR), Complex.sub_re, Complex.one_re]
    exact Real.one_lt_rpow hpR (sub_pos.mpr hs)
  have hne : (p : ℂ) ^ (1-s) ≠ 1 := fun h => by
    simp only [h, norm_one, lt_self_iff_false] at hnorm
  rw [resonant_zeta h₁, mul_eq_zero]
  exact or_iff_right (sub_ne_zero.mpr hne)

theorem resonant_character {N : ℕ} [NeZero N] (hN : 1 < N)
    (χ : DirichletCharacter ℂ N) (s : ℂ) :
    ZMod.LFunction (fun a => resonant N a * χ a) s = -DirichletCharacter.LFunction χ s := by
  classical
  have h : (fun a : ZMod N => resonant N a * χ a) = fun a => -(χ a) := by
    funext a
    by_cases ha : a = 0
    · subst a
      simp [χ.map_zero' (ne_of_gt hN)]
    · simp [resonant, ha]
  rw [h]
  simp only [DirichletCharacter.LFunction, ZMod.LFunction, neg_mul, Finset.sum_neg_distrib, mul_neg]

end PhaseInventory
```

## FiberPhase.lean

```lean
import LocalPhaseCancellation
import PeriodicContinuation

set_option autoImplicit false
open scoped BigOperators
open FiveUP UnitProgression
namespace PhaseInventory

noncomputable def fiberCoeff (M p : ℕ) (S : Finset ℕ) (a : ZMod p) : ℂ :=
  (rawPhaseError M p S.card (translatedRawHits M p a.val S) : ℂ)

theorem fiberCoeff_natCast (M p : ℕ) [NeZero p] (S : Finset ℕ) (n : ℕ) :
    fiberCoeff M p S n = (rawPhaseError M p S.card (translatedRawHits M p n S) : ℂ) := by
  have hp : Function.Periodic (fun a => translatedRawHits M p a S) p :=
    fun a => translatedRawHits_add_period M p a S
  have h := hp.nat_mul (n / p) (n % p)
  change translatedRawHits M p (n % p + n / p * p) S = translatedRawHits M p (n % p) S at h
  rw [Nat.mul_comm (n / p) p, Nat.mod_add_div] at h
  simp only [fiberCoeff, ZMod.val_natCast, h]

theorem fiber_entire (M p : ℕ) [NeZero p] (S : Finset ℕ) :
    Differentiable ℂ (ZMod.LFunction (fiberCoeff M p S)) := by
  apply ZMod.differentiable_LFunction_of_sum_zero
  exact complex_residue_sum_zero _ (local_rawPhaseError_sum_eq_zero M p S)

theorem fiber_on_half_plane (M p : ℕ) [NeZero p] (S : Finset ℕ) {s : ℂ} (hs : 1 < s.re) :
    ZMod.LFunction (fiberCoeff M p S) s =
      LSeries (fun n : ℕ => (rawPhaseError M p S.card (translatedRawHits M p n S) : ℂ)) s := by
  simpa only [fiberCoeff_natCast] using ZMod.LFunction_eq_LSeries (fiberCoeff M p S) hs

theorem fiber_resonant {p : ℕ} [NeZero p] :
    fiberCoeff (5*p) p {2*p} = resonant p := by
  classical
  funext a
  have hd : p ∣ 2 * (5*p) := dvd_mul_of_dvd_right (dvd_mul_left p 5) 2
  by_cases ha : a = 0 <;>
    simp [fiberCoeff, resonant, translatedRawHits, translatedRawHitSet,
      rawPhaseError, localRayCount, pairedRawHitZMod, hd, Finset.filter_singleton, ha]

theorem fiber_zeta_zeros {p : ℕ} [NeZero p] (hp : 1 < p) {s : ℂ} (hs : s.re < 1) :
    ZMod.LFunction (fiberCoeff (5*p) p {2*p}) s = 0 ↔ riemannZeta s = 0 := by
  rw [fiber_resonant]
  exact resonant_zero_iff hp hs

theorem fiber_character {N : ℕ} [NeZero N] (hN : 1 < N) (χ : DirichletCharacter ℂ N) (s : ℂ) :
    ZMod.LFunction (fun a => fiberCoeff (5*N) N {2*N} a * χ a) s =
      -DirichletCharacter.LFunction χ s := by
  rw [fiber_resonant]
  exact resonant_character hN χ s

end PhaseInventory
```

## KernelPhase.lean

```lean
import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
import PeriodicContinuation

set_option autoImplicit false
open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
namespace PhaseInventory

private theorem periodic_of_constant_window (f : ℕ → ℕ) (q C : ℕ)
    (h : ∀ n, ∑ i ∈ Finset.range q, f (n+i) = C) : Function.Periodic f q := by
  intro n
  have hleft := Finset.sum_range_succ (fun i => f (n+i)) q
  have hright := Finset.sum_range_succ' (fun i => f (n+i)) q
  have hshift : (∑ i ∈ Finset.range q, f (n + (i+1))) = C := by
    calc
      _ = ∑ i ∈ Finset.range q, f ((n+1) + i) :=
        Finset.sum_congr rfl (fun i _ => congrArg f (by ac_rfl))
      _ = C := h (n+1)
  rw [h n] at hleft
  rw [hshift, Nat.add_zero] at hright
  exact Nat.add_left_cancel (hleft.symm.trans hright)

theorem kernel_strike_periodic {A W q j : ℕ}
    (hW : 1 ≤ W) (hA : W ≤ A) (hd : W ∣ A) (hq : 2 ≤ q) (hc : Nat.Coprime q W)
    (hj : 1 ≤ j) :
    Function.Periodic (fun n => waveExternalStrikeCount A W q (j+n)) q := by
  apply periodic_of_constant_window _ _ ((A / W) * Nat.totient W)
  intro n
  simpa only [Nat.add_assoc] using
    (waveExternalStrikeCount_prefix_diff_and_period_sum hW hA hd hq hc
      (le_trans hj (Nat.le_add_right j n))).2.2.2.1

theorem kernel_strike_entire {A W q j : ℕ} [NeZero q]
    (hW : 1 ≤ W) (hA : W ≤ A) (hd : W ∣ A) (hq : 2 ≤ q) (hc : Nat.Coprime q W)
    (hj : 1 ≤ j) :
    Differentiable ℂ (ZMod.LFunction (fun a : ZMod q =>
      (((q : ℤ) * waveExternalStrikeCount A W q (j+a.val) -
        ((A / W) * Nat.totient W : ℕ) : ℤ) : ℂ))) := by
  have h := (waveExternalStrikeCount_prefix_diff_and_period_sum hW hA hd hq hc hj).2.2.2.1
  have hz : (∑ a ∈ Finset.range q, (waveExternalStrikeCount A W q (j+a) : ℤ)) =
      (((A/W) * Nat.totient W : ℕ) : ℤ) := by exact_mod_cast h
  apply ZMod.differentiable_LFunction_of_sum_zero
  refine complex_residue_sum_zero (fun a => (q : ℤ) * waveExternalStrikeCount A W q (j+a) -
      ((A / W) * Nat.totient W : ℕ)) ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz]
  simp

private theorem parity_strike (p n : ℕ) : waveExternalStrikeCount 2 2 p n =
    if p ∣ 2*n+1 then 1 else 0 := by
  classical
  have hset : ((Finset.Ico (n*2) ((n+1)*2)).filter (fun m => Nat.Coprime m 2 ∧ p ∣ m)) =
      ({2*n+1} : Finset ℕ).filter (fun m => p ∣ m) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton, Nat.coprime_two_right]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, ⟨k, hk⟩, hd⟩
      exact ⟨by omega, hd⟩
    · rintro ⟨rfl, hd⟩
      exact ⟨⟨by omega, by omega⟩, ⟨n, by omega⟩, hd⟩
  unfold waveExternalStrikeCount
  rw [hset]
  split_ifs with h <;> simp [Finset.filter_singleton, h]

noncomputable def parityCoeff (p j : ℕ) (a : ZMod p) : ℂ :=
  (((p : ℤ) * waveExternalStrikeCount 2 2 p (j+a.val) - 1 : ℤ) : ℂ)

theorem kernel_parity_resonant {p j : ℕ} [NeZero p] (hj : 2*j+1 = p) :
    parityCoeff p j = resonant p := by
  classical
  funext a
  have hc : Nat.Coprime p 2 := Nat.coprime_two_right.mpr ⟨j, by omega⟩
  have hd : p ∣ 2*(j+a.val)+1 ↔ a = 0 := by
    have hs : 2*(j+a.val)+1 = p+2*a.val := by omega
    rw [hs, Nat.dvd_add_self_left, hc.dvd_mul_left]
    simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff a.val p).symm
  simp only [parityCoeff, parity_strike, hd, resonant]
  split <;> simp

theorem kernel_parity_zeta {p j : ℕ} [NeZero p] (hj : 2*j+1 = p) {s : ℂ} (hs : s ≠ 1) :
    ZMod.LFunction (parityCoeff p j) s = ((p : ℂ)^(1-s)-1) * riemannZeta s := by
  rw [kernel_parity_resonant hj, resonant_zeta hs]

theorem kernel_parity_zeta_zeros {p j : ℕ} [NeZero p] (hj : 2*j+1 = p) (hp : 1 < p)
    {s : ℂ} (hs : s.re < 1) :
    ZMod.LFunction (parityCoeff p j) s = 0 ↔ riemannZeta s = 0 := by
  rw [kernel_parity_resonant hj]
  exact resonant_zero_iff hp hs

theorem kernel_parity_character {p j : ℕ} [NeZero p] (hj : 2*j+1 = p) (hp : 1 < p)
    (χ : DirichletCharacter ℂ p) (s : ℂ) :
    ZMod.LFunction (fun a => parityCoeff p j a * χ a) s = -DirichletCharacter.LFunction χ s := by
  rw [kernel_parity_resonant hj]
  exact resonant_character hp χ s

end PhaseInventory
```

