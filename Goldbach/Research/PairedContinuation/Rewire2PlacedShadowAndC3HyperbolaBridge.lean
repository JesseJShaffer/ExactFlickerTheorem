module

public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
public import ExactSpecies.PseudoExactSpeciesDefinitions
public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge
public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import Operations.ReciprocityRules.ModularComplementRules
public import Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire2PlacedShadowAndC3HyperbolaBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (primeDivisorSupport eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness zeroFiberHit_iff_dvd)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (dehydrateNat)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.RehydratingPrimeEx (rehydrateR rehydrateS rehydrateC)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers (fromSquareAbsorberPair)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of)
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions (PseudoSpecies9 pseudoSpeciesOf)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (omega5UP bigOmega5UP omegaQuarterTurnRotor triadicIndexedRotor bigOmega5UP_mul
   omegaQuarterTurnRotor_eq_triadicIndexedRotor omegaQuarterTurnRotor_sq_eq_liouville_and_mod4)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge
  (sqFreeKernelNat sqRootAmpNat NewtonChannel3 classifyNewtonChannel3
   canonical_newton_DT2_and_recovery newton_PA_K_N_exact_partition
   shadowBombQuad fwdDiff1 shadowBombQuad_finite_differences)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  (listQuadraticEnergy coalesceAt localCoalesceEnergyGain
   burau_energy_crossing_coalescence_and_derivative_bridge)
open ExactFlickerTheorem.Operations.ReciprocityRules.ModularComplementRules
  (omcDefect omcDefect_reconstruct_algebra_reciprocity_and_moments)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
  (lifted_quotient_remainder_identity lifted_quotient_eq lifted_remainder_eq)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
  (ProperFlicker properFlicker_witness_iff)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
  (V_pkr V_pkr_birth_horizon_le shadowPeriodicInd shadowProperOwner shadowShellInd shadowShellOwner
   newtons_shadow_clock_stride_cancel newtons_shadow_clock_kshell_cancel)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge (b_pulse_z)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge (crest30)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge
  (markedSources source_step sourceRow profileAt profile_step complete_registers
   inverseAt inverse_projection crest_jump_eq_pulses clear_row_cofactor_jump)

@[expose] public section

/-!
# Rewire 2 — Placed Shadow Witness, Cube-Root `C_3` Rotor & 3-Zone Reciprocal Hyperbola Bridge

Pure discrete `ℕ / ℤ` consolidation bridge uniting:
1. `PlacedShadowWitness A d` coupling `#013` wave-shear `(t_wave, r_slot, u_cof, rem)`, `#024`/`#156`
   `NewtonChannel3` (`D * T^2`), `#029`/`#146` `small-ω` vs `big-Ω` and quarter-turn rotor, `#049`
   Burau coalescence (`2 * d_a * d_b`), `#163` lifted `(Q_{pd}, R_{pd})`, `#166` `V_{p,k,r}` / Shadow
   Clock, and `25-M3b` incremental source/profile/crest jumps;
2. Shared `16-M3` cube-root `C_3` zero-`Ω ≥ 3` trichotomy and `#146` `Im_{C_3}(i^Ω) = π` identity;
3. Shared `#084` 3-Zone `(Q_d, r_d)` Reciprocal Hyperbola linear `-Q` stepping, Zone-1 unit-quotient
   law, Zone-3 symmetric parabola (`r_{S±k} = r_S + k^2`), and 3-zone carrier partition.
-/

-- Section 1: `PlacedShadowWitness` Structure & Core Structural Invariants

/-- Coordinate-complete placed shadow witness at anchor `A` and divisor modulus `d`. -/
structure PlacedShadowWitness (A d : ℕ) where
  ws : WaveShearQuotientWitness
  hA_eq : ws.A = A
  hd_eq : ws.d = d
  hx_pos : 1 ≤ ws.cardinal
  newtonD : ℕ
  newtonT : ℕ
  newtonCh : NewtonChannel3
  hD_eq : newtonD = sqFreeKernelNat ws.cardinal
  hT_eq : newtonT = sqRootAmpNat ws.cardinal
  hCh_eq : newtonCh = classifyNewtonChannel3 ws.cardinal
  species9 : PseudoSpecies9
  hSp_eq : species9 = pseudoSpeciesOf ws.cardinal
  smallOm : ℕ
  bigOm : ℕ
  hSmall_eq : smallOm = omega5UP ws.cardinal
  hBig_eq : bigOm = bigOmega5UP ws.cardinal
  rotor : GaussInt
  hRotor_eq : rotor = omegaQuarterTurnRotor bigOm
  leftGap : ℤ
  rightGap : ℤ

/-- Physical natural-number address represented by a `PlacedShadowWitness`. -/
def PlacedShadowWitness.x {A d : ℕ} (W : PlacedShadowWitness A d) : ℕ := W.ws.cardinal

/-- Local Burau quadratic energy gain `2 * leftGap * rightGap` upon merging adjacent gaps. -/
def PlacedShadowWitness.burauMergeGain {A d : ℕ} (W : PlacedShadowWitness A d) : ℤ :=
  localCoalesceEnergyGain 0 [W.leftGap, W.rightGap]

/-- Canonical constructor placing any `n ≥ 1` onto `(A, d)` wave-shear coordinates. -/
def mkPlacedShadowWitness (A d n : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (dL dR : ℤ) : PlacedShadowWitness A d :=
  let ws0 : WaveShearQuotientWitness :=
    { A := A, t_wave := n / A, r_slot := n % A, d := d, u_cof := n / d, rem := n % d,
      hA := hA, hd := hd, hr_lt := Nat.mod_lt n hA, hrem_lt := Nat.mod_lt n hd,
      h_grid_eq := (Nat.div_add_mod n A).trans (Nat.div_add_mod n d).symm }
  { ws := ws0, hA_eq := rfl, hd_eq := rfl,
    hx_pos := by change 1 ≤ A * (n / A) + n % A; rw [Nat.div_add_mod n A]; exact hn,
    newtonD := sqFreeKernelNat ws0.cardinal, newtonT := sqRootAmpNat ws0.cardinal,
    newtonCh := classifyNewtonChannel3 ws0.cardinal, hD_eq := rfl, hT_eq := rfl, hCh_eq := rfl,
    species9 := pseudoSpeciesOf ws0.cardinal, hSp_eq := rfl,
    smallOm := omega5UP ws0.cardinal, bigOm := bigOmega5UP ws0.cardinal,
    hSmall_eq := rfl, hBig_eq := rfl,
    rotor := omegaQuarterTurnRotor (bigOmega5UP ws0.cardinal), hRotor_eq := rfl,
    leftGap := dL, rightGap := dR }

/-- The canonical constructor places the witness at exact physical address `n`. -/
theorem mkPlacedShadowWitness_x (A d n : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (dL dR : ℤ) : (mkPlacedShadowWitness A d n hA hd hn dL dR).x = n :=
  Nat.div_add_mod n A

/-- Exact recovery of `(t_wave, r_slot)` and `(u_cof, rem)` as Euclidean quotients and remainders. -/
theorem placedShadow_qr_eq_div_mod {A d : ℕ} (W : PlacedShadowWitness A d) :
    W.ws.t_wave = W.x / A ∧ W.ws.r_slot = W.x % A ∧
    W.ws.u_cof = W.x / d ∧ W.ws.rem = W.x % d := by
  have hgrid : W.x = W.ws.d * W.ws.u_cof + W.ws.rem := W.ws.h_grid_eq
  have ht : W.ws.t_wave = W.x / W.ws.A := by
    change W.ws.t_wave = (W.ws.A * W.ws.t_wave + W.ws.r_slot) / W.ws.A
    rw [Nat.mul_add_div W.ws.hA, Nat.div_eq_of_lt W.ws.hr_lt, add_zero]
  have hr : W.ws.r_slot = W.x % W.ws.A := by
    change W.ws.r_slot = (W.ws.A * W.ws.t_wave + W.ws.r_slot) % W.ws.A
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt W.ws.hr_lt]
  have hu : W.ws.u_cof = W.x / W.ws.d := by
    rw [hgrid, Nat.mul_add_div W.ws.hd, Nat.div_eq_of_lt W.ws.hrem_lt, add_zero]
  have hrem : W.ws.rem = W.x % W.ws.d := by
    rw [hgrid, Nat.mul_add_mod, Nat.mod_eq_of_lt W.ws.hrem_lt]
  rw [W.hA_eq] at ht hr; rw [W.hd_eq] at hu hrem
  exact ⟨ht, hr, hu, hrem⟩

/-- Coupled structural invariants of `PlacedShadowWitness`: `#013` grid and zero-fiber divisibility,
    `#024`/`#156` lossless `D * T^2` recovery and 3-way channel partition, `#029`/`#146`
    `small-ω ≤ big-Ω` timing and triadic rotor factorization, and `#049` Burau merge gain. -/
theorem placedShadow_structural_invariants {A d : ℕ} (W : PlacedShadowWitness A d) :
    A * W.ws.t_wave + W.ws.r_slot = d * W.ws.u_cof + W.ws.rem ∧
    (W.ws.isZeroFiberHit ↔ d ∣ W.x) ∧
    (W.newtonD * W.newtonT ^ 2 = W.x ∧ Squarefree W.newtonD ∧
      fromSquareAbsorberPair W.newtonD W.newtonT =
        (rehydrateR (dehydrateNat W.x), rehydrateS (dehydrateNat W.x), rehydrateC (dehydrateNat W.x))) ∧
    W.smallOm ≤ W.bigOm ∧
    W.rotor = triadicIndexedRotor (indexedRSC5Of W.x).k (indexedRSC5Of W.x).B (indexedRSC5Of W.x).ell ∧
    (listQuadraticEnergy (coalesceAt 0 [W.leftGap, W.rightGap]) =
      listQuadraticEnergy [W.leftGap, W.rightGap] + 2 * W.leftGap * W.rightGap ∧
      W.burauMergeGain = 2 * W.leftGap * W.rightGap) ∧
    (2 ≤ W.x →
      (W.newtonCh = .PA ↔ Nat.Prime W.x) ∧
      (W.newtonCh = .CombK ↔ ¬ Nat.Prime W.x ∧ Squarefree W.x) ∧
      (W.newtonCh = .NewtonN ↔ ¬ Squarefree W.x)) := by
  have hgrid : A * W.ws.t_wave + W.ws.r_slot = d * W.ws.u_cof + W.ws.rem := by
    have h := W.ws.h_grid_eq; rw [W.hA_eq, W.hd_eq] at h; exact h
  have hzf : W.ws.isZeroFiberHit ↔ d ∣ W.x := by
    have h := zeroFiberHit_iff_dvd W.ws; rw [W.hd_eq] at h; exact h
  have hsm_le : W.smallOm ≤ W.bigOm := by
    rw [W.hSmall_eq, W.hBig_eq]
    unfold omega5UP bigOmega5UP
      Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeDivisorSupport_iff W.hx_pos).mp hp
    obtain ⟨_, hnot⟩ := eDepthExec_spec W.hx_pos hp_pr.two_le
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot hp_dvd
  have hrot : W.rotor = triadicIndexedRotor (indexedRSC5Of W.x).k (indexedRSC5Of W.x).B (indexedRSC5Of W.x).ell := by
    rw [W.hRotor_eq, W.hBig_eq]; exact omegaQuarterTurnRotor_eq_triadicIndexedRotor W.hx_pos
  have hburau : listQuadraticEnergy (coalesceAt 0 [W.leftGap, W.rightGap]) =
      listQuadraticEnergy [W.leftGap, W.rightGap] + 2 * W.leftGap * W.rightGap :=
    (burau_energy_crossing_coalescence_and_derivative_bridge [] 0 [W.leftGap, W.rightGap] []).2.1
  refine ⟨hgrid, hzf, by rw [W.hD_eq, W.hT_eq]; exact canonical_newton_DT2_and_recovery W.hx_pos,
    hsm_le, hrot, ⟨hburau, rfl⟩, fun hx2 => ?_⟩
  rw [W.hCh_eq]; have hp3 := newton_PA_K_N_exact_partition hx2; exact ⟨hp3.1, hp3.2.1, hp3.2.2.1⟩

-- Section 2: Lifted Quotient Step, Shadow Clock / `Δ^3 = 0` & Profile/Crest Bridge

/-- Advances a `PlacedShadowWitness A d` along the `#163` divisor lift `d ↦ p * d` at `W.x`. -/
def liftPlacedShadow {A d : ℕ} (W : PlacedShadowWitness A d) (p : ℕ) (hp : 1 ≤ p) :
    PlacedShadowWitness A (p * d) :=
  let hqr := placedShadow_qr_eq_div_mod W
  let hd_pos : 0 < d := W.hd_eq ▸ W.ws.hd
  let hid := lifted_quotient_remainder_identity W.x d p hd_pos hp
  let ws' : WaveShearQuotientWitness :=
    { A := W.ws.A, t_wave := W.ws.t_wave, r_slot := W.ws.r_slot,
      d := p * d, u_cof := W.ws.u_cof / p, rem := W.ws.rem + d * (W.ws.u_cof % p),
      hA := W.ws.hA, hd := Nat.mul_pos hp hd_pos, hr_lt := W.ws.hr_lt,
      hrem_lt := by rw [hqr.2.2.1, hqr.2.2.2]; exact hid.2,
      h_grid_eq := by
        change W.x = (p * d) * (W.ws.u_cof / p) + (W.ws.rem + d * (W.ws.u_cof % p))
        rw [hqr.2.2.1, hqr.2.2.2]; exact hid.1.symm }
  { ws := ws', hA_eq := W.hA_eq, hd_eq := rfl, hx_pos := W.hx_pos,
    newtonD := W.newtonD, newtonT := W.newtonT, newtonCh := W.newtonCh,
    hD_eq := W.hD_eq, hT_eq := W.hT_eq, hCh_eq := W.hCh_eq,
    species9 := W.species9, hSp_eq := W.hSp_eq, smallOm := W.smallOm, bigOm := W.bigOm,
    hSmall_eq := W.hSmall_eq, hBig_eq := W.hBig_eq, rotor := W.rotor, hRotor_eq := W.hRotor_eq,
    leftGap := W.leftGap, rightGap := W.rightGap }

/-- Exact `#163` lifted quotient/remainder transport under `d ↦ p * d` and lifted zero-fiber law. -/
theorem placedShadow_lifted_quotient_step {A d : ℕ} (W : PlacedShadowWitness A d)
    {p : ℕ} (hp : 1 ≤ p) :
    let W' := liftPlacedShadow W p hp
    W'.x = W.x ∧
    W'.ws.u_cof = W.ws.u_cof / p ∧ W'.ws.u_cof = W.x / (p * d) ∧
    W'.ws.rem = W.ws.rem + d * (W.ws.u_cof % p) ∧ W'.ws.rem = W.x % (p * d) ∧
    (W'.ws.isZeroFiberHit ↔ W.ws.isZeroFiberHit ∧ p ∣ W.ws.u_cof) := by
  dsimp only
  have hqr := placedShadow_qr_eq_div_mod W
  have hd_pos : 0 < d := W.hd_eq ▸ W.ws.hd
  refine ⟨rfl, rfl, ?_, rfl, ?_, ?_⟩
  · change W.ws.u_cof / p = W.x / (p * d); rw [hqr.2.2.1, lifted_quotient_eq W.x d p hd_pos hp]
  · change W.ws.rem + d * (W.ws.u_cof % p) = W.x % (p * d)
    rw [hqr.2.2.1, hqr.2.2.2, lifted_remainder_eq W.x d p hd_pos hp]
  · have hzf' : (liftPlacedShadow W p hp).ws.isZeroFiberHit ↔ (p * d) ∣ W.x :=
      zeroFiberHit_iff_dvd (liftPlacedShadow W p hp).ws
    have hzf : W.ws.isZeroFiberHit ↔ d ∣ W.x := by
      have h := zeroFiberHit_iff_dvd W.ws; rw [W.hd_eq] at h; exact h
    rw [hzf', hzf]
    constructor
    · intro hpd
      have hd_dvd : d ∣ W.x := dvd_trans (dvd_mul_left d p) hpd
      refine ⟨hd_dvd, ?_⟩
      have hmul : W.x = d * W.ws.u_cof := by
        have h := W.ws.h_grid_eq; rw [W.hd_eq, (hzf.mpr hd_dvd).1, add_zero] at h; exact h
      rw [hmul, mul_comm p d] at hpd
      exact (mul_dvd_mul_iff_left (Nat.ne_of_gt hd_pos)).mp hpd
    · rintro ⟨hd_dvd, ⟨k, hk⟩⟩
      have h := W.ws.h_grid_eq; rw [W.hd_eq, (hzf.mpr hd_dvd).1, add_zero, hk] at h
      exact ⟨k, by calc W.x = d * (p * k) := h
        _ = (p * d) * k := by ring⟩

/-- Couples `PlacedShadowWitness` into `#166` Shadow Clock stride/k-shell cancellation, `#156`
    quadratic root-track `Δ^3 f = 0`, `#165` pointwise `ProperFlicker`, and `#166` `V_{p,k,r}`. -/
theorem placedShadow_clock_stride_and_quad_diff {A d : ℕ} (W : PlacedShadowWitness A d)
    (B p k h : ℕ) (W_step r_step j : ℤ) :
    let f := shadowBombQuad (W.newtonD : ℤ) W_step r_step
    (p * B ∣ h →
      shadowProperOwner B p (W.x + h) - shadowProperOwner B p W.x =
        if W.x < p * p ∧ p * p ≤ W.x + h then shadowPeriodicInd B p W.x else 0) ∧
    (p ^ k * (p * B) ∣ h →
      shadowShellOwner B p k (W.x + h) - shadowShellOwner B p k W.x =
        if W.x < p * p ∧ p * p ≤ W.x + h then shadowShellInd B p k W.x else 0) ∧
    (fwdDiff1 f j = 2 * (W.newtonD : ℤ) * W_step * (W_step * j + r_step) +
        (W.newtonD : ℤ) * W_step ^ 2 ∧
      fwdDiff1 (fwdDiff1 f) j = 2 * (W.newtonD : ℤ) * W_step ^ 2 ∧
      fwdDiff1 (fwdDiff1 (fwdDiff1 f)) j = 0) ∧
    (d.Prime → (ProperFlicker d W.x ↔ W.ws.isZeroFiberHit ∧ d ≤ W.ws.u_cof)) ∧
    (∀ (I : Finset ℕ) (p_next r_om : ℕ), W.x ∈ V_pkr I p k r_om →
      (∀ q : ℕ, q.Prime → p < q → p_next ≤ q) → k ≤ r_om ∧ p ^ k * p_next ^ (r_om - k) ≤ W.x) := by
  dsimp only
  refine ⟨fun hdvd => newtons_shadow_clock_stride_cancel hdvd,
    fun hdvd => newtons_shadow_clock_kshell_cancel hdvd,
    shadowBombQuad_finite_differences (W.newtonD : ℤ) W_step r_step j,
    fun hd_pr => by have hpf := properFlicker_witness_iff W.ws (W.hd_eq.symm ▸ hd_pr); rwa [W.hd_eq] at hpf,
    fun _ _ _ hx hnext => V_pkr_birth_horizon_le hx hnext⟩

/-- Wires `PlacedShadowWitness` into `25-M3b` incremental source/profile stepping, complete
    `small-ω`/`big-Ω` register reconstruction, inverse-flicker projection, and crest-30 jumps. -/
theorem placedShadow_profile_and_crest_jump_eq_flicker {A d : ℕ} (W : PlacedShadowWitness A d) (k : ℕ) :
    markedSources (k + 1) W.x =
      (if (k + 1).Prime ∧ k + 1 ∣ W.x then insert (k + 1) (markedSources k W.x) else markedSources k W.x) ∧
    profileAt (k + 1) W.x =
      (if (k + 1).Prime ∧ k + 1 ∣ W.x then insert (sourceRow W.x (k + 1)) (profileAt k W.x) else profileAt k W.x) ∧
    (W.x ≤ k →
      (markedSources k W.x).card = W.smallOm ∧ (∑ p ∈ markedSources k W.x, eDepthExec W.x p) = W.bigOm) ∧
    inverseAt k W.x = (if ((markedSources k W.x).erase W.x) = ∅ then 1 else 0) ∧
    (1 ≤ W.ws.u_cof →
      crest30 W.ws.u_cof - crest30 (W.ws.u_cof - 1) =
        1 - b_pulse_z W.ws.u_cof 2 - b_pulse_z W.ws.u_cof 3 -
          b_pulse_z W.ws.u_cof 5 + b_pulse_z W.ws.u_cof 30) ∧
    (W.ws.isZeroFiberHit → headClearPred 5 W.x →
      crest30 W.ws.u_cof - crest30 (W.ws.u_cof - 1) = 1) := by
  refine ⟨source_step W.hx_pos, profile_step W.hx_pos, fun hxk => ?_,
    inverse_projection W.hx_pos, fun hu1 => crest_jump_eq_pulses hu1, fun hzf hclear => ?_⟩
  · have hcr := complete_registers W.hx_pos hxk; rw [W.hSmall_eq, W.hBig_eq]; exact ⟨hcr.1, hcr.2.1⟩
  · have hqr := placedShadow_qr_eq_div_mod W
    have hd_pos : 0 < d := W.hd_eq ▸ W.ws.hd
    have hd_dvd : d ∣ W.x := (W.hd_eq ▸ zeroFiberHit_iff_dvd W.ws).mp hzf
    rw [hqr.2.2.1]; exact clear_row_cofactor_jump W.hx_pos hd_pos hd_dvd hclear

-- Section 3: Shared `16-M3` Cube-Root `C_3` Zero-`Ω ≥ 3` & `#146` `Im_{C_3}(i^Ω) = π`

private theorem bigOmega5UP_one_local : bigOmega5UP 1 = 0 := by
  have hemp : primeDivisorSupport 1 = ∅ := by
    ext p; rw [mem_primeDivisorSupport_iff le_rfl]
    simp only [Finset.notMem_empty, iff_false, not_and]; exact fun hp hd => hp.not_dvd_one hd
  unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  rw [hemp, Finset.sum_empty]

private theorem bigOmega5UP_prime_local {p : ℕ} (hp : Nat.Prime p) : bigOmega5UP p = 1 := by
  have hsupp : primeDivisorSupport p = {p} := by
    ext q; rw [mem_primeDivisorSupport_iff hp.pos, Finset.mem_singleton]
    exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2, fun h => by rw [h]; exact ⟨hp, dvd_refl p⟩⟩
  have hspec := eDepthExec_spec hp.pos hp.two_le
  have he_pos : 1 ≤ eDepthExec p p := by
    by_contra h0; have hnd := hspec.2
    rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnd; exact hnd (dvd_refl p)
  have he_le1 : eDepthExec p p ≤ 1 := by
    by_contra hgt
    have hsq : p ^ 2 ∣ p := dvd_trans (Nat.pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hspec.1
    have hle := Nat.le_of_dvd hp.pos hsq; nlinarith [hp.two_le]
  unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  rw [hsupp, Finset.sum_singleton, le_antisymm he_le1 he_pos]

/-- **Shared `16-M3` Cube-Root `C_3` Zero-`Ω ≥ 3` Theorem:**
    Every `1 ≤ x < (C_3 + 1)^3` cleared of primes `≤ C_3` has `bigOmega5UP x ≤ 2` and is either
    `1`, prime, or a `P-2`/`SQ-A` semiprime `p * q` (`C_3 < p ≤ q`) with zero `Ω ≥ 3` composites. -/
theorem c3_cleared_bigOmega_le_two_and_trichotomy {C_3 x : ℕ}
    (hx1 : 1 ≤ x) (hcube : x < (C_3 + 1) ^ 3)
    (hclear : ∀ p : ℕ, Nat.Prime p → p ≤ C_3 → ¬ p ∣ x) :
    bigOmega5UP x ≤ 2 ∧
    (x = 1 ∨ Nat.Prime x ∨
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ C_3 < p ∧ p ≤ q ∧ x = p * q) ∧
    (x = 1 → bigOmega5UP x = 0) ∧
    (Nat.Prime x → bigOmega5UP x = 1) ∧
    (2 ≤ x → ¬ Nat.Prime x → bigOmega5UP x = 2) := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_gt1
  · exact ⟨by rw [bigOmega5UP_one_local]; exact Nat.zero_le 2, Or.inl rfl,
      fun _ => bigOmega5UP_one_local, fun hp => False.elim (Nat.not_prime_one hp), fun h2 _ => by linarith⟩
  · have hx2 : 2 ≤ x := Nat.succ_le_of_lt hx_gt1
    by_cases hpr : Nat.Prime x
    · have hbo1 := bigOmega5UP_prime_local hpr
      exact ⟨by rw [hbo1]; exact Nat.le_succ 1, Or.inr (Or.inl hpr),
        fun h1 => by linarith, fun _ => hbo1, fun _ hnp => False.elim (hnp hpr)⟩
    · set p := x.minFac; set q := x / p
      have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
      have hp_dvd : p ∣ x := Nat.minFac_dvd x
      have hmul : p * q = x := Nat.mul_div_cancel' hp_dvd
      have hp_gt : C_3 < p := by by_contra hle; exact hclear p hp (Nat.le_of_not_gt hle) hp_dvd
      have hq2 : 2 ≤ q := by
        rcases Nat.lt_or_ge q 2 with hq_lt | hq_ge
        · exfalso; rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
          · rw [hq0, mul_zero] at hmul; linarith
          · have hq1 : q = 1 := le_antisymm (Nat.le_of_lt_succ hq_lt) hq_pos
            rw [hq1, mul_one] at hmul; exact hpr (hmul ▸ hp)
        · exact hq_ge
      have hp_le_q : p ≤ q := by
        have hqm_pr : Nat.Prime q.minFac := Nat.minFac_prime (by linarith)
        have hqm_dvd : q.minFac ∣ x := dvd_trans (Nat.minFac_dvd q) ⟨p, by rw [← hmul, mul_comm]⟩
        exact (Nat.minFac_le_of_dvd hqm_pr.two_le hqm_dvd).trans (Nat.minFac_le (by linarith))
      have hq : Nat.Prime q := by
        by_contra hnq; set r := q.minFac
        have hr : Nat.Prime r := Nat.minFac_prime (by linarith)
        have hr_dvd : r ∣ x := dvd_trans (Nat.minFac_dvd q) ⟨p, by rw [← hmul, mul_comm]⟩
        have hr_gt : C_3 < r := by by_contra hle; exact hclear r hr (Nat.le_of_not_gt hle) hr_dvd
        have hr_sq : r * r ≤ q := by simpa [pow_two] using Nat.minFac_sq_le_self (by linarith : 0 < q) hnq
        have hsq_le : (C_3 + 1) * (C_3 + 1) ≤ r * r :=
          Nat.mul_le_mul (Nat.succ_le_of_lt hr_gt) (Nat.succ_le_of_lt hr_gt)
        have hcb_le : (C_3 + 1) ^ 3 ≤ p * q := by
          rw [show (C_3 + 1) ^ 3 = (C_3 + 1) * ((C_3 + 1) * (C_3 + 1)) by ring]
          exact Nat.mul_le_mul (Nat.succ_le_of_lt hp_gt) (hsq_le.trans hr_sq)
        linarith
      have hbo2 : bigOmega5UP x = 2 := by
        rw [← hmul, bigOmega5UP_mul hp.pos hq.pos, bigOmega5UP_prime_local hp, bigOmega5UP_prime_local hq]
      exact ⟨by rw [hbo2], Or.inr (Or.inr ⟨p, q, hp, hq, hp_gt, hp_le_q, hmul.symm⟩),
        fun h1 => by linarith, fun hp' => False.elim (hpr hp'), fun _ _ => hbo2⟩

/-- **Shared `#146` Exact `Im_{C_3}(i^Ω) = π` Prime-Count Identity:**
    On any `C_3`-cleared finite carrier `S` below `(C_3 + 1)^3`, zero elements have `Ω ≥ 3`,
    the summed imaginary part of `omegaQuarterTurnRotor (bigOmega5UP x)` equals `(S.filter Nat.Prime).card`,
    and the real part equals units minus semiprimes. -/
theorem c3_cleared_quarterTurnRotor_im_eq_prime_count (C_3 : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, 1 ≤ x ∧ x < (C_3 + 1) ^ 3 ∧ ∀ p : ℕ, Nat.Prime p → p ≤ C_3 → ¬ p ∣ x) :
    S.filter (fun x => 3 ≤ bigOmega5UP x) = ∅ ∧
    (∑ x ∈ S, (omegaQuarterTurnRotor (bigOmega5UP x)).im) = ((S.filter Nat.Prime).card : ℤ) ∧
    (∑ x ∈ S, (omegaQuarterTurnRotor (bigOmega5UP x)).re) =
      ((S.filter (fun x => x = 1)).card : ℤ) - ((S.filter (fun x => 2 ≤ x ∧ ¬ Nat.Prime x)).card : ℤ) := by
  have hite : ∀ (P : ℕ → Prop) [DecidablePred P],
      (∑ x ∈ S, if P x then (1 : ℤ) else 0) = ((S.filter P).card : ℤ) := fun P _ => by
    rw [Finset.sum_ite]; simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hzero : S.filter (fun x => 3 ≤ bigOmega5UP x) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
    obtain ⟨hxS, hge3⟩ := Finset.mem_filter.mp hx; obtain ⟨hx1, hcb, hcl⟩ := hS x hxS
    linarith [(c3_cleared_bigOmega_le_two_and_trichotomy hx1 hcb hcl).1]
  have him : (∑ x ∈ S, (omegaQuarterTurnRotor (bigOmega5UP x)).im) = ((S.filter Nat.Prime).card : ℤ) := by
    rw [← hite Nat.Prime]; refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hx1, hcb, hcl⟩ := hS x hx
    obtain ⟨_, _, h1, hp, h2⟩ := c3_cleared_bigOmega_le_two_and_trichotomy hx1 hcb hcl
    rcases eq_or_lt_of_le hx1 with rfl | hx_gt1
    · rw [h1 rfl, (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 0).2.1 rfl,
        ite_eq_right (fun h => Nat.not_prime_one h)]
    · by_cases hpr : Nat.Prime x
      · rw [hp hpr, (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 1).2.2.1 rfl, ite_eq_left hpr]
      · rw [h2 (Nat.succ_le_of_lt hx_gt1) hpr,
          (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 2).2.2.2.1 rfl, ite_eq_right hpr]
  have hre : (∑ x ∈ S, (omegaQuarterTurnRotor (bigOmega5UP x)).re) =
      ((S.filter (fun x => x = 1)).card : ℤ) - ((S.filter (fun x => 2 ≤ x ∧ ¬ Nat.Prime x)).card : ℤ) := by
    rw [← hite (fun x => x = 1), ← hite (fun x => 2 ≤ x ∧ ¬ Nat.Prime x), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hx1, hcb, hcl⟩ := hS x hx
    obtain ⟨_, _, h1, hp, h2⟩ := c3_cleared_bigOmega_le_two_and_trichotomy hx1 hcb hcl
    rcases eq_or_lt_of_le hx1 with rfl | hx_gt1
    · rw [h1 rfl, (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 0).2.1 rfl,
        ite_eq_left rfl, ite_eq_right (fun h => by linarith [h.1])]; norm_num
    · have hne1 : x ≠ 1 := Nat.ne_of_gt hx_gt1; have hx2 : 2 ≤ x := Nat.succ_le_of_lt hx_gt1
      by_cases hpr : Nat.Prime x
      · rw [hp hpr, (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 1).2.2.1 rfl,
          ite_eq_right hne1, ite_eq_right (fun h => h.2 hpr)]; norm_num
      · rw [h2 hx2 hpr, (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 2).2.2.2.1 rfl,
          ite_eq_right hne1, ite_eq_left ⟨hx2, hpr⟩]; norm_num
  exact ⟨hzero, him, hre⟩

-- Section 4: Shared `#084` 3-Zone `(Q_d, r_d)` Reciprocal Hyperbola Laws

private theorem omcDefect_eq_sub_of_mod_pos {N m : ℕ} (hm : 0 < m) (hpos : 0 < N % m) :
    omcDefect N m = m - N % m := by
  unfold omcDefect; exact Nat.mod_eq_of_lt (Nat.sub_lt hm hpos)

/-- **Hyperbola Plateau Linear `-Q` Stepping Theorem (`#084`):**
    On any constant-quotient plateau, `r_d = r_{d+1} + Q`, `r_d = r_{d+k} + k * Q`, and `#084`
    `omcDefect` steps by `+(Q + 1)` away from divisor hits. -/
theorem hyperbola_plateau_linear_step (N d Q r_d r_next : ℕ) :
    (d * Q + r_d = N → (d + 1) * Q + r_next = N → r_d = r_next + Q) ∧
    (∀ k r_k : ℕ, d * Q + r_d = N → (d + k) * Q + r_k = N → r_d = r_k + k * Q) ∧
    (1 ≤ d → N / d = N / (d + 1) →
      N % d = N % (d + 1) + N / d ∧
      (0 < N % (d + 1) → omcDefect N (d + 1) = omcDefect N d + (N / d + 1)) ∧
      (N % (d + 1) = 0 → omcDefect N (d + 1) = 0 ∧ (d + 1) ∣ N)) := by
  refine ⟨fun h1 h2 => by linarith, fun k r_k h1 h2 => by
      have : (d + k) * Q = d * Q + k * Q := by ring
      linarith, fun hd1 hq_eq => ?_⟩
  have h1 : d * (N / d) + N % d = N := Nat.div_add_mod N d
  have h2 : (d + 1) * (N / d) + N % (d + 1) = N := by rw [hq_eq]; exact Nat.div_add_mod N (d + 1)
  have hrem : N % d = N % (d + 1) + N / d := by linarith
  refine ⟨hrem, fun hpos => ?_, fun h0 => ?_⟩
  · have hpos_d : 0 < N % d := by rw [hrem]; exact Nat.add_pos_left hpos _
    rw [omcDefect_eq_sub_of_mod_pos (Nat.succ_pos d) hpos, omcDefect_eq_sub_of_mod_pos hd1 hpos_d]
    have hs1 := Nat.sub_add_cancel (Nat.mod_lt N hd1).le
    have hs2 := Nat.sub_add_cancel (Nat.mod_lt N (Nat.succ_pos d)).le
    linarith
  · have hdvd : (d + 1) ∣ N := Nat.dvd_of_mod_eq_zero h0
    exact ⟨((omcDefect_reconstruct_algebra_reciprocity_and_moments
      (N := N) (m := d + 1) (a := 0) (b := 0) ∅ (Nat.succ_pos d)).2.2.1).mpr hdvd, hdvd⟩

/-- **Hyperbola Zone-1 Unit-Quotient Law (`d > N / 2`):** `Q = 1`, `r_d = N - d`, and `#084` defect. -/
theorem hyperbola_zone1_unit_quotient {N d : ℕ} (hgt : N / 2 < d) (hle : d ≤ N) :
    N / d = 1 ∧ N % d = N - d ∧ omcDefect N d = (if d = N then 0 else 2 * d - N) := by
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hgt
  have hlt2d : N < 2 * d := by
    have := Nat.div_add_mod N 2; have := Nat.mod_lt N (by norm_num : 0 < 2); linarith
  have hQ1 : N / d = 1 := by
    have hge1 : 1 ≤ N / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)
    have hlt2 : N / d < 2 := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by linarith)
    linarith
  have hrem : N % d = N - d := by
    have hdm := Nat.div_add_mod N d; rw [hQ1, mul_one] at hdm; exact Nat.eq_sub_of_add_eq' hdm
  refine ⟨hQ1, hrem, ?_⟩
  by_cases hdn : d = N
  · subst hdn; rw [ite_eq_left rfl]
    exact ((omcDefect_reconstruct_algebra_reciprocity_and_moments
      (N := d) (m := d) (a := 0) (b := 0) ∅ hd_pos).2.2.1).mpr (dvd_refl d)
  · rw [ite_eq_right hdn]
    have hpos : 0 < N % d := by rw [hrem]; exact Nat.sub_pos_of_lt (lt_of_le_of_ne hle hdn)
    rw [omcDefect_eq_sub_of_mod_pos hd_pos hpos, hrem]
    have h1 := Nat.sub_add_cancel hle
    have h3 := Nat.sub_add_cancel (show N - d ≤ d by linarith)
    have h5 := Nat.sub_add_cancel (le_of_lt hlt2d)
    linarith

/-- **Hyperbola Zone-3 Symmetric Parabola Theorem (`r_{S±k} = r_S + k^2`):**
    Signed `ℤ` parabola identity, dual pure-`ℕ` Euclidean arms at `S + k` and `S - k`, equal
    remainder symmetry, and `#084` defect separation `+2 * k`. -/
theorem hyperbola_zone3_symmetric_parabola (N S : ℕ) (hS : S * S ≤ N) :
    let r_S := N - S * S
    (∀ k : ℤ, (N : ℤ) - ((S : ℤ) + k) * ((S : ℤ) - k) = ((N : ℤ) - (S : ℤ) ^ 2) + k ^ 2) ∧
    (∀ k : ℕ, k ≤ S → N = (S + k) * (S - k) + (r_S + k * k)) ∧
    (∀ k : ℕ, r_S + k * k < S - k →
      N / (S + k) = S - k ∧ N % (S + k) = r_S + k * k ∧
      N / (S - k) = S + k ∧ N % (S - k) = r_S + k * k ∧
      N % (S + k) = N % (S - k) ∧
      (0 < r_S + k * k → omcDefect N (S + k) = omcDefect N (S - k) + 2 * k)) := by
  dsimp only; set r_S := N - S * S
  have hnat_id : ∀ k : ℕ, k ≤ S → N = (S + k) * (S - k) + (r_S + k * k) := fun k hk => by
    have hsq : (S + k) * (S - k) + k * k = S * S := by
      set d := S - k; have hS_eq : S = d + k := (Nat.sub_add_cancel hk).symm
      calc (S + k) * d + k * k = ((d + k) + k) * d + k * k := by rw [hS_eq]
        _ = (d + k) * (d + k) := by ring
        _ = S * S := by rw [← hS_eq]
    have hNr : S * S + r_S = N := Nat.add_sub_of_le hS; linarith
  refine ⟨fun k => by ring, hnat_id, fun k hlt => ?_⟩
  have hSk_pos : 0 < S - k := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hk_lt : k < S := Nat.lt_of_sub_pos hSk_pos
  have hlt_plus : r_S + k * k < S + k := lt_of_lt_of_le hlt (le_trans (Nat.sub_le S k) (Nat.le_add_right S k))
  have hSp_pos : 0 < S + k := lt_of_le_of_lt (Nat.zero_le _) hlt_plus
  have hEq : N = (S + k) * (S - k) + (r_S + k * k) := hnat_id k (le_of_lt hk_lt)
  have hEq' : N = (S - k) * (S + k) + (r_S + k * k) := by rw [mul_comm (S - k) (S + k)]; exact hEq
  have hQp : N / (S + k) = S - k := by rw [hEq, Nat.mul_add_div hSp_pos, Nat.div_eq_of_lt hlt_plus, add_zero]
  have hRp : N % (S + k) = r_S + k * k := by rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_plus]
  have hQm : N / (S - k) = S + k := by rw [hEq', Nat.mul_add_div hSk_pos, Nat.div_eq_of_lt hlt, add_zero]
  have hRm : N % (S - k) = r_S + k * k := by rw [hEq', Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  refine ⟨hQp, hRp, hQm, hRm, hRp.trans hRm.symm, fun hpos => ?_⟩
  rw [omcDefect_eq_sub_of_mod_pos hSp_pos (hRp.symm ▸ hpos), omcDefect_eq_sub_of_mod_pos hSk_pos (hRm.symm ▸ hpos), hRp, hRm]
  have hsub1 := Nat.sub_add_cancel (le_of_lt hlt_plus)
  have hsub2 := Nat.sub_add_cancel (le_of_lt hlt)
  have hsubS := Nat.sub_add_cancel (le_of_lt hk_lt)
  linarith

/-- Exact 3-zone reciprocal-hyperbola partition of `Finset.Icc 1 N` (`N ≥ 2`). -/
theorem hyperbola_three_zone_partition {N : ℕ} (hN : 2 ≤ N) :
    let S := Nat.sqrt N
    let M := N / 2
    1 ≤ S ∧ S ≤ M ∧ M ≤ N ∧
    Finset.Icc 1 N = Finset.Icc 1 S ∪ Finset.Ioc S M ∪ Finset.Ioc M N ∧
    (Finset.Icc 1 S).card + (Finset.Ioc S M).card + (Finset.Ioc M N).card = N := by
  dsimp only; set S := Nat.sqrt N; set M := N / 2
  have hS1 : 1 ≤ S := Nat.le_sqrt.mpr (by linarith)
  have hM1 : 1 ≤ M := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  have hMN : M ≤ N := Nat.div_le_self N 2
  have hSM : S ≤ M := by
    by_contra hgt
    have hge : M + 1 ≤ S := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hsq : (M + 1) * (M + 1) ≤ N := (Nat.mul_le_mul hge hge).trans (Nat.sqrt_le N)
    have h2M : 2 * M + N % 2 = N := Nat.div_add_mod N 2
    have hmod : N % 2 < 2 := Nat.mod_lt N (by norm_num)
    nlinarith [hM1, hsq, h2M, hmod]
  have hu : Finset.Icc 1 N = Finset.Icc 1 S ∪ Finset.Ioc S M ∪ Finset.Ioc M N := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨hd1, hdN⟩
      rcases le_or_gt d S with hdS | hSd
      · exact Or.inl (Or.inl ⟨hd1, hdS⟩)
      · rcases le_or_gt d M with hdM | hMd
        · exact Or.inl (Or.inr ⟨hSd, hdM⟩)
        · exact Or.inr ⟨hMd, hdN⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  have hd1 : Disjoint (Finset.Icc 1 S) (Finset.Ioc S M) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by linarith [(Finset.mem_Icc.mp h1).2, (Finset.mem_Ioc.mp h2).1]
  have hd2 : Disjoint (Finset.Icc 1 S ∪ Finset.Ioc S M) (Finset.Ioc M N) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      rcases Finset.mem_union.mp h1 with ha | hb
      · linarith [(Finset.mem_Icc.mp ha).2, (Finset.mem_Ioc.mp h2).1]
      · linarith [(Finset.mem_Ioc.mp hb).2, (Finset.mem_Ioc.mp h2).1]
  have hcard : (Finset.Icc 1 S).card + (Finset.Ioc S M).card + (Finset.Ioc M N).card = N := by
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, ← hu, Nat.card_Icc]
    exact Nat.add_sub_cancel N 1
  exact ⟨hS1, hSM, Nat.div_le_self N 2, hu, hcard⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Rewire2PlacedShadowAndC3HyperbolaBridge
