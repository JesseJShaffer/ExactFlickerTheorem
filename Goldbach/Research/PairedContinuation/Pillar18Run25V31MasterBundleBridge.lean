module

public import Goldbach.Research.PairedContinuation.LemniscateGoldbachVoidAndQuotientShearBridge
public import Goldbach.Research.PairedContinuation.VarFlogAbsorberDepth5AndPronicSemiprimeBridge
public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge
public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge
public import Goldbach.Research.PairedContinuation.JordanTotientBareissCrestAndDistributedResetBridge
public import Goldbach.Research.PairedContinuation.LegendreWaveAbelCC7AbsorberAndCubeDebitBridge
public import Goldbach.Research.PairedContinuation.NativeERHEightOctantExtinctionAndSplitUnitaryBridge

/-!
# Pillar 18 (`Run 25` / `v3.1.0`) Pure-Discrete Master Bundle Bridge (`26-M4b`)

Pure-discrete (`ℕ`/`ℤ`/`ℚ`, `0` `ℝ`/`ℂ`/`Analysis`/`MeasureTheory`, `0` `RiemannHypothesis.Research`)
aggregation of all `7` `Goldbach/Research/PairedContinuation/` Run 25 leaves (`26-M2a/b`,
`26-M3a/b/c/d`, `26-M4a`) for continuation capstone `ExactFlickerFrameworkV3MasterCapstone`.
-/

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Pillar18Run25V31MasterBundleBridge

open LemniscateGoldbachVoidAndQuotientShearBridge
open VarFlogAbsorberDepth5AndPronicSemiprimeBridge
open LegendrePhaseTwoSpeciesAndUnitaryMomentBridge
open LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge
open JordanTotientBareissCrestAndDistributedResetBridge
open LegendreWaveAbelCC7AbsorberAndCubeDebitBridge
open NativeERHEightOctantExtinctionAndSplitUnitaryBridge
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred shellIoc shellPrimes)
open LegendreShellMarginAndCrest30Bridge (shellTop crest30)
open ShiftParitySplitCollisionAndFibGearBridge (CompMultSignChar)
open ExactSpecies.NativeOmegaV4_QuarterTurnRotor (bigOmega5UP omega5UP omegaQuarterPhaseOf)
open Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega)
open Topologies.Domains.PvenDomains (unitProcessionChart)
open Topologies.GeometricTopologies (squaresProcessionChart)
open FourQuadrantToroidalGridAndEightOctantFactorBridge (evenParityOctants octantParity)

set_option autoImplicit false
@[expose] public section

/-- **Pillar 18 (`Run 25` / `v3.1.0`) Pure-Discrete Master Bundle (`26-M4b`):**
    unites `26-M2a` (`V3.1-GB-01` Lemniscate outer-lobe void, `#013/#066` `GPF > √E` Quotient-Shear,
    and Saito V12/V13 two-clock union), `26-M2b` (`V3.1-GB-02` `varFlogWitness`, `{2,3,5}` `7^6` vs.
    `{2,3,5,7}` `11^6` Depth-5 lock, Jesse's Pronic `N(N+1)` half-shells, and cubic absorption locks),
    `26-M3a` (Astra Phase 2 `PhaseTwoSpecies` + `24 F_N` unitary moment), `26-M3b` (Astra Phase 2
    `PhaseTwoGeometry` + `JointPrefixEnvelope` + Saito signed upper dual & sharp one-block criterion),
    `26-M3c` (`V3.1-LEG-01` Jordan-totient `J_2(f)` Gram diagonalization, Bareiss invariance,
    Saito Distributed Primorial Reset, and Period-`30` `77/150 < 8/15` optimal jump-`L^2` bank),
    `26-M3d` (`V3.1-LEG-02` `CC-7` `311/420`, true cube horizon `F_N = Q_N = R_N = 0`, `LMT-GUARD-06`,
    Period-`30` overlap, and `LMT-GUARD-08`), and `26-M4a` (Jesse's Native ERH 8-Octant RHP
    extinction, `2^Ω - 4` vs. squarefree `Φ_odd = 2^ω - 4`, `r_D^{PX} = 2^ω`, and `+2D` parity flip). -/
def Pillar18Run25V31MasterBundle : Prop :=
  V31LemniscateVoidQuotientShearV13Bundle ∧
  V31GBVarFlogDepth5PronicCubicBundle ∧
  (∀ {N z : ℕ}, 1 ≤ N → z ≤ N → shellTop N < (z + 1) ^ 3 → ∀ (T : Finset ℕ),
      (∀ x ∈ T, x ∈ shellIoc N ∧ headClearPred N.sqrt x) →
    ((shellIoc N).filter (headClearPred z)).card =
      (shellPrimes N).card + ((shellIoc N).filter (straddlingSemiprimePred N z)).card ∧
    ∑ x ∈ T, triprimeUnitaryMoment x =
      (24 : ℤ) * ((T.filter (fun x => omega5UP x = 3)).card : ℤ) ∧
    (∀ q j : ℕ, N < q → q * j ∈ shellIoc N → headClearPred N.sqrt (q * j) → j = 1 ∨ j.Prime)) ∧
  ((∀ (mass weight price capacity lower upper : ℕ → ℚ) (n : ℕ), price n = 0 →
      (∀ i < n, 0 ≤ mass i ∧ mass i ≤ capacity i) →
      (∀ i < n, lower i ≤ cellPrefix mass i ∧ cellPrefix mass i ≤ upper i) →
      (∑ i ∈ Finset.range n,
          (min 0 (weight i - price i) * capacity i +
            min ((price i - price (i + 1)) * lower i) ((price i - price (i + 1)) * upper i))) ≤
        ∑ i ∈ Finset.range n, weight i * mass i ∧
      ∑ i ∈ Finset.range n, weight i * mass i ≤
        ∑ i ∈ Finset.range n,
          (max 0 (weight i - price i) * capacity i +
            max ((price i - price (i + 1)) * lower i) ((price i - price (i + 1)) * upper i))) ∧
   (∀ (C_pos C_zero C_neg L₀ U₀ : ℚ),
      0 ≤ C_pos → 0 ≤ C_zero → 0 ≤ C_neg → C_pos ≤ U₀ → L₀ ≤ C_pos + C_zero → L₀ ≤ U₀ →
      min C_pos U₀ - max 0 (L₀ - min C_pos U₀ - C_zero) = C_pos)) ∧
  ((∀ W : ℕ, 1 ≤ W → Squarefree W → ∀ x : ℕ → ℚ,
      (∑ d ∈ W.divisors, ∑ e ∈ W.divisors, x d * x e * ((Nat.gcd d e : ℚ) ^ 2 - 1)) =
        ∑ f ∈ W.divisors.erase 1, (jordanTotient2 f : ℚ) * (divisorTailSum W x f) ^ 2 ∧
      0 ≤ ∑ f ∈ W.divisors.erase 1, (jordanTotient2 f : ℚ) * (divisorTailSum W x f) ^ 2) ∧
   (∀ a : Fin 3 → Fin 3 → ℤ,
      a 0 0 * det3 a = det2 (a 0 0) (a 0 1) (a 1 0) (a 1 1) * det2 (a 0 0) (a 0 2) (a 2 0) (a 2 2) -
        det2 (a 0 0) (a 0 2) (a 1 0) (a 1 2) * det2 (a 0 0) (a 0 1) (a 2 0) (a 2 1)) ∧
   (∀ W K : ℕ, 1 ≤ W → Squarefree W → 1 ≤ K → ∀ g : Fin K → ℕ, Function.Injective g →
      (∀ i, g i ∣ W ∧ 1 < g i) →
      (∑ d ∈ W.divisors, distributedResetJump K g d * ((Nat.totient (W / d) : ℚ) / (W : ℚ)) = 0) ∧
      ((∑ j ∈ Finset.Icc 1 W, |distributedResetJump K g (Nat.gcd j W)|) / (W : ℚ) =
        2 * (Nat.totient W : ℚ) / (W : ℚ))) ∧
   (periodMeanSq 30 (divisorJump bOpt30) = (77 : ℚ) / 150 ∧
    periodMeanSq 30 (divisorJump bOpt30) < periodMeanSq 30 (divisorJump bCan30))) ∧
  ((primePowerTailDensity 2 + primePowerTailDensity 3 +
      primePowerTailDensity 5 + primePowerTailDensity 7 = (311 : ℚ) / 420) ∧
   (343 ∈ shellIoc 18 ∧ headClearPred 6 343 ∧ bigOmega 343 = 3 ∧ ¬ headClearPred 7 343) ∧
   (∀ j : ℕ, (if 6 ∣ j then (1 : ℤ) else 0) + (if 10 ∣ j then (1 : ℤ) else 0) +
      (if 15 ∣ j then (1 : ℤ) else 0) - 2 * (if 30 ∣ j then (1 : ℤ) else 0) =
      if (6 ∣ j ∨ 10 ∣ j ∨ 15 ∣ j) then (1 : ℤ) else 0) ∧
   (Nat.Prime 7 ∧ Nat.Prime 347 ∧ 7 * 347 ∈ shellIoc 49 ∧
      ¬ headClearPred (Nat.sqrt 49) (7 * 347) ∧ Nat.gcd 7 30 = 1 ∧ 0 < crest30 7 - crest30 6)) ∧
  (∀ {D : ℕ} {χ : ℕ → ℤ}, 1 ≤ D → CompMultSignChar D χ →
    (∀ n : ℕ, D ^ 2 < n → n ≤ D ^ 8 → headClearPred (D ^ 2) n → 1 ≤ bigOmega n ∧ bigOmega n ≤ 3) ∧
    (∀ n : ℕ, D ^ 2 < n → n ≤ D ^ 4 → headClearPred (D ^ 2) n → bigOmega n = 1 ∧ n.Prime) ∧
    ((∀ p : ℕ, p.Prime → D ^ 2 < p → p ≤ D ^ 8 → χ p ≠ 1) ↔
      (∀ n : ℕ, D ^ 2 < n → n ≤ D ^ 8 → headClearPred (D ^ 2) n → Nat.Coprime n D →
        χ n.minFac = -1 ∧ (χ n = 1 → bigOmega n = 2 ∧ n.minFac.Prime ∧ (n / n.minFac).Prime ∧
          n = n.minFac * (n / n.minFac) ∧ unitProcessionChart n = squaresProcessionChart n ∧
          χ n.minFac = -1 ∧ χ (n / n.minFac) = -1 ∧ eightOctantSignChart χ n = (-1, -1, 1) ∧
          octantParity (eightOctantSignChart χ n) = 1 ∧ eightOctantSignChart χ n ∈ evenParityOctants ∧
          twoPowBigOmegaSubFour n = 0 ∧ (Squarefree n → phiOddSquarefreeSelector n = 0)))) ∧
    (∀ p : ℕ, p.Prime → twoPowBigOmegaSubFour (p * p) = 0 ∧ phiOddSquarefreeSelector (p * p) = -2) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.Coprime n D →
      ((∀ p : ℕ, p.Prime → p ∣ n → χ p = 1) → pureDiscretePrimeExEpstein χ n = (2 : ℤ) ^ (omega5UP n)) ∧
      ((∃ p : ℕ, p.Prime ∧ p ∣ n ∧ χ p = -1) → pureDiscretePrimeExEpstein χ n = 0)) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.Coprime n D → headClearPred (D ^ 2) n → headClearPred (D ^ 2) (n + 2 * D) →
      Odd (bigOmega n + bigOmega (n + 2 * D)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n * (n + 2 * D) ∧ D ^ 2 < p ∧ χ p = 1))

/-- Unconditional proof of `Pillar18Run25V31MasterBundle` (`26-M4b`). -/
theorem pillar18_run25_v31_master_bundle : Pillar18Run25V31MasterBundle := by
  have h3c := v3_1_leg_jordanTotient_bareiss_distributed_reset_bundle
  have h3d := v3_1_leg_waveAbel_cc7_cubeDebit_bundle (N := 1) (z := 1) (n := 1) (W := 1) (T := 0)
    (by norm_num) (by norm_num) (by rw [shellTop]; norm_num) (by norm_num)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (V := 0)
    (fun _ => rfl) (fun _ _ => by simp) (fun _ hk => absurd hk (by simp))
  refine ⟨v3_1_gb_lemniscate_void_quotient_shear_v13_bundle,
    v3_1_gb_varFlog_depth5_pronic_cubic_bundle,
    fun hN hz cut T rows =>
      let h := legendre_phase_two_species_unitary_moment_bundle hN hz cut T rows
      ⟨h.1, h.2.2.1, h.2.2.2.2⟩,
    ⟨fun mass weight price capacity lower upper n last cell limits =>
        ⟨joint_prefix_capacity_dual_lower mass weight price capacity lower upper n last cell limits,
         joint_prefix_capacity_dual_upper mass weight price capacity lower upper n last cell limits⟩,
     fun _ _ _ _ _ hCp hCz hCn hCU hL hLU =>
        (sharp_one_block_ceiling_attained hCp hCz hCn hCU hL hLU).1⟩,
    ⟨h3c.1, h3c.2.1, h3c.2.2.2.2.1, h3c.2.2.2.2.2⟩,
    ⟨h3d.1.1, h3d.2.2.1, h3d.2.2.2.1.1,
      ⟨h3d.2.2.2.2.1, h3d.2.2.2.2.2.1, h3d.2.2.2.2.2.2.1, h3d.2.2.2.2.2.2.2.1,
       h3d.2.2.2.2.2.2.2.2.1, h3d.2.2.2.2.2.2.2.2.2.2⟩⟩,
    fun hD hχ =>
      let h := v3_1_native_erh_eightOctant_extinction_split_unitary_bundle hD hχ
      ⟨fun n hlo hhi hclr => let r := h.1 n hlo hhi hclr; ⟨r.1, r.2.1⟩,
       h.2.1, h.2.2.1,
       fun p hp => let r := h.2.2.2.1 p hp; ⟨r.1, r.2.1⟩,
       h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Pillar18Run25V31MasterBundleBridge
