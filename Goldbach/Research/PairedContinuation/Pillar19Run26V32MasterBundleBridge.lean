module

public import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
public import Goldbach.Research.PairedContinuation.GoldbachV13TwoClockMod3RenewalAndCounterexampleBridge
public import Goldbach.Research.PairedContinuation.MURCubicConservationAndKuramaPronicLedgerBridge
public import Goldbach.Research.PairedContinuation.PrimePronicAndCubicPronicExactSpeciesCutoffBridge
public import Goldbach.Research.PairedContinuation.DensityTwoSharedResidueAndBlockFloorBridge
public import Goldbach.Research.PairedContinuation.SingleFibreRamanujanEnergyAndMultiGroupResetBridge
public import Goldbach.Research.PairedContinuation.OrthogonalPulseBandIncompleteGramAndClippedPhaseBridge
public import Goldbach.Research.PairedContinuation.ZeroDriftB6SharpSqrt2DirectAnchorAndBase12Bridge
public import Goldbach.Research.PairedContinuation.NativeERHOrientedSemiprimeAndRoughFlipBridge
public import Goldbach.Research.PairedContinuation.SaitoV5ExactQTransportDensityAndGuardrailsBridge

/-!
# Pillar 19 (`Run 26` / `v3.2.0`) Pure-Discrete Master Bundle Bridge (`27-M5b`)

Pure-discrete (`ℕ`/`ℤ`/`ℚ`, `0` analytic imports, `0` forbidden tokens) aggregation of all `10`
`Goldbach/Research/PairedContinuation/` Run 26 leaves (`27-M2a/b/c`, `27-M3a/b/c/d`, `27-M4a/b`,
`27-M5a`), explicitly sealing **Kurama Tails `1–8`** (`KuramaTails1To8Sealed`) and isolating
Kurama Tail `9` (`GAP-L1`) for continuation capstone `ExactFlickerFrameworkV3MasterCapstone`.
-/

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Pillar19Run26V32MasterBundleBridge

open FourthRootGeodeFacesAndRankTwoSpeciesBridge
open GoldbachV13TwoClockMod3RenewalAndCounterexampleBridge
open MURCubicConservationAndKuramaPronicLedgerBridge
open PrimePronicAndCubicPronicExactSpeciesCutoffBridge
open DensityTwoSharedResidueAndBlockFloorBridge
open SingleFibreRamanujanEnergyAndMultiGroupResetBridge
open OrthogonalPulseBandIncompleteGramAndClippedPhaseBridge
open ZeroDriftB6SharpSqrt2DirectAnchorAndBase12Bridge
open NativeERHOrientedSemiprimeAndRoughFlipBridge
open SaitoV5ExactQTransportDensityAndGuardrailsBridge
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred shellIoc cofactorClearSet)
open LegendreShellMarginAndCrest30Bridge (shellTop)
open JordanTotientBareissCrestAndDistributedResetBridge (distributedResetJump)
open ShiftParitySplitCollisionAndFibGearBridge (CompMultSignChar)
open NativeERHEightOctantExtinctionAndSplitUnitaryBridge (pureDiscretePrimeExEpstein)
open NewtonianAtomAndKorialRadixWitnessBridge (additiveRung)
open ZeroOracleShadowWeaveAndKorialCalculusBridge (b_pulse_z)
open ExactSpecies.PrimeEX.PrimeExDefinitions
  (pulseLinReg pulseSqIndReg pulseSharedReg pulseCbReg)

set_option autoImplicit false
@[expose] public section

/-- **Kurama Tails `1–8` Sealed (`Run 26` / `v3.2.0`):**
    unifies Tails `1` & `8` (`26-M2b` pronic split + `27-M2c` Kurama Pronic joint two-half ledger +
    `27-M3b` shared-residue gluing, `19#` `1.018` dual-price crossing & `Saito v4` zero-PNT block
    surplus), Tails `2` & `4` (`27-M2a` per-quotient fourth-root `3K + 3M_1 = 3M_0 + 2M_2 + Q_sq`
    closure & unconditional `p^2 t` uniqueness + `27-M3a` `b < P^2` exact `Q` equality),
    Tails `3` & `5` (`27-M3a` Prime-Pronic / Cubic-Pronic cutoffs & `⌊√(pq)⌋ - p` shell-skip +
    `27-M2c` MUR cubic face conservation), Tail `6` (`27-M3c` single-fibre degeneracy, Ramanujan
    mode energy `E_d(H)` & `K ≥ 2` distributed reset + `27-M3d` pure-`ℤ` orthogonal pulse band,
    incomplete-frame Gram & `Int.ediv` clipped phase count), and Tail `7` (`27-M4a` log-free
    zero-drift `c_6`, sharp `√2` direct-anchor energy, all-depth Base-12 `4 → 8` lift, `mod 120`
    CRT & `e = 3` RSC zeroing), isolating **Kurama Tail `9`** (`GAP-L1`). -/
def KuramaTails1To8Sealed : Prop :=
  (∀ {N : ℕ}, 2 ≤ N → ∀ w : ℕ → ℕ,
    ((pronicFullShell N).filter Nat.Prime).card =
      ((pronicLowerHalf N).filter Nat.Prime).card + ((pronicUpperHalf N).filter Nat.Prime).card ∧
    ((pronicFullShell N).filter (fun x => ¬ x.Prime)).card =
      ((pronicLowerHalf N).filter (fun x => ¬ x.Prime)).card + 1 +
        ((pronicUpperHalf N).filter (fun x => ¬ x.Prime)).card ∧
    (∑ x ∈ pronicFullShell N, w x) =
      (∑ x ∈ pronicLowerHalf N, w x) + w (pronicMid N) + (∑ x ∈ pronicUpperHalf N, w x)) ∧
  ((∀ N j z u : ℕ, 1 ≤ j → j ≤ N * N → z < u → (∀ p : ℕ, p.Prime → z < p → p < u → False) →
      (N * N + 2 * N) / j < u ^ 4 →
      let C := cofactorClearSet N z j
      3 * (C.filter Nat.Prime).card + 3 * (∑ q ∈ C, (actualProperSources q).card) =
        3 * C.card + 2 * (∑ q ∈ C, facePairMoment (actualProperSources q).card) +
          (C.filter repeatedTriprimePred).card) ∧
   (∀ {N t p q : ℕ}, 1 ≤ t → N ^ 2 < p ^ 2 * t ∧ p ^ 2 * t ≤ N ^ 2 + 2 * N →
      N ^ 2 < q ^ 2 * t ∧ q ^ 2 * t ≤ N ^ 2 + 2 * N → p = q)) ∧
  ((∀ V P u b : ℕ, V < P ^ 4 → P ≤ u → u ^ 2 * b ≤ V → b < P ^ 2) ∧
   (∀ p : ℕ, 2 ≤ p → p * (p + 2) = (p + 1) ^ 2 - 1 ∧ Nat.sqrt (p * (p + 2)) - p = 0) ∧
   (ConsecutivePrimes 7 11 ∧ Nat.sqrt (7 * 11) - 7 = 1)) ∧
  (∀ (F : Finset ℤ) (M E : ℤ), E = 2 * M →
    E ^ 3 * (F.card : ℤ) =
      (∑ r ∈ F, (M - r) ^ 3) + (∑ r ∈ F, (M + r) ^ 3) + 3 * E * (∑ r ∈ F, (M ^ 2 - r ^ 2))) ∧
  ((∀ {N n : ℕ}, 2 * N < n → ∀ j₁ j₂ : ℕ, j₁ * n ∈ shellIoc N → j₂ * n ∈ shellIoc N → j₁ = j₂) ∧
   (∀ (W s : ℕ) (D : ℕ → ℚ), s ∈ Finset.range W → ∑ t ∈ Finset.range W, D t = 0 →
      (W : ℚ) * (D s) ^ 2 ≤ (W - 1 : ℚ) * ∑ t ∈ Finset.range W, (D t) ^ 2) ∧
   (∀ (W d : ℕ) (H : ℕ → ℤ), ramanujanModeEnergy W d H =
      ∑ a ∈ Finset.range W, ∑ b ∈ Finset.range W, H a * H b * ramanujanSumZ d (Int.natAbs ((a : ℤ) - (b : ℤ)))) ∧
   (shellTop 100000 / 421696 = 23714 ∧ 23714 < 30030 ∧ 110 * 273 = 30030 ∧ 5760 = 80 * 72 ∧
      distributedResetJump 2 g30030K2 (Nat.gcd 273 30030) = -72) ∧
   (∀ (t₀ : ℤ) (p : ℕ), 1 ≤ p → ∀ (k : ℤ) (e f : ℕ), 0 ≤ k → 1 ≤ e → e < f →
      ∑ X ∈ Finset.Ico t₀ (t₀ + k * ((p ^ f : ℕ) : ℤ)),
        orthPulseBandZ p e X * orthPulseBandZ p f X = 0) ∧
   (∀ (t₀ J β T : ℤ), 0 < T →
      Int.ediv J T ≤ clippedPhaseCount t₀ J β T ∧ clippedPhaseCount t₀ J β T ≤ Int.ediv J T + 1)) ∧
  ((∑ r ∈ Finset.range 6, c6Weight r = 0 ∧ (1 : ℚ) / 1 - 2 / 2 - 3 / 3 + 6 / 6 = 0) ∧
   (∀ u : Fin 6 → ℚ, (c6TranslateSum u 0) ^ 2 ≤ 2 * c6CollisionEnergy u ∧
      c6CollisionEnergy (fun r => u (r + 1)) = c6CollisionEnergy u) ∧
   ((base12SquareOneRoots 1).card = 4 ∧ ∀ k : ℕ, 2 ≤ k → (base12SquareOneRoots k).card = 8) ∧
   (∀ a : ℕ, Nat.Coprime a 30 → (a ^ 2 % 120 = 1 ∨ a ^ 2 % 120 = 49) ∧ a ^ 4 % 120 = 1) ∧
   (∀ p : ℕ, p.Prime → let Dp : ℕ → ℤ := fun k => b_pulse_z (p ^ 3) (additiveRung p k)
      pulseLinReg Dp = 0 ∧ pulseSqIndReg Dp = 0 ∧ pulseSharedReg 2 Dp = 0 ∧ pulseCbReg 2 Dp = 1)) ∧
  ((∀ e y : ℚ, e ≤ 210354183 / 1000000000000 →
      let c : ℚ := 100022 / 100000; let lam : ℚ := c ^ 2
      |y - (lam - 1)| ≤ (lam + 1) * e → (19 : ℚ) / 1000000 < y) ∧
   (∀ e η : ℚ, 0 ≤ e → e ≤ 210354183 / 1000000000000 → η ≤ 3059303571 / 10000000000 →
      let c : ℚ := 100040 / 100000; let lam : ℚ := c ^ 2
      0 < ((lam - 1) - (lam + 1) * e) - η * ((lam - 1) + (lam + 1) * e)))

/-- Unconditional proof sealing **Kurama Tails `1–8`** (`27-M5b`). -/
theorem kurama_tails_1_to_8_sealed : KuramaTails1To8Sealed := by
  have h3c := v3_2_leg_02_singleFibre_ramanujan_multiGroupReset_bundle
  have h4a := kurama_tail7_logfree_zeroDrift_sqrt2_base12_mod120_rsc_bundle
  have h3b := saito_v4_zero_pnt_block_positivity_and_species_surplus
  have hskip := legendre_shell_skip_witnesses
  refine ⟨fun hN w => let h := kurama_pronic_joint_prime_composite_ledger hN w; ⟨h.1, h.2.1, h.2.2.2.2.2.2.2⟩,
    ⟨fourth_root_per_quotient_face_sum_qsq, fun ht hp hq => shell_fixed_cofactor_square_unique ht hp hq⟩,
    ⟨fourthRoot_sqCofactor_lt_sq, fun p hp => ⟨(hskip.1 p hp).1, (hskip.1 p hp).2.2⟩,
      ⟨hskip.2.1, hskip.2.2.2.1⟩⟩,
    fun F M E hE => mur_cubic_face_unweighted F M E hE,
    ⟨h3c.2.1, h3c.2.2.1, h3c.2.2.2.1,
      ⟨h3c.2.2.2.2.2.2.1, h3c.2.2.2.2.2.2.2.1, h3c.2.2.2.2.2.2.2.2.1,
       h3c.2.2.2.2.2.2.2.2.2.2.1, h3c.2.2.2.2.2.2.2.2.2.2.2.2⟩,
      fun t₀ p hp => (frameDivCountZ_Ico_and_fullPeriod_orthogonality t₀ hp).2,
      fun t₀ J β T hT => (clippedPhaseCount_bounds t₀ J β T hT).2⟩,
    h4a,
    ⟨fun e y he herr => (h3b.2.2.1 e y he herr).2.2,
     fun e η he0 he hη => (h3b.2.2.2 e η he0 he hη).2.2.1⟩⟩

/-- **Pillar 19 (`Run 26` / `v3.2.0`) Pure-Discrete Master Bundle (`27-M5b`):**
    unites `KuramaTails1To8Sealed` with `27-M2b` (`V32GBV13TwoClockMod3CounterexampleBundle`),
    `27-M4b` (oriented semiprime incidence, `SAITO-ERH-GUARD-03`, `D = 7` twin witness &
    `R37-GUARD-W1-03`), and `27-M5a` (`SaitoV5PureDiscreteConformanceBundle`: exact-`Q` transport,
    pure-`ℚ` `> 13/500` Goldbach density, `LMT-GUARD-12` & `GB-GUARD-FR-01`). -/
def Pillar19Run26V32MasterBundle : Prop :=
  KuramaTails1To8Sealed ∧
  V32GBV13TwoClockMod3CounterexampleBundle ∧
  (∀ {D : ℕ} {χ : ℕ → ℤ}, 3 ≤ D → CompMultSignChar D χ → χ (D - 1) = -1 →
    (∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → Nat.Coprime a D → Nat.Coprime b D →
      pureDiscretePrimeExEpstein χ (a * b) = (if χ (a * b) = 1 then (2 : ℤ) else 0) * (1 + χ a)) ∧
    ((∑ u ∈ oddUnitsFinset D, χ (u ^ 2 - 1)) = 0 ∧
      4 * ((oddUnitsFinset D).filter (fun u => χ u = -1 ∧ χ (u ^ 2 - 1) = -1)).card ≤
        (oddUnitsFinset D).card) ∧
    (χ 2 = -1 → ∀ x : ℕ, Odd x → 3 ≤ x → pureDiscretePrimeExEpstein χ (x ^ 2 - 1) = 0) ∧
    (pureDiscretePrimeExEpstein chiMod7 (1439 * 3329) = 4 ∧
      pureDiscretePrimeExEpstein chiMod7 (1151 * 3041) = 0) ∧
    (∀ n : ℕ, headClearPred (D ^ 2) n → primorialIndicator 30 n = 1 ∧ primorialIndicator 210 n = 1)) ∧
  SaitoV5PureDiscreteConformanceBundle

/-- Unconditional proof of `Pillar19Run26V32MasterBundle` (`27-M5b`). -/
theorem pillar19_run26_v32_master_bundle : Pillar19Run26V32MasterBundle :=
  ⟨kurama_tails_1_to_8_sealed,
   v3_2_gb_v13_twoclock_mod3_counterexample_bundle,
   fun hD hχ hodd => v3_2_native_erh_oriented_semiprime_and_roughFlip_bundle hD hχ hodd,
   saitoV5_pureDiscrete_conformance_master_bundle⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Pillar19Run26V32MasterBundleBridge
