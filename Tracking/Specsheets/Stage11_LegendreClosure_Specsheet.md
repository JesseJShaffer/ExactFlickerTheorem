# Stage 11 Specsheet — `LegendreClosure/` (`6` Modules: `#124`–`#128` [`v1.10.0`], `#143` [`v1.13.1`], `6/6` Pure Discrete $\mathbb{N} / \mathbb{Z} / \mathbb{Q}$)

- **Status:** **VERIFIED GREEN (`v1.13.1+`)** — all `6` pure-discrete modules (`#124`–`#128` specified below + `#143` `LegendreWaveSumAndPvenFreeWindow` [`140` lines, `4` pub thms, `4/4` clean] specified in [Stage12_SignedIntegerExtension_Specsheet.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Specsheets/Stage12_SignedIntegerExtension_Specsheet.md)) compiled clean with `0` errors, `0` warnings, and `0` transitive $\mathbb{R}/\mathbb{C}$ leaks across `1,704` Mathlib files; receipt logged at [Stage11_Build_And_Axioms.md](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/Tracking/Build_Audits/Stage11_Build_And_Axioms.md) (`defaultTargets` untouched).
- **Folder Architecture:**
  - **Pure Discrete Capstone (`6` modules, `quarantined_rc: false`):** `LegendreClosure/` (`#124`–`#128`, `#143`) — **100% pure $\mathbb{N} / \mathbb{Z} / \mathbb{Q}$, `0` $\mathbb{R}$ / $\mathbb{C}$ imports**, registered as an opt-in discrete library `LegendreClosure` in [lakefile.toml](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/lakefile.toml).
  - **Zero Complex Bridge Contamination:** Strictly `0` imports from `Topologies.Domains.RealNumbers` (`#004`), `Topologies.ComplexExtensionTopology` (`#015`), `Operations.ReciprocityRules.ComplexReciprocalRules` (`#085`), or `RiemannHypothesis.ComplexBridge.*` (`#120`–`#123`). Allowed one-way discrete imports include Stage 9 `TwinPrimes/` (`#115`, `#117`, `#118`) and Stage 10's pure-discrete core `RiemannHypothesis.SingleSourceFlickerAndGaussBurau` (`#119`).
- **Stage Role:** Clean-room formalization of the **Legendre Single-Square-Shell Closure, Universal $k$-Root Reciprocal Tower, K-orial FTDM Filter Bank, Gate-1 $W$-Phase Templates, Twin-Lane Blockage, Coordinate-Disjoint Dual Fibonacci Gears, First-Incidence Prime-Gap Reduction, Pven Free Window (`#143`), and Subset-Exact Owner-Budget Goldbach Transfer**.
- **Quarantine Summary:** `6 / 6` Discrete $\mathbb{N} / \mathbb{Z} / \mathbb{Q}$ (`quarantined_rc: false`). **`0` Main Backbone modules (`#001`–`#114`), `0` Stage 9 `TwinPrimes/` modules (`#115`–`#118`), and `0` Stage 10 `RiemannHypothesis/` modules (`#119`–`#123`) may EVER import any Stage 11 module.**
- **Toolchain Contract:** `leanprover/lean4:v4.36.0` + pinned Mathlib `v4.36.0`, `module`, explicit `public import` lines, `set_option autoImplicit false`, `@[expose] public section`, $< 900$ lines/file ($< 1{,}200$ hard cap), **`0` executable forbidden tokens or custom axioms** (`axioms` $\subseteq$ `{propext, Classical.choice, Quot.sound}`).

---

## 1. Pure-Discrete Isolation Architecture & Mathematical Guardrails (`LEG-GUARD-01`–`LEG-GUARD-07`)

```text
  STAGES 1–8 BACKBONE (#001–#114)    STAGE 9 (#115–#118)     STAGE 10 DISCRETE (#119)
  (discrete imports only; 0 ℝ/ℂ)     (4/4 discrete Twins)    (SingleSourceFlicker, 0 ℝ/ℂ)
               │                              │                         │
               └──────────────────────────────┴────────────┬────────────┘
                                                           │  (strictly ONE-WAY discrete imports;
                                                           │   0 imports from #004/#015/#085/#120–#123)
                                                           ▼
  ┌─────────────────────────────────────────────────────────────────────────────────────────────────┐
  │ STAGE 11 — LEGENDRE CLOSURE (6/6 Pure Discrete ℕ / ℤ / ℚ, quarantined_rc: false)               │
  │ Opt-in Lake lib: [[lean_lib]] name = "LegendreClosure"                                          │
  │   #124  LegendreClosure.Gate1WPhaseTemplates                                                    │
  │   #125  LegendreClosure.KorialFTDMFilterBank                                                    │
  │   #126  LegendreClosure.KRootReciprocalTower                                                    │
  │   #127  LegendreClosure.TwinLaneBlockageAndDualGears                                            │
  │   #128  LegendreClosure.LegendreSingleSquareShellCapstone                                       │
  │   #143  LegendreClosure.LegendreWaveSumAndPvenFreeWindow (full decl spec in Stage 12 Specsheet) │
  └─────────────────────────────────────────────────────────────────────────────────────────────────┘
```

| Guard ID | Falsified / Fragile Pattern Barred | Enforced Clean-Room Rule in Stage 11 |
|---|---|---|
| **`LEG-GUARD-01`** | Hardcoded empirical Python constants / fixed $W=210$ claims | All theorems universally quantified over arbitrary $W \ge 1$, prime sets $P$, gap $g$, shell $S$, order $k$, and $\rho \in \mathbb{Q}$. |
| **`LEG-GUARD-02`** | Open-interval off-by-one at $g = qW$ | `#124` proves `wOpenInteriorCount W x (q * W) + [Coprime x W] = q * φ(W)`. |
| **`LEG-GUARD-03`** | Short-cell $2X^{1/3}$ adversarial collapse | Stage 11 targets the Legendre Single Square-Shell $(S^2, (S+1)^2)$. |
| **`LEG-GUARD-04`** | Gear 1 $\cap$ Gear 2 collision at $n=2$ & multi-hit Parseval sign bug | `#125` defines `parsevalE2Q` as a manifestly non-negative sum of squares in $\mathbb{Q}$; `#127` proves global disjointness for $m \ge 3$ via the 5-line elementary Fibonacci sandwich. |
| **`LEG-GUARD-05`** | `Real.rpow` & squarefree-only GCD failure | `#126` uses pure-$\mathbb{N}$ `IsExactKRoot` and proves general `powerCorePart` + squarefree `Finset.gcd` recovery. |
| **`LEG-GUARD-06`** | `ite` opacity, legacy `survivorProductAux`, & truncated `Nat` subtraction | `coprime6Prefix` uses `natMin`; `#126` writes `B < A + 2 * P * pLast`; `#128` binds Stage 2's native `nextPrimeGapNat` / `nextPrimeNat`. |
| **`LEG-GUARD-07`** | Open-Gate mirage (`GUARD-38` / `GUARD-42`) & `[5, 8]` raw-prime partition bug | `#128` isolates Open Gate `G6` (`LegendreThreeBandMarginAbove S₀`) as a typed `Prop` (`0` custom axioms) and replaces raw `oddPrimesInRough` with universal subset-exact `primesOnSubset T` + `subset_bp2_card_eq_sum_owner_fibers` + `goldbach_pair_of_reflected_shell_owner_budget_lt`. |

---

## 2. Declaration-Level Module Specifications (`#124`–`#128`)

---

## `#124` — `LegendreClosure.Gate1WPhaseTemplates`
- **Live Module:** [Gate1WPhaseTemplates.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/Gate1WPhaseTemplates.lean) (`894` lines, `20` public theorems)
- **Quarantine Status:** `Pure Discrete ℕ / ℤ / ℚ (quarantined_rc: false; 0 ℝ/ℂ imports; opt-in lib LegendreClosure)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.NaturalNumbers
  public import Topologies.ModularTopologies
  public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  public import FlickerWaveform.NumberLine_ObstructionDensity_Bisection
  public import Operations.OMC.QuotientWaveShearCRT
  public import Mathlib.Data.Rat.Defs
  public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LegendreClosure.Gate1WPhaseTemplates

  @[expose] public section
  ```
- **Exported Definitions & Theorems (`20` public theorems):**
  ```lean
  def natMin (a b : ℕ) : ℕ := a - (a - b)
  def unitCarrier (W : ℕ) : Finset ℕ
  def wOpenInteriorCount (W x g : ℕ) : ℕ
  def wAdmissiblePhases (W g : ℕ) : Finset ℕ
  def gate1SingularSeriesQ (g : ℕ) (P : Finset ℕ) : ℚ
  def gate1TwinConstantQ (P : Finset ℕ) : ℚ
  def gate1DesyncFactorQ (g : ℕ) (P : Finset ℕ) : ℚ
  def u30Inv (u : ℕ) : ℕ
  def u30CofactorRail (ud u : ℕ) : ℕ
  def u30Carry (ud u : ℕ) : ℕ
  def u30ZeroFiberPhase (td ud u : ℕ) : ℕ
  def InFollowingWave (A lo : ℕ) : Prop := A ≤ lo

  -- Exported theorems (20):
  -- following_wave_quotient_pos, wOpenInteriorCount_shift_periodic,
  -- wOpenInteriorCount_full_period_pos_rem, wOpenInteriorCount_exact_multiple,
  -- wOpenInteriorCount_sum_all_residues, wOpenInteriorCount_sum_unit_lanes_eq_cum_admissible,
  -- wAdmissiblePhases_mirror_involution, wAdmissiblePhases_card_prime,
  -- wAdmissiblePhases_card_coprime_mul, wAdmissiblePhases_card_squarefree_prod,
  -- gate1SingularSeriesQ_eq_crt_density, gate1SingularSeriesQ_disjoint_union,
  -- gate1SingularSeriesQ_twin_desync_factorization, gate1SingularSeriesQ_insert_monotone,
  -- u30_zero_fiber_exact_cofactor, u30_zero_fiber_mirror_identity,
  -- rat_pow_supporting_line, rat_pow_discrete_jensen_phase_sum,
  -- rat_pow_phase_sum_sandwich, rat_binomial_vs_inverse_bound
  ```

---

## `#125` — `LegendreClosure.KorialFTDMFilterBank`
- **Live Module:** [KorialFTDMFilterBank.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/KorialFTDMFilterBank.lean) (`458` lines, `15` public theorems)
- **Quarantine Status:** `Pure Discrete ℕ / ℤ / ℚ (quarantined_rc: false; 0 ℝ/ℂ imports; opt-in lib LegendreClosure)`
- **Exact Module Header:**
  ```lean
  module

  public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
  public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
  public import LegendreClosure.Gate1WPhaseTemplates

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LegendreClosure.KorialFTDMFilterBank

  @[expose] public section
  ```
- **Exported Definitions & Theorems (`15` public theorems):**
  ```lean
  def korial (a L : ℕ) : ℕ
  def korialTwinCenter (W : ℕ) : ℕ
  abbrev wOrthZ (q n : ℕ) : ℤ :=
    FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor.wOrth q n 0
  def channelHitCount (R : Finset ℕ) (q : ℕ) : ℕ
  def parsevalE2Q (R Q : Finset ℕ) : ℚ

  theorem wOrthZ_eq_ite_dvd (q n : ℕ) :
    wOrthZ q n = if q ∣ n then (q : ℤ) - 1 else -1

  theorem korial_twin_corridor_composite {W k R : ℕ} (hW : 6 ≤ W) (_hk : 1 ≤ k) (hR_pos : 1 ≤ R)
      (hR : ∀ p : ℕ, Nat.Prime p → p ∣ korialTwinCenter W → p ∣ R) (u : ℤ)
      (hpos : (0 : ℤ) < ((k * R + W : ℕ) : ℤ) + u)
      (hu : u.natAbs ≤ 1 ∨ 1 < Nat.gcd u.natAbs W) :
      1 < Nat.gcd (((k * R + W : ℕ) : ℤ) + u).toNat R

  theorem korial_twin_corridor_composite_of_natAbs_le {W k R : ℕ} (hW : 6 ≤ W) (hk : 1 ≤ k) (hR_pos : 1 ≤ R)
      (hR : ∀ p : ℕ, Nat.Prime p → p ∣ korialTwinCenter W → p ∣ R) (u : ℤ)
      (hu_le : u.natAbs ≤ R) (hu : u.natAbs ≤ 1 ∨ 1 < Nat.gcd u.natAbs W) :
      1 < Nat.gcd (((k * R + W : ℕ) : ℤ) + u).toNat R

  -- Exported theorems (15):
  -- factorial_dvd_korial, korial_captures_window_primes,
  -- korial_half_factorial_captures_all_primes, korial_twin_corridor_composite,
  -- korial_twin_corridor_composite_of_natAbs_le,
  -- korial_spectral_partition, wOrthZ_eq_ite_dvd, wOrthZ_dc_locked_on_korial_frames,
  -- wOrthZ_ac_zero_mean_on_uncaptured, wOrthZ_pairwise_orthogonal_full_frame,
  -- parsevalE2Q_nonneg, parsevalE2Q_expand, parsevalE2Q_short_cell,
  -- parsevalE2Q_filter_bank_additive, korial_lighthouse_dipole_coupling
  ```

---

## `#126` — `LegendreClosure.KRootReciprocalTower`
- **Live Module:** [KRootReciprocalTower.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/KRootReciprocalTower.lean) (`884` lines, `18` public theorems)
- **Quarantine Status:** `Pure Discrete ℕ / ℤ (quarantined_rc: false; 0 ℝ/ℂ imports; opt-in lib LegendreClosure)`
- **Exact Module Header:**
  ```lean
  module

  public import Topologies.Domains.NaturalNumbers
  public import Topologies.Domains.PvenDomains
  public import Topologies.Domains.ExactExponentDomains_PrimeEx
  public import Topologies.GeometricTopologies
  public import ExactSpecies.RSC_canonicalDefinitions
  public import LimitsAndBounds.CompositeKnowledgeRules
  public import LimitsAndBounds.LPFownershipRules
  public import LimitsAndBounds.GPFownershipRules
  public import Operations.ReciprocityRules.ReciprocityRules
  public import Operations.ReciprocityRules.ReciprocalRules
  public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LegendreClosure.KRootReciprocalTower

  @[expose] public section
  ```
- **Exported Definitions & Theorems (`18` public theorems):**
  ```lean
  def IsExactKRoot (k N z : ℕ) : Prop := z ^ k ≤ N ∧ N < (z + 1) ^ k
  def peelCofactor : ℕ → ℕ → ℕ
  def peelPrime (N i : ℕ) : ℕ
  def peelPrimeList (N m : ℕ) : List ℕ
  def peelPrefixProd (N m : ℕ) : ℕ
  def IsKLike (k N : ℕ) : Prop
  def dualReciprocal (N j : ℕ) : ℕ
  def dualReciprocalList (N k : ℕ) : List ℕ
  def natRadical (N : ℕ) : ℕ
  def powerCorePart (N : ℕ) : ℕ
  def subsetPrimeProd (N : ℕ) (I : Finset ℕ) : ℕ
  def subsetReciprocal (N : ℕ) (I : Finset ℕ) : ℕ
  def SingleKPowerShell (k M A B : ℕ) : Prop
  noncomputable def zRoughSlice (z A B : ℕ) : Finset ℕ
  def bandPrimeMultCount (lo hi n : ℕ) : ℕ
  structure RLikeFiberMember (A B P pLast : ℕ)

  -- Exported theorems (18):
  -- isExactKRoot_unique, peelCofactor_step_exact, peelCofactor_bigOmega_sub,
  -- peelPrime_monotone, kRoot_peel_step_bounds, peelTower_terminal_top_prime_and_le_kRoot,
  -- dualReciprocal_order_and_kMinusOneLike, dualReciprocal_prod_eq_pow,
  -- distinctSupport_dualReciprocal_gcd, subsetReciprocal_involution_and_sphenic_triangle,
  -- post_kRoot_omega_lt, singleKPowerShell_no_kth_powers,
  -- singleKPowerShell_band_hit_cap_and_top_prime, shortCellFiber_pMid_injective_and_pTop_antitone,
  -- legendre_bp_r_prefix_exceeds_half_width, legendre_universal_bp_r_cascade_injective_and_antitone,
  -- kRoot_peel_liouville_flip, kRoot_quotient_scale_parity_separation
  ```

---

## `#127` — `LegendreClosure.TwinLaneBlockageAndDualGears`
- **Live Module:** [TwinLaneBlockageAndDualGears.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/TwinLaneBlockageAndDualGears.lean) (`581` lines, `13` public theorems)
- **Quarantine Status:** `Pure Discrete ℕ (quarantined_rc: false; 0 ℝ/ℂ imports; opt-in lib LegendreClosure)`
- **Exact Module Header:**
  ```lean
  module

  public import ExactSpecies.FourRailPrimeSpecies
  public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
  public import FlickerWaveform.Evolution.LucasLimiters
  public import FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  public import TwinPrimes.TwinWaveFunctions
  public import TwinPrimes.TwinMod24ParityExclusion
  public import LegendreClosure.Gate1WPhaseTemplates

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LegendreClosure.TwinLaneBlockageAndDualGears

  @[expose] public section
  ```
- **Exported Definitions & Theorems (`13` public theorems):**
  ```lean
  def coprime6Prefix (n : ℕ) : ℕ
  def blockedMod6Lanes (p₁ p₂ : ℕ) : ℕ
  def fibPair : ℕ → ℕ × ℕ
  def fib (n : ℕ) : ℕ
  def lucas : ℕ → ℕ
  def gear1Tooth (p₀ Δ n : ℕ) : ℕ
  def gear2Tooth (p₀ Δ n : ℕ) : ℕ
  def sqStep (x t W : ℕ) : ℕ
  def pn1SqStep (x t q W : ℕ) : ℕ

  -- Exported theorems (13):
  -- twin_pair_distinct_owner, coprime6Prefix_step, blockedMod6Lanes_eq_wOpenInteriorCount_6,
  -- blockedMod6Lanes_exact_by_mod6, four_rail_prime_species_gap_blockage,
  -- dual_timing_interleaving_and_pocket_widths, fib_sq_strict_sandwich_and_dual_gear_disjoint,
  -- gear2_step1_step2_step4_identities, gear2_lucas_pair_coprime,
  -- gear1_and_composite_safe_gear2_4step_escape, gear1_gear2_pseudosquare_shell_interlock,
  -- dual_gear_catalan_mod4_sync_and_coset_invariance, sqStep_dual_lock_and_pn1SqStep_cofactor_shear
  ```

---

## `#128` — `LegendreClosure.LegendreSingleSquareShellCapstone`
- **Live Module:** [LegendreSingleSquareShellCapstone.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LegendreClosure/LegendreSingleSquareShellCapstone.lean) (`779` lines, `19` public theorems)
- **Quarantine Status:** `Pure Discrete ℕ / ℤ / ℚ (quarantined_rc: false; 0 ℝ/ℂ imports; opt-in lib LegendreClosure)`
- **Exact Module Header:**
  ```lean
  module

  public import PrimePulseGenerator.PrimePulseGeneratorSource
  public import PrimePulseGenerator.FTDMPrimeSourceGenerator
  public import LimitsAndBounds.LocalModularRestrictions
  public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGap
  public import LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity
  public import LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator
  public import LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate
  public import Operations.OvercomingSelbergParity
  public import TwinPrimes.TwinSegmentRelayAndBisection
  public import LegendreClosure.Gate1WPhaseTemplates
  public import LegendreClosure.KorialFTDMFilterBank
  public import LegendreClosure.KRootReciprocalTower
  public import LegendreClosure.TwinLaneBlockageAndDualGears

  set_option autoImplicit false

  namespace ExactFlickerTheorem.LegendreClosure.LegendreSingleSquareShellCapstone

  @[expose] public section
  ```
- **Exported Definitions, Subset-Exact Drop-In Interface, Open Gate `G6` & Theorems (`19` public theorems):**
  ```lean
  instance decRoughFree (z₃ n : ℕ) : Decidable (∀ p, Nat.Prime p → p ≤ z₃ → ¬ (p ∣ n))
  def LegendreConjectureTarget : Prop
  def FirstIncidenceFloor (g L : ℕ) : Prop
  abbrev SingleSquareShell (S A B : ℕ) : Prop := SingleKPowerShell 2 S A B
  def bp1RoughSurvivors (W_s z₃ A B : ℕ) : Finset ℕ
  def bp2Primes (z₃ S : ℕ) : Finset ℕ
  def primesOnSubset (T : Finset ℕ) : Finset ℕ
  def bp2ClosedOnSubset (T : Finset ℕ) (z₃ S : ℕ) : Finset ℕ
  def bp2OwnerFiberOnSubset (T : Finset ℕ) (q : ℕ) : Finset ℕ
  def bp2ClosedSlots (W_s z₃ S A B : ℕ) : Finset ℕ
  def survivingPrimesInBP1 (W_s z₃ A B : ℕ) : Finset ℕ
  def goldbachReflectedShellSubset (W_s z₃ A B E : ℕ) : Finset ℕ
  structure ThreeBandCapacityCert (W_s z₃ S A B : ℕ) -- hCube is subordinate internal two-band LPF split inside ≤ ⌊√B⌋
  def LegendreThreeBandMarginAbove (S₀ : ℕ) : Prop

  theorem gate1_inactive_above_sqrt {B n : ℕ} (hn2 : 2 ≤ n) (hnB : n ≤ B)
      (hfree : ∀ q : ℕ, Nat.Prime q → q ≤ Nat.sqrt B → q < n → ¬ (q ∣ n)) : Nat.Prime n

  theorem subset_single_square_shell_exact_partition {W_s z₃ S A B : ℕ} {T : Finset ℕ}
      (hshell : SingleSquareShell S A B) (hT : T ⊆ bp1RoughSurvivors W_s z₃ A B) :
      T.card = (primesOnSubset T).card + (bp2ClosedOnSubset T z₃ S).card

  theorem single_square_shell_exact_partition {W_s z₃ S A B : ℕ}
      (hshell : SingleSquareShell S A B) :
      (bp1RoughSurvivors W_s z₃ A B).card =
        (survivingPrimesInBP1 W_s z₃ A B).card + (bp2ClosedSlots W_s z₃ S A B).card

  theorem prime_exists_of_squareCutoff_capacity {W_s z₃ S A B : ℕ}
      (hshell : SingleSquareShell S A B)
      (hCap : (bp2ClosedSlots W_s z₃ S A B).card < (bp1RoughSurvivors W_s z₃ A B).card) :
      ∃ r ∈ Finset.Icc A B, Nat.Prime r

  -- Exported theorems (19):
  -- gate1_minFac_sq_le_of_composite, gate1_inactive_above_sqrt,
  -- gate1_saddle_above_exact_two_hits, gate1_saddle_below_at_least_four_hits,
  -- subset_bp2_zero_self_overlap_and_exact_owner_witness,
  -- subset_single_square_shell_exact_partition, single_square_shell_exact_partition,
  -- subset_bp2_card_eq_sum_owner_fibers, prime_in_subset_of_owner_budget_lt,
  -- goldbach_pair_of_reflected_shell_owner_budget_lt,
  -- parsevalE2Q_short_cell_jammed_lower_bound, prime_exists_of_squareCutoff_capacity,
  -- prime_exists_of_threeBandCapacityCert, legendre_finite_prefix_verified,
  -- legendre_conjecture_of_threeBandMargin, nextPrime_gap_le_four_sqrt_add_two_of_legendre,
  -- firstIncidenceFloor_of_gap_bound, firstIncidenceFloor_of_legendre,
  -- nextPrime_gate1_active_owner_and_kLike_floor
  ```
