module

public import ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
public import FlickerWaveform.Evolution.PseudoLucasLimiters
public import FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec isqrtExec_spec)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec mem_primeDivisorSupport_iff eDepthExec_spec eDepthExec_mul)
open ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology
  (SignedGridCoord toSignedGridCoord ofSignedGridCoord ofSignedGridCoord_toSignedGridCoord)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset dehydrateNat)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.RehydratingPrimeEx
  (rehydrateR rehydrateS rehydrateC rehydrateValue rehydrateValue_dehydrateNat_eq
   rehydrateR_C_squarefree_and_coprime)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
  (toSquareAbsorberPair fromSquareAbsorberPair squareAbsorber_global_and_gcd_recovery)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (indexedRSC5Of)
open ExactFlickerTheorem.ExactSpecies.PseudoRSC_canonicalDefinitions
  (pseudoRankModelA pseudoRankModelB pseudoRankModelA_eq_sum_ceil_half)
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions (pseudoSpeciesOf)
open ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions
  (fibExec fibSquareGearStep fibCubeGearStep fibSquareGearStep_and_cubeGearStep_iter
   fibExec_cassini_int fibExec_pos_of_pos)
open ExactFlickerTheorem.FlickerWaveform.Evolution.PseudoLucasLimiters
  (pseudoSquareIntervalCap purePowerSpacingCap chain2PseudoSquare_card_le_pseudoSquareIntervalCap
   f32_odd_prime_power_spacing_cap)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  (listQuadraticEnergy localBurauEnergyDelta coalesceAt localCoalesceEnergyGain
   burau_energy_crossing_coalescence_and_derivative_bridge)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge
  (stepTDMBurauState_waveShear_transport)

/-!
# Module `#156` — `FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge`

Stage 5 pure discrete (`ℕ / ℤ`, `0 ℝ/ℂ`, `0 Classical`) canonical unification of:
1. Reversible `n = D * T^2` Newtonian square-absorber decomposition (`PA + CombK + NewtonN`),
   lossless `(R, S, C) ↔ (D, T)` GCD recovery via `#024`/`#026`, and exact `p^2`-step laws;
2. Offset Shadow Bomb (`5UP_Offset_Shadow_Bomb_v10`): quadratic root-track `f(j) = D*(W*j + r)^2`
   exact `Δ³f = 0` law, reflected square-gear phase transport on full signed wave coordinates, and
   clipped square-root window bounds;
3. Fibonacci Gears × Timing Burau Energy unification (`fibExec` Cassini & `3×3`/`4×4` gears paired
   with `#047` `PS_SQ`/power spacing caps on `[F_{n+3}, F_{n+4}]` and `#049` Burau coalescence energy).
-/

-- ============================================================================
-- SECTION 1: CANONICAL `D * T^2` NEWTONIAN SPECIES & `PA + CombK + NewtonN`
-- ============================================================================

/-- Canonical squarefree Newtonian kernel `D(n) = R(n) * C(n)`. -/
def sqFreeKernelNat (n : ℕ) : ℕ :=
  let d := dehydrateNat n
  (toSquareAbsorberPair (rehydrateR d) (rehydrateS d) (rehydrateC d)).1

/-- Canonical square-amplitude root `T(n) = S(n) * C(n)`. -/
def sqRootAmpNat (n : ℕ) : ℕ :=
  let d := dehydrateNat n
  (toSquareAbsorberPair (rehydrateR d) (rehydrateS d) (rehydrateC d)).2

/-- Exclusive 3-way Newtonian composite partition `PA` (prime), `CombK` (squarefree composite),
    and `NewtonN` (powered composite `T ≥ 2`). -/
inductive NewtonChannel3 where
  | PA      : NewtonChannel3
  | CombK   : NewtonChannel3
  | NewtonN : NewtonChannel3
  deriving DecidableEq, Repr

/-- Constructive 3-way classifier `PA + CombK + NewtonN` via native `sqRootAmpNat` and `PvenDomains`. -/
def classifyNewtonChannel3 (n : ℕ) : NewtonChannel3 :=
  if 2 ≤ sqRootAmpNat n then .NewtonN
  else if Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅ then .PA
  else .CombK

private theorem rehydrate_pos_of_ge_one {n : ℕ} (hn : 1 ≤ n) :
    let d := dehydrateNat n
    1 ≤ rehydrateR d ∧ 1 ≤ rehydrateS d ∧ 1 ≤ rehydrateC d := by
  have hval := rehydrateValue_dehydrateNat_eq hn
  unfold rehydrateValue at hval
  have hne : rehydrateR (dehydrateNat n) * rehydrateS (dehydrateNat n) ^ 2 *
      rehydrateC (dehydrateNat n) ^ 3 ≠ 0 := by linarith
  refine ⟨Nat.pos_of_ne_zero (fun h => hne (by simp [h])),
    Nat.pos_of_ne_zero (fun h => hne (by simp [h])),
    Nat.pos_of_ne_zero (fun h => hne (by simp [h]))⟩

/-- **Canonical `D * T^2 = n` Decomposition & Lossless `(R, S, C)` Recovery (`#024` + `#026`):** -/
theorem canonical_newton_DT2_and_recovery {n : ℕ} (hn : 1 ≤ n) :
    let d := dehydrateNat n
    sqFreeKernelNat n * (sqRootAmpNat n) ^ 2 = n ∧
    Squarefree (sqFreeKernelNat n) ∧
    fromSquareAbsorberPair (sqFreeKernelNat n) (sqRootAmpNat n) =
      (rehydrateR d, rehydrateS d, rehydrateC d) := by
  dsimp only [sqFreeKernelNat, sqRootAmpNat]
  obtain ⟨hR1, hS1, hC1⟩ := rehydrate_pos_of_ge_one hn
  obtain ⟨hR_sqf, hC_sqf, hR_cop⟩ := rehydrateR_C_squarefree_and_coprime hn
  have hrec := squareAbsorber_global_and_gcd_recovery hR1 hS1 hC1 hR_sqf hC_sqf hR_cop
  have hval := rehydrateValue_dehydrateNat_eq hn
  unfold rehydrateValue at hval
  exact ⟨hrec.1.trans hval, hrec.2.2.1, hrec.2.2.2.2⟩

private theorem sqRootAmpNat_eq_one_iff_squarefree {n : ℕ} (hn : 1 ≤ n) :
    sqRootAmpNat n = 1 ↔ Squarefree n := by
  obtain ⟨hDT2, hD_sqf, _⟩ := canonical_newton_DT2_and_recovery hn
  have hT_pos : 1 ≤ sqRootAmpNat n := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, pow_two, mul_zero, mul_zero] at hDT2
    linarith
  constructor
  · intro hT1
    rw [hT1, one_pow, mul_one] at hDT2
    exact hDT2 ▸ hD_sqf
  · intro hnsq
    by_contra hne1
    have hT2 : 2 ≤ sqRootAmpNat n := lt_of_le_of_ne hT_pos (Ne.symm hne1)
    set q := (sqRootAmpNat n).minFac
    have hq : Nat.Prime q := Nat.minFac_prime (by linarith)
    have hq2_dvd : q * q ∣ n := by
      rw [← hDT2, pow_two]
      exact dvd_mul_of_dvd_right (mul_dvd_mul (Nat.minFac_dvd _) (Nat.minFac_dvd _)) _
    exact hq.ne_one (Nat.isUnit_iff.mp (hnsq q hq2_dvd))

/-- **Exact `PA + CombK + NewtonN = 1` Partition & Multiplicative `NewtonN` Absorption:** -/
theorem newton_PA_K_N_exact_partition {n : ℕ} (hn : 2 ≤ n) :
    (classifyNewtonChannel3 n = .PA ↔ Nat.Prime n) ∧
    (classifyNewtonChannel3 n = .CombK ↔ ¬ Nat.Prime n ∧ Squarefree n) ∧
    (classifyNewtonChannel3 n = .NewtonN ↔ ¬ Squarefree n) ∧
    (classifyNewtonChannel3 n = .NewtonN → ∀ m : ℕ, 1 ≤ m →
      classifyNewtonChannel3 (n * m) = .NewtonN) := by
  have hn1 : 1 ≤ n := by linarith
  have hT_pos : 1 ≤ sqRootAmpNat n := by
    obtain ⟨hDT2, _, _⟩ := canonical_newton_DT2_and_recovery hn1
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, pow_two, mul_zero, mul_zero] at hDT2
    linarith
  have hT2_iff : 2 ≤ sqRootAmpNat n ↔ ¬ Squarefree n := by
    have h1 := sqRootAmpNat_eq_one_iff_squarefree hn1
    exact ⟨fun h2 hsq => by linarith [h1.mpr hsq],
      fun hnsq => lt_of_le_of_ne hT_pos (fun h => hnsq (h1.mp h.symm))⟩
  have hdet : (Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅) = true ↔ Nat.Prime n := by
    rw [beq_iff_eq]
    exact (Topologies.Domains.PvenDomains.c04_prime_iff_unit_terminal hn).1.symm
  unfold classifyNewtonChannel3
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hpa
      split_ifs at hpa with h2 hpr
      exact hdet.mp hpr
    · intro hpr
      have hnot2 : ¬ 2 ≤ sqRootAmpNat n := fun h => (hT2_iff.mp h) hpr.squarefree
      rw [ite_eq_right hnot2, ite_eq_left (hdet.mpr hpr)]
  · constructor
    · intro hk
      split_ifs at hk with h2 hpr
      exact ⟨fun hp => by simp [hdet.mpr hp] at hpr,
        (sqRootAmpNat_eq_one_iff_squarefree hn1).mp
          (le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge h2)) hT_pos)⟩
    · rintro ⟨hnp, hsqf⟩
      have hnot2 : ¬ 2 ≤ sqRootAmpNat n := fun h => (hT2_iff.mp h) hsqf
      have hnotp : (Topologies.Domains.PvenDomains.detectionZeroSupport n == ∅) ≠ true :=
        fun h => hnp (hdet.mp h)
      rw [ite_eq_right hnot2, ite_eq_right hnotp]
  · rw [← hT2_iff]
    exact ⟨fun hN => by split_ifs at hN with h2; exact h2, fun h2 => by rw [ite_eq_left h2]⟩
  · intro hN m hm
    have hnsq : ¬ Squarefree n :=
      hT2_iff.mp (by split_ifs at hN with h2; exact h2)
    have hnm_nsq : ¬ Squarefree (n * m) := fun hsq => hnsq (hsq.squarefree_of_dvd (dvd_mul_right n m))
    have hm1 : 1 ≤ n * m := Nat.mul_pos hn1 hm
    have hnm_T2 : 2 ≤ sqRootAmpNat (n * m) := by
      have h1 := sqRootAmpNat_eq_one_iff_squarefree hm1
      have hpos : 1 ≤ sqRootAmpNat (n * m) := by
        obtain ⟨hDT2, _, _⟩ := canonical_newton_DT2_and_recovery hm1
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_two, mul_zero, mul_zero] at hDT2; linarith
      exact lt_of_le_of_ne hpos (fun h => hnm_nsq (h1.mp h.symm))
    rw [ite_eq_left hnm_T2]

private theorem dt2_uniqueness {D1 D2 T1 T2 : ℕ}
    (hT1 : 1 ≤ T1) (_hT2 : 1 ≤ T2) (hsq1 : Squarefree D1) (hsq2 : Squarefree D2)
    (heq : D1 * T1 ^ 2 = D2 * T2 ^ 2) :
    D1 = D2 ∧ T1 = T2 := by
  set g := Nat.gcd T1 T2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left T2 hT1
  set u1 := T1 / g
  set u2 := T2 / g
  have hT1_eq : T1 = u1 * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left T1 T2)).symm
  have hT2_eq : T2 = u2 * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right T1 T2)).symm
  have hcop : Nat.Coprime u1 u2 := Nat.coprime_div_gcd_div_gcd hg_pos
  have hgg_pos : 0 < g ^ 2 := pow_pos hg_pos 2
  have h_red : D1 * u1 ^ 2 = D2 * u2 ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right hgg_pos
    calc (D1 * u1 ^ 2) * g ^ 2 = D1 * (u1 * g) ^ 2 := by ring
      _ = D1 * T1 ^ 2 := by rw [← hT1_eq]
      _ = D2 * T2 ^ 2 := heq
      _ = D2 * (u2 * g) ^ 2 := by rw [← hT2_eq]
      _ = (D2 * u2 ^ 2) * g ^ 2 := by ring
  have hcop_sq : Nat.Coprime (u1 ^ 2) (u2 ^ 2) := (hcop.pow_left 2).pow_right 2
  have hu1_dvd : u1 ^ 2 ∣ D2 := hcop_sq.dvd_of_dvd_mul_right ⟨D1, by linarith [h_red]⟩
  have hu2_dvd : u2 ^ 2 ∣ D1 := hcop_sq.symm.dvd_of_dvd_mul_right ⟨D2, by linarith [h_red]⟩
  have hu1_unit : IsUnit u1 := hsq2 u1 (by simpa [sq] using hu1_dvd)
  have hu2_unit : IsUnit u2 := hsq1 u2 (by simpa [sq] using hu2_dvd)
  have hu1_eq : u1 = 1 := Nat.isUnit_iff.mp hu1_unit
  have hu2_eq : u2 = 1 := Nat.isUnit_iff.mp hu2_unit
  have hT_eq : T1 = T2 := by rw [hT1_eq, hT2_eq, hu1_eq, hu2_eq]
  have hD_eq : D1 = D2 := by
    rw [hu1_eq, hu2_eq, one_pow, mul_one, mul_one] at h_red
    exact h_red
  exact ⟨hD_eq, hT_eq⟩

private theorem eDepthExec_prime_self_and_other {q p : ℕ} (hq : Nat.Prime q) (hp : Nat.Prime p) :
    eDepthExec q q = 1 ∧ (p ≠ q → eDepthExec q p = 0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hd, hnot⟩ := eDepthExec_spec hq.pos hq.two_le
    apply le_antisymm
    · by_contra hgt
      have h2 : 2 ≤ eDepthExec q q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hsq : q * q ∣ q := by simpa [sq] using dvd_trans (pow_dvd_pow q h2) hd
      have hle := Nat.le_of_dvd hq.pos hsq
      have h2q := Nat.mul_le_mul_right q hq.two_le
      linarith [hq.pos]
    · by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot
      exact hnot (dvd_refl q)
  · intro hne
    obtain ⟨hd, _⟩ := eDepthExec_spec hq.pos hp.two_le
    by_contra hpos
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (dvd_trans (dvd_pow_self p hpos) hd))

private theorem ceil_half_add_two (e : ℕ) :
    (e + 2 + 1) / 2 = (e + 1) / 2 + 1 := by
  have hrew : e + 2 + 1 = (e + 1) + 1 * 2 := by ring
  rw [hrew, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]

/-- **`p^2`-Multiplication Newton Gear Step:**
    Multiplying `n ≥ 1` by `p^2` (`Nat.Prime p`) preserves `sqFreeKernelNat`, scales `sqRootAmpNat`
    by `* p`, and increments `pseudoRankModelA` by `+1`. -/
theorem newton_square_gear_step {n p : ℕ} (hn : 1 ≤ n) (hp : Nat.Prime p) :
    sqFreeKernelNat (n * (p * p)) = sqFreeKernelNat n ∧
    sqRootAmpNat (n * (p * p)) = sqRootAmpNat n * p ∧
    pseudoRankModelA (indexedRSC5Of (n * (p * p))) =
      pseudoRankModelA (indexedRSC5Of n) + 1 := by
  have hnpp : 1 ≤ n * (p * p) := Nat.mul_pos hn (Nat.mul_pos hp.pos hp.pos)
  obtain ⟨hDT2, hD_sqf, _⟩ := canonical_newton_DT2_and_recovery hn
  obtain ⟨hDT2', hD'_sqf, _⟩ := canonical_newton_DT2_and_recovery hnpp
  have hT_pos : 1 ≤ sqRootAmpNat n := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_two, mul_zero, mul_zero] at hDT2; linarith
  have hT'_pos : 1 ≤ sqRootAmpNat (n * (p * p)) := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, pow_two, mul_zero, mul_zero] at hDT2'; linarith
  have h_eq : sqFreeKernelNat (n * (p * p)) * (sqRootAmpNat (n * (p * p))) ^ 2 =
      sqFreeKernelNat n * (sqRootAmpNat n * p) ^ 2 := by
    calc sqFreeKernelNat (n * (p * p)) * (sqRootAmpNat (n * (p * p))) ^ 2
        = n * (p * p) := hDT2'
      _ = (sqFreeKernelNat n * (sqRootAmpNat n) ^ 2) * (p * p) := by rw [hDT2]
      _ = sqFreeKernelNat n * (sqRootAmpNat n * p) ^ 2 := by ring
  obtain ⟨hD_eq, hT_eq⟩ := dt2_uniqueness hT'_pos (Nat.mul_pos hT_pos hp.pos) hD'_sqf hD_sqf h_eq
  refine ⟨hD_eq, hT_eq, ?_⟩
  rw [pseudoRankModelA_eq_sum_ceil_half hnpp, pseudoRankModelA_eq_sum_ceil_half hn]
  have hsupp_eq : primeSupportFinset (n * (p * p)) = insert p (primeSupportFinset n) := by
    ext q
    unfold primeSupportFinset
    rw [mem_primeDivisorSupport_iff hnpp, Finset.mem_insert, mem_primeDivisorSupport_iff hn]
    constructor
    · rintro ⟨hq, hdvd⟩
      rcases hq.dvd_mul.mp hdvd with hqn | hqpp
      · exact Or.inr ⟨hq, hqn⟩
      · rcases hq.dvd_mul.mp hqpp with hqp | hqp <;>
          exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
    · rintro (rfl | ⟨hq, hqn⟩)
      · exact ⟨hp, dvd_mul_of_dvd_right (dvd_mul_left q q) n⟩
      · exact ⟨hq, dvd_mul_of_dvd_left hqn (p * p)⟩
  have he_self : eDepthExec (n * (p * p)) p = eDepthExec n p + 2 := by
    rw [eDepthExec_mul hn (Nat.mul_pos hp.pos hp.pos) hp,
      eDepthExec_mul hp.pos hp.pos hp, (eDepthExec_prime_self_and_other hp hp).1]
  have he_other : ∀ q ∈ primeSupportFinset n, q ≠ p →
      eDepthExec (n * (p * p)) q = eDepthExec n q := by
    intro q hq hne
    have hq_pr := ((mem_primeDivisorSupport_iff hn).mp hq).1
    rw [eDepthExec_mul hn (Nat.mul_pos hp.pos hp.pos) hq_pr,
      eDepthExec_mul hp.pos hp.pos hq_pr, (eDepthExec_prime_self_and_other hp hq_pr).2 hne,
      add_zero, add_zero]
  rw [hsupp_eq]
  by_cases hp_in : p ∈ primeSupportFinset n
  · rw [Finset.insert_eq_of_mem hp_in]
    have hins : insert p ((primeSupportFinset n).erase p) = primeSupportFinset n :=
      Finset.insert_erase hp_in
    have hnot : p ∉ (primeSupportFinset n).erase p := Finset.notMem_erase p _
    conv_lhs => rw [← hins, Finset.sum_insert hnot]
    conv_rhs => rw [← hins, Finset.sum_insert hnot]
    have hcongr :
        (∑ q ∈ (primeSupportFinset n).erase p, (eDepthExec (n * (p * p)) q + 1) / 2) =
          ∑ q ∈ (primeSupportFinset n).erase p, (eDepthExec n q + 1) / 2 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨hne, hqn⟩ := Finset.mem_erase.mp hq
      rw [he_other q hqn hne]
    rw [he_self, ceil_half_add_two, hcongr]
    ring
  · have he0 : eDepthExec n p = 0 := by
      obtain ⟨hd, _⟩ := eDepthExec_spec hn hp.two_le
      by_contra hpos
      exact hp_in ((mem_primeDivisorSupport_iff hn).mpr ⟨hp, dvd_trans (dvd_pow_self p hpos) hd⟩)
    rw [Finset.sum_insert hp_in, he_self, he0, ceil_half_add_two]
    have hcongr :
        (∑ q ∈ primeSupportFinset n, (eDepthExec (n * (p * p)) q + 1) / 2) =
          ∑ q ∈ primeSupportFinset n, (eDepthExec n q + 1) / 2 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hne : q ≠ p := fun h => hp_in (h ▸ hq)
      rw [he_other q hq hne]
    rw [hcongr]
    norm_num
    ring

-- ============================================================================
-- SECTION 2: OFFSET SHADOW BOMB QUADRATIC & PHASE-TRANSPORT LAWS (`v10`)
-- ============================================================================

/-- Root-track quadratic Shadow Bomb polynomial `f(j) = D * (W * j + r)^2`. -/
def shadowBombQuad (D W r j : ℤ) : ℤ :=
  D * (W * j + r) ^ 2

/-- Discrete unit forward difference operator `Δ¹ f(j) = f(j + 1) - f(j)`. -/
def fwdDiff1 (f : ℤ → ℤ) (j : ℤ) : ℤ :=
  f (j + 1) - f j

/-- **Offset Shadow Bomb Exact Cubic Annihilation (`5UP_Offset_Shadow_Bomb_v10` §2):**
    `Δ¹(D(Wj+r)²) = 2DW(Wj+r) + DW²`, `Δ² = 2DW²`, and `Δ³ = 0`. -/
theorem shadowBombQuad_finite_differences (D W r j : ℤ) :
    let f := shadowBombQuad D W r
    fwdDiff1 f j = 2 * D * W * (W * j + r) + D * W ^ 2 ∧
    fwdDiff1 (fwdDiff1 f) j = 2 * D * W ^ 2 ∧
    fwdDiff1 (fwdDiff1 (fwdDiff1 f)) j = 0 := by
  dsimp only [fwdDiff1, shadowBombQuad]
  refine ⟨by ring, by ring, by ring⟩

/-- Reflected square-gear phase transport `u' = p^2 * u + (1 - p^2) * E + h`. -/
def reflectedSquareGearPhase (p : ℕ) (E u h : ℤ) : ℤ :=
  (p : ℤ) ^ 2 * u + (1 - (p : ℤ) ^ 2) * E + h

/-- Exact physical reflection invariant `reflectedSquareGearPhase p E (E - x) h = (E + h) - p^2 * x`
    plus full quotient-grid preservation over `SignedGridCoord A`. -/
theorem reflectedSquareGearPhase_exact_identity
    {A : ℕ} (hA : 1 ≤ A) (p : ℕ) (E x h : ℤ) :
    reflectedSquareGearPhase p E (E - x) h = (E + h) - (p : ℤ) ^ 2 * x ∧
    ofSignedGridCoord (toSignedGridCoord A (reflectedSquareGearPhase p E (E - x) h)) =
      (E + h) - (p : ℤ) ^ 2 * x := by
  have hid : reflectedSquareGearPhase p E (E - x) h = (E + h) - (p : ℤ) ^ 2 * x := by
    unfold reflectedSquareGearPhase; ring
  exact ⟨hid, (ofSignedGridCoord_toSignedGridCoord hA _).trans hid⟩

/-- **Clipped Square-Root Window Bound (`5UP_Offset_Shadow_Bomb_v10` §3):**
    Every root `T` with `lo ≤ D * T^2 ≤ hi` lies in `[isqrtExec ((lo - 1) / D) + 1, isqrtExec (hi / D)]`,
    bounding valid roots on `[lo, hi]` by `isqrtExec (hi / D) - isqrtExec ((lo - 1) / D)`. -/
theorem shadowBomb_clipped_root_window_card {D lo hi : ℕ} (hD : 1 ≤ D) (hlo : 1 ≤ lo) :
    let T_lo := isqrtExec ((lo - 1) / D) + 1
    let T_hi := isqrtExec (hi / D)
    ∀ T : ℕ, lo ≤ D * (T * T) → D * (T * T) ≤ hi →
      T_lo ≤ T ∧ T ≤ T_hi := by
  intro T_lo T_hi T h_ge h_le
  have h1 := isqrtExec_spec ((lo - 1) / D)
  have h2 := isqrtExec_spec (hi / D)
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hT_le : T ≤ isqrtExec ((lo - 1) / D) := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
    have hsq_le : T * T ≤ (lo - 1) / D := (Nat.mul_le_mul hT_le hT_le).trans h1.1
    have hmul_le : D * (T * T) ≤ D * ((lo - 1) / D) := Nat.mul_le_mul_left D hsq_le
    have hdm : D * ((lo - 1) / D) ≤ lo - 1 := Nat.mul_div_le (lo - 1) D
    have hsub : lo - 1 + 1 = lo := Nat.sub_add_cancel hlo
    linarith
  · by_contra hgt
    have hge_sq : T_hi + 1 ≤ T := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hhi_gt : hi / D < (T_hi + 1) * (T_hi + 1) := h2.2
    have hsq_le : T * T ≤ hi / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm]; exact h_le)
    have hmul : (T_hi + 1) * (T_hi + 1) ≤ T * T := Nat.mul_le_mul hge_sq hge_sq
    linarith

-- ============================================================================
-- SECTION 3: FIBONACCI GEARS × TIMING BURAU ENERGY UNIFICATION
-- ============================================================================

private theorem two_le_fibExec_add_three (n : ℕ) : 2 ≤ fibExec (n + 3) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep : fibExec (k + 4) = fibExec (k + 2) + fibExec (k + 3) := rfl
    have hpos : 1 ≤ fibExec (k + 2) := fibExec_pos_of_pos (Nat.succ_pos (k + 1))
    linarith

/-- **Fibonacci Gears × PseudoLucas Shell Cap Unification (`#044` + `#047`):**
    Pairs `fibExec` Cassini + `3×3`/`4×4` gear orbits with Chain-2 PseudoSquare & odd-prime-power
    spacing caps on `[fibExec (n + 3), fibExec (n + 4)]`. -/
theorem fibGear_cassini_and_shell_pssq_cap (n q_min e : ℕ) (hq3 : 3 ≤ q_min) (he2 : 2 ≤ e) :
    (fibExec (n + 2) : ℤ) * (fibExec n : ℤ) - (fibExec (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1) ∧
    fibSquareGearStep^[n] (0, 0, 1) =
      (fibExec n ^ 2, fibExec n * fibExec (n + 1), fibExec (n + 1) ^ 2) ∧
    fibCubeGearStep^[n] (0, 0, 0, 1) =
      (fibExec n ^ 3, fibExec n ^ 2 * fibExec (n + 1),
       fibExec n * fibExec (n + 1) ^ 2, fibExec (n + 1) ^ 3) ∧
    ((Finset.Icc (fibExec (n + 3)) (fibExec (n + 4))).filter
      (fun x => pseudoSpeciesOf x = .PS_SQ)).card ≤
      pseudoSquareIntervalCap (fibExec (n + 3)) (fibExec (n + 4)) ∧
    ((Finset.Icc q_min (fibExec (n + 4))).filter
      (fun p => Nat.Prime p ∧ p % 2 = 1 ∧
        fibExec (n + 3) ≤ p ^ e ∧ p ^ e ≤ fibExec (n + 4))).card ≤
      purePowerSpacingCap (fibExec (n + 3)) (fibExec (n + 4)) q_min e := by
  set L := fibExec (n + 3)
  set U := fibExec (n + 4)
  have h2 : 2 ≤ L := two_le_fibExec_add_three n
  have hle : L ≤ U := by
    have h4 : U = fibExec (n + 2) + L := rfl
    rw [h4]
    exact Nat.le_add_left L (fibExec (n + 2))
  have hge := fibSquareGearStep_and_cubeGearStep_iter n
  exact ⟨fibExec_cassini_int n, hge.1, hge.2,
    chain2PseudoSquare_card_le_pseudoSquareIntervalCap h2,
    (f32_odd_prime_power_spacing_cap hq3 he2 hle).2⟩

/-- **Timing Burau Energy & Wave-Shear Transport Unification (`#049` + `#154`):** -/
theorem burau_coalesce_and_fib_gear_energy_laws
    {A : ℕ} (hA : 1 ≤ A) (n h k : ℕ) (word : List ℕ) (ds : List ℤ) :
    BurauGapRepresentation.stepTDMBurauState A h (BurauGapRepresentation.readTDMBurauState A n) =
      BurauGapRepresentation.readTDMBurauState A (n + h) ∧
    A * (BurauGapRepresentation.stepTDMBurauState A h (BurauGapRepresentation.readTDMBurauState A n)).zExp +
      (BurauGapRepresentation.stepTDMBurauState A h (BurauGapRepresentation.readTDMBurauState A n)).phase =
        n + h ∧
    listQuadraticEnergy (BurauGapRepresentation.burauBraidWord (1 : ℤ) word ds) =
      listQuadraticEnergy ds + BurauGapRepresentation.braidWordEnergyDelta word ds ∧
    listQuadraticEnergy (coalesceAt k ds) =
      listQuadraticEnergy ds + localCoalesceEnergyGain k ds := by
  have htr := stepTDMBurauState_waveShear_transport hA n h
  have hen := burau_energy_crossing_coalescence_and_derivative_bridge word k ds []
  exact ⟨htr.1, htr.2, hen.1, hen.2.1⟩

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge
