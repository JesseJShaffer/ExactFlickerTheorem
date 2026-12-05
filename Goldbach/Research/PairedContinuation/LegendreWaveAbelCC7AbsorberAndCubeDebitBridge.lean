module

public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge
public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge
public import Goldbach.Research.PairedContinuation.RSCCubicGeodeCollapseAndPillar17BundleBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreWaveAbelCC7AbsorberAndCubeDebitBridge

open scoped BigOperators
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred shellIoc shellPrimes)
open LegendreShellMarginAndCrest30Bridge (shellTop crest30)
open LegendreDoubleLargeCofactorAndFirstStrikeBridge (common_cutoff_residual_allK)
open LegendrePhaseTwoSpeciesAndUnitaryMomentBridge (straddlingSemiprimePred cube_horizon_exact_debit)
open LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge
  (shellForwardDiff complete_wave_abel complete_wave_abs_bound shell_abel_discrete_residual)
open NewtonianAtomAndKorialRadixWitnessBridge (additiveRung sixthAtomQuotient)
open RSCCubicGeodeCollapseAndPillar17BundleBridge (newtonian_atom_to_primeEx_f16_and_cc7_roundtrip)
open Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff primeDivisorSupport)
open LimitsAndBounds.GPFownershipRules (bigOmega_prime_eq_one bigOmega_mul_prime_gpf)
open ExactSpecies.NativeOmegaV4_QuarterTurnRotor (omega5UP)
open ExactSpecies.RSC_canonicalDefinitions (canonicalRSCOf)
open ExactSpecies.PrimeEX

@[expose] public section

/-!
# `26-M3d` — Legendre Wave-Abel, `CC-7` `{2,3,5,7}` Absorber & Cube-Horizon Debit Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`):
1. `{2,3,5,7}` `CC-7` prime-power tail density (`311/420`) & `25-M4b` universal factorization;
2. True cube-cutoff `F_N = Q_N = R_N = 0` annihilation (`26-M3a`) & `LMT-GUARD-06` (`N=18, 343=7^3`);
3. Period-`30` negative overlap, `crest30` forward step, & Period-`W` multi-wave Abel lift (`26-M3b`);
4. `LMT-GUARD-08` `7 * 347 ∈ I_49` positive head-hit witness & `v3_1_leg_waveAbel_cc7_cubeDebit_bundle`.
-/

-- SECTION 1: `{2, 3, 5, 7}` `CC-7` PRIME-POWER ABSORBER CAPTURE (`311 / 420`)

/-- Exact geometric prime-power absorber tail density `∑_{k ≥ 2} 1 / p^k = 1 / (p * (p - 1))`. -/
def primePowerTailDensity (p : ℕ) : ℚ := 1 / ((p : ℚ) * ((p : ℚ) - 1))

/-- Finite geometric partial-sum verification of `primePowerTailDensity p` for every `p ≥ 2`. -/
theorem primePowerTailDensity_partial_sum {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 : ℚ) / (p : ℚ) ^ (k + 2) =
      (1 - (1 / (p : ℚ)) ^ m) / ((p : ℚ) * ((p : ℚ) - 1)) ∧
    ∑ k ∈ Finset.range m, (1 : ℚ) / (p : ℚ) ^ (k + 2) =
      (1 - (1 / (p : ℚ)) ^ m) * primePowerTailDensity p ∧
    ∑ k ∈ Finset.range m, (1 : ℚ) / (p : ℚ) ^ (k + 2) ≤ primePowerTailDensity p := by
  have hpQ : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have hsum : ∑ k ∈ Finset.range m, (1 : ℚ) / (p : ℚ) ^ (k + 2) =
      (1 - (1 / (p : ℚ)) ^ m) / ((p : ℚ) * ((p : ℚ) - 1)) := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, one_div_pow, one_div_pow]
      field_simp [hp0, hp1, pow_ne_zero n hp0, pow_ne_zero (n + 1) hp0, pow_ne_zero (n + 2) hp0]
      ring
  have hmul : (1 - (1 / (p : ℚ)) ^ m) / ((p : ℚ) * ((p : ℚ) - 1)) =
      (1 - (1 / (p : ℚ)) ^ m) * primePowerTailDensity p := by unfold primePowerTailDensity; ring
  have hnn : 0 ≤ primePowerTailDensity p :=
    div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hpow : 0 ≤ (1 / (p : ℚ)) ^ m := pow_nonneg (div_nonneg (by norm_num) (by linarith)) m
  exact ⟨hsum, hsum.trans hmul, (hsum.trans hmul).le.trans (by nlinarith)⟩

/-- Exact rational capture share of the `{2, 3, 5, 7}` `CC-7` prime-power absorber bank. -/
theorem cc7_absorber_2357_density_eq_311_div_420 :
    primePowerTailDensity 2 + primePowerTailDensity 3 +
      primePowerTailDensity 5 + primePowerTailDensity 7 = (311 : ℚ) / 420 := by
  norm_num [primePowerTailDensity]

/-- Unites the `311 / 420` `{2, 3, 5, 7}` capture share with `25-M4b`'s universal `CC-7`
    factorization `R * S^2 * C^3 = D_5 * T_6^6 = A_sq * T^2 = n` for every `n ≥ 1`. -/
theorem cc7_absorber_universal_factorization_and_2357_capture {n : ℕ} (hn : 1 ≤ n) :
    let T_6 := ∏ q ∈ primeDivisorSupport n, additiveRung q (sixthAtomQuotient n q).toNat
    let D_5 := ∏ q ∈ primeDivisorSupport n, additiveRung q (eDepthExec n q % 6)
    let C_rsc := canonicalRSCOf hn
    let A_sq := (ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C).1
    let T := (ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C).2
    (∑ p ∈ ({2, 3, 5, 7} : Finset ℕ), primePowerTailDensity p) = (311 : ℚ) / 420 ∧
    C_rsc.R * C_rsc.S ^ 2 * C_rsc.C ^ 3 = D_5 * T_6 ^ 6 ∧ D_5 * T_6 ^ 6 = A_sq * T ^ 2 ∧
    A_sq * T ^ 2 = n ∧ Squarefree A_sq ∧ Nat.gcd T A_sq = C_rsc.C ∧
    ExSquareExCubeAbsorbers.fromSquareAbsorberPair A_sq T = (C_rsc.R, C_rsc.S, C_rsc.C) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, hDT, hAT, hCn, hSqf, hGcd, hRec, _, _⟩ :=
    newtonian_atom_to_primeEx_f16_and_cc7_roundtrip (p := 2) (E_max := eDepthExec n 2) (A := 1)
      hn (by norm_num) (by linarith) (by norm_num)
  refine ⟨?_, (hDT.trans hAT).symm, hDT, hAT.trans hCn, hSqf, hGcd, hRec⟩
  simpa [Finset.sum_insert, add_assoc] using cc7_absorber_2357_density_eq_311_div_420

-- SECTION 2: TRUE CUBE-CUTOFF `F_N = Q_N = R_N = 0` ANNIHILATION & `LMT-GUARD-06` WITNESS

/-- Prime-cube species predicate (`Q_N`): `x = p^3` for some prime `p`. -/
def primeCubePred (x : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ x = p ^ 3
instance decPrimeCubePred (x : ℕ) : Decidable (primeCubePred x) :=
  letI : DecidablePred Nat.Prime := Nat.decidablePrime
  decidable_of_iff (∃ p ∈ Finset.Icc 2 x, p.Prime ∧ x = p ^ 3)
    ⟨fun ⟨p, _, hp, hx⟩ => ⟨p, hp, hx⟩,
     fun ⟨p, hp, hx⟩ => ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, hx ▸ Nat.le_self_pow (by norm_num) p⟩, hp, hx⟩⟩

/-- Repeated-square-plus-prime species predicate (`R_N`): `x = p^2 * q` for distinct primes `p, q`. -/
def repeatedSqPrimePred (x : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ x = p ^ 2 * q
instance decRepeatedSqPrimePred (x : ℕ) : Decidable (repeatedSqPrimePred x) :=
  letI : DecidablePred Nat.Prime := Nat.decidablePrime
  decidable_of_iff
    (∃ p ∈ Finset.Icc 2 x, ∃ q ∈ Finset.Icc 2 x, p.Prime ∧ q.Prime ∧ p ≠ q ∧ x = p ^ 2 * q)
    ⟨fun ⟨p, _, q, _, hp, hq, hne, hx⟩ => ⟨p, q, hp, hq, hne, hx⟩,
     fun ⟨p, q, hp, hq, hne, hx⟩ =>
       ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, hx ▸ (Nat.le_self_pow (by norm_num) p).trans
          (Nat.le_mul_of_pos_right _ hq.pos)⟩,
        q, Finset.mem_Icc.mpr ⟨hq.two_le, hx ▸ Nat.le_mul_of_pos_left q (pow_pos hp.pos 2)⟩,
        hp, hq, hne, hx⟩⟩

private theorem omega5UP_le_bigOmega {x : ℕ} (hx : 1 ≤ x) : omega5UP x ≤ bigOmega x := by
  calc omega5UP x = ∑ _ ∈ primeDivisorSupport x, (1 : ℕ) := by change (primeDivisorSupport x).card = _; simp
    _ ≤ bigOmega x := Finset.sum_le_sum fun p hp => by
      obtain ⟨pr, dvd⟩ := (mem_primeDivisorSupport_iff hx).mp hp
      exact Nat.pos_of_ne_zero fun h0 => (eDepthExec_spec hx pr.two_le).2 (by simpa only [h0, zero_add, pow_one] using dvd)

private theorem bigOmega_prime_cube {p : ℕ} (hp : p.Prime) : bigOmega (p ^ 3) = 3 := by
  rw [show p ^ 3 = p * (p * p) by ring, bigOmega_mul_prime_gpf hp (Nat.mul_pos hp.pos hp.pos),
    bigOmega_mul_prime_gpf hp hp.pos, bigOmega_prime_eq_one hp]

private theorem bigOmega_prime_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    bigOmega (p ^ 2 * q) = 3 := by
  rw [show p ^ 2 * q = p * (p * q) by ring, bigOmega_mul_prime_gpf hp (Nat.mul_pos hp.pos hq.pos),
    bigOmega_mul_prime_gpf hp hq.pos, bigOmega_prime_eq_one hq]

/-- True cube horizon `shellTop N < (z + 1)^3` forces `bigOmega x ≤ 2`, annihilating
    `F_N` (`omega5UP = 3`), `Q_N` (`p^3`), and `R_N` (`p^2 * q`), wired to `cube_horizon_exact_debit`. -/
theorem cube_horizon_annihilates_triprime_and_higher {N z : ℕ} (hN : 1 ≤ N)
    (cut : shellTop N < (z + 1) ^ 3) :
    let carrier := (shellIoc N).filter (headClearPred z)
    (∀ x ∈ carrier, bigOmega x ≤ 2 ∧ omega5UP x ≤ 2 ∧
      omega5UP x ≠ 3 ∧ ¬ primeCubePred x ∧ ¬ repeatedSqPrimePred x) ∧
    (carrier.filter (fun x => omega5UP x = 3)).card = 0 ∧
    (carrier.filter primeCubePred).card = 0 ∧ (carrier.filter repeatedSqPrimePred).card = 0 ∧
    (z ≤ N → carrier.card =
      (shellPrimes N).card + ((shellIoc N).filter (straddlingSemiprimePred N z)).card) := by
  intro carrier
  have hpt : ∀ x ∈ carrier, bigOmega x ≤ 2 ∧ omega5UP x ≤ 2 ∧
      omega5UP x ≠ 3 ∧ ¬ primeCubePred x ∧ ¬ repeatedSqPrimePred x := fun x hx => by
    obtain ⟨hmem, hclr⟩ := Finset.mem_filter.mp hx; obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hmem
    have hx1 : 1 ≤ x := by nlinarith
    have hbo2 : bigOmega x ≤ 2 := Nat.le_of_lt_succ (common_cutoff_residual_allK hx1 hhi (Nat.one_mul x) hclr cut).1
    have hom2 : omega5UP x ≤ 2 := (omega5UP_le_bigOmega hx1).trans hbo2
    exact ⟨hbo2, hom2, by linarith, fun ⟨p, hp, heq⟩ => by rw [heq] at hbo2; linarith [bigOmega_prime_cube hp],
      fun ⟨p, q, hp, hq, _, heq⟩ => by rw [heq] at hbo2; linarith [bigOmega_prime_sq_mul_prime hp hq]⟩
  exact ⟨hpt,
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx => (hpt x hx).2.2.1),
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx => (hpt x hx).2.2.2.1),
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x hx => (hpt x hx).2.2.2.2),
    fun hz => cube_horizon_exact_debit hN hz cut⟩

/-- **`LMT-GUARD-06` Concrete Witness (`N = 18, 343 = 7^3`):** nominal cutoff `z_nom = 6` leaks
    `343 ∈ shellIoc 18` (`bigOmega 343 = 3`), whereas true cube cutoff `z_true = 7` clears it. -/
theorem lmt_guard_06_nominal_cube_leak_N18_343 :
    6 ^ 3 ≤ 18 ^ 2 ∧ 18 ^ 2 < 7 ^ 3 ∧ 343 = 7 ^ 3 ∧ 343 ∈ shellIoc 18 ∧
    headClearPred 6 343 ∧ bigOmega 343 = 3 ∧ primeCubePred 343 ∧
    shellTop 18 = 360 ∧ shellTop 18 < (7 + 1) ^ 3 ∧ ¬ headClearPred 7 343 := by
  have h7 : Nat.Prime 7 := by norm_num
  have hclr6 : headClearPred 6 343 := fun p hp hp6 hdvd => by
    have hd7 : p ∣ 7 := hp.dvd_of_dvd_pow (by simpa only [show (343 : ℕ) = 7 ^ 3 by norm_num] using hdvd)
    linarith [(Nat.prime_dvd_prime_iff_eq hp h7).mp hd7]
  have hbo : bigOmega 343 = 3 := by rw [show (343 : ℕ) = 7 ^ 3 by norm_num]; exact bigOmega_prime_cube h7
  exact ⟨by norm_num, by norm_num, by norm_num, by rw [shellIoc, Finset.mem_Ioc]; norm_num,
    hclr6, hbo, ⟨7, h7, by norm_num⟩, by unfold shellTop; norm_num, by unfold shellTop; norm_num,
    fun hc => hc 7 h7 le_rfl (by norm_num)⟩

-- SECTION 3: PERIOD-`30` NEGATIVE OVERLAP IDENTITY & MULTI-WAVE PERIOD-`W` ABEL LIFT

private theorem dvd_235_iff (m : ℕ) :
    (6 ∣ m ↔ 2 ∣ m ∧ 3 ∣ m) ∧ (10 ∣ m ↔ 2 ∣ m ∧ 5 ∣ m) ∧
    (15 ∣ m ↔ 3 ∣ m ∧ 5 ∣ m) ∧ (30 ∣ m ↔ 2 ∣ m ∧ 3 ∣ m ∧ 5 ∣ m) :=
  ⟨⟨fun h => ⟨dvd_trans ⟨3, rfl⟩ h, dvd_trans ⟨2, rfl⟩ h⟩,
    fun ⟨a, b⟩ => (by norm_num : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd a b⟩,
   ⟨fun h => ⟨dvd_trans ⟨5, rfl⟩ h, dvd_trans ⟨2, rfl⟩ h⟩,
    fun ⟨a, b⟩ => (by norm_num : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd a b⟩,
   ⟨fun h => ⟨dvd_trans ⟨5, rfl⟩ h, dvd_trans ⟨3, rfl⟩ h⟩,
    fun ⟨a, b⟩ => (by norm_num : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd a b⟩,
   ⟨fun h => ⟨dvd_trans ⟨15, rfl⟩ h, dvd_trans ⟨10, rfl⟩ h, dvd_trans ⟨6, rfl⟩ h⟩,
    fun ⟨a, b, c⟩ => (by norm_num : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd
      ((by norm_num : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd a b) c⟩⟩

private theorem succ_div_eq_add_ite {j d : ℕ} (hd : 0 < d) :
    (j + 1) / d = j / d + if d ∣ j + 1 then 1 else 0 := by
  have hdm : d * (j / d) + j % d = j := Nat.div_add_mod j d
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.mod_lt j hd)) with heq | hlt
  · have hmul : j + 1 = d * (j / d + 1) := by linarith
    have hdvd : d ∣ j + 1 := ⟨j / d + 1, hmul⟩
    rw [ite_eq_left hdvd, hmul, Nat.mul_div_right _ hd]
  · have hsplit : j + 1 = (j % d + 1) + d * (j / d) := by linarith
    have hndvd : ¬ d ∣ j + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact Nat.succ_ne_zero _
    rw [ite_eq_right hndvd, add_zero, hsplit, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hlt, zero_add]

/-- Exact `0 / 1` Period-`30` negative overlap indicator identity on pairwise products `{6, 10, 15}`. -/
theorem period30_negative_overlap_identity (j : ℕ) :
    (if 6 ∣ j then (1 : ℤ) else 0) + (if 10 ∣ j then (1 : ℤ) else 0) +
      (if 15 ∣ j then (1 : ℤ) else 0) - 2 * (if 30 ∣ j then (1 : ℤ) else 0) =
      if (6 ∣ j ∨ 10 ∣ j ∨ 15 ∣ j) then (1 : ℤ) else 0 := by
  obtain ⟨h6, h10, h15, h30⟩ := dvd_235_iff j
  by_cases a : 2 ∣ j <;> by_cases b : 3 ∣ j <;> by_cases c : 5 ∣ j <;>
    simp [h6, h10, h15, h30, a, b, c]

/-- Exact forward jump law of `crest30`: `+1` on `Coprime (j + 1) 30` minus the Period-`30`
    negative overlap indicator on `{6, 10, 15, 30}`. -/
theorem crest30_step_eq_coprime_sub_overlap (j : ℕ) :
    let m := j + 1
    crest30 m - crest30 j = (if Nat.Coprime m 30 then (1 : ℤ) else 0) -
      ((if 6 ∣ m then (1 : ℤ) else 0) + (if 10 ∣ m then (1 : ℤ) else 0) +
        (if 15 ∣ m then (1 : ℤ) else 0) - 2 * (if 30 ∣ m then (1 : ℤ) else 0)) ∧
    crest30 m - crest30 j = (if Nat.Coprime m 30 then (1 : ℤ) else 0) -
      (if (6 ∣ m ∨ 10 ∣ m ∨ 15 ∣ m) then (1 : ℤ) else 0) := by
  intro m
  have hstep : crest30 m - crest30 j = 1 - (if 2 ∣ m then (1 : ℤ) else 0) -
      (if 3 ∣ m then (1 : ℤ) else 0) - (if 5 ∣ m then (1 : ℤ) else 0) +
      (if 30 ∣ m then (1 : ℤ) else 0) := by
    unfold crest30
    rw [succ_div_eq_add_ite (d := 2) (by norm_num), succ_div_eq_add_ite (d := 3) (by norm_num),
      succ_div_eq_add_ite (d := 5) (by norm_num), succ_div_eq_add_ite (d := 30) (by norm_num)]
    have hm : (m : ℤ) = (j : ℤ) + 1 := by exact_mod_cast rfl
    rw [hm]; push_cast; ring
  have hcop : Nat.Coprime m 30 ↔ ¬ 2 ∣ m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m := by
    rw [Nat.coprime_comm, show (30 : ℕ) = 2 * (3 * 5) by norm_num, Nat.coprime_mul_iff_left,
      Nat.coprime_mul_iff_left, (by norm_num : Nat.Prime 2).coprime_iff_not_dvd,
      (by norm_num : Nat.Prime 3).coprime_iff_not_dvd, (by norm_num : Nat.Prime 5).coprime_iff_not_dvd]
  obtain ⟨h6, h10, h15, h30⟩ := dvd_235_iff m
  have hmain : crest30 m - crest30 j = (if Nat.Coprime m 30 then (1 : ℤ) else 0) -
      (if (6 ∣ m ∨ 10 ∣ m ∨ 15 ∣ m) then (1 : ℤ) else 0) := by
    rw [hstep]; by_cases a : 2 ∣ m <;> by_cases b : 3 ∣ m <;> by_cases c : 5 ∣ m <;>
      simp [hcop, h6, h10, h15, h30, a, b, c]
  exact ⟨by rw [period30_negative_overlap_identity m]; exact hmain, hmain⟩

private theorem sum_range_mul_waves (f : ℕ → ℚ) (T W : ℕ) :
    ∑ k ∈ Finset.range (T * W), f k = ∑ t ∈ Finset.range T, ∑ r ∈ Finset.range W, f (t * W + r) := by
  induction T with | zero => simp | succ t ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem periodic_mul_shift (w : ℕ → ℚ) {W : ℕ} (hper : ∀ k, w (k + W) = w k) (t r : ℕ) :
    w (t * W + r) = w r := by
  induction t with | zero => simp | succ t ih => rw [Nat.succ_mul, show t * W + W + r = (t * W + r) + W by ring, hper, ih]

private theorem sum_range_sub_shift (g : ℕ → ℚ) (T W : ℕ) :
    ∑ t ∈ Finset.range T, (g (t * W) - g ((t + 1) * W)) = g 0 - g (T * W) := by
  induction T with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- Multi-wave Period-`W` Abel lift of `26-M3b`'s `complete_wave_abel`, `complete_wave_abs_bound`,
    and `shell_abel_discrete_residual` (`R36-GUARD-W3-01` smooth-envelope vs. residual split). -/
theorem periodW_multiWave_abel_decomposition (w g a model : ℕ → ℚ) {W T : ℕ} {V : ℚ}
    (hper : ∀ k, w (k + W) = w k) (hht : ∀ r ≤ W, |w r - w 0| ≤ V)
    (hdown : ∀ k < T * W, g (k + 1) ≤ g k) :
    (∑ k ∈ Finset.range (T * W), shellForwardDiff w k * g k =
      ∑ t ∈ Finset.range T, ∑ r ∈ Finset.range W, shellForwardDiff w (t * W + r) * g (t * W + r)) ∧
    (∑ k ∈ Finset.range (T * W), shellForwardDiff w k * g k =
      ∑ t ∈ Finset.range T, ∑ r ∈ Finset.range W,
        (w (r + 1) - w 0) * (g (t * W + r) - g (t * W + r + 1))) ∧
    |∑ k ∈ Finset.range (T * W), shellForwardDiff w k * g k| ≤ V * (g 0 - g (T * W)) ∧
    ((∑ k ∈ Finset.range (T * W), (model k + shellForwardDiff w k) * g k) -
      (∑ k ∈ Finset.range (T * W), model k * g k) =
      ∑ t ∈ Finset.range T, ∑ r ∈ Finset.range W,
        (w (r + 1) - w 0) * (g (t * W + r) - g (t * W + r + 1))) ∧
    |(∑ k ∈ Finset.range (T * W), (model k + shellForwardDiff w k) * g k) -
      (∑ k ∈ Finset.range (T * W), model k * g k)| ≤ V * (g 0 - g (T * W)) ∧
    ((∑ k ∈ Finset.range (T * W), a k * g k) - (∑ k ∈ Finset.range (T * W), model k * g k) =
      (∑ k ∈ Finset.range (T * W), (a k - model k)) * g (T * W) -
        ∑ k ∈ Finset.range (T * W),
          (∑ i ∈ Finset.range (k + 1), (a i - model i)) * shellForwardDiff g k) := by
  have hsplit := sum_range_mul_waves (fun k => shellForwardDiff w k * g k) T W
  have hw0 : w W = w 0 := by simpa using hper 0
  have hshift : ∀ t : ℕ, ∑ r ∈ Finset.range W, shellForwardDiff (fun r => w (t * W + r)) r * g (t * W + r) =
      ∑ r ∈ Finset.range W, shellForwardDiff w (t * W + r) * g (t * W + r) := fun t =>
    Finset.sum_congr rfl fun r _ => by unfold shellForwardDiff; rw [Nat.add_assoc]
  have hmulti : ∑ k ∈ Finset.range (T * W), shellForwardDiff w k * g k =
      ∑ t ∈ Finset.range T, ∑ r ∈ Finset.range W,
        (w (r + 1) - w 0) * (g (t * W + r) - g (t * W + r + 1)) := by
    rw [hsplit]; refine Finset.sum_congr rfl fun t _ => ?_
    have h1 := complete_wave_abel (fun r => w (t * W + r)) (fun r => g (t * W + r)) (W := W)
      (by rw [periodic_mul_shift w hper, periodic_mul_shift w hper, hw0])
    rw [hshift t] at h1
    exact h1.trans (Finset.sum_congr rfl fun r _ => by
      rw [periodic_mul_shift w hper t (r + 1), periodic_mul_shift w hper t 0, Nat.add_assoc])
  have hbound : |∑ k ∈ Finset.range (T * W), shellForwardDiff w k * g k| ≤ V * (g 0 - g (T * W)) := by
    rw [hsplit]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Finset.range T, |∑ r ∈ Finset.range W, shellForwardDiff w (t * W + r) * g (t * W + r)|
        ≤ ∑ t ∈ Finset.range T, V * (g (t * W) - g ((t + 1) * W)) := Finset.sum_le_sum fun t ht => by
          have hb := complete_wave_abs_bound (fun r => w (t * W + r)) (fun r => g (t * W + r)) (W := W) (V := V)
            (by rw [periodic_mul_shift w hper, periodic_mul_shift w hper, hw0])
            (fun r hr => by rw [periodic_mul_shift w hper t r, periodic_mul_shift w hper t 0]; exact hht r hr)
            (fun r hr => by
              rw [← Nat.add_assoc]
              exact hdown (t * W + r) ((Nat.add_lt_add_left hr (t * W)).trans_le
                ((Nat.succ_mul t W).symm ▸ Nat.mul_le_mul_right W (Nat.succ_le_of_lt (Finset.mem_range.mp ht)))))
          rwa [hshift t, add_zero, show t * W + W = (t + 1) * W by rw [Nat.succ_mul]] at hb
      _ = V * (g 0 - g (T * W)) := by rw [← Finset.mul_sum, sum_range_sub_shift]
  have hsep : (∑ k ∈ Finset.range (T * W), (model k + shellForwardDiff w k) * g k) -
      (∑ k ∈ Finset.range (T * W), model k * g k) = ∑ k ∈ Finset.range (T * W), shellForwardDiff w k * g k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  exact ⟨hsplit, hmulti, hbound, hsep.trans hmulti, hsep.symm ▸ hbound,
    shell_abel_discrete_residual a model g (T * W)⟩

-- SECTION 4: `LMT-GUARD-08` `7 * 347 ∈ I_49` COUNTEREXAMPLE & RUN 25 `v3.1.0` BUNDLE

/-- **`LMT-GUARD-08` Concrete Counterexample (`N = 49, x = 7 * 347 = 2429`):** genuine head-hit
    composite (`7 ≤ Nat.sqrt 49`) with `gcd(7, 30) = gcd(2429, 30) = 1` and jump `+1 > 0`. -/
theorem lmt_guard_08_headHit_positive_jump_N49_witness :
    Nat.Prime 7 ∧ Nat.Prime 347 ∧ 7 * 347 = 2429 ∧ 7 * 347 ∈ shellIoc 49 ∧
    7 ≤ Nat.sqrt 49 ∧ ¬ headClearPred (Nat.sqrt 49) (7 * 347) ∧
    Nat.gcd 7 30 = 1 ∧ Nat.gcd (7 * 347) 30 = 1 ∧
    crest30 7 - crest30 6 = 1 ∧ 0 < crest30 7 - crest30 6 ∧
    crest30 (7 * 347) - crest30 (7 * 347 - 1) = 1 := by
  have h7 : Nat.Prime 7 := by norm_num
  have hle : 7 ≤ Nat.sqrt 49 := by rw [show Nat.sqrt 49 = 7 by rw [show (49 : ℕ) = 7 * 7 by norm_num, Nat.sqrt_eq]]
  have hjump7 : crest30 7 - crest30 6 = 1 := by norm_num [crest30]
  exact ⟨h7, by norm_num, by norm_num, by rw [shellIoc, Finset.mem_Ioc]; norm_num,
    hle, fun hc => hc 7 h7 hle (dvd_mul_right 7 347), by norm_num, by norm_num,
    hjump7, by linarith, by norm_num [crest30]⟩

/-- Run 25 `v3.1.0` capstone bundle uniting `CC-7` `311/420`, cube-horizon `F_N = Q_N = R_N = 0` &
    `LMT-GUARD-06`, Period-`30` overlap & Period-`W` Abel lift (`R36-GUARD-W3-01`), and `LMT-GUARD-08`. -/
theorem v3_1_leg_waveAbel_cc7_cubeDebit_bundle {N z n W T : ℕ} (hN : 1 ≤ N) (hz : z ≤ N)
    (cut : shellTop N < (z + 1) ^ 3) (hn : 1 ≤ n) (w g a model : ℕ → ℚ) {V : ℚ}
    (hper : ∀ k, w (k + W) = w k) (hht : ∀ r ≤ W, |w r - w 0| ≤ V)
    (hdown : ∀ k < T * W, g (k + 1) ≤ g k) :
    let carrier := (shellIoc N).filter (headClearPred z)
    let T_6 := ∏ q ∈ primeDivisorSupport n, additiveRung q (sixthAtomQuotient n q).toNat
    let D_5 := ∏ q ∈ primeDivisorSupport n, additiveRung q (eDepthExec n q % 6)
    let C_rsc := canonicalRSCOf hn
    (primePowerTailDensity 2 + primePowerTailDensity 3 +
      primePowerTailDensity 5 + primePowerTailDensity 7 = (311 : ℚ) / 420 ∧
      C_rsc.R * C_rsc.S ^ 2 * C_rsc.C ^ 3 = D_5 * T_6 ^ 6) ∧
    ((carrier.filter (fun x => omega5UP x = 3)).card = 0 ∧
      (carrier.filter primeCubePred).card = 0 ∧ (carrier.filter repeatedSqPrimePred).card = 0 ∧
      carrier.card = (shellPrimes N).card + ((shellIoc N).filter (straddlingSemiprimePred N z)).card) ∧
    (343 ∈ shellIoc 18 ∧ headClearPred 6 343 ∧ bigOmega 343 = 3 ∧ ¬ headClearPred 7 343) ∧
    ((∀ j : ℕ, (if 6 ∣ j then (1 : ℤ) else 0) + (if 10 ∣ j then (1 : ℤ) else 0) +
        (if 15 ∣ j then (1 : ℤ) else 0) - 2 * (if 30 ∣ j then (1 : ℤ) else 0) =
        if (6 ∣ j ∨ 10 ∣ j ∨ 15 ∣ j) then (1 : ℤ) else 0) ∧
      |∑ k ∈ Finset.range (T * W), shellForwardDiff w k * g k| ≤ V * (g 0 - g (T * W)) ∧
      |(∑ k ∈ Finset.range (T * W), (model k + shellForwardDiff w k) * g k) -
        (∑ k ∈ Finset.range (T * W), model k * g k)| ≤ V * (g 0 - g (T * W))) ∧
    (Nat.Prime 7 ∧ Nat.Prime 347 ∧ 7 * 347 ∈ shellIoc 49 ∧ ¬ headClearPred (Nat.sqrt 49) (7 * 347) ∧
      Nat.gcd 7 30 = 1 ∧ Nat.gcd (7 * 347) 30 = 1 ∧ 0 < crest30 7 - crest30 6) :=
  let hcc7 := cc7_absorber_universal_factorization_and_2357_capture hn
  let hcube := cube_horizon_annihilates_triprime_and_higher hN cut
  let hg6 := lmt_guard_06_nominal_cube_leak_N18_343
  let habel := periodW_multiWave_abel_decomposition w g a model hper hht hdown
  let hg8 := lmt_guard_08_headHit_positive_jump_N49_witness
  ⟨⟨cc7_absorber_2357_density_eq_311_div_420, hcc7.2.1⟩,
   ⟨hcube.2.1, hcube.2.2.1, hcube.2.2.2.1, hcube.2.2.2.2 hz⟩,
   ⟨hg6.2.2.2.1, hg6.2.2.2.2.1, hg6.2.2.2.2.2.1, hg6.2.2.2.2.2.2.2.2.2⟩,
   ⟨period30_negative_overlap_identity, habel.2.2.1, habel.2.2.2.2.1⟩,
   ⟨hg8.1, hg8.2.1, hg8.2.2.2.1, hg8.2.2.2.2.2.1,
    hg8.2.2.2.2.2.2.1, hg8.2.2.2.2.2.2.2.1, hg8.2.2.2.2.2.2.2.2.2.1⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreWaveAbelCC7AbsorberAndCubeDebitBridge
