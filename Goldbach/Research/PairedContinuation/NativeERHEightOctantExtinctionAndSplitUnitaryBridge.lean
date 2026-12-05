module

public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoSpeciesAndUnitaryMomentBridge
public import Goldbach.Research.PairedContinuation.LegendrePhaseTwoLemniscateAbelAndDualPrefixBridge
public import Goldbach.Research.PairedContinuation.ShiftParitySplitCollisionAndFibGearBridge
public import Goldbach.Research.SemiprimeDifference

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeERHEightOctantExtinctionAndSplitUnitaryBridge

open scoped BigOperators
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred)
open LegendreDoubleLargeCofactorAndFirstStrikeBridge (common_cutoff_residual_allK)
open LegendrePhaseTwoSpeciesAndUnitaryMomentBridge (triprimeUnitaryMoment triprime_unitary_moment_eq)
open FourQuadrantToroidalGridAndEightOctantFactorBridge (evenParityOctants oddParityOctants octantParity)
open ShiftParitySplitCollisionAndFibGearBridge (CompMultSignChar liouvilleSign)
open SemiprimeDifference (same_processions_iff_semiprime_or_prime_cube)
open Topologies.Domains.PvenDomains (unitProcessionChart)
open Topologies.GeometricTopologies (squaresProcessionChart)
open Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff primeDivisorSupport)
open ExactSpecies.NativeOmegaV4_QuarterTurnRotor (omega5UP)
open LimitsAndBounds.GPFownershipRules
  (bigOmega_prime_eq_one bigOmega_mul_prime_gpf bigOmega_eq_one_imp_prime
   bigOmega_two_factor_unique minFac_and_gpfOf_semiprime)
open LimitsAndBounds.CompositeKnowledgeRules (prod_primePower_eq_self)

@[expose] public section

/-!
# `26-M4a` — Native ERH 8-Octant RHP Extinction, `PrimeEX` Split-Unitary & `+2D` Parity Bridge
Pure discrete `ℕ / ℤ` bridge (`LAW-4` / `LAW-5`, zero real/complex or classical imports):
1. Fourth-root carrier `V_{D^2}((D^2, D^8])` (`1 ≤ Ω ≤ 3`, `1 ≤ ω ≤ Ω`) and square-cutoff `(D^2, D^4]` pure-prime lock;
2. 8-octant right-half-plane extinction `↔` zero split primes in `(D^2, D^8]`, locking `R_+(D)` into `Q3 (-,-)`
   (`P-2 ∪ SQ-A`, `unitProcessionChart = squaresProcessionChart`), `2^Ω - 4` vs. `2^ω - 4`, and `(D^2, D^4]` `Q3`-emptiness;
3. Pure-discrete `PrimeEX` Epstein product `r_D^{PX}(n) = ∏_{p ∣ n} (1 + χ(p))` welded to `26-M3a`'s `triprimeUnitaryMoment`;
4. `bigOmega`–`liouvilleSign` bridge, explicit `+2D` odd-parity rough-flip collision (`p > D^2`), and RHP parity lock.
-/

/-- 8-octant sign chart `(χ(minFac n), χ(n / minFac n), 1)` on the upper real sheet. -/
def eightOctantSignChart (χ : ℕ → ℤ) (n : ℕ) : ℤ × ℤ × ℤ := (χ n.minFac, χ (n / n.minFac), 1)
/-- Multiplicity selector `2^{Ω(n)} - 4`, vanishing across ALL of `Q3 = P-2 ∪ SQ-A`. -/
def twoPowBigOmegaSubFour (n : ℕ) : ℤ := (2 : ℤ) ^ (bigOmega n) - 4
/-- Distinct-prime squarefree selector `Φ_odd(n) = 2^{ω(n)} - 4` (`0` on `P-2`, `-2` on `SQ-A`). -/
def phiOddSquarefreeSelector (n : ℕ) : ℤ := (2 : ℤ) ^ (omega5UP n) - 4
/-- Pure-discrete `PrimeEX` Epstein product `r_D^{PX}(n) = ∏_{p ∈ supp(n)} (1 + χ(p))`. -/
def pureDiscretePrimeExEpstein (χ : ℕ → ℤ) (n : ℕ) : ℤ := ∏ p ∈ primeDivisorSupport n, (1 + χ p)

private theorem omega5UP_pos_and_le_bigOmega {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ omega5UP n ∧ omega5UP n ≤ bigOmega n := by
  have hn1 : 1 ≤ n := by linarith
  refine ⟨Finset.card_pos.mpr ⟨n.minFac,
      (mem_primeDivisorSupport_iff hn1).mpr ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩⟩, ?_⟩
  change (primeDivisorSupport n).card ≤ ∑ p ∈ primeDivisorSupport n, eDepthExec n p
  calc (primeDivisorSupport n).card = ∑ _ ∈ primeDivisorSupport n, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ primeDivisorSupport n, eDepthExec n p := Finset.sum_le_sum fun p hp => by
        obtain ⟨hpr, hdvd⟩ := (mem_primeDivisorSupport_iff hn1).mp hp
        exact Nat.pos_of_ne_zero fun h0 =>
          (eDepthExec_spec hn1 hpr.two_le).2 (by simpa only [h0, zero_add, pow_one] using hdvd)

private theorem compMultSignChar_pow {D : ℕ} {χ : ℕ → ℤ} (hχ : CompMultSignChar D χ) (a k : ℕ) :
    χ (a ^ k) = (χ a) ^ k := by
  induction k with | zero => simp [hχ.map_one] | succ k ih => rw [pow_succ, hχ.map_mul, ih, pow_succ]

private theorem compMultSignChar_prod {D : ℕ} {χ : ℕ → ℤ} (hχ : CompMultSignChar D χ)
    (S : Finset ℕ) (f : ℕ → ℕ) : χ (∏ p ∈ S, f p) = ∏ p ∈ S, χ (f p) := by
  induction S using Finset.induction with
  | empty => simp [hχ.map_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, hχ.map_mul, ih, Finset.prod_insert ha]

private theorem compMultSignChar_eq_negOne_pow_bigOmega {D n : ℕ} {χ : ℕ → ℤ}
    (hχ : CompMultSignChar D χ) (hn : 1 ≤ n)
    (hinert : ∀ p ∈ primeDivisorSupport n, χ p = -1) : χ n = (-1 : ℤ) ^ (bigOmega n) := by
  have hprod : (∏ p ∈ primeDivisorSupport n, p ^ eDepthExec n p) = n := prod_primePower_eq_self hn
  calc χ n = χ (∏ p ∈ primeDivisorSupport n, p ^ eDepthExec n p) := by rw [hprod]
    _ = ∏ p ∈ primeDivisorSupport n, χ (p ^ eDepthExec n p) := compMultSignChar_prod hχ _ _
    _ = ∏ p ∈ primeDivisorSupport n, (-1 : ℤ) ^ eDepthExec n p :=
        Finset.prod_congr rfl fun p hp => by rw [compMultSignChar_pow hχ, hinert p hp]
    _ = (-1 : ℤ) ^ (bigOmega n) := by rw [Finset.prod_pow_eq_pow_sum]; rfl

private theorem factorization_sum_eq_bigOmega {n : ℕ} (hn : 1 ≤ n) :
    (n.factorization.sum fun _ e => e) = bigOmega n := by
  have hn0 : n ≠ 0 := by linarith
  have hsupp : n.factorization.support = primeDivisorSupport n := by
    ext p; rw [Nat.support_factorization, Nat.mem_primeFactors, mem_primeDivisorSupport_iff hn]
    exact ⟨fun ⟨hp, hd, _⟩ => ⟨hp, hd⟩, fun ⟨hp, hd⟩ => ⟨hp, hd, hn0⟩⟩
  change ∑ p ∈ n.factorization.support, n.factorization p = ∑ p ∈ primeDivisorSupport n, eDepthExec n p
  rw [hsupp]; refine Finset.sum_congr rfl fun p hp => ?_
  have hpr : p.Prime := ((mem_primeDivisorSupport_iff hn).mp hp).1
  obtain ⟨hd, hnd⟩ := eDepthExec_spec hn hpr.two_le
  have hle := (hpr.pow_dvd_iff_le_factorization hn0).mp hd
  have hlt : ¬ (eDepthExec n p + 1 ≤ n.factorization p) := fun h => hnd ((hpr.pow_dvd_iff_le_factorization hn0).mpr h)
  linarith

private theorem bigOmega_mul_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  rw [← factorization_sum_eq_bigOmega (by nlinarith : 1 ≤ a * b),
    ← factorization_sum_eq_bigOmega ha, ← factorization_sum_eq_bigOmega hb,
    Nat.factorization_mul (by linarith) (by linarith),
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

private theorem prime_headClear_and_coprime_of_gt_sq {D p : ℕ} (hD : 1 ≤ D)
    (hp : p.Prime) (hgt : D ^ 2 < p) : headClearPred (D ^ 2) p ∧ Nat.Coprime p D :=
  ⟨fun q hq hqle hdvd => by linarith [(Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd],
   hp.coprime_iff_not_dvd.mpr fun hdvd => by have hle := Nat.le_of_dvd hD hdvd; nlinarith⟩

/-- On the fourth-root ERH rough carrier `V_{D^2}((D^2, D^8])`, `1 ≤ Ω ≤ 3` and `1 ≤ ω ≤ Ω`. -/
theorem fourthRoot_erh_carrier_omega_le_three {D n : ℕ} (hD : 1 ≤ D)
    (hlo : D ^ 2 < n) (hhi : n ≤ D ^ 8) (hclr : headClearPred (D ^ 2) n) :
    1 ≤ bigOmega n ∧ bigOmega n ≤ 3 ∧ 1 ≤ omega5UP n ∧ omega5UP n ≤ bigOmega n := by
  have hDsq := Nat.one_le_pow 2 D hD; have hn2 : 2 ≤ n := by linarith
  have hcut : D ^ 8 < (D ^ 2 + 1) ^ 4 := by
    rw [show (D ^ 2 + 1) ^ 4 = D ^ 8 + (4 * D ^ 6 + 6 * D ^ 4 + 4 * D ^ 2 + 1) by ring]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have hlt4 := (common_cutoff_residual_allK (by linarith) hhi (Nat.one_mul n) hclr hcut).1
  obtain ⟨hω1, hωle⟩ := omega5UP_pos_and_le_bigOmega hn2
  exact ⟨hω1.trans hωle, Nat.le_of_lt_succ hlt4, hω1, hωle⟩

/-- On the square-cutoff ERH window `(D^2, D^4]`, every `D^2`-rough integer is strictly prime (`Ω = 1`). -/
theorem squareCutoff_erh_window_pure_primes_zero_P2 {D n : ℕ} (hD : 1 ≤ D)
    (hlo : D ^ 2 < n) (hhi : n ≤ D ^ 4) (hclr : headClearPred (D ^ 2) n) :
    bigOmega n = 1 ∧ n.Prime := by
  have hDsq := Nat.one_le_pow 2 D hD; have hn2 : 2 ≤ n := by linarith
  have hcut : D ^ 4 < (D ^ 2 + 1) ^ 2 := by
    rw [show (D ^ 2 + 1) ^ 2 = D ^ 4 + (2 * D ^ 2 + 1) by ring]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have hlt2 := (common_cutoff_residual_allK (by linarith) hhi (Nat.one_mul n) hclr hcut).1
  obtain ⟨hω1, hωle⟩ := omega5UP_pos_and_le_bigOmega hn2
  have hΩ1 : bigOmega n = 1 := le_antisymm (Nat.le_of_lt_succ hlt2) (hω1.trans hωle)
  exact ⟨hΩ1, bigOmega_eq_one_imp_prime hn2 hΩ1⟩

/-- Zero split primes in `(D^2, D^8]` iff right-half-plane extinction holds (`χ(minFac n) ≠ 1`). -/
theorem no_split_prime_iff_rhp_extinct {D : ℕ} {χ : ℕ → ℤ} (hD : 1 ≤ D) :
    (∀ p : ℕ, p.Prime → D ^ 2 < p → p ≤ D ^ 8 → χ p ≠ 1) ↔
      (∀ n : ℕ, D ^ 2 < n → n ≤ D ^ 8 → headClearPred (D ^ 2) n → Nat.Coprime n D → χ n.minFac ≠ 1) := by
  constructor
  · intro hno n hlo hhi hclr _hcop
    have hDsq := Nat.one_le_pow 2 D hD; have hpr := Nat.minFac_prime (show n ≠ 1 by linarith)
    exact hno n.minFac hpr (lt_of_not_ge fun hle => hclr n.minFac hpr hle (Nat.minFac_dvd n))
      ((Nat.le_of_dvd (by linarith) (Nat.minFac_dvd n)).trans hhi)
  · intro hrhp p hp hlo hhi
    obtain ⟨hclr, hcop⟩ := prime_headClear_and_coprime_of_gt_sq hD hp hlo
    simpa only [hp.minFac_eq] using hrhp p hlo hhi hclr hcop

/-- **8-Octant Right-Half-Plane Extinction & `Q3 (-,-)` Split-Lighthouse Trap:**
    Zero split primes in `(D^2, D^8]` iff across `V_{D^2}((D^2, D^8])` coprime to `D`,
    `χ(minFac n) = -1` and every `χ n = 1` integer lies in `Q3 (-,-) = P-2 ∪ SQ-A` (`Ω = 2`,
    equal Unit/Squares charts, `2^Ω - 4 = 0`, and `Squarefree → 2^ω - 4 = 0`). -/
theorem eightOctant_rightHalfPlane_extinction_iff_no_split_prime {D : ℕ} {χ : ℕ → ℤ}
    (hD : 1 ≤ D) (hχ : CompMultSignChar D χ) :
    (∀ p : ℕ, p.Prime → D ^ 2 < p → p ≤ D ^ 8 → χ p ≠ 1) ↔
      (∀ n : ℕ, D ^ 2 < n → n ≤ D ^ 8 → headClearPred (D ^ 2) n → Nat.Coprime n D →
        χ n.minFac = -1 ∧ (χ n = 1 →
          bigOmega n = 2 ∧ n.minFac.Prime ∧ (n / n.minFac).Prime ∧ n = n.minFac * (n / n.minFac) ∧
          unitProcessionChart n = squaresProcessionChart n ∧ χ n.minFac = -1 ∧ χ (n / n.minFac) = -1 ∧
          eightOctantSignChart χ n = (-1, -1, 1) ∧ octantParity (eightOctantSignChart χ n) = 1 ∧
          eightOctantSignChart χ n ∈ evenParityOctants ∧ twoPowBigOmegaSubFour n = 0 ∧
          (Squarefree n → phiOddSquarefreeSelector n = 0))) := by
  constructor
  · intro hno n hlo hhi hclr hcop
    have hDsq := Nat.one_le_pow 2 D hD; have hn2 : 2 ≤ n := (by linarith); have hn1 : 1 ≤ n := (by linarith)
    have hpr_m := Nat.minFac_prime (show n ≠ 1 by linarith); have hdvd_m := Nat.minFac_dvd n
    have hm_neg : χ n.minFac = -1 :=
      (hχ.coprime_sign n.minFac (hcop.coprime_dvd_left hdvd_m)).resolve_left
        ((no_split_prime_iff_rhp_extinct (χ := χ) hD).mp hno n hlo hhi hclr hcop)
    refine ⟨hm_neg, fun hχn1 => ?_⟩
    have hinert : ∀ p ∈ primeDivisorSupport n, χ p = -1 := fun p hp => by
      obtain ⟨hpr, hdvd⟩ := (mem_primeDivisorSupport_iff hn1).mp hp
      exact (hχ.coprime_sign p (hcop.coprime_dvd_left hdvd)).resolve_left
        (hno p hpr (lt_of_not_ge fun hle => hclr p hpr hle hdvd) ((Nat.le_of_dvd hn1 hdvd).trans hhi))
    have hsign := compMultSignChar_eq_negOne_pow_bigOmega hχ hn1 hinert
    obtain ⟨hΩ1, hΩ3, _, _⟩ := fourthRoot_erh_carrier_omega_le_three hD hlo hhi hclr
    have hΩ2 : bigOmega n = 2 := by
      rcases eq_or_lt_of_le hΩ1 with h1 | hgt1
      · rw [← h1, hχn1] at hsign; norm_num at hsign
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt1) with h2 | hgt2
        · exact h2.symm
        · rw [le_antisymm hΩ3 (Nat.succ_le_of_lt hgt2), hχn1] at hsign; norm_num at hsign
    obtain ⟨p, q, hp, hq, hpq, hnpq⟩ := (bigOmega_two_factor_unique hn2).mp hΩ2
    have hmin_eq : n.minFac = p := hnpq ▸ (minFac_and_gpfOf_semiprime hp hq hpq).1
    have hdiv_eq : n / n.minFac = q := by rw [hmin_eq, hnpq, Nat.mul_div_cancel_left q hp.pos]
    have hrecon : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hdvd_m).symm
    have hdiv_neg : χ (n / n.minFac) = -1 := by
      have hmul : χ n = χ n.minFac * χ (n / n.minFac) := by conv_lhs => rw [hrecon]; exact hχ.map_mul _ _
      rw [hχn1, hm_neg] at hmul; linarith
    have hoct : eightOctantSignChart χ n = (-1, -1, 1) := by unfold eightOctantSignChart; rw [hm_neg, hdiv_neg]
    refine ⟨hΩ2, hpr_m, hdiv_eq ▸ hq, hrecon, (same_processions_iff_semiprime_or_prime_cube hn2).mpr (Or.inl hΩ2),
      hm_neg, hdiv_neg, hoct, by rw [hoct]; norm_num [octantParity], by rw [hoct]; simp [evenParityOctants],
      by unfold twoPowBigOmegaSubFour; rw [hΩ2]; norm_num, fun hsq => ?_⟩
    have hne : p ≠ q := fun heq => hp.ne_one (Nat.isUnit_iff.mp (hsq p (by rw [hnpq, ← heq])))
    have hsupp : primeDivisorSupport n = {p, q} := by
      ext r; rw [mem_primeDivisorSupport_iff hn1, Finset.mem_insert, Finset.mem_singleton, hnpq]
      exact ⟨fun ⟨hr, hdvd⟩ => (hr.dvd_mul.mp hdvd).elim
          (fun h => Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp).mp h))
          (fun h => Or.inr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h)),
        fun h => h.elim (by rintro rfl; exact ⟨hp, dvd_mul_right r q⟩) (by rintro rfl; exact ⟨hq, dvd_mul_left r p⟩)⟩
    have hω2 : omega5UP n = 2 := by change (primeDivisorSupport n).card = 2; rw [hsupp, Finset.card_pair hne]
    unfold phiOddSquarefreeSelector; rw [hω2]; norm_num
  · intro hrhs p hp hlo hhi
    obtain ⟨hclr, hcop⟩ := prime_headClear_and_coprime_of_gt_sq hD hp hlo
    have hneg := (hrhs p hlo hhi hclr hcop).1; rw [hp.minFac_eq] at hneg; rw [hneg]; norm_num

/-- Exact `SQ-A` vs. `P-2` contrast: `2^Ω(p^2) - 4 = 0` yet `Φ_odd(p^2) = 2^ω(p^2) - 4 = -2`. -/
theorem sqa_primeSq_twoPowBigOmega_zero_and_phiOdd_negTwo {p : ℕ} (hp : p.Prime) :
    bigOmega (p * p) = 2 ∧ omega5UP (p * p) = 1 ∧ ¬ Squarefree (p * p) ∧
    twoPowBigOmegaSubFour (p * p) = 0 ∧ phiOddSquarefreeSelector (p * p) = -2 := by
  have hΩ : bigOmega (p * p) = 2 := by rw [bigOmega_mul_prime_gpf hp hp.pos, bigOmega_prime_eq_one hp]
  have hsupp : primeDivisorSupport (p * p) = {p} := by
    ext q; rw [mem_primeDivisorSupport_iff (Nat.mul_pos hp.pos hp.pos), Finset.mem_singleton]
    exact ⟨fun ⟨hq, hdvd⟩ => (hq.dvd_mul.mp hdvd).elim
        (fun h => (Nat.prime_dvd_prime_iff_eq hq hp).mp h) (fun h => (Nat.prime_dvd_prime_iff_eq hq hp).mp h),
      by rintro rfl; exact ⟨hp, dvd_mul_right q q⟩⟩
  have hω : omega5UP (p * p) = 1 := by change (primeDivisorSupport (p * p)).card = 1; rw [hsupp, Finset.card_singleton]
  exact ⟨hΩ, hω, fun hsq => hp.ne_one (Nat.isUnit_iff.mp (hsq p (dvd_refl (p * p)))),
    by unfold twoPowBigOmegaSubFour; rw [hΩ]; norm_num, by unfold phiOddSquarefreeSelector; rw [hω]; norm_num⟩

/-- On `(D^2, D^4]`, zero split primes leaves `R_+(D) = ∅` and `Q3 (-,-) = ∅` (all entries land in `Q2`). -/
theorem squareCutoff_erh_Q3_empty_and_split_empty_under_desert {D n : ℕ} {χ : ℕ → ℤ}
    (hD : 1 ≤ D) (hχ : CompMultSignChar D χ)
    (hnoSplit : ∀ p : ℕ, p.Prime → D ^ 2 < p → p ≤ D ^ 4 → χ p ≠ 1)
    (hlo : D ^ 2 < n) (hhi : n ≤ D ^ 4) (hclr : headClearPred (D ^ 2) n) (hcop : Nat.Coprime n D) :
    bigOmega n = 1 ∧ n.Prime ∧ χ n = -1 ∧ χ n ≠ 1 ∧ eightOctantSignChart χ n = (-1, 1, 1) ∧
    eightOctantSignChart χ n ≠ (-1, -1, 1) ∧ eightOctantSignChart χ n ∈ oddParityOctants := by
  obtain ⟨hΩ1, hpr⟩ := squareCutoff_erh_window_pure_primes_zero_P2 hD hlo hhi hclr
  have hneg : χ n = -1 := (hχ.coprime_sign n hcop).resolve_left (hnoSplit n hpr hlo hhi)
  have hoct : eightOctantSignChart χ n = (-1, 1, 1) := by
    unfold eightOctantSignChart; rw [hpr.minFac_eq, Nat.div_self hpr.pos, hneg, hχ.map_one]
  exact ⟨hΩ1, hpr, hneg, by rw [hneg]; norm_num, hoct, by rw [hoct]; norm_num,
    by rw [hoct]; simp [oddParityOctants]⟩

private theorem finset_prod_one_add_char {D : ℕ} {χ : ℕ → ℤ} (hχ : CompMultSignChar D χ)
    (S : Finset ℕ) : (∏ p ∈ S, (1 + χ p)) = ∑ T ∈ S.powerset, χ (∏ p ∈ T, p) := by
  induction S using Finset.induction with
  | empty => simp [hχ.map_one]
  | insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun t ht1 ht2 => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image]
    · rw [add_mul, one_mul, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun T hT => by
        rw [Finset.prod_insert (fun h => ha (Finset.mem_powerset.mp hT h)), hχ.map_mul]
    · intro T₁ hT₁ T₂ hT₂ heq
      simpa only [Finset.erase_insert (fun h => ha (Finset.mem_powerset.mp hT₁ h)),
        Finset.erase_insert (fun h => ha (Finset.mem_powerset.mp hT₂ h))] using
        congrArg (fun u => Finset.erase u a) heq

/-- Coprime multiplicativity, prime-power readout `1 + χ(p)`, and squarefree powerset sum of `r_D^{PX}`. -/
theorem pureDiscrete_primeEx_epstein_multiplicative_and_primePow {D : ℕ} {χ : ℕ → ℤ}
    (hχ : CompMultSignChar D χ) :
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
      pureDiscretePrimeExEpstein χ (a * b) = pureDiscretePrimeExEpstein χ a * pureDiscretePrimeExEpstein χ b) ∧
    (∀ p e : ℕ, p.Prime → 1 ≤ e → pureDiscretePrimeExEpstein χ (p ^ e) = 1 + χ p) ∧
    (∀ n : ℕ, pureDiscretePrimeExEpstein χ n = ∑ T ∈ (primeDivisorSupport n).powerset, χ (∏ p ∈ T, p)) := by
  refine ⟨?_, ?_, fun n => finset_prod_one_add_char hχ (primeDivisorSupport n)⟩
  · intro a b ha hb hcop
    have hsupp : primeDivisorSupport (a * b) = primeDivisorSupport a ∪ primeDivisorSupport b := by
      ext p; simp only [Finset.mem_union, mem_primeDivisorSupport_iff (by nlinarith : 1 ≤ a * b),
        mem_primeDivisorSupport_iff ha, mem_primeDivisorSupport_iff hb]
      exact ⟨fun ⟨hp, hd⟩ => (hp.dvd_mul.mp hd).elim (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩),
        fun h => h.elim (fun ⟨hp, hd⟩ => ⟨hp, dvd_mul_of_dvd_left hd b⟩) (fun ⟨hp, hd⟩ => ⟨hp, dvd_mul_of_dvd_right hd a⟩)⟩
    have hdisj : Disjoint (primeDivisorSupport a) (primeDivisorSupport b) :=
      Finset.disjoint_left.mpr fun p hpa hpb => by
        obtain ⟨hp, hda⟩ := (mem_primeDivisorSupport_iff ha).mp hpa
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hda ((mem_primeDivisorSupport_iff hb).mp hpb).2)
    unfold pureDiscretePrimeExEpstein; rw [hsupp, Finset.prod_union hdisj]
  · intro p e hp he
    have hsupp : primeDivisorSupport (p ^ e) = {p} := by
      ext q; rw [mem_primeDivisorSupport_iff (Nat.one_le_pow e p hp.pos), Finset.mem_singleton]
      exact ⟨fun ⟨hq, hd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd),
        by rintro rfl; exact ⟨hp, dvd_pow_self q (by linarith)⟩⟩
    unfold pureDiscretePrimeExEpstein; rw [hsupp, Finset.prod_singleton]

/-- **Pure-Discrete `PrimeEX` Epstein Dichotomy & `26-M3a` Unitary-Moment Weld:**
    `r_D^{PX}(n) = 2^{ω(n)}` on split-only `n`, `0` on inert-struck `n`, matching `triprimeUnitaryMoment`. -/
theorem pureDiscrete_primeEx_epstein_eq_twoPow_smallOmega {D n : ℕ} {χ : ℕ → ℤ}
    (hn : 1 ≤ n) (hχ : CompMultSignChar D χ) (hcop : Nat.Coprime n D) :
    ((∀ p : ℕ, p.Prime → p ∣ n → χ p = 1) → pureDiscretePrimeExEpstein χ n = (2 : ℤ) ^ (omega5UP n)) ∧
    ((∃ p : ℕ, p.Prime ∧ p ∣ n ∧ χ p = -1) → pureDiscretePrimeExEpstein χ n = 0) ∧
    (pureDiscretePrimeExEpstein χ n = (2 : ℤ) ^ (omega5UP n) ∨ pureDiscretePrimeExEpstein χ n = 0) ∧
    ((∀ p : ℕ, p.Prime → p ∣ n → χ p = 1) → 1 ≤ omega5UP n → omega5UP n ≤ 3 →
      (pureDiscretePrimeExEpstein χ n - 2) * (pureDiscretePrimeExEpstein χ n - 4) = triprimeUnitaryMoment n ∧
      (pureDiscretePrimeExEpstein χ n - 2) * (pureDiscretePrimeExEpstein χ n - 4) =
        if omega5UP n = 3 then 24 else 0) := by
  have hsplit : (∀ p : ℕ, p.Prime → p ∣ n → χ p = 1) →
      pureDiscretePrimeExEpstein χ n = (2 : ℤ) ^ (omega5UP n) := fun hall => by
    unfold pureDiscretePrimeExEpstein
    have hpt : ∀ p ∈ primeDivisorSupport n, (1 + χ p) = (2 : ℤ) := fun p hp => by
      obtain ⟨hpr, hdvd⟩ := (mem_primeDivisorSupport_iff hn).mp hp; rw [hall p hpr hdvd]; norm_num
    rw [Finset.prod_congr rfl hpt, Finset.prod_const]; rfl
  have hinert : (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ χ p = -1) → pureDiscretePrimeExEpstein χ n = 0 := by
    rintro ⟨p, hpr, hdvd, hneg⟩; unfold pureDiscretePrimeExEpstein
    exact Finset.prod_eq_zero ((mem_primeDivisorSupport_iff hn).mpr ⟨hpr, hdvd⟩) (by rw [hneg]; norm_num)
  have hdich : pureDiscretePrimeExEpstein χ n = (2 : ℤ) ^ (omega5UP n) ∨ pureDiscretePrimeExEpstein χ n = 0 := by
    by_cases hex : ∃ p ∈ primeDivisorSupport n, χ p = -1
    · obtain ⟨p, hp, hneg⟩ := hex; obtain ⟨hpr, hdvd⟩ := (mem_primeDivisorSupport_iff hn).mp hp
      exact Or.inr (hinert ⟨p, hpr, hdvd, hneg⟩)
    · exact Or.inl (hsplit fun p hpr hdvd => (hχ.coprime_sign p (hcop.coprime_dvd_left hdvd)).resolve_right
        fun hneg => hex ⟨p, (mem_primeDivisorSupport_iff hn).mpr ⟨hpr, hdvd⟩, hneg⟩)
  refine ⟨hsplit, hinert, hdich, fun hall hlo hhi => ?_⟩
  rw [hsplit hall]; exact ⟨rfl, triprime_unitary_moment_eq hlo hhi⟩

/-- Exact bridge linking `ShiftParitySplitCollisionAndFibGearBridge.liouvilleSign` to `bigOmega`. -/
theorem liouvilleSign_eq_negOne_pow_bigOmega {n : ℕ} (hn : 1 ≤ n) :
    liouvilleSign n = (-1 : ℤ) ^ (bigOmega n) := by
  unfold liouvilleSign; rw [factorization_sum_eq_bigOmega hn]

/-- `+2D` shift preserves odd parity, `D`-coprimality, and character value `χ`. -/
theorem shift2D_preserves_odd_and_coprime_and_char {D n : ℕ} {χ : ℕ → ℤ}
    (hχ : CompMultSignChar D χ) :
    (Odd n ↔ Odd (n + 2 * D)) ∧ (Odd D → Odd n → Odd (n + 2 * D)) ∧
    (Nat.Coprime n D ↔ Nat.Coprime (n + 2 * D) D) ∧ χ (n + 2 * D) = χ n := by
  have hodd_iff : Odd n ↔ Odd (n + 2 * D) :=
    ⟨fun ⟨k, hk⟩ => ⟨k + D, by linarith⟩,
     fun ⟨k, hk⟩ => ⟨k - D, by linarith [Nat.sub_add_cancel (show D ≤ k by linarith)]⟩⟩
  have hstep : ∀ a : ℕ, Nat.Coprime a D ↔ Nat.Coprime (a + D) D := fun a =>
    ⟨fun hc => by rw [add_comm]; exact (Nat.coprime_self_add_right.mpr hc.symm).symm,
     fun hc => by rw [add_comm] at hc; exact (Nat.coprime_self_add_right.mp hc.symm).symm⟩
  have h2D : n + 2 * D = (n + D) + D := by ring
  exact ⟨hodd_iff, fun _ hn => hodd_iff.mp hn, by rw [h2D]; exact (hstep n).trans (hstep (n + D)),
    by rw [h2D, hχ.periodic (n + D), hχ.periodic n]⟩

/-- **Explicit `+2D` Odd-Parity Rough-Flip Split-Prime Collision Theorem:**
    For `D ≥ 1`, `CompMultSignChar D χ`, and `D^2`-rough `D`-coprime `n ≥ 1` whose `+2D` shift is
    `D^2`-rough with `Odd (Ω(n) + Ω(n + 2D))`, some split prime `p > D^2` divides `n * (n + 2D)`. -/
theorem oddD_shift2D_parity_flip_forces_split_prime_gt_Dsq {D n : ℕ} {χ : ℕ → ℤ}
    (_hD : 1 ≤ D) (hχ : CompMultSignChar D χ) (hn : 1 ≤ n) (hcop : Nat.Coprime n D)
    (hclr_n : headClearPred (D ^ 2) n) (hclr_shift : headClearPred (D ^ 2) (n + 2 * D))
    (hodd : Odd (bigOmega n + bigOmega (n + 2 * D))) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n * (n + 2 * D) ∧ D ^ 2 < p ∧ χ p = 1 := by
  have hshift := shift2D_preserves_odd_and_coprime_and_char (D := D) (n := n) hχ
  have hcop_mul : Nat.Coprime (n * (n + 2 * D)) D := hcop.mul_left (hshift.2.2.1.mp hcop)
  have hχ_sq : χ (n * (n + 2 * D)) = 1 := by
    rw [hχ.map_mul, hshift.2.2.2]; rcases hχ.coprime_sign n hcop with h | h <;> simp [h]
  have hprod_pos : 1 ≤ n * (n + 2 * D) := by nlinarith
  by_contra hnone
  have hinert : ∀ p ∈ primeDivisorSupport (n * (n + 2 * D)), χ p = -1 := fun p hp => by
    obtain ⟨hpr, hdvd⟩ := (mem_primeDivisorSupport_iff hprod_pos).mp hp
    have hgt : D ^ 2 < p := (hpr.dvd_mul.mp hdvd).elim
      (fun hdn => lt_of_not_ge fun hle => hclr_n p hpr hle hdn)
      (fun hds => lt_of_not_ge fun hle => hclr_shift p hpr hle hds)
    exact (hχ.coprime_sign p (hcop_mul.coprime_dvd_left hdvd)).resolve_left fun h1 => hnone ⟨p, hpr, hdvd, hgt, h1⟩
  have hχ_eq := compMultSignChar_eq_negOne_pow_bigOmega hχ hprod_pos hinert
  rw [bigOmega_mul_pos hn (by linarith : 1 ≤ n + 2 * D), hodd.neg_one_pow, hχ_sq] at hχ_eq
  norm_num at hχ_eq

/-- **Master `v3.1.0` Native ERH 8-Octant Extinction, `PrimeEX` Split-Unitary & `+2D` Parity Bundle.** -/
theorem v3_1_native_erh_eightOctant_extinction_split_unitary_bundle {D : ℕ} {χ : ℕ → ℤ}
    (hD : 1 ≤ D) (hχ : CompMultSignChar D χ) :
    (∀ n : ℕ, D ^ 2 < n → n ≤ D ^ 8 → headClearPred (D ^ 2) n →
      1 ≤ bigOmega n ∧ bigOmega n ≤ 3 ∧ 1 ≤ omega5UP n ∧ omega5UP n ≤ bigOmega n) ∧
    (∀ n : ℕ, D ^ 2 < n → n ≤ D ^ 4 → headClearPred (D ^ 2) n → bigOmega n = 1 ∧ n.Prime) ∧
    ((∀ p : ℕ, p.Prime → D ^ 2 < p → p ≤ D ^ 8 → χ p ≠ 1) ↔
      (∀ n : ℕ, D ^ 2 < n → n ≤ D ^ 8 → headClearPred (D ^ 2) n → Nat.Coprime n D →
        χ n.minFac = -1 ∧ (χ n = 1 → bigOmega n = 2 ∧ n.minFac.Prime ∧ (n / n.minFac).Prime ∧
          n = n.minFac * (n / n.minFac) ∧ unitProcessionChart n = squaresProcessionChart n ∧
          χ n.minFac = -1 ∧ χ (n / n.minFac) = -1 ∧ eightOctantSignChart χ n = (-1, -1, 1) ∧
          octantParity (eightOctantSignChart χ n) = 1 ∧ eightOctantSignChart χ n ∈ evenParityOctants ∧
          twoPowBigOmegaSubFour n = 0 ∧ (Squarefree n → phiOddSquarefreeSelector n = 0)))) ∧
    (∀ p : ℕ, p.Prime → twoPowBigOmegaSubFour (p * p) = 0 ∧
      phiOddSquarefreeSelector (p * p) = -2 ∧ ¬ Squarefree (p * p)) ∧
    ((∀ p : ℕ, p.Prime → D ^ 2 < p → p ≤ D ^ 4 → χ p ≠ 1) →
      ∀ n : ℕ, D ^ 2 < n → n ≤ D ^ 4 → headClearPred (D ^ 2) n → Nat.Coprime n D →
        χ n = -1 ∧ eightOctantSignChart χ n = (-1, 1, 1)) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.Coprime n D →
      ((∀ p : ℕ, p.Prime → p ∣ n → χ p = 1) → pureDiscretePrimeExEpstein χ n = (2 : ℤ) ^ (omega5UP n)) ∧
      ((∃ p : ℕ, p.Prime ∧ p ∣ n ∧ χ p = -1) → pureDiscretePrimeExEpstein χ n = 0)) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.Coprime n D → headClearPred (D ^ 2) n → headClearPred (D ^ 2) (n + 2 * D) →
      Odd (bigOmega n + bigOmega (n + 2 * D)) → ∃ p : ℕ, p.Prime ∧ p ∣ n * (n + 2 * D) ∧ D ^ 2 < p ∧ χ p = 1) ∧
    ((∀ p : ℕ, p.Prime → D ^ 2 < p → p ≤ D ^ 8 → χ p ≠ 1) →
      ∀ n : ℕ, 1 ≤ n → n + 2 * D ≤ D ^ 8 → Nat.Coprime n D →
        headClearPred (D ^ 2) n → headClearPred (D ^ 2) (n + 2 * D) → ¬ Odd (bigOmega n + bigOmega (n + 2 * D))) := by
  refine ⟨fun _ hlo hhi hclr => fourthRoot_erh_carrier_omega_le_three hD hlo hhi hclr,
    fun _ hlo hhi hclr => squareCutoff_erh_window_pure_primes_zero_P2 hD hlo hhi hclr,
    eightOctant_rightHalfPlane_extinction_iff_no_split_prime hD hχ,
    fun _ hp => let h := sqa_primeSq_twoPowBigOmega_zero_and_phiOdd_negTwo hp; ⟨h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩,
    fun hno _ hlo hhi hclr hcop =>
      let h := squareCutoff_erh_Q3_empty_and_split_empty_under_desert hD hχ hno hlo hhi hclr hcop; ⟨h.2.2.1, h.2.2.2.2.1⟩,
    fun _ hn hcop => let h := pureDiscrete_primeEx_epstein_eq_twoPow_smallOmega hn hχ hcop; ⟨h.1, h.2.1⟩,
    fun _ hn hcop hcn hcs hodd => oddD_shift2D_parity_flip_forces_split_prime_gt_Dsq hD hχ hn hcop hcn hcs hodd,
    fun hno n hn hle hcop hcn hcs hodd => ?_⟩
  obtain ⟨p, hpr, hdvd, hgt, h1⟩ := oddD_shift2D_parity_flip_forces_split_prime_gt_Dsq hD hχ hn hcop hcn hcs hodd
  exact hno p hpr hgt ((hpr.dvd_mul.mp hdvd).elim
    (fun hdn => (Nat.le_of_dvd hn hdn).trans (by linarith))
    (fun hds => (Nat.le_of_dvd (by linarith) hds).trans hle)) h1

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NativeERHEightOctantExtinctionAndSplitUnitaryBridge
