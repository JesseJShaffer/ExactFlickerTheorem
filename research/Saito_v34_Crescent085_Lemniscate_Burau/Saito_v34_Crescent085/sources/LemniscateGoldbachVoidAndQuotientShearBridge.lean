module

public import Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
public import Goldbach.Research.PairedContinuation.FourQuadrantToroidalGridAndEightOctantFactorBridge
public import Goldbach.Research.PairedContinuation.SeventeenVersionPn1AndResidueExtractionBridge
public import Operations.OMC.OMC5iBER_Definition

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LemniscateGoldbachVoidAndQuotientShearBridge

@[expose] public section

open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
  (normSq3D inv3D inv3D_divisorHyperbola_to_lemniscate)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourQuadrantToroidalGridAndEightOctantFactorBridge
  (FourQuadrantSignedGrid fourQuadRecon fourQuadFlip ofSignedGridCoordToFourQuad
   fourQuad_diagonal_bangZero_flip_involutive fourQuad_toroidal_seam_duality)
open ExactFlickerTheorem.Topologies.SignedCoordinateGridTopology (toSignedGridCoord)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness mkWaveShearQuotientWitness zeroFiberHit_iff_dvd)
open ExactFlickerTheorem.Operations.OMC.OMC5iBER_Definition
  (omcActiveObstructionOwners omc_fundamental_obstruction_conservation_and_adapterA)
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
  (gpfOf gpfOf_prime_and_dvd mem_primeSupport_le_gpfOf mem_primeSupportFinset_iff)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec eDepthExec_spec)

/-!
# `26-M2a` — Lemniscate Goldbach Outer-Lobe Void, `#013/#066` Quotient-Shear `S_unbal` & Saito V12/V13 Bridge

Pure discrete `ℕ / ℤ / ℚ` opt-in `LAW-4` / `LAW-5` bridge (`0` continuous imports, `0` square roots):
1. **`V3.1-GB-01` Pure-`ℚ` `inv3D` Outer-Lobe Void Goldbach `PA-PA` Separation:**
   `outerLobeDivisorWitness R x`, `inv3D`/`normSq3D` lemniscate weld, primality ↔ empty outer-lobe void,
   bilateral `PA-PA` / `A_miss` / `C-P` / `CC` separation, `#067` active-owner equivalence, and
   `24-M5` 4-Quadrant `!0` carry-free reflection compatibility;
2. **`#013/#066` `GPF > √E` Quotient-Shear `S_unbal` Isolation & `0` Square Rails Above `√E`:**
   `E < q * q`, `¬ (q * q ∣ x)`, `eDepthExec x q ≤ 1`, cofactor `x / q ≤ E.sqrt < q`, unique large prime
   `gpfOf x = q`, composite `x.minFac ≤ x / q ≤ E.sqrt < q`, and full `#013` `WaveShearQuotientWitness` lift;
3. **Saito V12/V13 `Pven` Owner Selector & Two-Clock Exact Union (`goldbach.md`):**
   `((ℓ * k).minFac = ℓ ↔ k.Prime)` on `ℓ ≤ k < ℓ * ℓ`, V13 two-clock containment + reflected Goldbach
   `2 * M - ℓ * k`, and exact two-clock union iff characterization on `Nat.Coprime x 6`.
-/

-- SECTION 1: `V3.1-GB-01` PURE-`ℚ` `inv3D` OUTER-LOBE VOID & `24-M5` REFLECTION

/-- Pure-`ℚ` outer-lobe divisor witness under `inv3D R`: `x = d * q` admits a divisor point strictly outside
    the trivial-divisor lemniscate radius `R ^ 2 / (1 + (d * q) ^ 2)`. -/
def outerLobeDivisorWitness (R : ℚ) (x : ℕ) : Prop :=
  ∃ d q : ℕ, 1 ≤ d ∧ 1 ≤ q ∧ x = d * q ∧
    R ^ 2 / (1 + (d * q : ℚ) ^ 2) < R ^ 2 / ((d : ℚ) ^ 2 + (q : ℚ) ^ 2)

/-- Exact pure-`ℚ` outer-lobe radius threshold (`0 √`): for `R > 0`, `1 ≤ d`, `1 ≤ q`,
    `(d, q)` lands strictly outside the trivial-divisor circle iff `1 < d ∧ 1 < q`. -/
theorem outerLobe_radius_strict_iff {R : ℚ} (hR : 0 < R) {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    (1 < d ∧ 1 < q) ↔
      R ^ 2 / (1 + (d * q : ℚ) ^ 2) < R ^ 2 / ((d : ℚ) ^ 2 + (q : ℚ) ^ 2) := by
  have hRsq : 0 < R ^ 2 := sq_pos_of_pos hR
  have hdQ : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hqQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hden1 : (0 : ℚ) < (d : ℚ) ^ 2 + (q : ℚ) ^ 2 := by nlinarith
  have hden2 : (0 : ℚ) < 1 + ((d : ℚ) * (q : ℚ)) ^ 2 := by nlinarith
  have hdiff : 1 + ((d : ℚ) * (q : ℚ)) ^ 2 - ((d : ℚ) ^ 2 + (q : ℚ) ^ 2) =
      ((d : ℚ) ^ 2 - 1) * ((q : ℚ) ^ 2 - 1) := by ring
  have hdiv_iff : R ^ 2 / (1 + ((d : ℚ) * (q : ℚ)) ^ 2) < R ^ 2 / ((d : ℚ) ^ 2 + (q : ℚ) ^ 2) ↔
      (d : ℚ) ^ 2 + (q : ℚ) ^ 2 < 1 + ((d : ℚ) * (q : ℚ)) ^ 2 := by
    rw [div_lt_div_iff₀ hden2 hden1]; exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  rw [hdiv_iff]
  constructor
  · rintro ⟨hd1, hq1⟩
    have hd2 : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hd1
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast Nat.succ_le_of_lt hq1
    have hpos : (0 : ℚ) < ((d : ℚ) ^ 2 - 1) * ((q : ℚ) ^ 2 - 1) :=
      mul_pos (by nlinarith) (by nlinarith)
    linarith [hdiff]
  · intro hlt
    have hpos : (0 : ℚ) < ((d : ℚ) ^ 2 - 1) * ((q : ℚ) ^ 2 - 1) := by linarith [hdiff]
    refine ⟨lt_of_le_of_ne hd (fun hd1 => by rw [← hd1] at hpos; norm_num at hpos),
      lt_of_le_of_ne hq (fun hq1 => by rw [← hq1] at hpos; norm_num at hpos)⟩

/-- Direct `inv3D` / `normSq3D` lemniscate bridge (`ComplexOMCAndRational3DInversionBridge`):
    connects `outerLobeDivisorWitness` to inverted squared norms and the divisor lemniscate curve. -/
theorem inv3D_divisor_point_normSq_and_lemniscate (R : ℚ) {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    normSq3D (inv3D R ((d : ℚ), (q : ℚ), 0)) = R ^ 2 / ((d : ℚ) ^ 2 + (q : ℚ) ^ 2) ∧
    normSq3D (inv3D R (1, ((d * q : ℕ) : ℚ), 0)) = R ^ 2 / (1 + (d * q : ℚ) ^ 2) ∧
    (let (X, Y, _) := inv3D R ((d : ℚ), (q : ℚ), 0);
      (X ^ 2 + Y ^ 2) ^ 2 = (R ^ 2 / ((d * q : ℕ) : ℚ)) * X * Y) ∧
    (0 < R → ((1 < d ∧ 1 < q) ↔
      normSq3D (inv3D R (1, ((d * q : ℕ) : ℚ), 0)) < normSq3D (inv3D R ((d : ℚ), (q : ℚ), 0)))) := by
  have hdQ : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hqQ : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hden1 : (d : ℚ) ^ 2 + (q : ℚ) ^ 2 ≠ 0 := by nlinarith
  have hden2 : (1 : ℚ) + ((d : ℚ) * (q : ℚ)) ^ 2 ≠ 0 := by nlinarith
  have hN0 : ((d * q : ℕ) : ℚ) ≠ 0 := by push_cast; nlinarith
  have hns1 : normSq3D (inv3D R ((d : ℚ), (q : ℚ), 0)) = R ^ 2 / ((d : ℚ) ^ 2 + (q : ℚ) ^ 2) := by
    simp only [inv3D, normSq3D]; field_simp [hden1]; ring
  have hns2 : normSq3D (inv3D R (1, ((d * q : ℕ) : ℚ), 0)) = R ^ 2 / (1 + (d * q : ℚ) ^ 2) := by
    simp only [inv3D, normSq3D]; push_cast; field_simp [hden2]; ring
  have hlem := inv3D_divisorHyperbola_to_lemniscate R ((d * q : ℕ) : ℚ) (d : ℚ) (q : ℚ) hN0 (by push_cast; rfl)
  exact ⟨hns1, hns2, hlem, fun hR => by rw [hns1, hns2]; exact outerLobe_radius_strict_iff hR hd hq⟩

private theorem composite_iff_outerLobeDivisorWitness {R : ℚ} (hR : 0 < R) {x : ℕ} (hx : 2 ≤ x) :
    ¬ x.Prime ↔ outerLobeDivisorWitness R x := by
  constructor
  · intro hnp
    set d := x.minFac; set q := x / d
    have hd_pr : d.Prime := Nat.minFac_prime (by linarith)
    have hdq : d * q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
    have hd1 : 1 < d := lt_of_lt_of_le (by norm_num) hd_pr.two_le
    have hq_pos : 1 ≤ q := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hdq; linarith
    have hq1 : 1 < q := lt_of_le_of_ne hq_pos fun h1 => hnp (by rw [← hdq, ← h1, mul_one]; exact hd_pr)
    exact ⟨d, q, hd1.le, hq1.le, hdq.symm, (outerLobe_radius_strict_iff hR hd1.le hq1.le).mp ⟨hd1, hq1⟩⟩
  · rintro ⟨d, q, hd, hq, hmul, hlt⟩ hpr
    obtain ⟨hd1, hq1⟩ := (outerLobe_radius_strict_iff hR hd hq).mpr hlt
    rcases hpr.eq_one_or_self_of_dvd d ⟨q, hmul⟩ with rfl | rfl
    · exact lt_irrefl 1 hd1
    · have hq_eq : q = 1 := mul_left_cancel₀ hpr.ne_zero (by rw [← hmul, mul_one])
      rw [hq_eq] at hq1; exact lt_irrefl 1 hq1

/-- Pure-`ℚ` outer-lobe primality characterization (`0 √`): `x ≥ 2` is prime iff its outer lobe is void. -/
theorem prime_iff_empty_outerLobe_void {R : ℚ} (hR : 0 < R) {x : ℕ} (hx : 2 ≤ x) :
    x.Prime ↔ ¬ outerLobeDivisorWitness R x := by
  have hiff := composite_iff_outerLobeDivisorWitness hR hx
  exact ⟨fun hpr hw => hiff.mpr hw hpr, fun hnw => by by_contra hnp; exact hnw (hiff.mp hnp)⟩

/-- **`V3.1-GB-01` Goldbach `PA-PA` Bilateral Empty Outer-Lobe Void Equivalence (`0 √`):** -/
theorem goldbach_papa_iff_bilateral_empty_outerLobe_void
    {R : ℚ} (hR : 0 < R) {E a : ℕ} (ha : 2 ≤ a) (haE : a + 2 ≤ E) :
    (a.Prime ∧ (E - a).Prime) ↔
      (¬ outerLobeDivisorWitness R a ∧ ¬ outerLobeDivisorWitness R (E - a)) := by
  have hEa : 2 ≤ E - a := by have := Nat.sub_add_cancel (by linarith : a ≤ E); linarith
  exact and_congr (prime_iff_empty_outerLobe_void hR ha) (prime_iff_empty_outerLobe_void hR hEa)

/-- **Pure-`ℚ` OMC 4-Channel Separation (`PA-PA` / `A_miss` / `C-P` / `CC`), `#067` Active-Owner Weld,
    `inv3D` Lemniscate & `24-M5` 4-Quadrant `!0` Carry-Free Reflection Compatibility:** -/
theorem goldbach_omc_channels_and_fourQuad_reflection
    {R : ℚ} (hR : 0 < R) {A E a : ℕ} (hA : 1 ≤ A) (ha : 2 ≤ a) (haE : a + 2 ≤ E) :
    (outerLobeDivisorWitness R a ↔ (omcActiveObstructionOwners a).Nonempty) ∧
    (outerLobeDivisorWitness R (E - a) ↔ (omcActiveObstructionOwners (E - a)).Nonempty) ∧
    (a.Prime ∧ ¬ (E - a).Prime → ¬ outerLobeDivisorWitness R a ∧ outerLobeDivisorWitness R (E - a)) ∧
    (¬ a.Prime ∧ (E - a).Prime → outerLobeDivisorWitness R a ∧ ¬ outerLobeDivisorWitness R (E - a)) ∧
    (¬ a.Prime ∧ ¬ (E - a).Prime → outerLobeDivisorWitness R a ∧ outerLobeDivisorWitness R (E - a)) ∧
    (let (Xa, Ya, _) := inv3D R (1, (a : ℚ), 0); (Xa ^ 2 + Ya ^ 2) ^ 2 = (R ^ 2 / (a : ℚ)) * Xa * Ya) ∧
    (let (Xb, Yb, _) := inv3D R (1, ((E - a : ℕ) : ℚ), 0);
      (Xb ^ 2 + Yb ^ 2) ^ 2 = (R ^ 2 / ((E - a : ℕ) : ℚ)) * Xb * Yb) ∧
    (let c_a := ofSignedGridCoordToFourQuad (toSignedGridCoord A (a : ℤ));
      fourQuadFlip (fourQuadFlip c_a) = c_a ∧
      (fourQuadFlip c_a).t_wave = -c_a.t_wave ∧ (fourQuadFlip c_a).r_slot = -c_a.r_slot ∧
      fourQuadRecon c_a = (a : ℤ) ∧ (E : ℤ) + fourQuadRecon (fourQuadFlip c_a) = ((E - a : ℕ) : ℤ)) ∧
    (∀ M : ℕ, E = 2 * M →
      let c_off := ofSignedGridCoordToFourQuad (toSignedGridCoord A ((M : ℤ) - (a : ℤ)));
      (fourQuadFlip c_off).t_wave = -c_off.t_wave ∧ (fourQuadFlip c_off).r_slot = -c_off.r_slot ∧
      (M : ℤ) + fourQuadRecon c_off = ((E - a : ℕ) : ℤ) ∧
      (M : ℤ) + fourQuadRecon (fourQuadFlip c_off) = (a : ℤ)) := by
  have hsub_le : a ≤ E := by linarith
  have hEa : 2 ≤ E - a := by have := Nat.sub_add_cancel hsub_le; linarith
  have hca := composite_iff_outerLobeDivisorWitness hR ha
  have hcb := composite_iff_outerLobeDivisorWitness hR hEa
  have hpa := prime_iff_empty_outerLobe_void hR ha
  have hpb := prime_iff_empty_outerLobe_void hR hEa
  have homc_a : omcActiveObstructionOwners a = ∅ ↔ a.Prime :=
    (omc_fundamental_obstruction_conservation_and_adapterA (M := 5) (c := a) (q := 2) (by norm_num) ha (by norm_num)).2.1
  have homc_b : omcActiveObstructionOwners (E - a) = ∅ ↔ (E - a).Prime :=
    (omc_fundamental_obstruction_conservation_and_adapterA (M := 5) (c := E - a) (q := 2) (by norm_num) hEa (by norm_num)).2.1
  have haQ0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by linarith : a ≠ 0)
  have hbQ0 : ((E - a : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by linarith : E - a ≠ 0)
  have hdu := (fourQuad_toroidal_seam_duality hA).2.2.1
  refine ⟨?_, ?_, fun ⟨h1, h2⟩ => ⟨hpa.mp h1, hcb.mp h2⟩, fun ⟨h1, h2⟩ => ⟨hca.mp h1, hpb.mp h2⟩,
    fun ⟨h1, h2⟩ => ⟨hca.mp h1, hcb.mp h2⟩,
    inv3D_divisorHyperbola_to_lemniscate R (a : ℚ) 1 (a : ℚ) haQ0 (one_mul _),
    inv3D_divisorHyperbola_to_lemniscate R ((E - a : ℕ) : ℚ) 1 ((E - a : ℕ) : ℚ) hbQ0 (one_mul _), ?_, ?_⟩
  · rw [← hca, Finset.nonempty_iff_ne_empty, not_iff_not]; exact homc_a.symm
  · rw [← hcb, Finset.nonempty_iff_ne_empty, not_iff_not]; exact homc_b.symm
  · set c_a := ofSignedGridCoordToFourQuad (toSignedGridCoord A (a : ℤ))
    have hfl := fourQuad_diagonal_bangZero_flip_involutive c_a
    have hrec : fourQuadRecon c_a = (a : ℤ) := (hdu (a : ℤ)).1
    exact ⟨hfl.1, hfl.2.1, hfl.2.2.1, hrec, by rw [hfl.2.2.2.1, hrec, Int.ofNat_sub hsub_le]; ring⟩
  · intro M hEM
    set c_off := ofSignedGridCoordToFourQuad (toSignedGridCoord A ((M : ℤ) - (a : ℤ)))
    have hfl := fourQuad_diagonal_bangZero_flip_involutive c_off
    have hrec : fourQuadRecon c_off = (M : ℤ) - (a : ℤ) := (hdu ((M : ℤ) - (a : ℤ))).1
    exact ⟨hfl.2.1, hfl.2.2.1, by rw [hrec, Int.ofNat_sub hsub_le, hEM]; push_cast; ring,
      by rw [hfl.2.2.2.1, hrec]; ring⟩

-- SECTION 2: `#013/#066` `GPF > √E` QUOTIENT-SHEAR `S_unbal` & `0` SQUARE RAILS

/-- **Zero Square Rails Above `√E`:** any prime `q > E.sqrt` satisfies `E < q * q`, cannot divide any
    `1 ≤ x ≤ E` twice (`¬ (q * q ∣ x)`), and has exact `q`-adic depth `eDepthExec x q ≤ 1`. -/
theorem zero_square_rails_above_sqrt {E x q : ℕ}
    (hx1 : 1 ≤ x) (hxE : x ≤ E) (hq : q.Prime) (hsqrt : E.sqrt < q) :
    E < q * q ∧ ¬ (q * q ∣ x) ∧ eDepthExec x q ≤ 1 := by
  have hsq1 : E.sqrt + 1 ≤ q := Nat.succ_le_of_lt hsqrt
  have hEq : E < q * q := lt_of_lt_of_le (Nat.lt_succ_sqrt E) (Nat.mul_le_mul hsq1 hsq1)
  have hndvd : ¬ (q * q ∣ x) := fun hd => by linarith [Nat.le_of_dvd (by linarith) hd]
  have hdep : eDepthExec x q ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ eDepthExec x q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    have hsq_dvd : q * q ∣ q ^ eDepthExec x q := by rw [← pow_two]; exact Nat.pow_dvd_pow q h2
    exact hndvd (dvd_trans hsq_dvd (eDepthExec_spec hx1 hq.two_le).1)
  exact ⟨hEq, hndvd, hdep⟩

/-- **`#013/#066` Unbalanced Large-Prime `GPF > √E` Isolation (`S_unbal`):**
    a prime divisor `q > E.sqrt` of `1 ≤ x ≤ E` forces cofactor `x / q ≤ E.sqrt < q`, uniqueness of `q`
    above `E.sqrt`, `gpfOf x = q`, and for composite `x` traps `2 ≤ x / q` and `x.minFac ≤ x / q ≤ E.sqrt < q`. -/
theorem unbalanced_large_prime_unique_and_gpf {E x q : ℕ}
    (hx1 : 1 ≤ x) (hxE : x ≤ E) (hq : q.Prime) (hsqrt : E.sqrt < q) (hqx : q ∣ x) :
    x / q ≤ E.sqrt ∧ x / q < q ∧
    (∀ p : ℕ, p.Prime → p ∣ x → p ≤ q) ∧
    (∀ p : ℕ, p.Prime → p ∣ x → E.sqrt < p → p = q) ∧
    gpfOf x = q ∧
    (¬ x.Prime → 2 ≤ x / q ∧ x.minFac ≤ x / q ∧ x.minFac ≤ E.sqrt ∧ x.minFac < q) := by
  have hmul : q * (x / q) = x := Nat.mul_div_cancel' hqx
  have hx2 : 2 ≤ x := le_trans hq.two_le (Nat.le_of_dvd (by linarith) hqx)
  have hcof_le : x / q ≤ E.sqrt := by
    by_contra hgt
    have hE_lt : E < q * (x / q) := lt_of_lt_of_le (Nat.lt_succ_sqrt E)
      (Nat.mul_le_mul (Nat.succ_le_of_lt hsqrt) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)))
    linarith [hmul]
  have hcof_lt : x / q < q := lt_of_le_of_lt hcof_le hsqrt
  have huniq_gt : ∀ p : ℕ, p.Prime → p ∣ x → E.sqrt < p → p = q := by
    intro p hp hpx hps; by_contra hne
    have hpq_dvd : p * q ∣ x := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hpx hqx
    have hpq_le : p * q ≤ E := le_trans (Nat.le_of_dvd (by linarith) hpq_dvd) hxE
    have hE_lt : E < p * q := lt_of_lt_of_le (Nat.lt_succ_sqrt E)
      (Nat.mul_le_mul (Nat.succ_le_of_lt hps) (Nat.succ_le_of_lt hsqrt))
    linarith
  have hall_le : ∀ p : ℕ, p.Prime → p ∣ x → p ≤ q := fun p hp hpx =>
    (le_or_gt p E.sqrt).elim (fun hle => le_trans hle hsqrt.le) (fun hgt => (huniq_gt p hp hpx hgt).le)
  have hgpf : gpfOf x = q := by
    obtain ⟨hg_pr, hg_dvd, _⟩ := gpfOf_prime_and_dvd hx2
    exact le_antisymm (hall_le (gpfOf x) hg_pr hg_dvd)
      (mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff hx1).mpr ⟨hq, hqx⟩))
  refine ⟨hcof_le, hcof_lt, hall_le, huniq_gt, hgpf, fun hnp => ?_⟩
  have hcof_pos : 1 ≤ x / q := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; linarith
  have hcof2 : 2 ≤ x / q :=
    Nat.succ_le_of_lt (lt_of_le_of_ne hcof_pos fun h1 => hnp (by rw [← hmul, ← h1, mul_one]; exact hq))
  have hcm_pr : (x / q).minFac.Prime := Nat.minFac_prime (by linarith)
  have hcm_dvd_x : (x / q).minFac ∣ x := dvd_trans (Nat.minFac_dvd (x / q)) ⟨q, by rw [mul_comm, hmul]⟩
  have hmin_le : x.minFac ≤ x / q :=
    le_trans (Nat.minFac_le_of_dvd hcm_pr.two_le hcm_dvd_x) (Nat.minFac_le (by linarith))
  exact ⟨hcof2, hmin_le, le_trans hmin_le hcof_le, lt_of_le_of_lt hmin_le hcof_lt⟩

/-- **Full `#013` `WaveShearQuotientWitness` Lift of `S_unbal` (`GPF > √E`):**
    packages any `q > E.sqrt` divisor hit on `1 ≤ x ≤ E` into a coordinate-complete `(t_wave, r_slot, u_cof, 0)`
    carrier with `¬ (q ∣ W.u_cof)`, `W.u_cof ≤ E.sqrt < q`, and `gpfOf W.cardinal = q`. -/
theorem quotient_shear_sunbal_witness_isolation {A E x q : ℕ}
    (hA : 1 ≤ A) (hx1 : 1 ≤ x) (hxE : x ≤ E) (hq : q.Prime) (hsqrt : E.sqrt < q) (hqx : q ∣ x) :
    ∃ W : WaveShearQuotientWitness,
      W.A = A ∧ W.d = q ∧ W.cardinal = x ∧ W.isZeroFiberHit ∧
      W.u_cof = x / q ∧ W.u_cof ≤ E.sqrt ∧ W.u_cof < q ∧ ¬ (q ∣ W.u_cof) ∧
      gpfOf W.cardinal = q ∧
      (¬ x.Prime → 2 ≤ W.u_cof ∧ W.cardinal.minFac ≤ W.u_cof ∧ W.cardinal.minFac ≤ E.sqrt) := by
  obtain ⟨W, hWA, hWd, hWcard, hWqr⟩ := mkWaveShearQuotientWitness A hA q hq.pos x
  have hhit : W.isZeroFiberHit := (zeroFiberHit_iff_dvd W).mpr (by rw [hWd, hWcard]; exact hqx)
  have hucof : W.u_cof = x / q := congrArg Prod.fst hWqr
  have hu := unbalanced_large_prime_unique_and_gpf hx1 hxE hq hsqrt hqx
  have hndvd_u : ¬ (q ∣ W.u_cof) := fun ⟨m, hm⟩ =>
    (zero_square_rails_above_sqrt hx1 hxE hq hsqrt).2.1
      ⟨m, by rw [← Nat.mul_div_cancel' hqx, ← hucof, hm]; ring⟩
  exact ⟨W, hWA, hWd, hWcard, hhit, hucof, hucof ▸ hu.1, hucof ▸ hu.2.1, hndvd_u,
    hWcard ▸ hu.2.2.2.2.1, fun hnp => by obtain ⟨h1, h2, h3, _⟩ := hu.2.2.2.2.2 hnp; rw [hWcard, hucof]; exact ⟨h1, h2, h3⟩⟩

-- SECTION 3: SAITO V12/V13 `Pven` OWNER SELECTOR & TWO-CLOCK EXACT UNION

private theorem five_le_minFac_of_coprime_six {x : ℕ} (hx2 : 2 ≤ x) (hcop6 : Nat.Coprime x 6) :
    5 ≤ x.minFac := by
  set r := x.minFac
  have hr_pr : r.Prime := Nat.minFac_prime (by linarith)
  have hr_dvd : r ∣ x := Nat.minFac_dvd x
  have hnd2 : r ≠ 2 := fun h2 => by
    have hd : 2 ∣ Nat.gcd x 6 := Nat.dvd_gcd (h2 ▸ hr_dvd) (by norm_num)
    rw [hcop6.gcd_eq_one] at hd; linarith [Nat.le_of_dvd zero_lt_one hd]
  have hnd3 : r ≠ 3 := fun h3 => by
    have hd : 3 ∣ Nat.gcd x 6 := Nat.dvd_gcd (h3 ▸ hr_dvd) (by norm_num)
    rw [hcop6.gcd_eq_one] at hd; linarith [Nat.le_of_dvd zero_lt_one hd]
  have hnd4 : r ≠ 4 := fun h4 => by rw [h4] at hr_pr; norm_num at hr_pr
  by_contra hlt
  have hr_lt5 : r < 5 := Nat.lt_of_not_ge hlt
  have hr_ge2 : 2 ≤ r := hr_pr.two_le
  interval_cases r
  · exact hnd2 rfl
  · exact hnd3 rfl
  · exact hnd4 rfl

/-- **Saito V12 `Pven` Owner Selector (`goldbach.md`):**
    for prime `ℓ` and `ℓ ≤ k < ℓ * ℓ`, `ℓ` is the least prime factor of `ℓ * k` iff `k` is prime. -/
theorem lpf_prime_mul_eq_self_iff_prime {ℓ k : ℕ}
    (hℓ : ℓ.Prime) (hle : ℓ ≤ k) (hlt : k < ℓ * ℓ) :
    (ℓ * k).minFac = ℓ ↔ k.Prime := by
  have hk2 : 2 ≤ k := le_trans hℓ.two_le hle
  have hlk2 : 2 ≤ ℓ * k := by nlinarith [hℓ.two_le]
  constructor
  · intro hmin; by_contra hnp
    have hsq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by linarith) hnp
    have hkm_pr : k.minFac.Prime := Nat.minFac_prime (by linarith)
    have hkm_lt : k.minFac < ℓ := by
      by_contra hge
      have hℓle : ℓ ≤ k.minFac := Nat.le_of_not_gt hge
      have : ℓ * ℓ ≤ k.minFac * k.minFac := Nat.mul_le_mul hℓle hℓle
      rw [pow_two] at hsq; linarith
    have hle_km : (ℓ * k).minFac ≤ k.minFac :=
      Nat.minFac_le_of_dvd hkm_pr.two_le (dvd_mul_of_dvd_right (Nat.minFac_dvd k) ℓ)
    rw [hmin] at hle_km; linarith
  · intro hk
    apply le_antisymm (Nat.minFac_le_of_dvd hℓ.two_le (dvd_mul_right ℓ k))
    have hm_pr : (ℓ * k).minFac.Prime := Nat.minFac_prime (by linarith)
    rcases hm_pr.dvd_mul.mp (Nat.minFac_dvd (ℓ * k)) with hdℓ | hdk
    · exact ((Nat.prime_dvd_prime_iff_eq hm_pr hℓ).mp hdℓ).ge
    · exact le_trans hle ((Nat.prime_dvd_prime_iff_eq hm_pr hk).mp hdk).ge

/-- **Saito V13 Two-Clock Union Containment & Reflected Goldbach Form (`goldbach.md`):**
    any mod-6-coprime `x` carrying a prime clock `p ∈ [5, q₀)` with `p ^ h ≤ x` (`2 ≤ h`) and prime cofactor
    clock `g ∣ x` is composite with `5 ≤ x.minFac ≤ p < q₀`, including on reflected `x = 2 * M - ℓ * k`. -/
theorem v13_two_clock_union_containment {x p g h q₀ : ℕ}
    (hp : p.Prime) (_hg : g.Prime) (hpx : p ∣ x) (_hgx : g ∣ x)
    (hcop6 : Nat.Coprime x 6) (hpow : p ^ h ≤ x) (hh2 : 2 ≤ h) (hp5 : 5 ≤ p) (hpq0 : p < q₀) :
    ¬ x.Prime ∧ 5 ≤ x.minFac ∧ x.minFac ≤ p ∧ x.minFac < q₀ ∧
    (∀ {M ℓ k : ℕ}, ℓ * k < 2 * M → x = 2 * M - ℓ * k →
      ¬ (2 * M - ℓ * k).Prime ∧ 5 ≤ (2 * M - ℓ * k).minFac ∧ (2 * M - ℓ * k).minFac < q₀) := by
  have hp2_le : p * p ≤ x := by
    have hpow2 : p ^ 2 ≤ p ^ h := Nat.pow_le_pow_right hp.pos hh2
    rw [pow_two] at hpow2; exact le_trans hpow2 hpow
  have hx2 : 2 ≤ x := by nlinarith
  have hp_lt_x : p < x := by nlinarith
  have hnp : ¬ x.Prime := fun hx_pr => by rcases hx_pr.eq_one_or_self_of_dvd p hpx with h1 | heq <;> linarith
  have h5 : 5 ≤ x.minFac := five_le_minFac_of_coprime_six hx2 hcop6
  have hle_p : x.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpx
  have hlt_q0 : x.minFac < q₀ := lt_of_le_of_lt hle_p hpq0
  exact ⟨hnp, h5, hle_p, hlt_q0, fun _ hEq => by rw [← hEq]; exact ⟨hnp, h5, hlt_q0⟩⟩

/-- **Saito V13 Exact Two-Clock Union Equality Theorem (`goldbach.md`, `12/12` Exact Characterization):**
    for `2 ≤ x` coprime to `6`, being composite with `5 ≤ x.minFac < q₀` is equivalent to the exact
    V13 two-clock existential `(p, g, h)` with `p ^ h ≤ x`, `2 ≤ h`, `5 ≤ p < q₀`. -/
theorem v13_two_clock_union_iff_selected_tail {x q₀ : ℕ} (hx2 : 2 ≤ x) (hcop6 : Nat.Coprime x 6) :
    (¬ x.Prime ∧ 5 ≤ x.minFac ∧ x.minFac < q₀) ↔
      (∃ p g h : ℕ, p.Prime ∧ g.Prime ∧ p ∣ x ∧ g ∣ x ∧ p ^ h ≤ x ∧ 2 ≤ h ∧ 5 ≤ p ∧ p < q₀) := by
  constructor
  · rintro ⟨hnp, h5, hlt⟩
    obtain ⟨hg_pr, hg_dvd, _⟩ := gpfOf_prime_and_dvd hx2
    exact ⟨x.minFac, gpfOf x, 2, Nat.minFac_prime (by linarith), hg_pr, Nat.minFac_dvd x, hg_dvd,
      Nat.minFac_sq_le_self (by linarith) hnp, le_refl 2, h5, hlt⟩
  · rintro ⟨p, g, h, hp, hg, hpx, hgx, hpow, hh2, hp5, hpq0⟩
    have hcont := v13_two_clock_union_containment hp hg hpx hgx hcop6 hpow hh2 hp5 hpq0
    exact ⟨hcont.1, hcont.2.1, hcont.2.2.2.1⟩

-- SECTION 4: COMPACT MASTER SUMMARY BUNDLE (`def`, NOT `abbrev`)

/-- Compact Run 25 `26-M2a` export bundle (`def`, not `abbrev`, for Capstone `.olean` budget). -/
def V31LemniscateVoidQuotientShearV13Bundle : Prop :=
  (∀ {R : ℚ} {d q : ℕ}, 0 < R → 1 ≤ d → 1 ≤ q →
    ((1 < d ∧ 1 < q) ↔ R ^ 2 / (1 + (d * q : ℚ) ^ 2) < R ^ 2 / ((d : ℚ) ^ 2 + (q : ℚ) ^ 2))) ∧
  (∀ {R : ℚ} {x : ℕ}, 0 < R → 2 ≤ x → (x.Prime ↔ ¬ outerLobeDivisorWitness R x)) ∧
  (∀ {R : ℚ} {E a : ℕ}, 0 < R → 2 ≤ a → a + 2 ≤ E →
    ((a.Prime ∧ (E - a).Prime) ↔ (¬ outerLobeDivisorWitness R a ∧ ¬ outerLobeDivisorWitness R (E - a)))) ∧
  (∀ {E x q : ℕ}, 1 ≤ x → x ≤ E → q.Prime → E.sqrt < q →
    E < q * q ∧ ¬ (q * q ∣ x) ∧ eDepthExec x q ≤ 1) ∧
  (∀ {E x q : ℕ}, 1 ≤ x → x ≤ E → q.Prime → E.sqrt < q → q ∣ x →
    x / q ≤ E.sqrt ∧ x / q < q ∧ (∀ p : ℕ, p.Prime → p ∣ x → p ≤ q) ∧
    (∀ p : ℕ, p.Prime → p ∣ x → E.sqrt < p → p = q) ∧ gpfOf x = q ∧
    (¬ x.Prime → 2 ≤ x / q ∧ x.minFac ≤ x / q ∧ x.minFac ≤ E.sqrt ∧ x.minFac < q)) ∧
  (∀ {ℓ k : ℕ}, ℓ.Prime → ℓ ≤ k → k < ℓ * ℓ → ((ℓ * k).minFac = ℓ ↔ k.Prime)) ∧
  (∀ {x q₀ : ℕ}, 2 ≤ x → Nat.Coprime x 6 →
    ((¬ x.Prime ∧ 5 ≤ x.minFac ∧ x.minFac < q₀) ↔
      (∃ p g h : ℕ, p.Prime ∧ g.Prime ∧ p ∣ x ∧ g ∣ x ∧ p ^ h ≤ x ∧ 2 ≤ h ∧ 5 ≤ p ∧ p < q₀)))

/-- Master unconditional bundle uniting `V3.1-GB-01` outer-lobe void, `#013/#066` `S_unbal` isolation,
    and Saito V12/V13 `Pven` owner selector & two-clock exact union. -/
theorem v3_1_gb_lemniscate_void_quotient_shear_v13_bundle :
    V31LemniscateVoidQuotientShearV13Bundle :=
  ⟨fun hR hd hq => outerLobe_radius_strict_iff hR hd hq,
   fun hR hx => prime_iff_empty_outerLobe_void hR hx,
   fun hR ha haE => goldbach_papa_iff_bilateral_empty_outerLobe_void hR ha haE,
   fun hx1 hxE hq hs => zero_square_rails_above_sqrt hx1 hxE hq hs,
   fun hx1 hxE hq hs hqx => unbalanced_large_prime_unique_and_gpf hx1 hxE hq hs hqx,
   fun hℓ hle hlt => lpf_prime_mul_eq_self_iff_prime hℓ hle hlt,
   fun hx2 hcop6 => v13_two_clock_union_iff_selected_tail hx2 hcop6⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LemniscateGoldbachVoidAndQuotientShearBridge
