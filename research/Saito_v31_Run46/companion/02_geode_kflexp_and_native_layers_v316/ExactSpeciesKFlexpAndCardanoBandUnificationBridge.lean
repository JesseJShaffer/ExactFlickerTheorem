module

public import Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge
public import Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
public import Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge
public import Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge
public import Goldbach.Research.PairedContinuation.OMCPureRatchetCore
public import Goldbach.Research.PairedContinuation.OMCReciprocalCutlineAndRamanujanFoldEngine
public import Operations.OMC.SignedOMC5iBER_Arithmetic
public import FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge
public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExactSpeciesKFlexpAndCardanoBandUnificationBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (mkGlobalExactSpeciesFormulas cc1_purePk_refines_PA_PB_and_semiprime)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HalfSumAdditiveRootAndCardanoBandBridge (safeBandSum safeBandSum_of_le two_mul_safeBandSum_eq_mul mur_sq_sub_sq_eq_band)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge (kFlexp kFlexp_one_eq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TripleFiberRadicalBoundAndGoldbachQuarticBridge (cardano_centered_cubic_triple_spread_int)
open ExactFlickerTheorem.Goldbach.SecantParabola (secantProduct)
open ExactFlickerTheorem.Goldbach.Research.SecantCubeFloorPtolemyDecoder (secantW secantJ)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SemiprimeWitnessSecantCayleyMod12Bridge (ProjRat dualAreaUpper dualAreaLower secantJ_affine_cayleyNorm secantParabola_cayleyCone_five_way_weld)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore (omcLowerPrimes omcUpperPrimes omcWitnessPA omcMissSet omcCCSet omc_six_cardinality_conservation midpoint_repeating_middle_overlap_and_growth)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCReciprocalCutlineAndRamanujanFoldEngine (secondSquareDisc reciprocal_shear_d0_delta_cancellation second_square_timing_chain_identities sqrt_quotient_reciprocity)
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt gaussOne gaussI gaussZero gaussConj gaussNormSq gaussI_sq gaussI_pow_four gaussConj_involutive gaussConj_mul gaussNormSq_mul)
open ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic (signedOMCComplement bangZeroOMCComplement signedOMCComplement_involutive bangZeroOMCComplement_eq_neg unitCircleRotor unitCircleRotor_period_four unitCircleRotor_normSq_eq_one)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge (burauStep burau4Left burau4Right burau4_yang_baxter burauStep_iter_four_eq_id_of_absorber_poly)
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau (burau3Gauss burau3GaussPow burau3Gauss_universal_supercycle_and_conjugate_sheet)

/-!
# `24-M4` — Exact Species `#026`, `kFlexp`, Cardano Band Unification & `5iBER` Group Hardening
Pure discrete `ℕ / ℤ` bridge (`LAW-4` / `LAW-5` clean; zero continuous imports, constructive):
(1) `#026` ↔ `kFlexp` ↔ centered odd-band bijection, Run 34 folded square/cubic secant address,
strictly positive triprime Cardano discriminant, and `S_4 / V_4 ≅ S_3` Ferrari resolvent cubic;
(2) `5UP → 5iBER → Algebra` group hardening: OMC `D_∞`, `#013` carry 2-cocycle, lemniscate
divisor-swap involution, and `GaussInt` `D_4` order-8 relations;
(3) Plücker-free `SecantParabola` + OMC ratchet + timing cut-line + `GaussInt`/ring Burau weld;
(4) Compact Pillar-16 export bundle (`def`, not `abbrev`).
-/

-- PRIVATE CONSTRUCTIVE HELPERS

private theorem sum_Ico_odd_eq_sq_sub_sq {d m : ℕ} (h : d ≤ m) :
    ∑ j ∈ Finset.Ico d m, (2 * j + 1) = m ^ 2 - d ^ 2 := by
  induction m with
  | zero => have hd0 : d = 0 := Nat.eq_zero_of_le_zero h; subst hd0; simp
  | succ m ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · simp
      · have hdm : d ≤ m := Nat.le_of_lt_succ hlt
        rw [Finset.sum_Ico_succ_top hdm, ih hdm]
        zify [Nat.pow_le_pow_left hdm 2, Nat.pow_le_pow_left (Nat.le_succ_of_le hdm) 2]; ring

private theorem kFlexp_one_eq_two_mul_choose_and_sq (n : ℕ) :
    kFlexp n 1 = 2 * Nat.choose n 2 ∧ kFlexp n 1 + n = n ^ 2 := by
  have hch : ∀ k : ℕ, 2 * Nat.choose k 2 = (k - 1) * k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih, Nat.add_sub_cancel]
        cases k with | zero => simp | succ m => rw [Nat.add_sub_cancel]; ring
  cases n with
  | zero =>
      have hk0 : kFlexp 0 1 = 0 := by unfold kFlexp ZeroOracleShadowWeaveAndKorialCalculusBridge.korial; simp [Finset.prod_range_succ]
      rw [hk0]; simp
  | succ k =>
      have hk1 : kFlexp (k + 1) 1 = k * (k + 1) := by simpa [Nat.add_sub_cancel] using kFlexp_one_eq (Nat.succ_pos k)
      have hch1 : 2 * Nat.choose (k + 1) 2 = k * (k + 1) := by simpa [Nat.add_sub_cancel] using hch (k + 1)
      exact ⟨hk1.trans hch1.symm, by rw [hk1]; ring⟩

private theorem odd_mul_two_div {a : ℕ} (ha : a % 2 = 1) : 2 * (a / 2) + 1 = a := by
  have h := Nat.div_add_mod a 2; rw [ha] at h; exact h

-- SECTION 1: EXACT SPECIES `#026` ↔ `kFlexp` ↔ CARDANO & FOLDED SECANT ADDRESS

/-- **Unique Centered Odd-Integer Band Bijection (`#026` ↔ `17-M1` `safeBandSum` ↔ `17-M2` `kFlexp`):**
    Every odd product `p₁ * p₂` (`1 ≤ p₁ ≤ p₂`) equals `m^2 - d^2` (`m = (p₂ + p₁)/2`, `d = (p₂ - p₁)/2`),
    links directly to `17-M1.mur_sq_sub_sq_eq_band` & `17-M2.kFlexp`, is unique among centered pairs `(d, m)`
    (and unique among all nontrivial bands `1 < m' - d'` for odd primes!), with `d = 0 ↔ p₁ = p₂`
    characterizing squares `m^2 = kFlexp m 1 + m = 2 * Nat.choose m 2 + m`. -/
theorem semiprime_unique_centered_odd_band_bijection {p₁ p₂ : ℕ}
    (h1 : 1 ≤ p₁) (hle : p₁ ≤ p₂) (hp1_odd : p₁ % 2 = 1) (hp2_odd : p₂ % 2 = 1) :
    let m := (p₂ + p₁) / 2; let d := (p₂ - p₁) / 2
    d < m ∧ m - d = p₁ ∧ m + d = p₂ ∧ p₁ * p₂ = m ^ 2 - d ^ 2 ∧
    m ^ 2 - d ^ 2 = 2 * safeBandSum d (m - 1) + (m - d) ∧
    m ^ 2 - d ^ 2 = 2 * safeBandSum d m - (m + d) ∧
    m ^ 2 - d ^ 2 = ∑ j ∈ Finset.Ico d m, (2 * j + 1) ∧
    m ^ 2 - d ^ 2 = (kFlexp m 1 + m) - (kFlexp d 1 + d) ∧
    (∀ d' m' : ℕ, d' < m' → m' - d' = p₁ → m' + d' = p₂ → d' = d ∧ m' = m) ∧
    (Nat.Prime p₁ → Nat.Prime p₂ → ∀ d' m' : ℕ, d' < m' → 1 < m' - d' → m' ^ 2 - d' ^ 2 = p₁ * p₂ → d' = d ∧ m' = m) ∧
    ((d = 0 ↔ p₁ = p₂) ∧ m ^ 2 = kFlexp m 1 + m ∧ kFlexp m 1 = 2 * Nat.choose m 2) := by
  dsimp only; have _ := h1
  have h1_eq := odd_mul_two_div hp1_odd; have h2_eq := odd_mul_two_div hp2_odd
  have hdiv_le : p₁ / 2 ≤ p₂ / 2 := by linarith
  have hm_eq : (p₂ + p₁) / 2 = p₂ / 2 + p₁ / 2 + 1 := by
    rw [show p₂ + p₁ = 2 * (p₂ / 2 + p₁ / 2 + 1) by linarith, Nat.mul_div_right _ (by norm_num)]
  have hd_eq : (p₂ - p₁) / 2 = p₂ / 2 - p₁ / 2 := by
    rw [show p₂ - p₁ = 2 * (p₂ / 2 - p₁ / 2) by zify [hle, hdiv_le]; linarith, Nat.mul_div_right _ (by norm_num)]
  set m := (p₂ + p₁) / 2; set d := (p₂ - p₁) / 2
  have hdm : d < m := by have := Nat.sub_le (p₂ / 2) (p₁ / 2); linarith
  have hm_sub : m - d = p₁ := Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel hdiv_le; linarith)
  have hm_add : m + d = p₂ := by have := Nat.sub_add_cancel hdiv_le; linarith
  have hprod : p₁ * p₂ = m ^ 2 - d ^ 2 := by
    rw [← hm_sub, ← hm_add]; zify [Nat.le_of_lt hdm, Nat.pow_le_pow_left (Nat.le_of_lt hdm) 2]; ring
  have hband1 : m ^ 2 - d ^ 2 = 2 * safeBandSum d (m - 1) + (m - d) := by
    rw [safeBandSum_of_le (show d ≤ m - 1 from Nat.le_pred_of_lt hdm)]; exact mur_sq_sub_sq_eq_band hdm
  have hband2 : m ^ 2 - d ^ 2 = 2 * safeBandSum d m - (m + d) := by
    have h2s := two_mul_safeBandSum_eq_mul (Nat.le_succ_of_le (Nat.le_of_lt hdm))
    have heq : 2 * safeBandSum d m = (m ^ 2 - d ^ 2) + (m + d) := by
      rw [h2s]; zify [Nat.le_of_lt hdm, Nat.le_succ_of_le (Nat.le_of_lt hdm), Nat.pow_le_pow_left (Nat.le_of_lt hdm) 2]; ring
    rw [heq, Nat.add_sub_cancel]
  have huniq : ∀ d' m' : ℕ, d' < m' → m' - d' = p₁ → m' + d' = p₂ → d' = d ∧ m' = m := fun d' m' hlt' hs' ha' => by
    have h1' : (m' : ℤ) - (d' : ℤ) = (p₁ : ℤ) := by exact_mod_cast (Int.ofNat_sub (Nat.le_of_lt hlt')).symm.trans (congrArg Nat.cast hs')
    have h2' : (m' : ℤ) + (d' : ℤ) = (p₂ : ℤ) := by exact_mod_cast ha'
    have h1m : (m : ℤ) - (d : ℤ) = (p₁ : ℤ) := by exact_mod_cast (Int.ofNat_sub (Nat.le_of_lt hdm)).symm.trans (congrArg Nat.cast hm_sub)
    have h2m : (m : ℤ) + (d : ℤ) = (p₂ : ℤ) := by exact_mod_cast hm_add
    exact ⟨by exact_mod_cast (by linarith : (d' : ℤ) = (d : ℤ)), by exact_mod_cast (by linarith : (m' : ℤ) = (m : ℤ))⟩
  have hprime_uniq : Nat.Prime p₁ → Nat.Prime p₂ →
      ∀ d' m' : ℕ, d' < m' → 1 < m' - d' → m' ^ 2 - d' ^ 2 = p₁ * p₂ → d' = d ∧ m' = m := fun hpr1 hpr2 d' m' hlt' hgt1 hsq' => by
    have hfac : (m' - d') * (m' + d') = p₁ * p₂ := by rw [← hsq']; zify [Nat.le_of_lt hlt', Nat.pow_le_pow_left (Nat.le_of_lt hlt') 2]; ring
    have hle_ma : m' - d' ≤ m' + d' := le_trans (Nat.sub_le m' d') (Nat.le_add_right m' d')
    rcases hpr1.dvd_mul.mp ⟨p₂, hfac⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : k * (m' + d') = p₂ := Nat.eq_of_mul_eq_mul_left hpr1.pos (by rw [← mul_assoc, ← hk, hfac])
      rcases hpr2.eq_one_or_self_of_dvd k ⟨m' + d', hk2.symm⟩ with hk1 | hkp2
      · subst hk1; rw [mul_one] at hk; rw [one_mul] at hk2; exact huniq d' m' hlt' hk hk2
      · rw [hkp2] at hk2; have hma1 : m' + d' = 1 := Nat.eq_of_mul_eq_mul_left hpr2.pos (hk2.trans (mul_one p₂).symm); linarith
    · have hk2 : (m' - d') * k = p₂ := Nat.eq_of_mul_eq_mul_left hpr1.pos (by
        calc p₁ * ((m' - d') * k) = (m' - d') * (p₁ * k) := by ring
          _ = (m' - d') * (m' + d') := by rw [← hk]
          _ = p₁ * p₂ := hfac)
      rcases hpr2.eq_one_or_self_of_dvd (m' - d') ⟨k, hk2.symm⟩ with h1' | hp2'
      · linarith
      · have hk1 : k = 1 := Nat.eq_of_mul_eq_mul_left hpr2.pos ((hp2' ▸ hk2).trans (mul_one p₂).symm)
        rw [hk1, mul_one] at hk; have heq_p : p₁ = p₂ := le_antisymm hle (by linarith)
        exact huniq d' m' hlt' (hp2'.trans heq_p.symm) (hk.trans heq_p)
  have hd0_iff : d = 0 ↔ p₁ = p₂ :=
    ⟨fun hd0 => by rw [hd0, Nat.sub_zero] at hm_sub; rw [hd0, add_zero] at hm_add; exact hm_sub.symm.trans hm_add,
     fun hp => by rw [hd_eq, hp, Nat.sub_self]⟩
  have hkf_m := kFlexp_one_eq_two_mul_choose_and_sq m; have hkf_d := kFlexp_one_eq_two_mul_choose_and_sq d
  exact ⟨hdm, hm_sub, hm_add, hprod, hband1, hband2, (sum_Ico_odd_eq_sq_sub_sq (Nat.le_of_lt hdm)).symm,
    by rw [hkf_m.2, hkf_d.2], huniq, hprime_uniq, ⟨hd0_iff, hkf_m.2.symm, hkf_m.1⟩⟩

/-- **Exact Species `#026` Semiprime Formula ↔ `kFlexp` Square Decomposition:** uniform indicator on `S`. -/
theorem exactSpecies026_semiprime_kFlexp_counts (S : Finset ℕ) :
    let B := mkGlobalExactSpeciesFormulas S (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ))
      (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ))
    2 * B.D_PP_distinct = (kFlexp S.card 1 : ℤ) ∧ B.D_PP_distinct = (Nat.choose S.card 2 : ℤ) ∧
    B.D_SQA = (S.card : ℤ) ∧ 2 * B.D_PP_distinct + B.D_SQA = (S.card : ℤ) ^ 2 ∧
    2 * B.D_SP_semiprime = (S.card : ℤ) ^ 2 + (S.card : ℤ) := by
  dsimp only
  set B := mkGlobalExactSpeciesFormulas S (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ))
    (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ))
  have hcc := (cc1_purePk_refines_PA_PB_and_semiprime S (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ))
    (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ))).2.2.2 (fun _ _ => by norm_num)
  have hsum1 : (∑ _p ∈ S, (1 : ℤ)) = (S.card : ℤ) := by simp
  have hsqa : B.D_SQA = (S.card : ℤ) := hsum1
  have h2sp : 2 * B.D_SP_semiprime = (S.card : ℤ) ^ 2 + (S.card : ℤ) := by rw [hcc, hsum1]
  have hsp_def : B.D_SP_semiprime = B.D_PP_distinct + B.D_SQA := rfl
  have hkf := kFlexp_one_eq_two_mul_choose_and_sq S.card
  have hkfZ : (kFlexp S.card 1 : ℤ) + (S.card : ℤ) = (S.card : ℤ) ^ 2 := by exact_mod_cast hkf.2
  have hchZ : (kFlexp S.card 1 : ℤ) = 2 * (Nat.choose S.card 2 : ℤ) := by exact_mod_cast hkf.1
  exact ⟨by linarith, by linarith, hsqa, by linarith, h2sp⟩

/-- **Run 34 Folded Square & Cubic Secant Address Identity (`ℤ`):** with exact non-diagonal `u ≠ d` quotient recovery. -/
theorem folded_square_and_cubic_secant_address_identity (u d : ℤ) :
    ((u + d) ^ 2 - (u - d) ^ 2 = 4 * (u * d)) ∧ (u ^ 3 - d ^ 3 = (u - d) * (u ^ 2 + u * d + d ^ 2)) ∧
    (u ≠ d → (u ^ 3 - d ^ 3) % (u - d) = 0 ∧ (u ^ 3 - d ^ 3) / (u - d) = u ^ 2 + u * d + d ^ 2 ∧
      u * d = (u + d) ^ 2 - (u ^ 3 - d ^ 3) / (u - d) ∧ 3 * (u * d) = (u ^ 3 - d ^ 3) / (u - d) - (u - d) ^ 2) := by
  refine ⟨by ring, by ring, fun hne => ?_⟩
  have hfac : u ^ 3 - d ^ 3 = (u - d) * (u ^ 2 + u * d + d ^ 2) := by ring
  have hdiv : (u ^ 3 - d ^ 3) / (u - d) = u ^ 2 + u * d + d ^ 2 := by rw [hfac]; exact Int.mul_ediv_cancel_left _ (sub_ne_zero.mpr hne)
  exact ⟨by rw [hfac]; exact Int.mul_emod_right _ _, hdiv, by rw [hdiv]; ring, by rw [hdiv]; ring⟩

/-- **Triprime Cardano Strict Discriminant Positivity (Wired to `23-M2.cardano_centered_cubic_triple_spread_int`):**
    Proves `4 * (3 * twoΔ₂)^3 - 8 * 27 * Δ₃^2 = 8 * 27^2 * ((p₁ - p₂)*(p₂ - p₃)*(p₃ - p₁))^2 > 0`
    and `27 * Δ₃^2 < 4 * (3 * Δ₂)^3` for every ordered triple `p₁ < p₂ < p₃ : ℤ`. -/
theorem triprime_cardano_discriminant_strict_pos {p₁ p₂ p₃ : ℤ} (h12 : p₁ < p₂) (h23 : p₂ < p₃) :
    let S := p₁ + p₂ + p₃; let e₂ := p₁ * p₂ + p₂ * p₃ + p₃ * p₁; let Δ₂ := S ^ 2 - 3 * e₂
    let twoΔ₂ := (p₁ - p₂) ^ 2 + (p₂ - p₃) ^ 2 + (p₃ - p₁) ^ 2
    let Δ₃ := (3 * p₁ - S) * (3 * p₂ - S) * (3 * p₃ - S)
    54 * (p₁ * p₂ * p₃) = 2 * S ^ 3 - 3 * S * twoΔ₂ + 2 * Δ₃ ∧
    27 * (p₁ * p₂ * p₃) = S ^ 3 - 3 * S * Δ₂ + Δ₃ ∧
    4 * (3 * twoΔ₂) ^ 3 - 8 * 27 * Δ₃ ^ 2 = 8 * 27 ^ 2 * ((p₁ - p₂) * (p₂ - p₃) * (p₃ - p₁)) ^ 2 ∧
    0 < 4 * (3 * twoΔ₂) ^ 3 - 8 * 27 * Δ₃ ^ 2 ∧ 27 * Δ₃ ^ 2 < 4 * (3 * Δ₂) ^ 3 := by
  dsimp only; have hcc := cardano_centered_cubic_triple_spread_int p₁ p₂ p₃; dsimp only at hcc
  set S := p₁ + p₂ + p₃; set e₂ := p₁ * p₂ + p₂ * p₃ + p₃ * p₁; set Δ₂ := S ^ 2 - 3 * e₂
  set twoΔ₂ := (p₁ - p₂) ^ 2 + (p₂ - p₃) ^ 2 + (p₃ - p₁) ^ 2
  set Δ₃ := (3 * p₁ - S) * (3 * p₂ - S) * (3 * p₃ - S)
  have hdisc : 4 * (3 * twoΔ₂) ^ 3 - 8 * 27 * Δ₃ ^ 2 = 8 * 27 ^ 2 * ((p₁ - p₂) * (p₂ - p₃) * (p₃ - p₁)) ^ 2 := by
    dsimp only [S, twoΔ₂, Δ₃]; ring
  have hprod_pos : 0 < (p₁ - p₂) * (p₂ - p₃) * (p₃ - p₁) := by
    rw [show (p₁ - p₂) * (p₂ - p₃) * (p₃ - p₁) = (p₂ - p₁) * (p₃ - p₂) * (p₃ - p₁) by ring]
    exact mul_pos (mul_pos (sub_pos.mpr h12) (sub_pos.mpr h23)) (sub_pos.mpr (lt_trans h12 h23))
  have hpos : 0 < 4 * (3 * twoΔ₂) ^ 3 - 8 * 27 * Δ₃ ^ 2 := by rw [hdisc]; positivity
  have hred : 8 * (4 * (3 * Δ₂) ^ 3 - 27 * Δ₃ ^ 2) = 4 * (3 * twoΔ₂) ^ 3 - 8 * 27 * Δ₃ ^ 2 := by rw [hcc.2.1]; ring
  exact ⟨hcc.1, hcc.2.2 Δ₂ hcc.2.1, hdisc, hpos, by linarith⟩

/-- **Quadruple Ferrari Resolvent Cubic = Three Middle Pair-Sums (`S_4 / V_4 ≅ S_3`):**
    Equates the elementary-symmetric Ferrari resolvent cubic of `(X - p₁)(X - p₂)(X - p₃)(X - m)`
    to `(Y - (p₁*p₂ + p₃*m)) * (Y - (p₁*p₃ + p₂*m)) * (Y - (p₂*p₃ + p₁*m))`. -/
theorem quadruple_ferrari_resolvent_eq_three_middle_pairs (p₁ p₂ p₃ m X Y : ℤ) :
    let e₁ := p₁ + p₂ + p₃ + m; let e₂ := p₁ * p₂ + p₁ * p₃ + p₁ * m + p₂ * p₃ + p₂ * m + p₃ * m
    let e₃ := p₁ * p₂ * p₃ + p₁ * p₂ * m + p₁ * p₃ * m + p₂ * p₃ * m; let e₄ := p₁ * p₂ * p₃ * m
    ((X - p₁) * (X - p₂) * (X - p₃) * (X - m) = X ^ 4 - e₁ * X ^ 3 + e₂ * X ^ 2 - e₃ * X + e₄) ∧
    (Y ^ 3 - e₂ * Y ^ 2 + (e₁ * e₃ - 4 * e₄) * Y - (e₁ ^ 2 * e₄ + e₃ ^ 2 - 4 * e₂ * e₄) =
      (Y - (p₁ * p₂ + p₃ * m)) * (Y - (p₁ * p₃ + p₂ * m)) * (Y - (p₂ * p₃ + p₁ * m))) ∧
    ((p₁ * p₂ + p₃ * m) - (p₁ * p₃ + p₂ * m) = (p₁ - m) * (p₂ - p₃) ∧
     (p₁ * p₃ + p₂ * m) - (p₂ * p₃ + p₁ * m) = (p₃ - m) * (p₁ - p₂) ∧
     (p₂ * p₃ + p₁ * m) - (p₁ * p₂ + p₃ * m) = (p₂ - m) * (p₃ - p₁)) := by
  dsimp only; exact ⟨by ring, by ring, ⟨by ring, by ring, by ring⟩⟩

-- SECTION 2: PURE-DISCRETE `5UP → 5iBER → ALGEBRA` GROUP HARDENING

/-- **OMC `5iBER` Dihedral `D_∞ = ℤ ⋊ C_2` Composition, Involutivity & `!0` Anchor Law (`#136`).** -/
theorem omc5iBER_dihedral_composition_eq_even_step (E E₁ E₂ x a : ℤ) :
    signedOMCComplement E₂ (signedOMCComplement E₁ x) = x + (E₂ - E₁) ∧
    signedOMCComplement E (signedOMCComplement E x) = x ∧
    signedOMCComplement E x = E + bangZeroOMCComplement x ∧
    bangZeroOMCComplement (x + a) = bangZeroOMCComplement x - a ∧
    signedOMCComplement E (x + a) = signedOMCComplement E x - a := by
  refine ⟨by unfold signedOMCComplement; ring, signedOMCComplement_involutive E x,
    by rw [bangZeroOMCComplement_eq_neg]; unfold signedOMCComplement; ring,
    by rw [bangZeroOMCComplement_eq_neg, bangZeroOMCComplement_eq_neg]; ring,
    by unfold signedOMCComplement; ring⟩

/-- Base-`W` carry map `c_W(a, b) = (a % W + b % W) / W` on `#013` grid residues. -/
def carryW (W a b : ℕ) : ℕ := (a % W + b % W) / W

private theorem div_add_eq_carryW {W : ℕ} (hW : 1 ≤ W) (a b : ℕ) :
    (a + b) / W = a / W + b / W + carryW W a b := by
  have ha := Nat.div_add_mod a W; have hb := Nat.div_add_mod b W; have hc := Nat.div_add_mod (a % W + b % W) W
  have hab : a + b = (a % W + b % W) % W + W * (a / W + b / W + carryW W a b) := by unfold carryW; linarith
  rw [hab, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt (Nat.mod_lt _ hW), zero_add]

/-- **`#013` Grid Carry 2-Cocycle Identity (`H^2(ℤ/W, ℤ)`):** quotient transport + 2-cocycle equation. -/
theorem grid013_carry_two_cocycle_identity {W : ℕ} (hW : 1 ≤ W) (r₁ r₂ r₃ : ℕ) :
    (r₁ + r₂) / W = r₁ / W + r₂ / W + carryW W r₁ r₂ ∧
    carryW W r₁ r₂ + carryW W ((r₁ + r₂) % W) r₃ = carryW W r₂ r₃ + carryW W r₁ ((r₂ + r₃) % W) ∧
    carryW W r₁ r₂ = carryW W r₂ r₁ ∧ carryW W 0 r₁ = 0 ∧ carryW W r₁ r₂ ≤ 1 := by
  have h12 := div_add_eq_carryW hW r₁ r₂; have h23 := div_add_eq_carryW hW r₂ r₃
  have hL := div_add_eq_carryW hW (r₁ + r₂) r₃; have hR := div_add_eq_carryW hW r₁ (r₂ + r₃)
  have hassoc : (r₁ + r₂ + r₃) / W = (r₁ + (r₂ + r₃)) / W := by rw [Nat.add_assoc]
  have hmodL : carryW W ((r₁ + r₂) % W) r₃ = carryW W (r₁ + r₂) r₃ := by unfold carryW; rw [Nat.mod_mod]
  have hmodR : carryW W r₁ ((r₂ + r₃) % W) = carryW W r₁ (r₂ + r₃) := by unfold carryW; rw [Nat.mod_mod]
  have hle1 : carryW W r₁ r₂ ≤ 1 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hW).mpr
    (by linarith [Nat.mod_lt r₁ hW, Nat.mod_lt r₂ hW]))
  exact ⟨h12, by rw [hmodL, hmodR]; linarith, by unfold carryW; rw [Nat.add_comm],
    by unfold carryW; rw [Nat.zero_mod, zero_add, Nat.div_eq_of_lt (Nat.mod_lt r₁ hW)], hle1⟩

/-- Lemniscate divisor-swap involution `τ(d, u) = (u, d)`. -/
def divisorSwap (p : ℕ × ℕ) : ℕ × ℕ := (p.2, p.1)

/-- **Lemniscate Divisor-Swap Involution Fixed-Point Square Characterization (`SQ-1`):** -/
theorem lemniscate_divisor_swap_fixed_iff_square (p : ℕ × ℕ) :
    divisorSwap (divisorSwap p) = p ∧ (divisorSwap p = p ↔ p.1 = p.2) ∧
    p.1 * p.2 = (divisorSwap p).1 * (divisorSwap p).2 ∧
    (divisorSwap p = p → p.1 * p.2 = p.1 ^ 2) ∧ (0 < p.1 → p.1 * p.2 = p.1 ^ 2 → divisorSwap p = p) := by
  rcases p with ⟨d, u⟩
  have hiff : divisorSwap (d, u) = (d, u) ↔ d = u := by
    unfold divisorSwap; simp only [Prod.mk.injEq]; exact ⟨fun ⟨h, _⟩ => h.symm, fun h => ⟨h.symm, h⟩⟩
  exact ⟨rfl, hiff, mul_comm d u, fun h => by rw [← hiff.mp h, sq],
    fun hd hsq => hiff.mpr (Nat.eq_of_mul_eq_mul_left hd (by simpa [sq] using hsq)).symm⟩

/-- **`GaussInt` Dihedral `D_4` Order-8 Group Relations (`#136.unitCircleRotor` × `gaussConj`):**
    Proves `r^4 = id`, `σ^2 = id`, `σ ∘ r = r^3 ∘ σ`, and exact `gaussNormSq` invariance on `ℤ[i]`. -/
theorem gauss_dihedral_d4_order_eight_relations (k : ℕ) (z : GaussInt) :
    unitCircleRotor (k + 4) = unitCircleRotor k ∧ unitCircleRotor 4 * z = z ∧
    (fun w : GaussInt => unitCircleRotor 1 * w)^[4] z = z ∧ gaussConj (gaussConj z) = z ∧
    unitCircleRotor 3 = -gaussI ∧ gaussConj (gaussI * z) = (-gaussI) * gaussConj z ∧
    gaussConj (unitCircleRotor 1 * z) = unitCircleRotor 3 * gaussConj z ∧
    gaussNormSq (unitCircleRotor k * z) = gaussNormSq z ∧ gaussNormSq (gaussConj z) = gaussNormSq z := by
  have h3 : unitCircleRotor 3 = -gaussI := by
    unfold unitCircleRotor
    calc gaussI ^ 3 = (gaussI * gaussI) * gaussI := by ring
      _ = (-1 : GaussInt) * gaussI := by rw [gaussI_sq]
      _ = -gaussI := by ring
  have h4 : unitCircleRotor 4 = 1 := by unfold unitCircleRotor; exact gaussI_pow_four
  have hiter4 : (fun w : GaussInt => unitCircleRotor 1 * w)^[4] z = z := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, unitCircleRotor, pow_one]
    calc gaussI * (gaussI * (gaussI * (gaussI * z))) = gaussI ^ 4 * z := by ring
      _ = z := by rw [gaussI_pow_four, one_mul]
  have hconjI : gaussConj gaussI = -gaussI := by ext <;> simp [gaussConj, gaussI]
  have hrel : gaussConj (gaussI * z) = (-gaussI) * gaussConj z := by rw [gaussConj_mul, hconjI]
  exact ⟨unitCircleRotor_period_four k, by rw [h4, one_mul], hiter4, gaussConj_involutive z, h3, hrel,
    by rw [show unitCircleRotor 1 = gaussI by simp [unitCircleRotor], h3, hrel],
    by rw [gaussNormSq_mul, unitCircleRotor_normSq_eq_one k, one_mul], by unfold gaussNormSq gaussConj; dsimp only; ring⟩

-- SECTION 3: PLÜCKER-FREE SECANT + OMC TIMING GRID + BURAU UNIFIED WELD

/-- Statement of the Plücker-free `SecantParabola` + OMC timing grid + `GaussInt`/ring Burau weld. -/
def PluckerFreeSecantOMCBurauWeldProp : Prop :=
  (∀ q M r : ℕ, (2 ≤ q → (q - 1) * (M * M + r * r) - (q - 2) * (M * M) = secantJ q M r) ∧
    (1 ≤ q → ∀ hM : 0 < M, (secantJ q M r : ℤ) = ((q : ℤ) - 1) * (ProjRat.ofFrame M hM (r : ℤ)).cayleyCone.norm - ((q : ℤ) - 2) * (M : ℤ) ^ 2)) ∧
  (∀ {M r : ℕ} (hM : 0 < M), r ≤ M →
    let u := ProjRat.ofFrame M hM (r : ℤ); let z : GaussInt := ⟨(M : ℤ), (r : ℤ)⟩
    u.cayleyCone.xNum = (secantProduct M r : ℤ) ∧ u.cayleyCone.yNum = ((dualAreaUpper M r + dualAreaLower M r : ℕ) : ℤ) ∧
    u.cayleyCone.norm - u.cayleyCone.yNum = ((M - r : ℕ) : ℤ) ^ 2 ∧ u.cayleyCone.norm + u.cayleyCone.yNum = ((M + r : ℕ) : ℤ) ^ 2 ∧
    u.cayleyCone.norm = gaussNormSq z ∧ u.cayleyCone.xNum ^ 2 + u.cayleyCone.yNum ^ 2 = u.cayleyCone.norm ^ 2 ∧
    (z * z).re = u.cayleyCone.xNum ∧ (z * z).im = u.cayleyCone.yNum ∧ (secantW M r : ℤ) = u.cayleyCone.xNum ∧
    secondSquareDisc (secantProduct M r : ℤ) (M : ℤ) (M : ℤ) 0 = 4 * (r : ℤ) ^ 2) ∧
  (∀ (E : ℕ) (W_win : Finset ℕ), (omcLowerPrimes W_win).card = (omcWitnessPA E W_win).card + (omcMissSet E W_win).card ∧
    (omcWitnessPA E W_win).card + W_win.card = (omcLowerPrimes W_win).card + (omcUpperPrimes E W_win).card + (omcCCSet E W_win).card) ∧
  (∀ {H Δ : ℕ}, 4 ∣ H → 4 ∣ Δ → Δ ≤ 2 * H → (H + Δ) / 4 ≤ 3 * H / 4 ∧
    (3 * H / 4 - (H + Δ) / 4) = H / 2 - Δ / 4 ∧ (3 * (H + Δ) / 4 - (H + Δ) / 4) = (3 * H / 4 - H / 4) + Δ / 2) ∧
  (∀ N d₀ Q₀ r₀ ε δ s : ℤ, N = d₀ * Q₀ + r₀ → Q₀ = d₀ + ε → (d₀ - δ) * (Q₀ + δ + s) = N → δ ^ 2 + (s + ε) * δ - (d₀ * s - r₀) = 0) ∧
  (∀ N d₀ Q₀ r₀ ε s p q : ℤ, N = d₀ * Q₀ + r₀ → Q₀ = d₀ + ε → p * q = N → s = (p + q) - (d₀ + Q₀) →
    (s + ε) ^ 2 + 4 * (d₀ * s - r₀) = secondSquareDisc N d₀ Q₀ s ∧ secondSquareDisc N d₀ Q₀ s = (q - p) ^ 2) ∧
  (∀ N d : ℕ, 0 < d → d * d ≤ N → N / (N / d) = d ∧ N % (N / d) = N % d) ∧
  (∀ (R : Type) [CommRing R] (t : R) (d : R × R × R × R),
    burau4Left t (burau4Right t (burau4Left t d)) = burau4Right t (burau4Left t (burau4Right t d))) ∧
  (∀ (R : Type) [CommRing R] {t : R}, (1 - t) * (1 + t * t) = 0 → t ^ 4 = 1 → ∀ d : R × R × R, (burauStep t)^[4] d = d) ∧
  (∀ (t : GaussInt) (d : GaussInt × GaussInt × GaussInt), burauStep t d = burau3Gauss t d ∧
    ((burau3Gauss t d).1 + (burau3Gauss t d).2.1 + (burau3Gauss t d).2.2 = d.1 + d.2.1 + d.2.2) ∧
    burau3GaussPow gaussOne 2 d = d ∧ (burau3GaussPow gaussI 4 d = d ∧ (burau3GaussPow gaussI 2 d).2.1 = -d.2.1) ∧
    burau3GaussPow gaussZero 2 d = burau3Gauss gaussZero d ∧
    (let c := fun x : GaussInt × GaussInt × GaussInt => (gaussConj x.1, gaussConj x.2.1, gaussConj x.2.2)
     c (burau3Gauss t d) = burau3Gauss (gaussConj t) (c d)))

/-- **Plücker-Free `SecantParabola` + OMC Timing Grid + Gaussian Burau Unified Weld (`LAW-4` Pure Discrete):**
    Composes `SemiprimeWitnessSecantCayleyMod12Bridge` (bypassing Plücker `R8.2-GUARD-SC1`),
    `OMCPureRatchetCore`, `OMCReciprocalCutlineAndRamanujanFoldEngine`, `SignedFTDMGaussBurauBridge`,
    and `#119` `SingleSourceFlickerAndGaussBurau` into one pure-discrete capstone theorem. -/
theorem plucker_free_secant_omc_burau_unified_weld : PluckerFreeSecantOMCBurauWeldProp := by
  refine ⟨secantJ_affine_cayleyNorm, ?_, omc_six_cardinality_conservation,
    fun h4H h4D hD => midpoint_repeating_middle_overlap_and_growth h4H h4D hD,
    reciprocal_shear_d0_delta_cancellation, second_square_timing_chain_identities,
    sqrt_quotient_reciprocity, fun R _ t d => burau4_yang_baxter t d,
    fun R _ t hpoly ht4 d => burauStep_iter_four_eq_id_of_absorber_poly hpoly ht4 d,
    fun t d => ⟨rfl, burau3Gauss_universal_supercycle_and_conjugate_sheet t d⟩⟩
  intro M r hM hrM; have hw := secantParabola_cayleyCone_five_way_weld hM hrM; dsimp only at hw ⊢
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2, by unfold secondSquareDisc secantProduct; zify [hrM]; ring⟩

-- SECTION 4: COMPACT PILLAR-16 EXPORT BUNDLE (`def`, NOT `abbrev`)

/-- Compact Pillar-16 export bundle (`def`, not `abbrev`, for Capstone `.olean` budget). -/
def Pillar16ExactSpeciesCardanoAnd5iBERGroupBundle : Prop :=
  (∀ {p₁ p₂ : ℕ}, 1 ≤ p₁ → p₁ ≤ p₂ → p₁ % 2 = 1 → p₂ % 2 = 1 →
    let m := (p₂ + p₁) / 2; let d := (p₂ - p₁) / 2
    d < m ∧ m - d = p₁ ∧ m + d = p₂ ∧ p₁ * p₂ = m ^ 2 - d ^ 2 ∧
    m ^ 2 - d ^ 2 = 2 * safeBandSum d (m - 1) + (m - d) ∧ m ^ 2 - d ^ 2 = 2 * safeBandSum d m - (m + d) ∧
    m ^ 2 - d ^ 2 = ∑ j ∈ Finset.Ico d m, (2 * j + 1) ∧ m ^ 2 - d ^ 2 = (kFlexp m 1 + m) - (kFlexp d 1 + d) ∧
    (∀ d' m' : ℕ, d' < m' → m' - d' = p₁ → m' + d' = p₂ → d' = d ∧ m' = m) ∧
    (Nat.Prime p₁ → Nat.Prime p₂ → ∀ d' m' : ℕ, d' < m' → 1 < m' - d' → m' ^ 2 - d' ^ 2 = p₁ * p₂ → d' = d ∧ m' = m) ∧
    ((d = 0 ↔ p₁ = p₂) ∧ m ^ 2 = kFlexp m 1 + m ∧ kFlexp m 1 = 2 * Nat.choose m 2)) ∧
  (∀ S : Finset ℕ,
    let B := mkGlobalExactSpeciesFormulas S (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ))
      (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ)) (fun _ => (0 : ℤ))
    2 * B.D_PP_distinct = (kFlexp S.card 1 : ℤ) ∧ B.D_PP_distinct = (Nat.choose S.card 2 : ℤ) ∧
    B.D_SQA = (S.card : ℤ) ∧ 2 * B.D_PP_distinct + B.D_SQA = (S.card : ℤ) ^ 2 ∧
    2 * B.D_SP_semiprime = (S.card : ℤ) ^ 2 + (S.card : ℤ)) ∧
  (∀ u d : ℤ, ((u + d) ^ 2 - (u - d) ^ 2 = 4 * (u * d)) ∧ (u ^ 3 - d ^ 3 = (u - d) * (u ^ 2 + u * d + d ^ 2)) ∧
    (u ≠ d → (u ^ 3 - d ^ 3) % (u - d) = 0 ∧ (u ^ 3 - d ^ 3) / (u - d) = u ^ 2 + u * d + d ^ 2 ∧
      u * d = (u + d) ^ 2 - (u ^ 3 - d ^ 3) / (u - d) ∧ 3 * (u * d) = (u ^ 3 - d ^ 3) / (u - d) - (u - d) ^ 2)) ∧
  (∀ {p₁ p₂ p₃ : ℤ}, p₁ < p₂ → p₂ < p₃ →
    let S := p₁ + p₂ + p₃; let e₂ := p₁ * p₂ + p₂ * p₃ + p₃ * p₁; let Δ₂ := S ^ 2 - 3 * e₂
    let twoΔ₂ := (p₁ - p₂) ^ 2 + (p₂ - p₃) ^ 2 + (p₃ - p₁) ^ 2; let Δ₃ := (3 * p₁ - S) * (3 * p₂ - S) * (3 * p₃ - S)
    54 * (p₁ * p₂ * p₃) = 2 * S ^ 3 - 3 * S * twoΔ₂ + 2 * Δ₃ ∧ 27 * (p₁ * p₂ * p₃) = S ^ 3 - 3 * S * Δ₂ + Δ₃ ∧
    4 * (3 * twoΔ₂) ^ 3 - 8 * 27 * Δ₃ ^ 2 = 8 * 27 ^ 2 * ((p₁ - p₂) * (p₂ - p₃) * (p₃ - p₁)) ^ 2 ∧
    0 < 4 * (3 * twoΔ₂) ^ 3 - 8 * 27 * Δ₃ ^ 2 ∧ 27 * Δ₃ ^ 2 < 4 * (3 * Δ₂) ^ 3) ∧
  (∀ p₁ p₂ p₃ m X Y : ℤ,
    let e₁ := p₁ + p₂ + p₃ + m; let e₂ := p₁ * p₂ + p₁ * p₃ + p₁ * m + p₂ * p₃ + p₂ * m + p₃ * m
    let e₃ := p₁ * p₂ * p₃ + p₁ * p₂ * m + p₁ * p₃ * m + p₂ * p₃ * m; let e₄ := p₁ * p₂ * p₃ * m
    ((X - p₁) * (X - p₂) * (X - p₃) * (X - m) = X ^ 4 - e₁ * X ^ 3 + e₂ * X ^ 2 - e₃ * X + e₄) ∧
    (Y ^ 3 - e₂ * Y ^ 2 + (e₁ * e₃ - 4 * e₄) * Y - (e₁ ^ 2 * e₄ + e₃ ^ 2 - 4 * e₂ * e₄) =
      (Y - (p₁ * p₂ + p₃ * m)) * (Y - (p₁ * p₃ + p₂ * m)) * (Y - (p₂ * p₃ + p₁ * m))) ∧
    ((p₁ * p₂ + p₃ * m) - (p₁ * p₃ + p₂ * m) = (p₁ - m) * (p₂ - p₃) ∧
     (p₁ * p₃ + p₂ * m) - (p₂ * p₃ + p₁ * m) = (p₃ - m) * (p₁ - p₂) ∧
     (p₂ * p₃ + p₁ * m) - (p₁ * p₂ + p₃ * m) = (p₂ - m) * (p₃ - p₁))) ∧
  (∀ E E₁ E₂ x a : ℤ, signedOMCComplement E₂ (signedOMCComplement E₁ x) = x + (E₂ - E₁) ∧
    signedOMCComplement E (signedOMCComplement E x) = x ∧ signedOMCComplement E x = E + bangZeroOMCComplement x ∧
    bangZeroOMCComplement (x + a) = bangZeroOMCComplement x - a ∧ signedOMCComplement E (x + a) = signedOMCComplement E x - a) ∧
  (∀ {W : ℕ}, 1 ≤ W → ∀ r₁ r₂ r₃ : ℕ, (r₁ + r₂) / W = r₁ / W + r₂ / W + carryW W r₁ r₂ ∧
    carryW W r₁ r₂ + carryW W ((r₁ + r₂) % W) r₃ = carryW W r₂ r₃ + carryW W r₁ ((r₂ + r₃) % W) ∧
    carryW W r₁ r₂ = carryW W r₂ r₁ ∧ carryW W 0 r₁ = 0 ∧ carryW W r₁ r₂ ≤ 1) ∧
  (∀ p : ℕ × ℕ, divisorSwap (divisorSwap p) = p ∧ (divisorSwap p = p ↔ p.1 = p.2) ∧
    p.1 * p.2 = (divisorSwap p).1 * (divisorSwap p).2 ∧
    (divisorSwap p = p → p.1 * p.2 = p.1 ^ 2) ∧ (0 < p.1 → p.1 * p.2 = p.1 ^ 2 → divisorSwap p = p)) ∧
  (∀ (k : ℕ) (z : GaussInt), unitCircleRotor (k + 4) = unitCircleRotor k ∧ unitCircleRotor 4 * z = z ∧
    (fun w : GaussInt => unitCircleRotor 1 * w)^[4] z = z ∧ gaussConj (gaussConj z) = z ∧
    unitCircleRotor 3 = -gaussI ∧ gaussConj (gaussI * z) = (-gaussI) * gaussConj z ∧
    gaussConj (unitCircleRotor 1 * z) = unitCircleRotor 3 * gaussConj z ∧
    gaussNormSq (unitCircleRotor k * z) = gaussNormSq z ∧ gaussNormSq (gaussConj z) = gaussNormSq z) ∧
  PluckerFreeSecantOMCBurauWeldProp

/-- Unconditional proof of `Pillar16ExactSpeciesCardanoAnd5iBERGroupBundle`. -/
theorem pillar16ExactSpeciesCardanoAnd5iBERGroupBundle_holds :
    Pillar16ExactSpeciesCardanoAnd5iBERGroupBundle :=
  ⟨semiprime_unique_centered_odd_band_bijection, exactSpecies026_semiprime_kFlexp_counts,
   folded_square_and_cubic_secant_address_identity, triprime_cardano_discriminant_strict_pos,
   quadruple_ferrari_resolvent_eq_three_middle_pairs, omc5iBER_dihedral_composition_eq_even_step,
   grid013_carry_two_cocycle_identity, lemniscate_divisor_swap_fixed_iff_square,
   gauss_dihedral_d4_order_eight_relations, plucker_free_secant_omc_burau_unified_weld⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExactSpeciesKFlexpAndCardanoBandUnificationBridge
