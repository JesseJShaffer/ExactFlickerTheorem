module

public import Goldbach.Research.PairedContinuation.SeventeenVersionPn1AndResidueExtractionBridge
public import Goldbach.Research.PairedContinuation.CardanoToroidalDihedralQuarticTurnoverBridge
public import Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge
public import Goldbach.Research.PairedContinuation.LegendreDivisibleAnchorAndPerfectFramePullbackBridge
public import Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge
public import ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
public import ExactSpecies.PrimeEX.PrimeExDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.RSCCubicGeodeCollapseAndPillar17BundleBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures (radixAnchor_prod AnchorSeq)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open ExactFlickerTheorem.PrimePulseGenerator.PrimeWavePulseGeneratorSource (P_poly R_poly)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource (IsNextPrimeAboveCutoff)
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse (factorialLighthouse primorialLighthouse)
open ExactFlickerTheorem.FlickerWaveform.Evolution.FibonacciGearTransitions (fibExec)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (canonicalRSCOf)
open ExactFlickerTheorem.ExactSpecies.PrimeEX
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ZeroOracleShadowWeaveAndKorialCalculusBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SeventeenVersionPn1AndResidueExtractionBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CardanoToroidalDihedralQuarticTurnoverBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreDivisibleAnchorAndPerfectFramePullbackBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreExactSpeciesAndOverlapCreditBridge (repeatedNoncubeSurvivors sqfreeTriprimeSurvivors)

/-!
# `25-M4b` — RSC Characteristic Cubic, Geode Collapse & Pillar 17 Run 24 v3.0.0 Master Bundle
Pure discrete `ℕ / ℤ / ℚ` capstone (`LAW-4` & `LAW-5` clean: constructive algebraic carrier):
(1) `rsc_characteristic_cubic_roots_and_disc_nonneg` (`Δ_dep ≥ 0` + Base-`p` QR `(a,b,c,d)` for `N < p^4`);
(2) `newtonian_atom_to_primeEx_f16_and_cc7_roundtrip` (`F16a–F16c` + `CC-7` + `25-M4a` 6th-atom + `#013`);
(3) `primeEx_geode_collapse_to_fuss_catalan_and_mur_integral` (`1 - s * α^2 ≠ 0` + K-orial Hyper-Catalan + MUR);
(4) Cross-welds uniting `25-M2a..b`, `25-M3a..d`, `25-M4a`, `PrimeEX` and `Pillar17Run24V3MasterBundle`.
-/

/-- Pure-`ℕ` order-`k` Fuss–Catalan number `F_k(n) = C(k * n, n) / ((k - 1) * n + 1)`. -/
def fussCatalanKorial (k n : ℕ) : ℕ := Nat.choose (k * n) n / ((k - 1) * n + 1)

private theorem fussCatalanKorial_dvd {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : ((k - 1) * n + 1) ∣ Nat.choose (k * n) n := by
  cases n with
  | zero => simp
  | succ m =>
      have hk1 : 1 ≤ k := le_trans (by norm_num) hk; have hch := Nat.choose_succ_right_eq (k * (m + 1)) m
      rw [show k * (m + 1) - m = (k - 1) * (m + 1) + 1 from Nat.sub_eq_of_eq_add
        (by calc k * (m + 1) = ((k - 1) + 1) * (m + 1) := by rw [Nat.sub_add_cancel hk1]
            _ = _ := by ring)] at hch
      have hmul : ((k - 1) * (m + 1) + 1) * ((k - 1) * Nat.choose (k * (m + 1)) m) = (k - 1) * (m + 1) * Nat.choose (k * (m + 1)) (m + 1) := by
        calc ((k - 1) * (m + 1) + 1) * ((k - 1) * Nat.choose (k * (m + 1)) m) = (k - 1) * (Nat.choose (k * (m + 1)) m * ((k - 1) * (m + 1) + 1)) := by ring
          _ = (k - 1) * (m + 1) * Nat.choose (k * (m + 1)) (m + 1) := by rw [← hch]; ring
      exact ⟨Nat.choose (k * (m + 1)) (m + 1) - (k - 1) * Nat.choose (k * (m + 1)) m, by rw [Nat.mul_sub_left_distrib, hmul]; exact (Nat.sub_eq_of_eq_add (by ring)).symm⟩

private theorem mur_integral_int (M : ℕ) :
    6 * ∑ r ∈ Finset.range M, ((M : ℤ) ^ 2 - (r : ℤ) ^ 2) = (M : ℤ) * ((M : ℤ) + 1) * (4 * (M : ℤ) - 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
      have hsplit : ∑ r ∈ Finset.range m, (((m + 1 : ℕ) : ℤ) ^ 2 - (r : ℤ) ^ 2) = ∑ _r ∈ Finset.range m, (2 * (m : ℤ) + 1) + ∑ r ∈ Finset.range m, ((m : ℤ) ^ 2 - (r : ℤ) ^ 2) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by push_cast; ring
      rw [Finset.sum_range_succ, hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, mul_add, ih]; push_cast; ring

private theorem mur_integral_nat (M : ℕ) :
    6 * ∑ r ∈ Finset.range M, (M ^ 2 - r ^ 2) = 4 * kFlexp (M + 1) 2 + 3 * kFlexp (M + 1) 1 := by
  cases M with
  | zero =>
      have hk2 : kFlexp 1 2 = 0 := by unfold kFlexp korial; rw [show 1 - 2 = 0 from rfl, Finset.prod_range_succ']; simp
      have hk1 : kFlexp 1 1 = 0 := by unfold kFlexp korial; rw [show 1 - 1 = 0 from rfl, Finset.prod_range_succ']; simp
      simp [hk2, hk1]
  | succ m =>
      set M := m + 1; have hM1 : 1 ≤ M := Nat.succ_pos m
      have hk2 : kFlexp (M + 1) 2 = (M - 1) * M * (M + 1) := by rw [kFlexp_two_eq (Nat.succ_le_succ hM1), Nat.succ_sub_succ M 1, Nat.add_sub_cancel M 1]
      have hk1 : kFlexp (M + 1) 1 = M * (M + 1) := by rw [kFlexp_one_eq (Nat.succ_pos M), Nat.add_sub_cancel M 1]
      have hcast : ((∑ r ∈ Finset.range M, (M ^ 2 - r ^ 2) : ℕ) : ℤ) = ∑ r ∈ Finset.range M, ((M : ℤ) ^ 2 - (r : ℤ) ^ 2) := by
        rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun r hr => by rw [Nat.cast_sub (Nat.pow_le_pow_left (le_of_lt (Finset.mem_range.mp hr)) 2), Nat.cast_pow, Nat.cast_pow]
      apply Int.ofNat.inj; change ((6 * ∑ r ∈ Finset.range M, (M ^ 2 - r ^ 2) : ℕ) : ℤ) = ((4 * kFlexp (M + 1) 2 + 3 * kFlexp (M + 1) 1 : ℕ) : ℤ)
      rw [Nat.cast_mul, show ((6 : ℕ) : ℤ) = 6 from rfl, hcast, mur_integral_int M]; conv_rhs => rw [hk2, hk1]
      push_cast [hM1]; ring

private theorem c_rsc_pos {n : ℕ} (hn : 1 ≤ n) : let C := canonicalRSCOf hn; 1 ≤ C.R ∧ 1 ≤ C.S ∧ 1 ≤ C.C :=
  ⟨Nat.pos_of_ne_zero fun h => by have e := (canonicalRSCOf hn).h_eq; rw [h, zero_mul, zero_mul] at e; linarith,
   Nat.pos_of_ne_zero fun h => by have e := (canonicalRSCOf hn).h_eq; rw [h, zero_pow (by norm_num), mul_zero, zero_mul] at e; linarith,
   Nat.pos_of_ne_zero fun h => by have e := (canonicalRSCOf hn).h_eq; rw [h, zero_pow (by norm_num), mul_zero] at e; linarith⟩

-- SECTION 1: RSC CHARACTERISTIC CUBIC, `F16a–F16c` / `CC-7` ROUNDTRIP & GEODE COLLAPSE

/-- **1. RSC Characteristic Cubic on `{R, S^2, C^3}` (`Δ_dep ≥ 0`) & Base-`p` QR `(a, b, c, d)` Depth Readout (`OWF-GUARD-1`):** -/
theorem rsc_characteristic_cubic_roots_and_disc_nonneg
    {R S C N p : ℕ} (hRSC : R * S ^ 2 * C ^ 3 = N) (hN : 1 ≤ N) (hp : 2 ≤ p) (hNp : N < p ^ 4) (X : ℤ) :
    let u : ℤ := R; let v : ℤ := (S : ℤ) ^ 2; let w : ℤ := (C : ℤ) ^ 3
    let sig : ℤ := u + v + w; let e₂ : ℤ := u * v + u * w + v * w
    let Δ₂ : ℤ := sig ^ 2 - 3 * e₂; let Δ₃ : ℤ := (3 * u - sig) * (3 * v - sig) * (3 * w - sig)
    let d : ℕ := N % p; let q₁ : ℕ := N / p; let c : ℕ := q₁ % p; let q₂ : ℕ := q₁ / p; let b : ℕ := q₂ % p; let a : ℕ := q₂ / p
    (X ^ 3 - sig * X ^ 2 + e₂ * X - (N : ℤ) = (X - u) * (X - v) * (X - w)) ∧
    ((X ^ 3 - sig * X ^ 2 + e₂ * X = (N : ℤ)) ↔ X = u ∨ X = v ∨ X = w) ∧
    (cubicValue (-sig) e₂ (-(N : ℤ)) X = 0 ↔ X = u ∨ X = v ∨ X = w) ∧
    27 * (N : ℤ) = sig ^ 3 - 3 * sig * Δ₂ + Δ₃ ∧ 4 * Δ₂ ^ 3 - Δ₃ ^ 2 = 27 * ((u - v) * (v - w) * (w - u)) ^ 2 ∧
    0 ≤ 4 * Δ₂ ^ 3 - Δ₃ ^ 2 ∧ (u < v → v < w → 0 < 4 * Δ₂ ^ 3 - Δ₃ ^ 2) ∧
    (a < p ∧ b < p ∧ c < p ∧ d < p ∧ N = a * p ^ 3 + b * p ^ 2 + c * p + d ∧
      eDepthExec N p ≤ 3 ∧ (eDepthExec N p = 0 ↔ d ≠ 0) ∧ (eDepthExec N p = 1 ↔ d = 0 ∧ c ≠ 0) ∧
      (eDepthExec N p = 2 ↔ d = 0 ∧ c = 0 ∧ b ≠ 0) ∧ (eDepthExec N p = 3 ↔ d = 0 ∧ c = 0 ∧ b = 0 ∧ a ≠ 0)) := by
  dsimp only; set u : ℤ := (R : ℤ); set v : ℤ := (S : ℤ) ^ 2; set w : ℤ := (C : ℤ) ^ 3
  set sig : ℤ := u + v + w; set e₂ : ℤ := u * v + u * w + v * w; set Δ₂ : ℤ := sig ^ 2 - 3 * e₂; set Δ₃ : ℤ := (3 * u - sig) * (3 * v - sig) * (3 * w - sig)
  have hNZ : (N : ℤ) = u * v * w := by dsimp only [u, v, w]; exact_mod_cast hRSC.symm
  have hfac : X ^ 3 - sig * X ^ 2 + e₂ * X - (N : ℤ) = (X - u) * (X - v) * (X - w) := by rw [hNZ]; dsimp only [sig, e₂]; ring
  have hroots : (X ^ 3 - sig * X ^ 2 + e₂ * X = (N : ℤ)) ↔ X = u ∨ X = v ∨ X = w := by rw [← sub_eq_zero, hfac]; simp only [mul_eq_zero, sub_eq_zero, or_assoc]
  have hcub : cubicValue (-sig) e₂ (-(N : ℤ)) X = 0 ↔ X = u ∨ X = v ∨ X = w := by
    rw [show cubicValue (-sig) e₂ (-(N : ℤ)) X = X ^ 3 - sig * X ^ 2 + e₂ * X - (N : ℤ) by unfold cubicValue; ring, hfac]; simp only [mul_eq_zero, sub_eq_zero, or_assoc]
  have hcard : 27 * (N : ℤ) = sig ^ 3 - 3 * sig * Δ₂ + Δ₃ := by rw [hNZ]; dsimp only [sig, e₂, Δ₂, Δ₃]; ring
  have hdisc : 4 * Δ₂ ^ 3 - Δ₃ ^ 2 = 27 * ((u - v) * (v - w) * (w - u)) ^ 2 := by dsimp only [sig, e₂, Δ₂, Δ₃]; ring
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le (by norm_num) hp
  set d := N % p; set q₁ := N / p; set c := q₁ % p; set q₂ := q₁ / p; set b := q₂ % p; set a := q₂ / p
  have hdm1 : p * q₁ + d = N := Nat.div_add_mod N p; have hdm2 : p * q₂ + c = q₁ := Nat.div_add_mod q₁ p; have hdm3 : p * a + b = q₂ := Nat.div_add_mod q₂ p
  have hq1_lt : q₁ < p ^ 3 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (hdm1 ▸ Nat.le_add_right (p * q₁) d) (by rw [← pow_succ']; exact hNp) : p * q₁ < p * p ^ 3)
  have hq2_lt : q₂ < p ^ 2 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (hdm2 ▸ Nat.le_add_right (p * q₂) c) (by rw [← pow_succ']; exact hq1_lt) : p * q₂ < p * p ^ 2)
  have ha_lt : a < p := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (hdm3 ▸ Nat.le_add_right (p * a) b) (by rw [← sq]; exact hq2_lt) : p * a < p * p)
  have hN_eq : N = a * p ^ 3 + b * p ^ 2 + c * p + d := by (conv_lhs => rw [← hdm1, ← hdm2, ← hdm3]); ring
  have hdvd1 : p ∣ N ↔ d = 0 := ⟨Nat.mod_eq_zero_of_dvd, Nat.dvd_of_mod_eq_zero⟩
  have hdvd2 : p ^ 2 ∣ N ↔ d = 0 ∧ c = 0 := ⟨fun h2 => let hd0 := hdvd1.mp (dvd_trans (by rw [sq]; exact dvd_mul_right p p) h2)
    ⟨hd0, Nat.mod_eq_zero_of_dvd ((Nat.mul_dvd_mul_iff_left hp_pos).mp (by rw [show N = p * q₁ by rw [← hdm1, hd0, add_zero], sq] at h2; exact h2))⟩,
    fun ⟨hd0, hc0⟩ => ⟨a * p + b, by rw [hN_eq, hd0, hc0]; ring⟩⟩
  have hdvd3 : p ^ 3 ∣ N ↔ d = 0 ∧ c = 0 ∧ b = 0 := ⟨fun h3 => by
    obtain ⟨hd0, hc0⟩ := hdvd2.mp (dvd_trans ⟨p, by ring⟩ h3); rw [show N = p ^ 2 * (a * p + b) by rw [hN_eq, hd0, hc0]; ring, show p ^ 3 = p ^ 2 * p by ring] at h3
    exact ⟨hd0, hc0, Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right ⟨a, mul_comm a p⟩).mp ((Nat.mul_dvd_mul_iff_left (pow_pos hp_pos 2)).mp h3)) (Nat.mod_lt q₂ hp_pos)⟩,
    fun ⟨hd0, hc0, hb0⟩ => ⟨a, by rw [hN_eq, hd0, hc0, hb0]; ring⟩⟩
  obtain ⟨he_dvd, he_not⟩ := eDepthExec_spec hN hp
  have he_le3 : eDepthExec N p ≤ 3 := by by_contra hgt; exact Nat.not_dvd_of_pos_of_lt hN hNp (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) he_dvd)
  have hdvd_iff : ∀ k : ℕ, p ^ k ∣ N ↔ k ≤ eDepthExec N p := fun k =>
    ⟨fun hk => by by_contra hgt; exact he_not (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hk), fun hk => dvd_trans (pow_dvd_pow p hk) he_dvd⟩
  have h1 := hdvd_iff 1; rw [pow_one, hdvd1] at h1; have h2 := hdvd_iff 2; rw [hdvd2] at h2; have h3 := hdvd_iff 3; rw [hdvd3] at h3
  refine ⟨hfac, hroots, hcub, hcard, hdisc, by rw [hdisc]; positivity,
    fun huv hvw => by rw [hdisc]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr huv.ne) (sub_ne_zero.mpr hvw.ne)) (sub_ne_zero.mpr (lt_trans huv hvw).ne'))),
    ha_lt, Nat.mod_lt q₂ hp_pos, Nat.mod_lt q₁ hp_pos, Nat.mod_lt N hp_pos, hN_eq, he_le3,
    ⟨fun h0 hd0 => by have hle := h1.mp hd0; rw [h0] at hle; exact absurd hle (by norm_num), fun hd0 => Nat.eq_zero_of_not_pos fun hpos => hd0 (h1.mpr hpos)⟩,
    ⟨fun h => ⟨h1.mpr h.symm.le, fun hc0 => by have := h2.mp ⟨h1.mpr h.symm.le, hc0⟩; rw [h] at this; exact absurd this (by norm_num)⟩, fun ⟨hd0, hc0⟩ => le_antisymm (Nat.le_of_not_lt fun hgt => hc0 (h2.mpr hgt).2) (h1.mp hd0)⟩,
    ⟨fun h => ⟨(h2.mpr h.symm.le).1, (h2.mpr h.symm.le).2, fun hb0 => by have := h3.mp ⟨(h2.mpr h.symm.le).1, (h2.mpr h.symm.le).2, hb0⟩; rw [h] at this; exact absurd this (by norm_num)⟩, fun ⟨hd0, hc0, hb0⟩ => le_antisymm (Nat.le_of_not_lt fun hgt => hb0 (h3.mpr hgt).2.2) (h2.mp ⟨hd0, hc0⟩)⟩,
    ⟨fun h => ⟨(h3.mpr h.symm.le).1, (h3.mpr h.symm.le).2.1, (h3.mpr h.symm.le).2.2, fun ha0 => by have h0 := hN_eq; rw [ha0, (h3.mpr h.symm.le).2.2, (h3.mpr h.symm.le).2.1, (h3.mpr h.symm.le).1] at h0; simp at h0; exact Nat.ne_of_gt hN h0⟩, fun ⟨hd0, hc0, hb0, _⟩ => le_antisymm he_le3 (h3.mp ⟨hd0, hc0, hb0⟩)⟩⟩

/-- **2. Newtonian Atom to `PrimeEX` `F16a–F16c` + `CC-7` Global Absorber Roundtrip + `#013` OMC Lock:** -/
theorem newtonian_atom_to_primeEx_f16_and_cc7_roundtrip
    {n p E_max A : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) (hE : eDepthExec n p ≤ 2 * E_max) (hA : 1 ≤ A) :
    let D_pulse : ℕ → ℤ := fun k => b_pulse_z n (additiveRung p k)
    let T_6 := ∏ q ∈ primeDivisorSupport n, additiveRung q (sixthAtomQuotient n q).toNat
    let D_5 := ∏ q ∈ primeDivisorSupport n, additiveRung q (eDepthExec n q % 6)
    let C_rsc := canonicalRSCOf hn
    let A_sq := (ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C).1
    let T := (ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C).2
    PrimeExDefinitions.pulseLinReg D_pulse = (PrimeExDefinitions.linExp (eDepthExec n p) : ℤ) ∧
    PrimeExDefinitions.pulseSqIndReg D_pulse = (PrimeExDefinitions.sqInd (eDepthExec n p) : ℤ) ∧
    PrimeExDefinitions.pulseCbReg E_max D_pulse = (PrimeExDefinitions.cbExp (eDepthExec n p) : ℤ) ∧
    PrimeExDefinitions.pulseSharedReg E_max D_pulse = (PrimeExDefinitions.sharedInd (eDepthExec n p) : ℤ) ∧
    PrimeExDefinitions.pulseSqAmpReg E_max D_pulse = (PrimeExDefinitions.sqExp (eDepthExec n p) : ℤ) ∧
    sixthAtomQuotient n p = (eDepthExec n p / 6 : ℕ) ∧ D_5 * T_6 ^ 6 = A_sq * T ^ 2 ∧
    A_sq * T ^ 2 = C_rsc.R * C_rsc.S ^ 2 * C_rsc.C ^ 3 ∧ C_rsc.R * C_rsc.S ^ 2 * C_rsc.C ^ 3 = n ∧
    Squarefree A_sq ∧ Nat.gcd T A_sq = C_rsc.C ∧ ExSquareExCubeAbsorbers.fromSquareAbsorberPair A_sq T = (C_rsc.R, C_rsc.S, C_rsc.C) ∧
    (∃ W : WaveShearQuotientWitness, W.A = A ∧ W.d = A_sq ∧ W.cardinal = n ∧ W.isZeroFiberHit ∧ A * W.t_wave + W.r_slot = A_sq * W.u_cof ∧ W.u_cof = T ^ 2) ∧
    (∃ W₆ : WaveShearQuotientWitness, W₆.A = A ∧ W₆.d = T_6 ^ 6 ∧ W₆.cardinal = n ∧ W₆.isZeroFiberHit ∧ W₆.u_cof = D_5) := by
  dsimp only; set D_pulse : ℕ → ℤ := fun k => b_pulse_z n (additiveRung p k)
  have hD_eq : D_pulse = fun k => if k ≤ eDepthExec n p then 1 else 0 := funext fun k => by
    have pp : 1 ≤ p := le_trans (by norm_num) hp; have hpos : 1 ≤ additiveRung p k := by rw [additiveRung_eq_radix p pp, radixAnchor_prod]; exact Nat.pow_pos pp
    by_cases hk : k ≤ eDepthExec n p
    · rw [ite_eq_left hk]; exact (atom_pulse_iff hn hp k).mpr hk
    · rw [ite_eq_right hk]; exact (b_pulse_z_eq_zero_iff_not_dvd hn hpos).mpr fun hd => hk ((atom_pulse_iff hn hp k).mp ((b_pulse_z_eq_one_iff_dvd hn hpos).mpr hd))
  have hf16 := PrimeExDefinitions.cc5_pulse_registers_eq_natMin_registers hE; dsimp only at hf16; rw [← hD_eq] at hf16
  have h6 := sixth_atom_readout hn hp; have habs := sixth_atom_absorber hn
  set T_6 := ∏ q ∈ primeDivisorSupport n, additiveRung q (sixthAtomQuotient n q).toNat; set D_5 := ∏ q ∈ primeDivisorSupport n, additiveRung q (eDepthExec n q % 6)
  set C_rsc := canonicalRSCOf hn; set pair := ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C; set A_sq := pair.1; set T := pair.2
  obtain ⟨hR1, hS1, hC1⟩ := c_rsc_pos hn; have hcc7 := ExSquareExCubeAbsorbers.squareAbsorber_global_and_gcd_recovery hR1 hS1 hC1 C_rsc.hR_sqf C_rsc.hC_sqf C_rsc.hR_SC_cop
  dsimp only at hcc7; have hA_sq1 : 1 ≤ A_sq := Nat.mul_pos hR1 hC1; have hT6_1 : 1 ≤ T_6 ^ 6 := Nat.pos_of_ne_zero fun h => by have h0 : T_6 ^ 6 * D_5 = n := habs; rw [h, zero_mul] at h0; linarith
  obtain ⟨W, hWA, hWd, hWcard, _⟩ := mkWaveShearQuotientWitness A hA A_sq hA_sq1 n; obtain ⟨W₆, hW₆A, hW₆d, hW₆card, _⟩ := mkWaveShearQuotientWitness A hA (T_6 ^ 6) hT6_1 n
  have hWz : W.isZeroFiberHit := (zeroFiberHit_iff_dvd W).mpr (by rw [hWcard, hWd]; exact ⟨T ^ 2, by rw [hcc7.1, C_rsc.h_eq]⟩)
  have hW₆z : W₆.isZeroFiberHit := (zeroFiberHit_iff_dvd W₆).mpr (by rw [hW₆card, hW₆d]; exact ⟨D_5, habs.symm⟩)
  exact ⟨hf16.1, hf16.2.1, hf16.2.2.1, hf16.2.2.2.1, hf16.2.2.2.2, h6.1,
    (mul_comm D_5 _).trans (habs.trans (C_rsc.h_eq.symm.trans hcc7.1.symm)), hcc7.1, C_rsc.h_eq, hcc7.2.2.1, hcc7.2.2.2.1, hcc7.2.2.2.2,
    ⟨W, hWA, hWd, hWcard, hWz, by rw [← hWA, ← hWd, W.h_grid_eq, hWz.1, add_zero], Nat.eq_of_mul_eq_mul_left hA_sq1 (by conv_lhs => rw [← hWd, ← hWz.2, hWcard, ← C_rsc.h_eq, ← hcc7.1])⟩,
    ⟨W₆, hW₆A, hW₆d, hW₆card, hW₆z, Nat.eq_of_mul_eq_mul_left hT6_1 (by conv_lhs => rw [← hW₆d, ← hW₆z.2, hW₆card, ← habs])⟩⟩

/-- **3. `PrimeEX` Infinite-Geode Collapse (`1 - s * α^2 ≠ 0`), K-orial Hyper-Catalan Quotient & MUR Integral:** -/
theorem primeEx_geode_collapse_to_fuss_catalan_and_mur_integral
    (s c α : ℚ) (hden : 1 - s * α ^ 2 ≠ 0) {k : ℕ} (hk : 2 ≤ k) (n m m₂ m₃ M : ℕ) :
    (1 - α) * (1 - s * α ^ 2) + s * α ^ 2 + c * α ^ 3 = 1 - α + (s + c) * α ^ 3 ∧
    (1 - α) + (s * α ^ 2) / (1 - s * α ^ 2) + (c * α ^ 3) / (1 - s * α ^ 2) = (1 - α + (s + c) * α ^ 3) / (1 - s * α ^ 2) ∧
    (((1 - α) + (s * α ^ 2) / (1 - s * α ^ 2) + (c * α ^ 3) / (1 - s * α ^ 2) = 0) ↔ α = 1 + (s + c) * α ^ 3) ∧
    ((k - 1) * n + 1) * fussCatalanKorial k n = Nat.choose (k * n) n ∧
    ((k - 1) * n + 1) * Nat.factorial n * fussCatalanKorial k n = korial ((k - 1) * n + 1) n ∧
    (fussCatalanKorial k n : ℚ) = (korial ((k - 1) * n + 1) n : ℚ) / ((((k - 1) * n + 1) * Nat.factorial n : ℕ) : ℚ) ∧
    (fussCatalanKorial k (m + 1) : ℚ) = (korial ((k - 1) * (m + 1) + 2) m : ℚ) / (Nat.factorial (m + 1) : ℚ) ∧
    (1 ≤ m₂ + m₃ → korial (2 + m₂ + 2 * m₃) (m₂ + m₃ - 1) * Nat.factorial (1 + m₂ + 2 * m₃) = Nat.factorial (2 * m₂ + 3 * m₃)) ∧
    6 * (∑ r ∈ Finset.range M, (M ^ 2 - r ^ 2)) = 4 * kFlexp (M + 1) 2 + 3 * kFlexp (M + 1) 1 ∧
    (∑ r ∈ Finset.range M, ((M : ℚ) ^ 2 - (r : ℚ) ^ 2)) = (4 * (kFlexp (M + 1) 2 : ℚ) + 3 * (kFlexp (M + 1) 1 : ℚ)) / 6 := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk
  have hfrac : (1 - α) + (s * α ^ 2) / (1 - s * α ^ 2) + (c * α ^ 3) / (1 - s * α ^ 2) = (1 - α + (s + c) * α ^ 3) / (1 - s * α ^ 2) := by
    rw [add_assoc, ← add_div, eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]; ring
  have hfc_mul : ((k - 1) * n + 1) * fussCatalanKorial k n = Nat.choose (k * n) n := Nat.mul_div_cancel' (fussCatalanKorial_dvd hk n)
  have hkor_fc : ((k - 1) * n + 1) * Nat.factorial n * fussCatalanKorial k n = korial ((k - 1) * n + 1) n := by
    rw [korial_eq_factorial_mul_choose (Nat.succ_pos _) n, show (k - 1) * n + 1 + n - 1 = k * n from by rw [Nat.add_right_comm, Nat.add_sub_cancel, show (k - 1) * n + n = (k - 1 + 1) * n by ring, Nat.sub_add_cancel hk1], mul_right_comm ((k - 1) * n + 1), hfc_mul, mul_comm]
  have hfc_succ : Nat.factorial (m + 1) * fussCatalanKorial k (m + 1) = korial ((k - 1) * (m + 1) + 2) m := by
    have hstep : korial ((k - 1) * (m + 1) + 1) (m + 1) = ((k - 1) * (m + 1) + 1) * korial ((k - 1) * (m + 1) + 2) m := by
      unfold korial; rw [Finset.prod_range_succ', add_zero, mul_comm]; exact congrArg (((k - 1) * (m + 1) + 1) * ·) (Finset.prod_congr rfl fun j _ => by ring)
    have hkor_s : korial ((k - 1) * (m + 1) + 1) (m + 1) = Nat.factorial (m + 1) * Nat.choose (k * (m + 1)) (m + 1) := by
      rw [korial_eq_factorial_mul_choose (Nat.succ_pos _) (m + 1), show (k - 1) * (m + 1) + 1 + (m + 1) - 1 = k * (m + 1) from by rw [Nat.add_right_comm, Nat.add_sub_cancel, show (k - 1) * (m + 1) + (m + 1) = (k - 1 + 1) * (m + 1) by ring, Nat.sub_add_cancel hk1]]
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos ((k - 1) * (m + 1)))
    rw [mul_left_comm, show ((k - 1) * (m + 1) + 1) * fussCatalanKorial k (m + 1) = Nat.choose (k * (m + 1)) (m + 1) from Nat.mul_div_cancel' (fussCatalanKorial_dvd hk (m + 1)), ← hkor_s, hstep]
  have hmurN := mur_integral_nat M
  refine ⟨by ring, hfrac, by rw [hfrac, div_eq_zero_iff, or_iff_left hden]; exact ⟨fun h => by linarith, fun h => by linarith⟩, hfc_mul, hkor_fc,
    by rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos n)))), ← Nat.cast_mul, mul_comm, hkor_fc],
    by rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.factorial_pos _))), ← Nat.cast_mul, mul_comm, hfc_succ],
    fun hm23 => by
      have hadd1 : (m₂ + m₃ - 1) + 1 = m₂ + m₃ := Nat.sub_add_cancel hm23
      have h1 : 2 + m₂ + 2 * m₃ + (m₂ + m₃ - 1) - 1 = 2 * m₂ + 3 * m₃ := by rw [show 2 + m₂ + 2 * m₃ + (m₂ + m₃ - 1) = (m₂ + 2 * m₃ + ((m₂ + m₃ - 1) + 1)) + 1 by ring, Nat.add_sub_cancel, hadd1]; ring
      have h2 : 2 * m₂ + 3 * m₃ - (m₂ + m₃ - 1) = 1 + m₂ + 2 * m₃ := Nat.sub_eq_of_eq_add (by rw [show 1 + m₂ + 2 * m₃ + (m₂ + m₃ - 1) = m₂ + 2 * m₃ + ((m₂ + m₃ - 1) + 1) by ring, hadd1]; ring)
      rw [korial_eq_factorial_mul_choose (by linarith : 1 ≤ 2 + m₂ + 2 * m₃), h1, mul_comm (Nat.factorial (m₂ + m₃ - 1)), ← h2, Nat.choose_mul_factorial_mul_factorial (le_trans (Nat.sub_le _ _) (by linarith))],
    hmurN, ?_⟩
  have hNat := congrArg (Nat.cast (R := ℚ)) hmurN
  have hsum : ((∑ r ∈ Finset.range M, (M ^ 2 - r ^ 2) : ℕ) : ℚ) = ∑ r ∈ Finset.range M, ((M : ℚ) ^ 2 - (r : ℚ) ^ 2) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun r hr => by rw [Nat.cast_sub (Nat.pow_le_pow_left (le_of_lt (Finset.mem_range.mp hr)) 2), Nat.cast_pow, Nat.cast_pow]
  push_cast [← hsum] at hNat ⊢; linarith

-- SECTION 2: `25-M2` + `25-M3` + `25-M4a` + `PrimeEX` UNIFIED CROSS-WELDS

/-- **4. All-`k` Reciprocity, `PA + K + N = 1` Trichotomy, `D * T^2` Kernel & `PrimeEX` Species Weld:** -/
theorem allK_reciprocity_pa_k_n_and_primeEx_species_weld
    {x z k : ℕ} (hx : 1 ≤ x) (hx2 : 2 ≤ x) (hrough : headClearPred z x) (hcut : x < (z + 1) ^ k) :
    let C_rsc := canonicalRSCOf hx
    let D := (ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C).1
    let T := (ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C).2
    (bigOmega x < k ∧ ∀ p : ℕ, p.Prime → eDepthExec x p < k) ∧
    (D * T ^ 2 = x ∧ Squarefree D ∧ (¬ Squarefree x ↔ 2 ≤ T) ∧
      ExSquareExCubeAbsorbers.fromSquareAbsorberPair D T = (C_rsc.R, C_rsc.S, C_rsc.C)) ∧
    (x.Prime ∨ (2 ≤ x ∧ ¬ x.Prime ∧ Squarefree x) ∨ (2 ≤ x ∧ ¬ Squarefree x)) ∧
    (¬ (x.Prime ∧ 2 ≤ x ∧ ¬ x.Prime ∧ Squarefree x) ∧ ¬ (x.Prime ∧ 2 ≤ x ∧ ¬ Squarefree x) ∧
      ¬ ((2 ≤ x ∧ ¬ x.Prime ∧ Squarefree x) ∧ (2 ≤ x ∧ ¬ Squarefree x))) ∧
    (∀ y m : ℕ, ¬ Squarefree y → 1 ≤ m → ¬ Squarefree (y * m)) ∧
    (k = 6 → bigOmega x ≤ 5 ∧ ∀ p : ℕ, p.Prime → sixthAtomQuotient x p = 0 ∧ eDepthExec x p ≤ 5) ∧
    eDepthExec x 10 = min (eDepthExec x 2) (eDepthExec x 5) := by
  dsimp only; set C_rsc := canonicalRSCOf hx; set pair := ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C; set D := pair.1; set T := pair.2
  obtain ⟨hR1, hS1, hC1⟩ := c_rsc_pos hx
  have hcc7 := ExSquareExCubeAbsorbers.squareAbsorber_global_and_gcd_recovery hR1 hS1 hC1 C_rsc.hR_sqf C_rsc.hC_sqf C_rsc.hR_SC_cop
  dsimp only at hcc7; have hDT2 : D * T ^ 2 = x := hcc7.1.trans C_rsc.h_eq; have hD_sqf : Squarefree D := hcc7.2.2.1; have hT1 : 1 ≤ T := Nat.pos_of_ne_zero fun h => by rw [h, zero_pow (by norm_num), mul_zero] at hDT2; linarith
  have hnsq_iff : ¬ Squarefree x ↔ 2 ≤ T :=
    ⟨fun hnsq => by by_contra hlt; have hTeq : T = 1 := (by linarith); rw [hTeq, one_pow, mul_one] at hDT2; exact hnsq (hDT2 ▸ hD_sqf),
     fun hT2 hsq => by have hu := Nat.isUnit_iff.mp (hsq T ⟨D, by rw [← hDT2]; ring⟩); linarith⟩
  have htri : x.Prime ∨ (2 ≤ x ∧ ¬ x.Prime ∧ Squarefree x) ∨ (2 ≤ x ∧ ¬ Squarefree x) := if hp : x.Prime then Or.inl hp else
    (lt_or_ge T 2).elim (fun hlt => Or.inr (Or.inl ⟨hx2, hp, by have hTeq : T = 1 := (by linarith); rw [← hDT2, hTeq, one_pow, mul_one]; exact hD_sqf⟩)) (fun hge => Or.inr (Or.inr ⟨hx2, hnsq_iff.mpr hge⟩))
  exact ⟨common_cutoff_residual_allK hx le_rfl (Nat.one_mul x) hrough hcut, ⟨hDT2, hD_sqf, hnsq_iff, hcc7.2.2.2.2⟩, htri,
    ⟨fun ⟨h1, h2⟩ => h2.2.1 h1, fun ⟨h1, h2⟩ => h2.2 h1.squarefree, fun ⟨h1, h2⟩ => h2.2 h1.2.2⟩,
    fun y m hnsq _ hsq => hnsq fun r hr => hsq r (dvd_mul_of_dvd_left hr m),
    fun hk6 => common_cutoff_residual_depthFive hx le_rfl (Nat.one_mul x) hrough (hk6 ▸ hcut), decimal_depth_eq_min hx⟩

/-- **5. Collapsing Wave-Onset, Factorial Wavelength Promotion & `P(n+1)` `Γ_N` Residue Weld:** -/
theorem collapsing_wave_onset_factorial_wavelength_and_pn1_residue_weld
    {A m N q i r c e j u : ℕ} (hN : 2 ≤ N) (hA : 1 ≤ A) (_hm : 1 ≤ m) (hu : u < A)
    (_hc : 1 ≤ c) (he : 1 ≤ e) (hx : c * (i * A + r) ^ e = j * A + u) (hq_next : IsNextPrimeAboveCutoff N q) :
    (c * i ^ e * A ^ (e - 1) ≤ j ∧ ((i * A + r) ^ 2 ≤ j * A + u → i ^ 2 * A ≤ j)) ∧
    (let lam := m / Nat.gcd A m; m / Nat.gcd ((N + 1) * A) m = lam / Nat.gcd lam (N + 1)) ∧
    (∀ d : ℕ, 1 ≤ d → 2 * d ≤ N → d ^ 2 ∣ Nat.factorial N) ∧
    (∑ X ∈ Finset.range q, ((factorialWaveBivariatePoly N q).coeff X).eval 1) =
      ((q : ℤ) - 1) * (factorialAnchorGamma N : ℤ) * (Nat.totient (primorialLighthouse N) : ℤ) ∧
    (∑ X ∈ Finset.range q, ((Finset.range (factorialLighthouse N)).filter
      (fun v => Nat.Coprime v (primorialLighthouse N) ∧ ¬ (q ∣ X * factorialLighthouse N + v))).card) =
      factorialAnchorGamma N * Nat.totient (q * primorialLighthouse N) := by
  have hgen : c * i ^ e * A ^ (e - 1) ≤ j := Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (by
    calc c * i ^ e * A ^ (e - 1) * A = c * (i * A) ^ e := by rw [mul_assoc (c * i ^ e), ← pow_succ, Nat.sub_add_cancel he, mul_pow]; ring
      _ ≤ c * (i * A + r) ^ e := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.le_add_right _ _) e)
      _ = j * A + u := hx
      _ < (j + 1) * A := by nlinarith))
  have hlpf : (i * A + r) ^ 2 ≤ j * A + u → i ^ 2 * A ≤ j := fun hsq => Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right
    (by have := Nat.pow_le_pow_left (Nat.le_add_right (i * A) r) 2; nlinarith))
  have hlam : (let lam := m / Nat.gcd A m; m / Nat.gcd ((N + 1) * A) m = lam / Nat.gcd lam (N + 1)) := by
    dsimp only; set g := Nat.gcd A m; have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hA
    set a := A / g; set lam := m / g
    have hAg : A = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left A m)).symm; have hmg : m = g * lam := (Nat.mul_div_cancel' (Nat.gcd_dvd_right A m)).symm
    have hgcd_eq : Nat.gcd ((N + 1) * A) m = g * Nat.gcd lam (N + 1) := by
      rw [hAg, hmg, show (N + 1) * (g * a) = g * ((N + 1) * a) by ring, Nat.gcd_mul_left]
      exact congrArg (g * ·) ((Nat.Coprime.gcd_mul_right_cancel (N + 1) (Nat.coprime_div_gcd_div_gcd hg_pos)).trans (Nat.gcd_comm _ _))
    rw [hgcd_eq, hmg, Nat.mul_div_mul_left _ _ hg_pos]
  have hfac_sq : ∀ d : ℕ, 1 ≤ d → 2 * d ≤ N → d ^ 2 ∣ Nat.factorial N := fun d hd h2dN => by
    have haux : ∀ n : ℕ, 2 * d ≤ n → d ^ 2 ∣ Nat.factorial n := fun n hn => by
      induction n with
      | zero => exact absurd hn (by linarith)
      | succ k ih =>
        by_cases hlt : 2 * d ≤ k
        · rw [Nat.factorial_succ]; exact dvd_mul_of_dvd_right (ih hlt) (k + 1)
        · have heq : k + 1 = 2 * d := Nat.le_antisymm (Nat.lt_of_not_ge hlt) hn
          have h2d1 : 2 * d - 1 + 1 = 2 * d := Nat.sub_add_cancel (by linarith)
          rw [heq]; conv_rhs => rw [← h2d1, Nat.factorial_succ]
          rw [sq]; exact mul_dvd_mul ⟨2, by rw [h2d1, mul_comm]⟩ (Nat.dvd_factorial hd (by linarith))
    exact haux N h2dN
  have hres := pn1_gamma_residue_class_wave_slice_conservation hN hq_next
  exact ⟨⟨hgen, hlpf⟩, hlam, hfac_sq, hres.2.1, hres.2.2.1⟩

/-- **6. Anchored Cardano Cubic, Three-Factor Band & Toroidal Dihedral Step Weld:** -/
theorem cardano_cubic_secant_band_and_toroidal_dihedral_weld
    {A : ℕ} (hA : 1 ≤ A) (A_seq : AnchorSeq) (level : ℕ) (delta b c d s E x y u v : ℤ) (hs : 2 * s = c - b + 1)
    {m p₁ p₂ p₃ : ℤ} (hm1 : m < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃)
    {E_nat a_nat : ℕ} (haE : a_nat ≤ E_nat) (hodd : (E_nat - a_nat) % 2 = 1) :
    (cubicValue b c d (x + 1) = cubicValue b c d x + cubicFirst b c x ∧
      cubicValue b c d (anchoredOffset A_seq level delta) = 0 ↔
        (cubicValue b c d (x + 1) = cubicValue b c d x + cubicFirst b c x ∧
          OperationalWaveSumCommRingAndWalkBridge.sHat
            (HalfSumAdditiveRootAndCardanoBandBridge.halfSumZ (anchoredOffset A_seq level delta) + s)
            (HalfSumAdditiveRootAndCardanoBandBridge.halfSumZ (anchoredOffset A_seq level delta) +
              s + anchoredOffset A_seq level delta + b - 1) = b * c - d)) ∧
    threeFactorBand y u v = y * (y + u) * (y + v) ∧
    (let y₁ := p₁ * p₂ + p₃ * m; let y₂ := p₁ * p₃ + p₂ * m; let y₃ := p₂ * p₃ + p₁ * m
     let SY := y₁ + y₂ + y₃; let Δ₂Y := SY ^ 2 - 3 * (y₁ * y₂ + y₂ * y₃ + y₃ * y₁); let Δ₃Y := (3 * y₁ - SY) * (3 * y₂ - SY) * (3 * y₃ - SY)
     27 * (y₁ * y₂ * y₃) = SY ^ 3 - 3 * SY * Δ₂Y + Δ₃Y ∧ 27 * Δ₃Y ^ 2 < 4 * (3 * Δ₂Y) ^ 3) ∧
    Nat.gcd (E_nat - a_nat) (E_nat + 2 - a_nat) = 1 ∧
    (∀ cg : FourQuadrantToroidalGridAndEightOctantFactorBridge.FourQuadrantSignedGrid A,
      Operations.OMC.SignedOMC5iBER_Arithmetic.signedOMCComplement E (FourQuadrantToroidalGridAndEightOctantFactorBridge.fourQuadRecon cg) =
      E + FourQuadrantToroidalGridAndEightOctantFactorBridge.fourQuadRecon (FourQuadrantToroidalGridAndEightOctantFactorBridge.fourQuadFlip cg)) :=
  let hreg := cubic_register_step b c d x; let hoddB := anchored_cardano_band_odd A_seq level delta b c d s hs
  ⟨⟨fun ⟨_, hb⟩ => ⟨hreg.1, hoddB.mp hb⟩, fun ⟨_, hb⟩ => ⟨hreg.1, hoddB.mpr hb⟩⟩, threeFactorBand_exact y u v,
   (cardano_ferrari_resolvent_strict_pos_of_ordered_quartic hm1 h12 h23 0 0).2.2.2.2.2,
   (dihedral_stepTwo_zero_persistence_gcd_and_prime_exclusion haE hodd).1,
   fun cg => (fourQuad_bangZero_seam_and_dihedral_step_invariance hA E 0 0 cg).1⟩

/-- **7. Legendre Perfect-Frame, Double-Large Cofactor & Crest Variational Weld:** -/
theorem legendre_perfect_frame_double_cofactor_and_crest_variational_weld
    {N h t p q M : ℕ} (hN : 0 < N) (hh : 0 < h) (ht : 0 < t)
    (hp : N / h < p) (hq : N / h < q) (hu : t * p * q ≤ N * (N + 2))
    (hM : 3 ≤ M) (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r) (W : ℕ) (hW : ∀ r ∈ S, r ∣ W) (hWN : W ∣ M) (hM1 : 1 ≤ M) :
    N * t < (N + 2) * h * h ∧
    (headSurvivors M (M - 1)).card = (shellPrimes M).card + (if M.Prime ∧ (M + 2).Prime then 1 else 0) ∧
    ∑ x ∈ shellIoc M, waveResidualWeight S x = 0 ∧
    (¬ (2310 ∣ 720) ∧ (1 : ℚ) < |∑ x ∈ shellIoc 720, waveResidualWeight ({2, 3, 5, 7, 11} : Finset ℕ) x|) ∧
    ((repeatedNoncubeSurvivors M M.sqrt).card + 2 * (sqfreeTriprimeSurvivors M M.sqrt).card +
      (quadrupleRows M).card < (shellPrimes M).card → ∃ r ∈ shellIoc M, Nat.Prime r) :=
  ⟨two_large_cofactor_bound hN hh ht hp hq hu, previous_prefix_card M hM,
   (divisible_anchor_waveResidualSum_eq_zero S hS hW).2.1 hWN,
   ⟨nondivisible_anchor_counterexample_720_2310.2.1, nondivisible_anchor_counterexample_720_2310.2.2.2.2.2.2⟩,
   fun hm => prime_of_species_margin hM1 hm⟩

/-- **8. K-orial Radix Stirling, Centered Odd-Power & MUR Rational Crossover Weld:** -/
theorem korial_radix_stirling_centered_odd_and_mur_crossover_weld
    {p a M r X d : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hX : 1 ≤ X) (hd : 1 ≤ d) (hr : r < M) (L b e : ℕ) :
    eDepthExec (korial a L) p = ∑ i ∈ Finset.range L, eDepthExec (a + i) p ∧
    eDepthExec X.factorial p = ∑ i ∈ Finset.range X, eDepthExec (1 + i) p ∧
    b ^ e = ∑ j ∈ Finset.range (e + 1), Nat.stirlingSecond e j * korial (b + 1 - j) j ∧
    M ^ (2 * r + 1) = ∑ j ∈ Finset.range (r + 1), centeredCoeff r j * centeredBank M j ∧
    (kFlexp X 1 : ℚ) / (X : ℚ) ^ 2 = 1 - 1 / (X : ℚ) ∧ (kFlexp (d + 1) 2 : ℚ) / (d : ℚ) ^ 3 = 1 - 1 / (d : ℚ) ^ 2 ∧
    (korial (M - r) (2 * r + 1) : ℚ) / (M : ℚ) ^ (2 * r + 1) = ∏ j ∈ Finset.Icc 1 r, (1 - (j : ℚ) ^ 2 / (M : ℚ) ^ 2) :=
  ⟨atom_korial_sum hp ha L, atom_factorial_sum hp X, radix_stirling_expansion b e, centered_odd_expansion M r,
   kFlexp_one_div_sq_eq_u085 hX, kFlexp_two_div_cube_eq_recip_sq hd, mur_allRadius_korial_div_pow_rat hr⟩

-- SECTION 3: COMPACT `Pillar17Run24V3MasterBundle` (`def`, NOT `abbrev`)

/-- Compact Run 24 `v3.0.0` Pillar 17 master bundle (`def`, not `abbrev`, uniting `25-M2a..25-M4b`). -/
def Pillar17Run24V3MasterBundle : Prop :=
  ((∀ {W q : ℕ}, 0 < W → Nat.Prime q → ¬ (q ∣ W) → P_poly (q * W) = P_poly W * R_poly W q - (P_poly W).comp ((Polynomial.X : Polynomial ℤ) ^ q)) ∧
   (∀ {W q : ℕ}, Nat.Prime q → 3 ≤ q → Nat.Coprime W q → ∀ M₀ r : ℤ, (transportedLowerRootZ W q M₀ r ≡ transportedUpperRootZ W q M₀ r [ZMOD (q : ℤ)] ↔ (q : ℤ) ∣ r)) ∧
   (∀ n k m : ℕ, 2 ≤ k → (3 ∣ fibExec n ↔ 4 ∣ n) ∧ (5 ∣ fibExec n ↔ 5 ∣ n) ∧ (7 ∣ fibExec n ↔ 8 ∣ n) ∧ 840 ∣ fibExec (120 * m)) ∧
   (∀ {N q : ℕ}, 2 ≤ N → IsNextPrimeAboveCutoff N q → (∑ X ∈ Finset.range q, ((factorialWaveBivariatePoly N q).coeff X).eval 1) = ((q : ℤ) - 1) * (factorialAnchorGamma N : ℤ) * (Nat.totient (primorialLighthouse N) : ℤ))) ∧
  V3GB02CardanoToroidalDihedralQuarticBundle ∧
  ((∀ {N : ℕ}, 1 ≤ N → (repeatedNoncubeSurvivors N N.sqrt).card + 2 * (sqfreeTriprimeSurvivors N N.sqrt).card + (quadrupleRows N).card < (shellPrimes N).card → ∃ p ∈ shellIoc N, Nat.Prime p) ∧
   (∀ {N b : ℕ}, 4 ≤ N → shellTop N < (b + 1) ^ 3 → (repeatedNoncubeSurvivors N N.sqrt).card ≤ 2 * b ∧ (largeSquareSources N b).card ≤ b) ∧
   (∀ j : ℕ, crest30 j = 0 ∨ crest30 j = 1)) ∧
  ((∀ M : ℕ, 3 ≤ M → (headSurvivors M (M - 1)).card = (shellPrimes M).card + (if M.Prime ∧ (M + 2).Prime then 1 else 0)) ∧
   (∀ L U J p : ℕ, |clippedJumps L U J p| ≤ 1) ∧
   (∀ (L U J : ℕ) (S : Finset ℕ) (w : ℕ → ℤ), (∀ p ∈ S, 0 ≤ w p) → |∑ p ∈ S, w p * clippedJumps L U J p| ≤ ∑ p ∈ S.filter (· ≤ U / (J + 1)), w p)) ∧
  ((∀ {x U b r z : ℕ}, 1 ≤ x → x ≤ U → b * r = x → headClearPred z r → U < (z + 1) ^ 6 → bigOmega r ≤ 5 ∧ ∀ p : ℕ, p.Prime → sixthAtomQuotient r p = 0 ∧ eDepthExec r p ≤ 5) ∧
   (∀ {N p q : ℕ}, p.Prime → N.sqrt < p → p * q ∈ shellIoc N → headClearPred p q → 1 ≤ q → bigOmega q ≤ 2) ∧
   (∀ x u v : ℤ, threeFactorBand x u v = x * (x + u) * (x + v)) ∧ (∀ {a x : ℕ}, a.Prime → 2 ≤ x → (bigOmega (a * x) = 2 ↔ x.Prime))) ∧
  LegendreDivisiblePerfectFramePullbackBundle ∧
  ((∀ {x p : ℕ}, 1 ≤ x → 2 ≤ p → sixthAtomQuotient x p = (eDepthExec x p / 6 : ℕ)) ∧
   (∀ {x : ℕ}, 1 ≤ x → (∏ p ∈ primeDivisorSupport x, additiveRung p (sixthAtomQuotient x p).toNat) ^ 6 * (∏ p ∈ primeDivisorSupport x, additiveRung p (eDepthExec x p % 6)) = x) ∧
   (∀ b e : ℕ, b ^ e = ∑ j ∈ Finset.range (e + 1), Nat.stirlingSecond e j * korial (b + 1 - j) j) ∧
   (∀ M r : ℕ, M ^ (2 * r + 1) = ∑ j ∈ Finset.range (r + 1), centeredCoeff r j * centeredBank M j)) ∧
  ((∀ {R S C N p : ℕ}, R * S ^ 2 * C ^ 3 = N → 1 ≤ N → 2 ≤ p → N < p ^ 4 → ∀ X : ℤ,
      let u : ℤ := R; let v : ℤ := (S : ℤ) ^ 2; let w : ℤ := (C : ℤ) ^ 3; let sig : ℤ := u + v + w; let e₂ : ℤ := u * v + u * w + v * w; let Δ₂ : ℤ := sig ^ 2 - 3 * e₂; let Δ₃ : ℤ := (3 * u - sig) * (3 * v - sig) * (3 * w - sig)
      ((X ^ 3 - sig * X ^ 2 + e₂ * X = (N : ℤ)) ↔ X = u ∨ X = v ∨ X = w) ∧ 0 ≤ 4 * Δ₂ ^ 3 - Δ₃ ^ 2 ∧ eDepthExec N p ≤ 3) ∧
   (∀ {n p E_max A : ℕ} (hn : 1 ≤ n), 2 ≤ p → eDepthExec n p ≤ 2 * E_max → 1 ≤ A →
      let D_pulse : ℕ → ℤ := fun k => b_pulse_z n (additiveRung p k); let C_rsc := canonicalRSCOf hn; let pair := ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C
      PrimeExDefinitions.pulseLinReg D_pulse = (PrimeExDefinitions.linExp (eDepthExec n p) : ℤ) ∧ pair.1 * pair.2 ^ 2 = n ∧ ExSquareExCubeAbsorbers.fromSquareAbsorberPair pair.1 pair.2 = (C_rsc.R, C_rsc.S, C_rsc.C) ∧ (∃ W : WaveShearQuotientWitness, W.A = A ∧ W.d = pair.1 ∧ W.cardinal = n ∧ W.isZeroFiberHit)) ∧
   (∀ (s c α : ℚ), 1 - s * α ^ 2 ≠ 0 → ∀ (k n M : ℕ), 2 ≤ k → (1 - α) * (1 - s * α ^ 2) + s * α ^ 2 + c * α ^ 3 = 1 - α + (s + c) * α ^ 3 ∧ ((k - 1) * n + 1) * Nat.factorial n * fussCatalanKorial k n = korial ((k - 1) * n + 1) n ∧ 6 * (∑ r ∈ Finset.range M, (M ^ 2 - r ^ 2)) = 4 * kFlexp (M + 1) 2 + 3 * kFlexp (M + 1) 1) ∧
   (∀ {x z k : ℕ} (hx : 1 ≤ x), 2 ≤ x → headClearPred z x → x < (z + 1) ^ k → let C_rsc := canonicalRSCOf hx; let pair := ExSquareExCubeAbsorbers.toSquareAbsorberPair C_rsc.R C_rsc.S C_rsc.C; bigOmega x < k ∧ pair.1 * pair.2 ^ 2 = x ∧ (x.Prime ∨ (2 ≤ x ∧ ¬ x.Prime ∧ Squarefree x) ∨ (2 ≤ x ∧ ¬ Squarefree x))))

/-- Unconditional proof of `Pillar17Run24V3MasterBundle`. -/
theorem pillar17_run24_v3_master_bundle : Pillar17Run24V3MasterBundle :=
  ⟨⟨fun hW hq hqW => (pn1_v5_prefix_wave_poly_and_finite_sum_identity hW hq hqW).2.1, fun hq hq3 hcop M₀ r => (pn1_v9_opposing_roots_separation_of_not_dvd hq hq3 hcop M₀ r).2.2,
    fun n k m hk2 => let h := pn1_v17_small_prime_ranks_and_period240_exclusion n k m hk2; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.1⟩,
    fun hN hq_next => (pn1_gamma_residue_class_wave_slice_conservation hN hq_next).2.1⟩,
   v3_gb_02_cardano_toroidal_dihedral_quartic_turnover_bundle_holds,
   ⟨fun hN hm => prime_of_species_margin hN hm, fun hN hcut => ⟨repeated_card_le_twice_cut hN hcut, large_square_phase_count hcut⟩, crest_values⟩,
   ⟨previous_prefix_card, abs_clippedJumps_le_one, weighted_tail_bound⟩,
   ⟨common_cutoff_residual_depthFive, first_owner_cofactor_at_most_two, threeFactorBand_exact, fixed_prime_semiprime_iff⟩,
   legendreDivisiblePerfectFramePullbackBundle_holds,
   ⟨fun hx hp => (sixth_atom_readout hx hp).1, sixth_atom_absorber, radix_stirling_expansion, centered_odd_expansion⟩,
   ⟨fun hRSC hN hp hNp X => let h := rsc_characteristic_cubic_roots_and_disc_nonneg hRSC hN hp hNp X; ⟨h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    fun hn hp hE hA => let h := newtonian_atom_to_primeEx_f16_and_cc7_roundtrip hn hp hE hA; ⟨h.1, h.2.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, let ⟨W, hWA, hWd, hWc, hWz, _⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.1; ⟨W, hWA, hWd, hWc, hWz⟩⟩,
    fun s c α hden _k n M hk => let h := primeEx_geode_collapse_to_fuss_catalan_and_mur_integral s c α hden hk n 0 0 0 M; ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩,
    fun hx hx2 hrough hcut => let h := allK_reciprocity_pa_k_n_and_primeEx_species_weld hx hx2 hrough hcut; ⟨h.1.1, h.2.1.1, h.2.2.1⟩⟩⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.RSCCubicGeodeCollapseAndPillar17BundleBridge