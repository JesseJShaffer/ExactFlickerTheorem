module

public import Topologies.CoordinateGridTopology
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import FlickerWaveform.PrefixCoset_Definition
public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
public import Goldbach.Research.PairedContinuation.LegendreDivisibleAnchorAndPerfectFramePullbackBridge
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CrescentOpenShellTimedInv3DAndWPromotionBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology (GridCoord ofGridCoord)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard (WaveShearQuotientWitness)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega smallOmega repeatIndexDelta primeDivisorSupport eDepthExec mem_primeDivisorSupport_iff eDepthExec_spec)
open ExactFlickerTheorem.Topologies.ModularTopologies (unitResidueFinset)
open ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition (unitResidueFinset_card_eq_totient)
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
  (waveExternalStrikeCount waveExternalStrikeCount_prefix_diff_and_period_sum)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
  (burauAt burauBraidWord burauBraidWord_length_and_span_invariant burauAt_involution_yang_baxter_and_far_comm)
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
  (genPrimeAt genPrimorial generatedStage StageInvariant generatedStage_invariant
   genPrimeAt_and_genPrimorial_spec genPrimeAt_prime genPrimeAt_step_lt
   genPrimorial_two_le constructive_coprime_of_prime_not_dvd)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
  (inv3D normSq3D inv3D_involutive)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge (shellIoc)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge (shellTop)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
  (sieveDensity sieveCoprimeCount)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreDivisibleAnchorAndPerfectFramePullbackBridge
  (waveResidualWeight waveResidualSum_eq_centered_powerset divisible_anchor_waveResidualSum_eq_zero)

@[expose] public section

/-! # Open-Shell Crescent Ratio Separation, `W → Wq` Affine Promotion & Timed `inv3D` Burau Bridge

Pure-discrete (`ℕ`/`ℤ`/`ℚ`, zero real/complex imports, fully constructive, `LAW-4`/`LAW-5` clean) module:
1. **Section 1 (`C34-G3`):** open-shell adjacent Crescent band gap (`ℕ`/`ℚ`), pairwise band disjointness,
   soundness/uniqueness of `Nat.sqrt (U * a / b)`, and closed `[16, 25]` collision counterexample;
2. **Section 2 (`R79-GUARD-PROMO-CYCLE`):** iterative `modPowIter`/Euler inverse (zero `Nat.gcd`),
   `W → W*q` affine promotion identity & signed discrepancy recurrence, `W ∣ N → Δ_W(I_N) = 0`,
   and concrete `W = 6 → 30` at `N = 6` non-invariance witness;
3. **Section 3 (`47-M2`):** pure-`ℚ` timed `inv3D` lemniscate locus & involutive roundtrip,
   `timed_burau_gap_carry`, `n = 64` rank/depth separation (`littleOmega = 1, bigOmega = 6`),
   faithful `B_3`/`B_4` strand cap (`nStrands ≤ 4`, `v3.25-GUARD-01`), and `#036` `q`-period conservation. -/

/-! ## Section 1: Open-Shell Crescent Ratio Separation & Pure-`ℕ` Zero-`gcd` Decoder (`C34-G3`) -/

/-- Open square-shell endpoints `L_N = N^2 + 1`, `U_N = N^2 + 2*N`, rational bands & zero-`gcd` decoder. -/
def openShellLo (N : ℕ) : ℕ := N ^ 2 + 1
def openShellHi (N : ℕ) : ℕ := N ^ 2 + 2 * N
def crescentBandLoQ (N d : ℕ) : ℚ := (d : ℚ) ^ 2 / (openShellHi N : ℚ)
def crescentBandHiQ (N d : ℕ) : ℚ := (d : ℚ) ^ 2 / (openShellLo N : ℚ)
def crescentZeroGcdDecode (N a b : ℕ) : ℕ := Nat.sqrt (openShellHi N * a / b)

/-- **[Exact mathematical identity]** Subtraction-free `ℕ` adjacent Crescent band separation identity (`d ≤ N`). -/
theorem openShell_crescent_band_gap_nat {N d : ℕ} (hdN : d ≤ N) :
    d ^ 2 * (N ^ 2 + 2 * N) + (2 * N * d * (N - d) + N ^ 2 + (d + 1) ^ 2) = (d + 1) ^ 2 * (N ^ 2 + 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hdN; rw [Nat.add_sub_cancel_left]; ring

/-- **[Exact mathematical identity]** Rational form of the adjacent open-shell Crescent band gap. -/
theorem openShell_crescent_band_gap_rat (N d : ℚ) :
    (d + 1) ^ 2 * (N ^ 2 + 1) - d ^ 2 * (N ^ 2 + 2 * N) = 2 * N * d * (N - d) + N ^ 2 + (d + 1) ^ 2 := by ring

/-- **[Exact mathematical identity]** Strict adjacent cross-product separation on open shell `(N^2, N^2 + 2*N]`. -/
theorem openShell_crescent_band_strict_sep_nat {N d : ℕ} (hdN : d ≤ N) :
    d ^ 2 * openShellHi N < (d + 1) ^ 2 * openShellLo N := by
  unfold openShellLo openShellHi
  have hgap := openShell_crescent_band_gap_nat hdN
  have hpos : 0 < 2 * N * d * (N - d) + N ^ 2 + (d + 1) ^ 2 := by positivity
  linarith

/-- **[Exact mathematical identity]** Adjacent open-shell rational Crescent bands satisfy `d^2 / L_N < (d + 1)^2 / U_N`. -/
theorem openShell_crescent_band_adj_lt {N d : ℕ} (hN : 1 ≤ N) (hdN : d ≤ N) :
    crescentBandHiQ N d < crescentBandLoQ N (d + 1) := by
  unfold crescentBandHiQ crescentBandLoQ
  have hL : (0 : ℚ) < (openShellLo N : ℚ) := Nat.cast_pos.mpr (by unfold openShellLo; exact Nat.succ_pos _)
  have hU : (0 : ℚ) < (openShellHi N : ℚ) := Nat.cast_pos.mpr (by unfold openShellHi; nlinarith)
  rw [div_lt_div_iff₀ hL hU]; exact_mod_cast openShell_crescent_band_strict_sep_nat hdN

/-- **[Exact mathematical identity]** Pairwise disjointness of `[d^2 / U_N, d^2 / L_N]` for distinct `d₁, d₂ ≤ N`. -/
theorem openShell_crescent_bands_pairwise_disjoint {N d₁ d₂ : ℕ} (hN : 1 ≤ N)
    (hd₁ : d₁ ≤ N) (hd₂ : d₂ ≤ N) (hne : d₁ ≠ d₂) (ρ : ℚ)
    (h₁ : crescentBandLoQ N d₁ ≤ ρ ∧ ρ ≤ crescentBandHiQ N d₁)
    (h₂ : crescentBandLoQ N d₂ ≤ ρ ∧ ρ ≤ crescentBandHiQ N d₂) : False := by
  have hU : (0 : ℚ) < (openShellHi N : ℚ) := Nat.cast_pos.mpr (by unfold openShellHi; nlinarith)
  have hmono : ∀ a b : ℕ, a ≤ b → crescentBandLoQ N a ≤ crescentBandLoQ N b := fun a b hab => by
    unfold crescentBandLoQ; rw [div_le_div_iff₀ hU hU]
    have habQ : (a : ℚ) ≤ (b : ℚ) := Nat.cast_le.mpr hab
    have ha0 : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
    have hsq : (a : ℚ) ^ 2 ≤ (b : ℚ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq hU.le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [openShell_crescent_band_adj_lt hN hd₁, hmono (d₁ + 1) d₂ (Nat.succ_le_of_lt hlt)]
  · linarith [openShell_crescent_band_adj_lt hN hd₂, hmono (d₂ + 1) d₁ (Nat.succ_le_of_lt hgt)]

/-- **[Exact mathematical identity]** Soundness and uniqueness of pure-`ℕ` zero-`gcd` `Nat.sqrt (U_N * a / b)`. -/
theorem crescent_zero_gcd_decoder_sound {N d a b : ℕ} (hdN : d ≤ N) (hb : 0 < b)
    (hlo : d ^ 2 * b ≤ openShellHi N * a) (hhi : openShellLo N * a ≤ d ^ 2 * b) :
    crescentZeroGcdDecode N a b = d ∧
    (∀ d' : ℕ, d' ≤ N → d' ^ 2 * b ≤ openShellHi N * a → openShellLo N * a ≤ d' ^ 2 * b → d' = d) := by
  have hdec : ∀ k : ℕ, k ≤ N → k ^ 2 * b ≤ openShellHi N * a → openShellLo N * a ≤ k ^ 2 * b →
      crescentZeroGcdDecode N a b = k := fun k hkN hklo hkhi => by
    unfold crescentZeroGcdDecode; symm; rw [Nat.eq_sqrt']
    refine ⟨(Nat.le_div_iff_mul_le hb).mpr hklo, (Nat.div_lt_iff_lt_mul hb).mpr ?_⟩
    have hmul_b := Nat.mul_lt_mul_of_pos_right (openShell_crescent_band_strict_sep_nat hkN) hb
    exact lt_of_mul_lt_mul_left (calc
      openShellLo N * (openShellHi N * a) = openShellHi N * (openShellLo N * a) := by ring
      _ ≤ openShellHi N * (k ^ 2 * b) := Nat.mul_le_mul_left (openShellHi N) hkhi
      _ = k ^ 2 * openShellHi N * b := by ring
      _ < (k + 1) ^ 2 * openShellLo N * b := hmul_b
      _ = openShellLo N * ((k + 1) ^ 2 * b) := by ring) (Nat.zero_le _)
  have hd_eq := hdec d hdN hlo hhi
  exact ⟨hd_eq, fun d' hd'N hd'lo hd'hi => (hdec d' hd'N hd'lo hd'hi).symm.trans hd_eq⟩

/-- **[Exact mathematical identity]** Direct divisor-cofactor recovery on open shell `(N^2, N^2 + 2*N]`. -/
theorem crescent_divisor_cofactor_recovery {N d c : ℕ} (_hd1 : 1 ≤ d) (hdN : d ≤ N)
    (hlo : openShellLo N ≤ d * c) (hhi : d * c ≤ openShellHi N) :
    crescentZeroGcdDecode N d c = d ∧ d ^ 2 * c ≤ openShellHi N * d ∧ openShellHi N * d < (d + 1) ^ 2 * c := by
  have hc_pos : 0 < c := by
    cases c with
    | zero => rw [Nat.mul_zero] at hlo; unfold openShellLo at hlo; exact absurd hlo (Nat.not_le_of_gt (Nat.succ_pos _))
    | succ c' => exact Nat.succ_pos c'
  have hlo' : d ^ 2 * c ≤ openShellHi N * d := (show d ^ 2 * c = (d * c) * d by ring) ▸ Nat.mul_le_mul_right d hhi
  have hhi' : openShellLo N * d ≤ d ^ 2 * c := (show d ^ 2 * c = (d * c) * d by ring) ▸ Nat.mul_le_mul_right d hlo
  have hdec := (crescent_zero_gcd_decoder_sound hdN hc_pos hlo' hhi').1
  exact ⟨hdec, hlo', (Nat.div_lt_iff_lt_mul hc_pos).mp (Nat.eq_sqrt'.mp hdec.symm).2⟩

/-- **[Finite certificate]** `C34-G3` closed-shell negative control on `[16, 25]`: `(4, 4)` and `(5, 5)` collide at `ρ = 1`. -/
theorem c34_g3_closed_shell_16_25_collision :
    (16 ≤ 4 * 4 ∧ 4 * 4 ≤ 25) ∧ (16 ≤ 5 * 5 ∧ 5 * 5 ≤ 25) ∧
    ((4 : ℚ) / 4 = 1 ∧ (5 : ℚ) / 5 = 1) ∧
    (((4 : ℚ) ^ 2 / 25 ≤ 1 ∧ 1 ≤ (4 : ℚ) ^ 2 / 16) ∧ ((5 : ℚ) ^ 2 / 25 ≤ 1 ∧ 1 ≤ (5 : ℚ) ^ 2 / 16)) ∧
    (Nat.sqrt (25 * 4 / 4) = 5 ∧ Nat.sqrt (25 * 4 / 4) ≠ 4) := by
  have hsq : Nat.sqrt (25 * 4 / 4) = 5 := by
    rw [show 25 * 4 / 4 = 25 by norm_num]; exact (Nat.eq_sqrt.mpr ⟨by norm_num, by norm_num⟩).symm
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ⟨hsq, by rw [hsq]; norm_num⟩⟩

/-! ## Section 2: `R79-GUARD-PROMO-CYCLE` Iterative `modPowIter` & `W → Wq` Affine Promotion -/

/-- Pure iterative binary-squaring modular exponentiation & Euler inverse (zero `Nat.gcd`). -/
def modPowAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
      if e = 0 then acc % m
      else if e % 2 = 1 then modPowAux m fuel ((b * b) % m) (e / 2) ((acc * b) % m)
      else modPowAux m fuel ((b * b) % m) (e / 2) acc
def modPowIter (b e m : ℕ) : ℕ := modPowAux m (e + 1) (b % m) e 1
def modInvEuler (q W : ℕ) : ℕ := modPowIter q (Nat.totient W - 1) W

private theorem modPowAux_spec (m : ℕ) :
    ∀ (fuel b e acc : ℕ), e ≤ fuel → modPowAux m fuel b e acc = (acc * b ^ e) % m
  | 0, _, e, acc, hle => by obtain rfl : e = 0 := Nat.le_zero.mp hle; simp [modPowAux]
  | fuel + 1, b, e, acc, hle => by
      unfold modPowAux; by_cases he0 : e = 0
      · subst he0; simp
      · simp only [he0, ↓reduceIte]
        have hhalf : e / 2 ≤ fuel := by
          rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero he0) with h1 | h2
          · rw [← h1]; exact Nat.zero_le fuel
          · have := Nat.mul_div_le e 2; have := Nat.div_pos h2 (by norm_num); linarith
        have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
        by_cases hodd : e % 2 = 1
        · simp only [hodd, ↓reduceIte]
          rw [modPowAux_spec m fuel ((b * b) % m) (e / 2) ((acc * b) % m) hhalf,
            Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod (b * b) (e / 2) m, ← Nat.mul_mod,
            show acc * b * (b * b) ^ (e / 2) = acc * b ^ e by
              rw [← pow_two b, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by linarith]]
        · simp only [hodd, ↓reduceIte]
          have hev : e % 2 = 0 := (Nat.mod_two_eq_zero_or_one e).elim id (fun h1 => absurd h1 hodd)
          rw [modPowAux_spec m fuel ((b * b) % m) (e / 2) acc hhalf,
            Nat.mul_mod, ← Nat.pow_mod (b * b) (e / 2) m, ← Nat.mul_mod,
            show acc * (b * b) ^ (e / 2) = acc * b ^ e by rw [← pow_two b, ← pow_mul, show 2 * (e / 2) = e by linarith]]

/-- **[Exact mathematical identity]** Soundness of `modPowIter` (`b^e mod m`). -/
theorem modPowIter_eq (b e m : ℕ) : modPowIter b e m = b ^ e % m := by
  unfold modPowIter; rw [modPowAux_spec m (e + 1) (b % m) e 1 (Nat.le_succ e), one_mul, ← Nat.pow_mod]

/-- **[Exact mathematical identity]** Soundness of the zero-`gcd` Euler modular inverse `modInvEuler`. -/
theorem modInvEuler_spec {q W : ℕ} (hW : 1 < W) (hcop : Nat.Coprime q W) :
    modInvEuler q W < W ∧ (q * modInvEuler q W) % W = 1 ∧ Nat.Coprime (modInvEuler q W) W := by
  have hphi_pos : 1 ≤ Nat.totient W := Nat.totient_pos.mpr (by linarith)
  have hlt : modInvEuler q W < W := by unfold modInvEuler; rw [modPowIter_eq]; exact Nat.mod_lt _ (by linarith)
  have hmul : (q * modInvEuler q W) % W = 1 := by
    have heuler : q ^ Nat.totient W % W = 1 := by
      have hme : q ^ Nat.totient W % W = 1 % W := Nat.ModEq.pow_totient hcop
      exact hme.trans (Nat.mod_eq_of_lt hW)
    unfold modInvEuler; rw [modPowIter_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ',
      Nat.sub_add_cancel hphi_pos, heuler]
  have hcop_inv : Nat.Coprime (modInvEuler q W) W := by
    apply Nat.coprime_of_dvd'; intro d _ hd_inv hd_W
    have hdm := Nat.div_add_mod (q * modInvEuler q W) W; rw [hmul] at hdm
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hd_W _)).mp (hdm.symm ▸ dvd_mul_of_dvd_right hd_inv q)
  exact ⟨hlt, hmul, hcop_inv⟩

/-- Residue-set count `F_W`, promoted count `F_{W*q}`, shifted affine interval, and signed discrepancy `Δ_W`. -/
def residueSetCount (W : ℕ) (A_W : Finset ℕ) (I : Finset ℕ) : ℕ := (I.filter (fun x => x % W ∈ A_W)).card
def promotedResidueCount (W q : ℕ) (A_W Forb : Finset ℕ) (I : Finset ℕ) : ℕ :=
  (I.filter (fun x => x % W ∈ A_W ∧ x % q ∉ Forb)).card
def shiftedAffineInterval (lo hi q a s : ℕ) : Finset ℕ := Finset.Icc ((lo - a + q - 1) / q + s) ((hi - a) / q + s)
def signedDiscrepancyZ (W F n B_W : ℕ) : ℤ := (W : ℤ) * (F : ℤ) - (n : ℤ) * (B_W : ℤ)

private theorem ceil_div_le_iff_le_mul {lo a q y : ℕ} (hq : 0 < q) (ha : a ≤ lo) :
    (lo - a + q - 1) / q ≤ y ↔ lo ≤ q * y + a := by
  have := Nat.sub_add_cancel (by linarith : 1 ≤ lo - a + q); have := Nat.sub_add_cancel ha
  have : (y + 1) * q = q * y + q := by ring
  exact ⟨fun hle => by have := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_of_le hle); linarith,
    fun hle => Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq).mpr (by linarith))⟩

private theorem single_residue_affine_shift_card {W q lo hi a : ℕ}
    (hW : 1 < W) (hq : 0 < q) (hcop : Nat.Coprime q W) (A_W : Finset ℕ) (hA : A_W ⊆ Finset.range W)
    (ha_lt : a < q) (ha_lo : a ≤ lo) (ha_hi : a ≤ hi) :
    let q_inv := modInvEuler q W; let s := (a * q_inv) % W; let A_W' := A_W.image (fun r => (r * q_inv) % W)
    ((Finset.Icc lo hi).filter (fun x => x % W ∈ A_W ∧ x % q = a)).card =
      residueSetCount W A_W' (shiftedAffineInterval lo hi q a s) := by
  dsimp only; set q_inv := modInvEuler q W; set s := (a * q_inv) % W; set A_W' := A_W.image (fun r => (r * q_inv) % W)
  have hqinv := (modInvEuler_spec hW hcop).2.1
  have hmod_step : ∀ y : ℕ, (q * (y + s)) % W = (q * y + a) % W := fun y => by
    have hqs : (q * s) % W = a % W := by
      dsimp only [s]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show q * (a * q_inv) = a * (q * q_inv) by ring,
        Nat.mul_mod, hqinv, mul_one, Nat.mod_mod]
    rw [mul_add, Nat.add_mod, hqs, ← Nat.add_mod]
  have hmem_iff : ∀ y : ℕ, (q * y + a) % W ∈ A_W ↔ (y + s) % W ∈ A_W' := fun y =>
    ⟨fun hx => Finset.mem_image.mpr ⟨(q * y + a) % W, hx, by
        rw [Nat.mul_mod, Nat.mod_mod, ← hmod_step y, ← Nat.mul_mod,
          show q * (y + s) * q_inv = (y + s) * (q * q_inv) by ring, Nat.mul_mod, hqinv, mul_one, Nat.mod_mod]⟩,
     fun hz => by
       obtain ⟨r, hrA, hr_eq⟩ := Finset.mem_image.mp hz
       rw [show (q * y + a) % W = r by
         rw [← hmod_step y, Nat.mul_mod, ← hr_eq, ← Nat.mul_mod,
           show q * (r * q_inv) = r * (q * q_inv) by ring,
           Nat.mul_mod, hqinv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp (hA hrA))]]; exact hrA⟩
  unfold residueSetCount shiftedAffineInterval; apply Finset.card_bij (fun x _ => x / q + s)
  · intro x hx; obtain ⟨hx_icc, hxW, hxq⟩ := Finset.mem_filter.mp hx; obtain ⟨hx_lo, hx_hi⟩ := Finset.mem_Icc.mp hx_icc
    have hx_eq : q * (x / q) + a = x := by rw [← hxq]; exact Nat.div_add_mod x q
    have hy_lo := (ceil_div_le_iff_le_mul hq ha_lo).mpr (by rw [hx_eq]; exact hx_lo)
    have hy_hi : x / q ≤ (hi - a) / q := (Nat.le_div_iff_mul_le hq).mpr
      (by have := Nat.sub_add_cancel ha_hi; rw [mul_comm]; linarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.add_le_add_right hy_lo s, Nat.add_le_add_right hy_hi s⟩,
      (hmem_iff (x / q)).mp (hx_eq.symm ▸ hxW)⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [← Nat.div_add_mod x₁ q, ← Nat.div_add_mod x₂ q, Nat.add_right_cancel heq,
      (Finset.mem_filter.mp hx₁).2.2, (Finset.mem_filter.mp hx₂).2.2]
  · intro z hz; obtain ⟨hz_icc, hzW⟩ := Finset.mem_filter.mp hz; obtain ⟨hz_lo, hz_hi⟩ := Finset.mem_Icc.mp hz_icc
    set y := z - s; have hy_add : y + s = z := Nat.sub_add_cancel (le_trans (Nat.le_add_left s _) hz_lo)
    have hx_lo : lo ≤ q * y + a := (ceil_div_le_iff_le_mul hq ha_lo).mp (by linarith)
    have hx_hi : q * y + a ≤ hi := by
      have h1 := (Nat.le_div_iff_mul_le hq).mp (by linarith : y ≤ (hi - a) / q)
      have := Nat.sub_add_cancel ha_hi; rw [mul_comm] at h1; linarith
    have hx_div : (q * y + a) / q = y := by
      rw [Nat.add_comm (q * y) a, Nat.add_mul_div_left a y hq, Nat.div_eq_zero_iff.mpr (Or.inr ha_lt), zero_add]
    exact ⟨q * y + a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx_lo, hx_hi⟩, (hmem_iff y).mpr (hy_add.symm ▸ hzW),
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt]⟩, by rw [hx_div, hy_add]⟩

/-- **[Exact mathematical identity]** Exact affine `W → W * q` promotion identity and signed
    discrepancy recurrence (`47-M1c`), using zero-`gcd` `modInvEuler q W`. -/
theorem affine_promotion_and_discrepancy_recurrence {W q lo hi : ℕ}
    (hW : 1 < W) (hq : 0 < q) (hcop : Nat.Coprime q W)
    (A_W Forb : Finset ℕ) (hA : A_W ⊆ Finset.range W) (hForb : Forb ⊆ Finset.range q)
    (hlo : ∀ a ∈ Forb, a ≤ lo) (hhi : ∀ a ∈ Forb, a ≤ hi) :
    let q_inv := modInvEuler q W; let A_W' := A_W.image (fun r => (r * q_inv) % W)
    let F_W := residueSetCount W A_W (Finset.Icc lo hi)
    let F_Wq := promotedResidueCount W q A_W Forb (Finset.Icc lo hi)
    let F_a := fun a => residueSetCount W A_W' (shiftedAffineInterval lo hi q a ((a * q_inv) % W))
    F_Wq + ∑ a ∈ Forb, F_a a = F_W ∧ (F_Wq : ℤ) = (F_W : ℤ) - ∑ a ∈ Forb, (F_a a : ℤ) ∧
    (∀ (n B_W : ℕ) (n_a : ℕ → ℕ), Forb.card ≤ q →
      signedDiscrepancyZ (W * q) F_Wq n ((q - Forb.card) * B_W) =
        (q : ℤ) * (signedDiscrepancyZ W F_W n B_W - ∑ a ∈ Forb, signedDiscrepancyZ W (F_a a) (n_a a) B_W) +
        (B_W : ℤ) * ((Forb.card : ℤ) * (n : ℤ) - (q : ℤ) * ∑ a ∈ Forb, (n_a a : ℤ))) := by
  dsimp only; set q_inv := modInvEuler q W; set A_W' := A_W.image (fun r => (r * q_inv) % W)
  set I := Finset.Icc lo hi; set S_W := I.filter (fun x => x % W ∈ A_W)
  have hpart : (S_W.filter (fun x => x % q ∉ Forb)).card + (S_W.filter (fun x => x % q ∈ Forb)).card = S_W.card := by
    linarith [Finset.card_filter_add_card_filter_not (s := S_W) (fun x => x % q ∈ Forb)]
  have hsurv : (S_W.filter (fun x => x % q ∉ Forb)).card = promotedResidueCount W q A_W Forb I := by
    unfold promotedResidueCount; congr 1; ext x; simp only [S_W, Finset.mem_filter, and_assoc]
  have hpw : Set.PairwiseDisjoint (↑Forb : Set ℕ) (fun a => S_W.filter (fun x => x % q = a)) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hbi : Forb.biUnion (fun a => S_W.filter (fun x => x % q = a)) = S_W.filter (fun x => x % q ∈ Forb) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, ha, hxS, hxq⟩ => ⟨hxS, hxq ▸ ha⟩, fun ⟨hxS, hxq⟩ => ⟨x % q, hxq, hxS, rfl⟩⟩
  have hsum : (S_W.filter (fun x => x % q ∈ Forb)).card =
      ∑ a ∈ Forb, residueSetCount W A_W' (shiftedAffineInterval lo hi q a ((a * q_inv) % W)) := by
    rw [← hbi, Finset.card_biUnion hpw]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [show S_W.filter (fun x => x % q = a) = I.filter (fun x => x % W ∈ A_W ∧ x % q = a) by
      ext x; simp only [S_W, Finset.mem_filter, and_assoc]]
    exact single_residue_affine_shift_card hW hq hcop A_W hA (Finset.mem_range.mp (hForb ha)) (hlo a ha) (hhi a ha)
  have hadd : promotedResidueCount W q A_W Forb I +
      ∑ a ∈ Forb, residueSetCount W A_W' (shiftedAffineInterval lo hi q a ((a * q_inv) % W)) =
      residueSetCount W A_W I := by rw [← hsurv, ← hsum]; exact hpart
  have hsubZ : (promotedResidueCount W q A_W Forb I : ℤ) = (residueSetCount W A_W I : ℤ) -
      ∑ a ∈ Forb, (residueSetCount W A_W' (shiftedAffineInterval lo hi q a ((a * q_inv) % W)) : ℤ) := by
    have hZ : (promotedResidueCount W q A_W Forb I : ℤ) +
        ∑ a ∈ Forb, (residueSetCount W A_W' (shiftedAffineInterval lo hi q a ((a * q_inv) % W)) : ℤ) =
        (residueSetCount W A_W I : ℤ) := by exact_mod_cast hadd
    linarith
  refine ⟨hadd, hsubZ, fun n B_W n_a hFq => ?_⟩
  unfold signedDiscrepancyZ
  rw [hsubZ, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hFq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring

private theorem eq_of_mod_eq_Ico {W c a b : ℕ}
    (ha : c ≤ a) (hb : b < c + W) (hle : a ≤ b) (hmod : a % W = b % W) : a = b := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso; have := Nat.div_add_mod a W; have := Nat.div_add_mod b W; have := Nat.sub_add_cancel hle
    have : W * (b / W - a / W) + W * (a / W) = W * (b / W) := by rw [← mul_add, Nat.sub_add_cancel (Nat.div_le_div_right hle)]
    have hdvd : W ∣ (b - a) := ⟨b / W - a / W, by linarith⟩
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd; linarith

private theorem residueSetCount_Ico_one_period {W : ℕ} (hW : 0 < W)
    (A_W : Finset ℕ) (hA : A_W ⊆ Finset.range W) (c : ℕ) :
    residueSetCount W A_W (Finset.Ico c (c + W)) = A_W.card := by
  unfold residueSetCount; apply Finset.card_bij (fun x _ => x % W)
  · intro x hx; exact (Finset.mem_filter.mp hx).2
  · intro x₁ hx₁ x₂ hx₂ hmod
    obtain ⟨h1lo, h1hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁).1
    obtain ⟨h2lo, h2hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂).1
    exact (le_total x₁ x₂).elim (fun h => eq_of_mod_eq_Ico h1lo h2hi h hmod)
      (fun h => (eq_of_mod_eq_Ico h2lo h1hi h hmod.symm).symm)
  · intro r hr; have hr_lt := Finset.mem_range.mp (hA hr); have hc_lt := Nat.mod_lt c hW
    set off := (r + W - c % W) % W
    have hmod : (c + off) % W = r := by
      have h1 : (c + off) % W = (c % W + (r + W - c % W)) % W := by dsimp only [off]; rw [Nat.add_mod_mod, Nat.mod_add_mod]
      have h2 : c % W + (r + W - c % W) = r + W := by linarith [Nat.sub_add_cancel (by linarith : c % W ≤ r + W)]
      rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
    have hoff_lt : off < W := Nat.mod_lt (r + W - c % W) hW
    exact ⟨c + off, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right c off, by linarith⟩, hmod.symm ▸ hr⟩, hmod⟩

/-- **[Exact mathematical identity]** Divisible-anchor zero-discrepancy theorem (`W ∣ N → Δ_W(I_N) = 0`). -/
theorem divisible_anchor_discrepancy_eq_zero {W N : ℕ} (hW : 0 < W)
    (A_W : Finset ℕ) (hA : A_W ⊆ Finset.range W) (hWN : W ∣ N) :
    let I_N := Finset.Icc (openShellLo N) (openShellHi N)
    residueSetCount W A_W I_N = (2 * N / W) * A_W.card ∧
    signedDiscrepancyZ W (residueSetCount W A_W I_N) (2 * N) A_W.card = 0 := by
  dsimp only
  have hmul_k : ∀ k a : ℕ, residueSetCount W A_W (Finset.Ico a (a + k * W)) = k * A_W.card := by
    intro k; induction k with
    | zero => intro a; simp [residueSetCount]
    | succ k ih =>
      intro a
      have hsplit : Finset.Ico a (a + (k + 1) * W) = Finset.Ico a (a + k * W) ∪ Finset.Ico (a + k * W) (a + k * W + W) := by
        rw [show a + (k + 1) * W = a + k * W + W by ring]
        exact (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a (k * W)) (Nat.le_add_right _ W)).symm
      have hdisj : Disjoint ((Finset.Ico a (a + k * W)).filter (fun x => x % W ∈ A_W))
          ((Finset.Ico (a + k * W) (a + k * W + W)).filter (fun x => x % W ∈ A_W)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => by
          linarith [(Finset.mem_Ico.mp (Finset.mem_filter.mp h1).1).2, (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1]
      unfold residueSetCount; rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
      change residueSetCount W A_W (Finset.Ico a (a + k * W)) +
        residueSetCount W A_W (Finset.Ico (a + k * W) (a + k * W + W)) = (k + 1) * A_W.card
      rw [ih a, residueSetCount_Ico_one_period hW A_W hA (a + k * W)]; ring
  obtain ⟨m, rfl⟩ := hWN
  have hIcc : Finset.Icc (openShellLo (W * m)) (openShellHi (W * m)) =
      Finset.Ico (openShellLo (W * m)) (openShellLo (W * m) + (2 * m) * W) := by
    ext x; unfold openShellLo openShellHi; simp only [Finset.mem_Icc, Finset.mem_Ico]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  have hcnt : residueSetCount W A_W (Finset.Icc (openShellLo (W * m)) (openShellHi (W * m))) = (2 * m) * A_W.card := by
    rw [hIcc, hmul_k (2 * m) (openShellLo (W * m))]
  refine ⟨by rw [hcnt, show 2 * (W * m) = (2 * m) * W by ring, Nat.mul_div_cancel _ hW], ?_⟩
  unfold signedDiscrepancyZ; rw [hcnt]; push_cast; ring

private theorem unitResidueFinset_image_modInv {W q : ℕ} (hW : 1 < W) (hcop : Nat.Coprime q W) :
    (unitResidueFinset W).image (fun r => (r * modInvEuler q W) % W) = unitResidueFinset W := by
  obtain ⟨_, hmul, hcop_inv⟩ := modInvEuler_spec hW hcop; have hW_pos : 0 < W := by linarith
  have hcop_mod : ∀ a : ℕ, Nat.Coprime a W → Nat.Coprime (a % W) W := fun a ha => by
    rw [Nat.Coprime] at ha ⊢; rwa [Nat.gcd_comm a W, Nat.gcd_rec W a] at ha
  ext u; simp only [Finset.mem_image, unitResidueFinset, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨r, ⟨_, hr⟩, e⟩ => e ▸ ⟨Nat.mod_lt _ hW_pos, hcop_mod _ (hr.mul_left hcop_inv)⟩,
    fun ⟨hu_lt, hu_cop⟩ => ⟨(q * u) % W, ⟨Nat.mod_lt _ hW_pos, hcop_mod _ (hcop.mul_left hu_cop)⟩, by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show q * u * modInvEuler q W = u * (q * modInvEuler q W) by ring,
        Nat.mul_mod, hmul, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hu_lt]⟩⟩

/-- **[Finite certificate]** `R79-GUARD-PROMO-CYCLE` counterexample (`W = 6 → 30`, `N = 6`):
    `6 ∣ 6` forces `Δ_6(I_6) = 0`, yet `q = 5` promotion yields `Δ_30(I_6) = 24 ≠ 0` (`∑ A_30 = 4 / 5`). -/
theorem r79_guard_promo_cycle_counterexample_6_to_30 :
    let I_6 := Finset.Icc (openShellLo 6) (openShellHi 6)
    (6 ∣ 6) ∧ residueSetCount 6 (unitResidueFinset 6) I_6 = 4 ∧
    signedDiscrepancyZ 6 (residueSetCount 6 (unitResidueFinset 6) I_6) 12 (unitResidueFinset 6).card = 0 ∧
    promotedResidueCount 6 5 (unitResidueFinset 6) {0} I_6 = 4 ∧
    signedDiscrepancyZ 30 (promotedResidueCount 6 5 (unitResidueFinset 6) {0} I_6) 12 (Nat.totient 30) = 24 ∧
    signedDiscrepancyZ 30 (promotedResidueCount 6 5 (unitResidueFinset 6) {0} I_6) 12 (Nat.totient 30) ≠ 0 ∧
    (∑ x ∈ shellIoc 6, waveResidualWeight ({2, 3} : Finset ℕ) x = 0 ∧
     ∑ x ∈ shellIoc 6, waveResidualWeight ({2, 3, 5} : Finset ℕ) x = (4 : ℚ) / 5) := by
  dsimp only; set I_6 := Finset.Icc (openShellLo 6) (openShellHi 6)
  have hcop23 : Nat.Coprime 2 3 := (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr (by norm_num)
  have hcop56 : Nat.Coprime 5 6 := (by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr (by norm_num)
  have hphi6 : Nat.totient 6 = 2 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.totient_mul hcop23, Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  have hphi30 : Nat.totient 30 = 8 := by
    rw [show (30 : ℕ) = 5 * 6 by norm_num, Nat.totient_mul hcop56, Nat.totient_prime (by norm_num), hphi6]
  have hU6_card : (unitResidueFinset 6).card = 2 := by rw [unitResidueFinset_card_eq_totient 6, hphi6]
  have hU6_sub : unitResidueFinset 6 ⊆ Finset.range 6 := Finset.filter_subset _ _
  obtain ⟨hF6_eq, hD6_eq⟩ := divisible_anchor_discrepancy_eq_zero (by norm_num : 0 < 6) (unitResidueFinset 6) hU6_sub (dvd_refl 6)
  have hF6 : residueSetCount 6 (unitResidueFinset 6) I_6 = 4 := by rw [hF6_eq, hU6_card]
  have hD6 : signedDiscrepancyZ 6 (residueSetCount 6 (unitResidueFinset 6) I_6) 12 (unitResidueFinset 6).card = 0 := by
    simpa only [show 2 * 6 = 12 by norm_num] using hD6_eq
  have hpromo := (affine_promotion_and_discrepancy_recurrence (W := 6) (q := 5) (lo := openShellLo 6) (hi := openShellHi 6)
    (by norm_num) (by norm_num) hcop56 (unitResidueFinset 6) ({0} : Finset ℕ) hU6_sub
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact Finset.mem_range.mpr (by norm_num))
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact Nat.zero_le _)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact Nat.zero_le _)).1
  rw [Finset.sum_singleton, unitResidueFinset_image_modInv (by norm_num) hcop56] at hpromo
  have hshift : shiftedAffineInterval (openShellLo 6) (openShellHi 6) 5 0 ((0 * modInvEuler 5 6) % 6) = Finset.Icc 8 9 := by
    unfold shiftedAffineInterval openShellLo openShellHi; simp only [zero_mul, Nat.zero_mod, add_zero]; norm_num
  have hI89 : residueSetCount 6 (unitResidueFinset 6) (Finset.Icc 8 9) = 0 := by
    unfold residueSetCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hmem; obtain ⟨h8, h9⟩ := Finset.mem_Icc.mp hx; have hcopx : Nat.Coprime (x % 6) 6 := (Finset.mem_filter.mp hmem).2
    rcases Nat.eq_or_lt_of_le h8 with rfl | hgt
    · have hd2 : 2 ∣ Nat.gcd (8 % 6) 6 := Nat.dvd_gcd (by norm_num) (by norm_num)
      rw [hcopx.gcd_eq_one] at hd2; exact absurd (Nat.le_of_dvd zero_lt_one hd2) (by norm_num)
    · obtain rfl : x = 9 := le_antisymm h9 (Nat.succ_le_of_lt hgt)
      have hd3 : 3 ∣ Nat.gcd (9 % 6) 6 := Nat.dvd_gcd (by norm_num) (by norm_num)
      rw [hcopx.gcd_eq_one] at hd3; exact absurd (Nat.le_of_dvd zero_lt_one hd3) (by norm_num)
  rw [hshift, hI89, add_zero, hF6] at hpromo
  have hD30 : signedDiscrepancyZ 30 (promotedResidueCount 6 5 (unitResidueFinset 6) {0} I_6) 12 (Nat.totient 30) = 24 := by
    rw [hpromo, hphi30]; unfold signedDiscrepancyZ; norm_num
  have hS6 : ∀ p ∈ ({2, 3} : Finset ℕ), Nat.Prime p := fun p hp => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num
  have hS30 : ∀ p ∈ ({2, 3, 5} : Finset ℕ), Nat.Prime p := fun p hp => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl <;> norm_num
  have hw6 : ∑ x ∈ shellIoc 6, waveResidualWeight ({2, 3} : Finset ℕ) x = 0 :=
    (divisible_anchor_waveResidualSum_eq_zero ({2, 3} : Finset ℕ) hS6 (W := 6) (N := 6)
      (fun p hp => by simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num)).2.1 (dvd_refl 6)
  have hdens30 : sieveDensity ({2, 3, 5} : Finset ℕ) = (4 : ℚ) / 15 := by
    unfold sieveDensity; rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]; norm_num
  have hst6 : shellTop 6 = 48 := by unfold shellTop; norm_num
  have hcnt30 : sieveCoprimeCount ({2, 3, 5} : Finset ℕ) (6 * 6) (shellTop 6) =
      promotedResidueCount 6 5 (unitResidueFinset 6) {0} I_6 := by
    rw [hst6]; unfold sieveCoprimeCount promotedResidueCount; apply congrArg Finset.card; ext x
    simp only [I_6, openShellLo, openShellHi, Finset.mem_filter, Finset.mem_Ioc,
      Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, unitResidueFinset, Finset.mem_range]
    have hcop_iff : (x % 6 < 6 ∧ Nat.Coprime (x % 6) 6) ↔ ¬ (2 ∣ x) ∧ ¬ (3 ∣ x) := by
      have hmod6 : Nat.Coprime (x % 6) 6 ↔ Nat.Coprime x 6 := by rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm x 6, Nat.gcd_rec 6 x]
      have h2 : Nat.Coprime x 2 ↔ ¬ (2 ∣ x) := by rw [Nat.coprime_comm]; exact (by norm_num : Nat.Prime 2).coprime_iff_not_dvd
      have h3 : Nat.Coprime x 3 ↔ ¬ (3 ∣ x) := by rw [Nat.coprime_comm]; exact (by norm_num : Nat.Prime 3).coprime_iff_not_dvd
      rw [and_iff_right (Nat.mod_lt x (by norm_num)), hmod6, show (6 : ℕ) = 2 * 3 by norm_num, Nat.coprime_mul_iff_right, h2, h3]
    constructor
    · rintro ⟨⟨h1, h2⟩, hall⟩
      exact ⟨⟨by linarith, by linarith⟩, hcop_iff.mpr ⟨hall 2 (Or.inl rfl), hall 3 (Or.inr (Or.inl rfl))⟩,
        fun h0 => hall 5 (Or.inr (Or.inr rfl)) (Nat.dvd_of_mod_eq_zero h0)⟩
    · rintro ⟨⟨h1, h2⟩, h6, h5⟩; obtain ⟨hn2, hn3⟩ := hcop_iff.mp h6
      exact ⟨⟨by linarith, by linarith⟩, fun p hp => by rcases hp with rfl | rfl | rfl; exacts [hn2, hn3, fun hd => h5 (Nat.mod_eq_zero_of_dvd hd)]⟩
  have hw30 : ∑ x ∈ shellIoc 6, waveResidualWeight ({2, 3, 5} : Finset ℕ) x = (4 : ℚ) / 5 := by
    rw [(waveResidualSum_eq_centered_powerset ({2, 3, 5} : Finset ℕ) hS30 6).1, hcnt30, hpromo, hdens30]; norm_num
  exact ⟨dvd_refl 6, hF6, hD6, hpromo, hD30, by rw [hD30]; norm_num, hw6, hw30⟩

/-! ## Section 3: Pure-`ℚ` Timed `inv3D`, Burau Carry, `C34-G4` & `B_3/B_4` Primorial Bisection Lock (`47-M2`) -/

/-- **[Exact mathematical identity]** Timed 3D lemniscate locus `n*(X^2+Y^2+Z^2)^2 = S^2*X*Y` (`S = A^2`) & roundtrip. -/
theorem timed_inv3D_surface_locus_and_roundtrip (A d c t n : ℚ)
    (hA : A ≠ 0) (hn : n = d * c) (hD : d ^ 2 + c ^ 2 + t ^ 2 ≠ 0) :
    let S := A ^ 2; let v := inv3D S (d, c, t)
    n * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) ^ 2 = S ^ 2 * v.1 * v.2.1 ∧
    n * normSq3D v ^ 2 = S ^ 2 * v.1 * v.2.1 ∧ inv3D S v = (d, c, t) := by
  dsimp only
  have hv_ne : (d, c, t) ≠ (0, 0, 0) := fun h0 => by
    rcases Prod.mk.inj h0 with ⟨rfl, h0'⟩
    rcases Prod.mk.inj h0' with ⟨rfl, rfl⟩
    norm_num at hD
  have hloc : n * normSq3D (inv3D (A ^ 2) (d, c, t)) ^ 2 =
      (A ^ 2) ^ 2 * (inv3D (A ^ 2) (d, c, t)).1 * (inv3D (A ^ 2) (d, c, t)).2.1 := by
    rw [hn]; unfold inv3D normSq3D; dsimp only; field_simp [hD]
  exact ⟨hloc, hloc, inv3D_involutive (A ^ 2) (pow_ne_zero 2 hA) (d, c, t) hv_ne⟩

/-- **[Exact mathematical identity]** Coordinate-complete `#013` zero-fiber witness embedding into timed `inv3D`. -/
theorem waveShear_zeroFiber_timed_inv3D (W : WaveShearQuotientWitness) (hzero : W.isZeroFiberHit) :
    let A : ℚ := (W.A : ℚ); let v := inv3D (A ^ 2) ((W.d : ℚ), (W.u_cof : ℚ), (W.t_wave : ℚ))
    (W.cardinal : ℚ) * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) ^ 2 = (A ^ 2) ^ 2 * v.1 * v.2.1 ∧
    inv3D (A ^ 2) v = ((W.d : ℚ), (W.u_cof : ℚ), (W.t_wave : ℚ)) := by
  dsimp only
  have hd_pos : (0 : ℚ) < (W.d : ℚ) := Nat.cast_pos.mpr W.hd
  have h := timed_inv3D_surface_locus_and_roundtrip (W.A : ℚ) (W.d : ℚ) (W.u_cof : ℚ) (W.t_wave : ℚ)
    (W.cardinal : ℚ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt W.hA)) (by exact_mod_cast hzero.2) (ne_of_gt (by positivity))
  exact ⟨h.1, h.2.2⟩

/-- **[Exact mathematical identity]** Exact timed Burau gap carry law (`C34-G5`) in `ℤ` and `ℕ` on `#010` `GridCoord A`. -/
theorem timed_burau_gap_carry {A : ℕ} (c₁ c₂ : GridCoord A) :
    ((ofGridCoord c₂ : ℤ) - (ofGridCoord c₁ : ℤ)) =
      (A : ℤ) * ((c₂.t_wave : ℤ) - (c₁.t_wave : ℤ)) + ((c₂.r_slot : ℤ) - (c₁.r_slot : ℤ)) ∧
    (c₁.t_wave ≤ c₂.t_wave → c₁.r_slot ≤ c₂.r_slot →
      ofGridCoord c₂ - ofGridCoord c₁ = A * (c₂.t_wave - c₁.t_wave) + (c₂.r_slot - c₁.r_slot)) ∧
    (c₁.t_wave < c₂.t_wave → c₂.r_slot < c₁.r_slot →
      ofGridCoord c₂ - ofGridCoord c₁ = A * (c₂.t_wave - c₁.t_wave - 1) + (A + c₂.r_slot - c₁.r_slot)) ∧
    (1 ≤ A → c₁.t_wave ≠ c₂.t_wave →
      ((ofGridCoord c₂ : ℤ) - (ofGridCoord c₁ : ℤ)) ≠ ((c₂.r_slot : ℤ) - (c₁.r_slot : ℤ))) := by
  have hZ : ((ofGridCoord c₂ : ℤ) - (ofGridCoord c₁ : ℤ)) =
      (A : ℤ) * ((c₂.t_wave : ℤ) - (c₁.t_wave : ℤ)) + ((c₂.r_slot : ℤ) - (c₁.r_slot : ℤ)) := by
    unfold ofGridCoord; push_cast; ring
  refine ⟨hZ, ?_, ?_, ?_⟩
  · intro ht hr; unfold ofGridCoord; have ht' := Nat.add_sub_cancel' ht; have hr' := Nat.add_sub_cancel' hr
    exact Nat.sub_eq_of_eq_add (calc A * c₂.t_wave + c₂.r_slot
      = A * (c₁.t_wave + (c₂.t_wave - c₁.t_wave)) + (c₁.r_slot + (c₂.r_slot - c₁.r_slot)) := by rw [ht', hr']
      _ = A * (c₂.t_wave - c₁.t_wave) + (c₂.r_slot - c₁.r_slot) + (A * c₁.t_wave + c₁.r_slot) := by ring)
  · intro ht hr; unfold ofGridCoord
    have ht' : c₁.t_wave + ((c₂.t_wave - c₁.t_wave - 1) + 1) = c₂.t_wave := by
      rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt ht), Nat.add_sub_cancel' (le_of_lt ht)]
    have hr' := Nat.sub_add_cancel (by linarith [c₁.h_slot_lt] : c₁.r_slot ≤ A + c₂.r_slot)
    have hexp : A * c₂.t_wave = A * c₁.t_wave + A * (c₂.t_wave - c₁.t_wave - 1) + A := by
      calc A * c₂.t_wave = A * (c₁.t_wave + ((c₂.t_wave - c₁.t_wave - 1) + 1)) := by rw [ht']
        _ = A * c₁.t_wave + A * (c₂.t_wave - c₁.t_wave - 1) + A := by ring
    exact Nat.sub_eq_of_eq_add (by linarith)
  · intro hA hne heq; rw [hZ] at heq
    have hsub0 : (c₂.t_wave : ℤ) - (c₁.t_wave : ℤ) = 0 :=
      (mul_eq_zero.mp (by linarith : (A : ℤ) * ((c₂.t_wave : ℤ) - (c₁.t_wave : ℤ)) = 0)).resolve_left
        (by exact_mod_cast (Nat.ne_of_gt hA))
    exact hne (Int.ofNat.inj (sub_eq_zero.mp hsub0)).symm

/-- Canonical distinct-prime-factor rank alias (`littleOmega = smallOmega`). -/
abbrev littleOmega (n : ℕ) : ℕ := smallOmega n

/-- **[Finite certificate]** `C34-G4` rank vs. exponent-depth separation witness at `n = 64`: `littleOmega = 1, bigOmega = 6`. -/
theorem c34_g4_rank_depth_separation_64 :
    primeDivisorSupport 64 = {2} ∧ littleOmega 64 = 1 ∧ bigOmega 64 = 6 ∧
    repeatIndexDelta 64 = 5 ∧ littleOmega 64 ≠ bigOmega 64 := by
  have hsupp : primeDivisorSupport 64 = {2} := by
    ext p; rw [mem_primeDivisorSupport_iff (by norm_num), Finset.mem_singleton]
    exact ⟨fun ⟨hp, hd⟩ => (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      (hp.dvd_of_dvd_pow (by rwa [show (64 : ℕ) = 2 ^ 6 by norm_num] at hd)),
      fun hp => by subst hp; exact ⟨by norm_num, by norm_num⟩⟩
  have hdep : eDepthExec 64 2 = 6 := by
    obtain ⟨hd0, hnot0⟩ := eDepthExec_spec (by norm_num : 1 ≤ 64) (by norm_num : 2 ≤ 2)
    have hd6 : 2 ^ 6 ∣ 64 := by norm_num
    have hnot7 : ¬ (2 ^ 7 ∣ 64) := Nat.not_dvd_of_pos_of_lt (by norm_num) (by norm_num)
    exact le_antisymm
      ((le_or_gt (eDepthExec 64 2) 6).elim id fun hgt => False.elim (hnot7 (dvd_trans (pow_dvd_pow 2 (Nat.succ_le_of_lt hgt)) hd0)))
      ((le_or_gt 6 (eDepthExec 64 2)).elim id fun hgt => False.elim (hnot0 (dvd_trans (pow_dvd_pow 2 (Nat.succ_le_of_lt hgt)) hd6)))
  have hlo : littleOmega 64 = 1 := by unfold littleOmega smallOmega; rw [hsupp, Finset.card_singleton]
  have hbo : bigOmega 64 = 6 := by unfold bigOmega; rw [hsupp, Finset.sum_singleton, hdep]
  exact ⟨hsupp, hlo, hbo, by unfold repeatIndexDelta; change bigOmega 64 - littleOmega 64 = 5; rw [hbo, hlo], by rw [hlo, hbo]; norm_num⟩

/-- Faithful low-strand Burau Primorial Bisection strand-cap predicate (`v3.25-GUARD-01`: `nStrands ≤ 4`). -/
def FaithfulBurauStrandCap (nStrands : ℕ) : Prop := nStrands ≤ 4

/-- **[Exact mathematical identity]** `v3.25-GUARD-01` `B_3`/`B_4` faithful Burau strand-cap lock +
    `#049` braid-word invariants + `#171`/`#036` `q`-period strike conservation. -/
theorem faithful_b3_b4_primorial_bisection_and_q_period_conservation
    (t : ℤ) (word : List ℕ) (ds : List ℤ) (hcap : FaithfulBurauStrandCap ds.length)
    (n A j : ℕ) (hW_le : genPrimorial n ≤ A) (hW_dvd : genPrimorial n ∣ A) (hj1 : 1 ≤ j) :
    FaithfulBurauStrandCap (burauBraidWord t word ds).length ∧ (burauBraidWord t word ds).sum = ds.sum ∧
    (ds.length = 4 → burauAt t 0 (burauAt t 1 (burauAt t 0 ds)) = burauAt t 1 (burauAt t 0 (burauAt t 1 ds))) ∧
    ¬ FaithfulBurauStrandCap 5 ∧ StageInvariant n (generatedStage n) ∧
    (∑ s ∈ Finset.range (genPrimeAt (n + 1)),
      waveExternalStrikeCount A (genPrimorial n) (genPrimeAt (n + 1)) (j + s)) =
      (A / genPrimorial n) * Nat.totient (genPrimorial n) := by
  obtain ⟨hlen, hsum⟩ := burauBraidWord_length_and_span_invariant t word ds
  have hW_pos : 1 ≤ genPrimorial n := le_trans (by norm_num : 1 ≤ 2) (genPrimorial_two_le n)
  have hq_pr : Nat.Prime (genPrimeAt (n + 1)) := genPrimeAt_prime (n + 1)
  have hcop : Nat.Coprime (genPrimeAt (n + 1)) (genPrimorial n) :=
    constructive_coprime_of_prime_not_dvd hq_pr fun hd =>
      Nat.not_lt_of_ge (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ hq_pr).mp hd) (genPrimeAt_step_lt n)
  exact ⟨by unfold FaithfulBurauStrandCap at hcap ⊢; rw [hlen]; exact hcap, hsum,
    fun h4 => (burauAt_involution_yang_baxter_and_far_comm t 0 0 ds).2.2 (by linarith),
    by unfold FaithfulBurauStrandCap; norm_num, generatedStage_invariant n,
    (waveExternalStrikeCount_prefix_diff_and_period_sum hW_pos hW_le hW_dvd hq_pr.two_le hcop hj1).2.2.2.1⟩

/-- Compact summary bundle for Phase 2 capstone integration. -/
def CrescentTimedInv3DAndWPromotionBundle : Prop :=
  (∀ N d : ℕ, d ≤ N → d ^ 2 * openShellHi N < (d + 1) ^ 2 * openShellLo N) ∧
  (Nat.sqrt (25 * 4 / 4) = 5 ∧ Nat.sqrt (25 * 4 / 4) ≠ 4) ∧
  (∀ q W : ℕ, 1 < W → Nat.Coprime q W → (q * modInvEuler q W) % W = 1) ∧
  (signedDiscrepancyZ 30 (promotedResidueCount 6 5 (unitResidueFinset 6) {0}
    (Finset.Icc (openShellLo 6) (openShellHi 6))) 12 (Nat.totient 30) = 24) ∧
  (littleOmega 64 = 1 ∧ bigOmega 64 = 6) ∧ ¬ FaithfulBurauStrandCap 5

theorem crescent_timed_inv3D_and_w_promotion_bundle : CrescentTimedInv3DAndWPromotionBundle :=
  ⟨fun _ _ hdN => openShell_crescent_band_strict_sep_nat hdN,
   c34_g3_closed_shell_16_25_collision.2.2.2.2,
   fun _ _ hW hcop => (modInvEuler_spec hW hcop).2.1,
   r79_guard_promo_cycle_counterexample_6_to_30.2.2.2.2.1,
   ⟨c34_g4_rank_depth_separation_64.2.1, c34_g4_rank_depth_separation_64.2.2.1⟩,
   by unfold FaithfulBurauStrandCap; norm_num⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CrescentOpenShellTimedInv3DAndWPromotionBridge
