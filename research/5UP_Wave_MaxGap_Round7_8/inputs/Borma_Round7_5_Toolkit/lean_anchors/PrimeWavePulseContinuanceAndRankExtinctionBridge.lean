module

public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
public import FlickerWaveform.PrimeWavePulseFlickerBridge
public import FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge
public import Goldbach.Research.PrimorialContinuation
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimeWavePulseContinuanceAndRankExtinctionBridge
open scoped BigOperators
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion PrimePulseGenerator.FactorialPrimorialGeneratorSource
open PrimePulseGenerator.PrimeWavePulseGeneratorSource PrimePulseGenerator.PrimePulseGeneratorSource
open LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
open LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves
open FlickerWaveform.EuclideanAnchorBridge (nativePrimeAt)
open FlickerWaveform.PrimeFlicker_Definitions FlickerWaveform.PrimeWavePulseFlickerBridge
open FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
open FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge Goldbach.Research.PrimorialContinuation
open Topologies.Domains.PvenDomains (IsFirstOwner)
open Topologies.CoordinateGridTopology Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
@[expose] public section
def coeff2D (F : Polynomial (Polynomial ℤ)) (j a : ℕ) : ℤ := (F.coeff j).coeff a
def IsBoolean2D (F : Polynomial (Polynomial ℤ)) : Prop := ∀ j a : ℕ, coeff2D F j a = 0 ∨ coeff2D F j a = 1
def waveAmplitude (A δ j : ℕ) : ℕ := ((translatedCoset A δ).filter (fun a => Nat.Prime (j * A + δ + a))).card
def rankPersistenceHorizon (A δ k L : ℕ) : Prop := 1 ≤ k ∧ 1 ≤ L ∧ ∀ j : ℕ, 1 ≤ j → j < L → k ≤ waveAmplitude A δ j
end

public section

/-! # `45-M1a` — Prime Wave Pulse Continuance, Generated-Bank Projections & Rank-Extinction Bridge
Pure-discrete (`ℕ`/`ℤ`, `LAW-4` clean: zero real/complex, zero nonconstructive choice, zero forbidden tokens):
1. **Section 1 (`Exact mathematical identity`):** Direct `#171.generatedStage` projections to `PnPlusOneEvolutionStep`,
   `squareOnsetPrimePulse` (via `minDiv_spec` & `wavesetDepthPulse_eq_dvd_indicator`), `wave_to_prefix_cycle_reconstruction_poly`,
   and `scaledFreqPulse_eq_q_mul_bPulse` (`PGEN-GUARD-01..05`).
2. **Section 2 (`Exact mathematical identity`):** `primorialContinuation_shadow_bridge` (`R2-PF02`) and translated wave-shear
   carry onto `#010` `GridCoord` & `#013` `WaveShearQuotientWitness`.
3. **Section 3 (`Exact mathematical identity`):** Bivariate `Polynomial (Polynomial ℤ)` waveforms (`wavePulsePolyRaw`,
   `wavePulsePolyFull`, `headPrimeSelfPoly`, `properPvenErasurePolyRaw`), division-free positive balance, `PWP-GUARD-01`
   `31`-self-erasure control, 2D Hadamard `⊙`, sequential erasure recurrence, and bilateral Hadamard conservation.
4. **Section 4 (`Exact mathematical identity` / `Conditional receiver` / `Open producer`):** Rank-persistence horizon `J_k`,
   `factorial_aligned_dead_wave_exists` (`PGEN-GUARD-06`), `rankPersistence_from_erasure_budget`, `wave.py` receivers, and `PF37-07`. -/

-- Section 1: Direct `#171.generatedStage` Projections (`PGEN-GUARD-01..05`)
/-- **Exact mathematical identity:** `#171.generatedStage` primes match `#172`/`nativePrimeAt` (`PGEN-GUARD-01`). -/
theorem generatedBank_genPrimeAt_eq_nativePrimeAt (n : ℕ) :
    genPrimeAt n = nativePrimeAt n ∧ (generatedStage n).current = nativePrimeAt n ∧
    (generatedStage (n + 1)).current = nativePrimeAt (n + 1) ∧ Nat.Prime (nativePrimeAt n) := by
  obtain ⟨_, hcur0, _⟩ := generatedStage_invariant n; obtain ⟨_, hcur1, _⟩ := generatedStage_invariant (n + 1)
  exact ⟨genPrimeAt_eq_nativePrimeAt n, hcur0.trans (genPrimeAt_eq_nativePrimeAt n), hcur1.trans (genPrimeAt_eq_nativePrimeAt (n + 1)), nativePrimeAt_is_prime n⟩
/-- **Exact mathematical identity:** Constructive `PnPlusOneEvolutionStep` from `#171.generatedStage` (`PG-REC-01`). -/
def nextEvolutionStep_from_generatedBank (n : ℕ) : PnPlusOneEvolutionStep :=
  let S := generatedStage n; let S1 := generatedStage (n + 1); let S2 := generatedStage (n + 2)
  have hS := generatedStage_invariant n; have hS1 := generatedStage_invariant (n + 1); have hS2 := generatedStage_invariant (n + 2)
  have hspec0 := genPrimeAt_and_genPrimorial_spec n; have hspec1 := genPrimeAt_and_genPrimorial_spec (n + 1)
  { W_n := S.primorial, p_next := S1.current, p_after := S2.current,
    hW_pos := hS.2.2.1.symm ▸ genPrimorial_two_le n, hp_next := hS1.2.1.symm ▸ genPrimeAt_prime (n + 1), hp_after := hS2.2.1.symm ▸ genPrimeAt_prime (n + 2),
    h_not_dvd := fun hd => Nat.not_lt_of_ge ((hspec0.2.2.2.1 _ (genPrimeAt_prime (n + 1))).mp (hS.2.2.1 ▸ hS1.2.1 ▸ hd)) (genPrimeAt_step_lt n),
    h_primes_lt := fun q hq hqd => Nat.lt_of_le_of_lt ((hspec0.2.2.2.1 q hq).mp (hS.2.2.1 ▸ hqd)) (hS1.2.1 ▸ genPrimeAt_step_lt n),
    h_lt := hS1.2.1 ▸ hS2.2.1 ▸ genPrimeAt_step_lt (n + 1), h_adj := fun m hm1 hm2 => hspec1.2.2.2.2.2 m (hS1.2.1 ▸ hm1) (hS2.2.1 ▸ hm2) }
theorem nextEvolutionStep_from_generatedBank_fields (n : ℕ) :
    let E := nextEvolutionStep_from_generatedBank n; let S := generatedStage n
    E.W_n = S.primorial ∧ E.p_next = nativePrimeAt (n + 1) ∧ E.p_after = nativePrimeAt (n + 2) ∧
    S.head.card = n + 1 ∧ ∏ h ∈ S.head, h = E.W_n ∧ IsCompleteBank S.bank S.bankLead := by
  dsimp only; obtain ⟨_, _, _, _, _, hcard, hprod, _, hbank⟩ := generatedStage_invariant n
  obtain ⟨_, hcur1, _⟩ := generatedStage_invariant (n + 1); obtain ⟨_, hcur2, _⟩ := generatedStage_invariant (n + 2)
  exact ⟨rfl, hcur1.trans (genPrimeAt_eq_nativePrimeAt (n + 1)), hcur2.trans (genPrimeAt_eq_nativePrimeAt (n + 2)), hcard, hprod, hbank⟩
/-- **Exact mathematical identity:** Generated-bank square-onset pulse (`#171` complete bank `B`). -/
def generatedBankSquareOnsetPulse (B : Finset ℕ) (A cut t r : ℕ) : ℤ :=
  ∏ p ∈ B.filter (fun p => p ≤ cut), (1 - (if p * p ≤ A * t + r then wavesetDepthPulse A p 1 t r else 0))

/-- **Exact mathematical identity:** Proved directly from `#171` (`minDiv_spec`, `minDiv_sq_le_of_lt`) and
    `wavesetDepthPulse_eq_dvd_indicator` with pure constructive primality. -/
theorem generatedBank_squareOnsetPrimePulse_eq {B : Finset ℕ} {M A cut t r : ℕ}
    (hB : IsCompleteBank B M) (hcut : cut ≤ M) (hn2 : 2 ≤ A * t + r) (h_sq : A * t + r < (cut + 1) * (cut + 1)) :
    generatedBankSquareOnsetPulse B A cut t r = squareOnsetPrimePulse A cut t r ∧
    squareOnsetPrimePulse A cut t r = (if Nat.Prime (A * t + r) then 1 else 0) := by
  have hfilt : B.filter (fun p => p ≤ cut) = (Finset.Icc 2 cut).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, hB p]
    exact ⟨fun ⟨⟨hp2, _, hpp⟩, hpc⟩ => ⟨⟨hp2, hpc⟩, hpp⟩, fun ⟨⟨hp2, hpc⟩, hpp⟩ => ⟨⟨hp2, le_trans hpc hcut, hpp⟩, hpc⟩⟩
  refine ⟨by unfold generatedBankSquareOnsetPulse squareOnsetPrimePulse; rw [hfilt], ?_⟩
  unfold squareOnsetPrimePulse; set n := A * t + r
  split_ifs with hp
  · apply Finset.prod_eq_one; intro p hp_mem
    obtain ⟨_, hp_pr⟩ := Finset.mem_filter.mp hp_mem
    rw [wavesetDepthPulse_eq_dvd_indicator hp_pr.pos, pow_one]
    rcases le_or_gt (p * p) n with hsq | hnsq
    · have hp_lt_n : p < n := lt_of_lt_of_le (by nlinarith [hp_pr.two_le] : p < p * p) hsq
      have hnd : ¬ (p ∣ n) := fun hdvd => (hp.eq_one_or_self_of_dvd p hdvd).elim
        (fun h1 => hp_pr.ne_one h1) (fun heq => Nat.ne_of_lt hp_lt_n heq)
      rw [ite_eq_left_iff.mpr (fun h => absurd hsq h), ite_eq_right_iff.mpr (fun h => absurd h hnd), sub_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.not_le_of_gt hnsq)), sub_zero]
  · set q := minDiv n
    obtain ⟨hq2, hq_le, hq_dvd, hq_pr, _⟩ := minDiv_spec hn2
    have hq_lt : q < n := (Nat.eq_or_lt_of_le hq_le).elim (fun heq => absurd (heq ▸ hq_pr) hp) id
    have hq_sq : q * q ≤ n := minDiv_sq_le_of_lt hn2 hq_lt
    have hq_cut : q ≤ cut := (Nat.lt_or_ge cut q).elim
      (fun hgt => absurd (le_trans (Nat.mul_le_mul hgt hgt) hq_sq) (Nat.not_le_of_gt h_sq)) id
    apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq2, hq_cut⟩, hq_pr⟩)
    rw [wavesetDepthPulse_eq_dvd_indicator hq_pr.pos, pow_one,
      ite_eq_left_iff.mpr (fun h => absurd hq_sq h), ite_eq_left_iff.mpr (fun h => absurd hq_dvd h), sub_self]

/-- **Exact mathematical identity:** Connects `#171.generatedStage n` directly to `wave_to_prefix_cycle_reconstruction_poly` (`PGEN-GUARD-05`). -/
theorem generator_wave_to_prefix_reconstruction (n : ℕ) :
    let S := generatedStage n; let p := S.current; let q := (generatedStage (n + 1)).current
    derivedGeneratorFinset p = S.head ∧ primorialLighthouse p = S.primorial ∧ IsNextPrimeAboveCutoff p q ∧
    (let A := factorialLighthouse p; let W := S.primorial; let gamma := A / W
     (∑ X ∈ Finset.range q, (Polynomial.X : Polynomial ℤ) ^ (X * A) *
       ∑ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u)), (Polynomial.X : Polynomial ℤ) ^ u) =
     P_poly (q * W) * R_poly (q * W) gamma) := by
  dsimp only; obtain ⟨_, hcur0, _, _, hhead0, _, hprod0, _, _⟩ := generatedStage_invariant n
  obtain ⟨_, hcur1, _, _, _, _, _, _, _⟩ := generatedStage_invariant (n + 1); have hspec := genPrimeAt_and_genPrimorial_spec n
  have hhead_eq : derivedGeneratorFinset (generatedStage n).current = (generatedStage n).head := by
    ext d; rw [hcur0, hhead0, derivedGeneratorFinset, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hd2, hdp⟩, hfo⟩ => ?_, fun ⟨k, hk, heq⟩ => ?_⟩
    · have hd_pr : Nat.Prime d := prime_of_minimal_div hd2 hfo.2.2; obtain ⟨k, hkd⟩ := genPrimeAt_surj_prime hd_pr
      exact ⟨k, (le_or_gt k n).elim id fun hgt => absurd (hkd ▸ hdp) (Nat.not_le_of_gt (genPrimeAt_strictMono hgt)), hkd.symm⟩
    · subst heq; have hk_pr := genPrimeAt_prime k
      exact ⟨⟨hk_pr.two_le, genPrimeAt_strictMono.monotone hk⟩, hk_pr.two_le, dvd_refl _, fun j _ _ hjd =>
        (hk_pr.eq_one_or_self_of_dvd j hjd).elim (fun _ => by linarith) (fun _ => by linarith)⟩
  have hW_eq : primorialLighthouse (generatedStage n).current = (generatedStage n).primorial := by unfold primorialLighthouse primorialUpTo; rw [hhead_eq, hprod0]
  have hnext : IsNextPrimeAboveCutoff (generatedStage n).current (generatedStage (n + 1)).current := by rw [hcur0, hcur1]; exact ⟨genPrimeAt_prime (n + 1), genPrimeAt_step_lt n, hspec.2.2.2.2.2⟩
  have hrec := wave_to_prefix_cycle_reconstruction_poly (N := (generatedStage n).current) (q := (generatedStage (n + 1)).current) (hcur0 ▸ (genPrimeAt_prime n).two_le) hnext
  dsimp only at hrec; rw [hW_eq] at hrec; exact ⟨hhead_eq, hW_eq, hnext, hrec⟩

/-- **Exact mathematical identity:** Attaches `IsFirstOwner`, `minDiv`, and `scaledFreqPulse_eq_q_mul_bPulse` onto `#171.generatedStage`. -/
theorem generatedBank_first_owner_projection (n T X : ℕ)
    (hT_lo : (generatedStage n).bankLead ≤ T)
    (hT_sq : T < ((generatedStage n).bankLead + 1) * ((generatedStage n).bankLead + 1))
    (hX : X ∈ Finset.Ioc (generatedStage n).bankLead T) :
    let S := generatedStage n; let B' := extendBankLead S.bank S.bankLead T
    (X ∈ B' ↔ Nat.Prime X) ∧
    (¬ Nat.Prime X → let q := minDiv X
      q ∈ S.bank ∧ IsFirstOwner X q ∧ q * q ≤ X ∧
      scaledFreqPulse q X = (q : ℤ) * (bPulse q (X - 1) 1 : ℤ) ∧ scaledFreqPulse q X = (q : ℤ)) ∧
    (∀ q ∈ S.bank, ¬ (q ∣ X) → scaledFreqPulse q X = 0) := by
  dsimp only; obtain ⟨_, _, hW, _, _, _, _, hlead, hbank⟩ := generatedStage_invariant n
  have hM2 : 2 ≤ (generatedStage n).bankLead := le_trans (hW ▸ genPrimorial_two_le n) hlead
  obtain ⟨hcomp, hown⟩ := generatedBank_square_extension_exact hM2 hbank hT_lo hT_sq
  obtain ⟨hMX, hXT⟩ := Finset.mem_Ioc.mp hX
  have hX2 : 2 ≤ X := le_trans hM2 (le_of_lt hMX); have hX1 : 1 ≤ X := le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hX2
  have hsub1 : X - 1 + 1 = X := Nat.sub_add_cancel hX1
  refine ⟨by rw [hcomp X]; exact ⟨fun h => h.2.2, fun hp => ⟨hX2, hXT, hp⟩⟩, fun hnp => ?_, fun q hq hnd => ?_⟩
  · obtain ⟨hq2, hq_le, hq_dvd, hq_pr, hq_no⟩ := minDiv_spec hX2
    have hsc := scaledFreqPulse_eq_q_mul_bPulse hq_pr.pos hX1; rw [Nat.add_zero] at hsc
    have hbp : bPulse (minDiv X) (X - 1) 1 = 1 := (bPulse_eq_one_iff_dvd hq_pr.pos (hsub1.symm ▸ hX1)).mpr (hsub1.symm ▸ hq_dvd)
    exact ⟨((hown X hX).2 hnp).1, ⟨hq2, hq_dvd, hq_no⟩,
      minDiv_sq_le_of_lt hX2 ((Nat.eq_or_lt_of_le hq_le).elim (fun heq => absurd (heq ▸ hq_pr) hnp) id),
      hsc, by rw [hsc, hbp]; simp⟩
  · have hq_pr := ((hbank q).mp hq).2.2
    have hsc := scaledFreqPulse_eq_q_mul_bPulse hq_pr.pos hX1; rw [Nat.add_zero] at hsc
    have hbp : bPulse q (X - 1) 1 = 0 := (bPulse_eq_zero_iff_not_dvd hq_pr.pos (hsub1.symm ▸ hX1)).mpr (hsub1.symm ▸ hnd)
    rw [hsc, hbp]; simp

-- Section 2: `PrimorialContinuation` Shadow Bridge & `#010`/`#013` Carry

/-- **Exact mathematical identity (`R2-PF02`):** Non-swapping shadow bridge linking `#171.generatedStage` to `PrimorialContinuation`,
    separating raw coset survival `Nat.Coprime x W_n` from physical primality (`PGEN-GUARD-01`, `PGEN-GUARD-03`). -/
theorem primorialContinuation_shadow_bridge (n : ℕ) :
    let S := generatedStage n; let p := S.current; let q := (generatedStage (n + 1)).current
    IsNextPrimeAboveCutoff p q ∧ primorialUpTo p = S.primorial ∧
    (∀ x : ℕ, 2 ≤ x → (q ≤ x.minFac ↔ Nat.Coprime x S.primorial)) ∧
    (∀ x : ℕ, q ≤ x → x < q * q → (Nat.Coprime x S.primorial ↔ Nat.Prime x)) ∧
    (Nat.Coprime (q * q) S.primorial ∧ ¬ Nat.Prime (q * q)) ∧
    (∀ H x : ℕ, H < q * q * q → 2 ≤ x → x ≤ H → Nat.Coprime x S.primorial → (Nat.Prime x ↔ x ∉ cubeProducts q H)) ∧
    (Nat.Coprime (11 * 11) (generatedStage 3).primorial ∧ ¬ Nat.Prime (11 * 11)) := by
  dsimp only; obtain ⟨_, hW_eq, hnext, _⟩ := generator_wave_to_prefix_reconstruction n
  have hW_prim : primorialUpTo (generatedStage n).current = (generatedStage n).primorial := hW_eq
  have hq_pr : Nat.Prime (generatedStage (n + 1)).current := hnext.1
  have hrough : ∀ x : ℕ, 2 ≤ x → ((generatedStage (n + 1)).current ≤ x.minFac ↔ Nat.Coprime x (generatedStage n).primorial) :=
    fun x hx2 => by rw [← hW_prim]; exact rough_iff_primorial_coprime hnext hx2
  have hq2 : 2 ≤ (generatedStage (n + 1)).current := hq_pr.two_le
  have hcop_qq : Nat.Coprime ((generatedStage (n + 1)).current * (generatedStage (n + 1)).current) (generatedStage n).primorial := by
    have h1 := (hrough _ hq2).mp (by rw [hq_pr.minFac_eq])
    exact h1.mul_left h1
  have hnp_qq : ¬ Nat.Prime ((generatedStage (n + 1)).current * (generatedStage (n + 1)).current) := fun hp =>
    (hp.eq_one_or_self_of_dvd _ (dvd_mul_right _ _)).elim (fun h1 => hq_pr.ne_one h1) (fun _ => by nlinarith)
  have h210 : (generatedStage 3).primorial = 210 := by
    rw [(generatedStage_invariant 3).2.2.1]; exact genPrimeAt_small_values.2.2.2.2.2
  refine ⟨hnext, hW_prim, hrough, fun x hqx hx_sq => ?_, ⟨hcop_qq, hnp_qq⟩, fun H x hH hx2 hxH hcop => ?_, ?_⟩
  · have hx2 : 2 ≤ x := le_trans hq2 hqx
    refine ⟨fun hcop => ?_, fun hxp => (hrough x hx2).mp (by rw [hxp.minFac_eq]; exact hqx)⟩
    have hm_ge := (hrough x hx2).mpr hcop; obtain ⟨_, hd_le, hd_dvd, hd_pr, _⟩ := minDiv_spec hx2
    exact (Nat.eq_or_lt_of_le hd_le).elim (fun heq => heq ▸ hd_pr) fun hlt => by
      have hmin_ge : (generatedStage (n + 1)).current ≤ minDiv x := le_trans hm_ge (Nat.minFac_le_of_dvd hd_pr.two_le hd_dvd)
      exact absurd (le_trans (Nat.mul_le_mul hmin_ge hmin_ge) (minDiv_sq_le_of_lt hx2 hlt)) (Nat.not_le_of_gt hx_sq)
  · exact prime_iff_notMem_cubeProducts hnext hx2 hxH
      (by rw [show (generatedStage (n + 1)).current ^ 3 = (generatedStage (n + 1)).current * (generatedStage (n + 1)).current * (generatedStage (n + 1)).current by ring]; exact hH)
      (hW_prim.symm ▸ hcop)
  · rw [h210]; refine ⟨by norm_num, fun hp => (hp.eq_one_or_self_of_dvd 11 (dvd_mul_right 11 11)).elim (by norm_num) (by norm_num)⟩

/-- **Exact mathematical identity:** Translated wave-shear carry lifting `j * A + δ + a` onto `#010` `GridCoord A`
    and `#013` `WaveShearQuotientWitness` with explicit physical quotient `u_cof` (`GUARD-44`). -/
theorem translated_waveShear_carry_witness (A d j δ a : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) :
    let x := j * A + δ + a; let c := toGridCoord A hA x
    c.t_wave = j + (δ + a) / A ∧ c.r_slot = (δ + a) % A ∧ ofGridCoord c = x ∧
    (δ + a < A → c.t_wave = j ∧ c.r_slot = δ + a) ∧
    (∃ W : WaveShearQuotientWitness,
      W.A = A ∧ W.d = d ∧ W.t_wave = j + (δ + a) / A ∧ W.r_slot = (δ + a) % A ∧ W.cardinal = x ∧
      (W.u_cof, W.rem) = Topologies.ModularTopologies.qrEncode x d ∧
      (W.isZeroFiberHit ↔ d ∣ x) ∧ (d ∣ x → W.isZeroFiberHit ∧ d * W.u_cof = x)) := by
  dsimp only; set x := j * A + δ + a; have hx_eq : x = (δ + a) + j * A := by dsimp only [x]; ring
  have hdiv : x / A = j + (δ + a) / A := by rw [hx_eq, Nat.add_mul_div_right _ _ hA, add_comm]
  have hmod : x % A = (δ + a) % A := by rw [hx_eq, Nat.add_mul_mod_self_right]
  refine ⟨hdiv, hmod, ofGridCoord_toGridCoord hA x, fun hlt => ?_, ?_⟩
  · simp only [toGridCoord]; rw [hdiv, hmod, Nat.div_eq_of_lt hlt, add_zero, Nat.mod_eq_of_lt hlt]; exact ⟨rfl, rfl⟩
  · let W : WaveShearQuotientWitness :=
      { A := A, t_wave := x / A, r_slot := x % A, d := d, u_cof := x / d, rem := x % d,
        hA := hA, hd := hd, hr_lt := Nat.mod_lt x hA, hrem_lt := Nat.mod_lt x hd,
        h_grid_eq := (Nat.div_add_mod x A).trans (Nat.div_add_mod x d).symm }
    refine ⟨W, rfl, rfl, hdiv, hmod, Nat.div_add_mod x A, rfl, ?_, fun hdx => ?_⟩
    · rw [zeroFiberHit_iff_dvd W]; change d ∣ A * (x / A) + x % A ↔ d ∣ x; rw [Nat.div_add_mod x A]
    · exact ⟨(zeroFiberHit_iff_dvd W).mpr (by change d ∣ A * (x / A) + x % A; rw [Nat.div_add_mod x A]; exact hdx), Nat.mul_div_cancel' hdx⟩

-- Section 3: Bivariate `Polynomial (Polynomial ℤ)` Waveforms & 2D Hadamard (`PWP-GUARD-01`)
private theorem coeff2D_ext {F G : Polynomial (Polynomial ℤ)} (h : ∀ j a : ℕ, coeff2D F j a = coeff2D G j a) : F = G := by
  ext j a; exact h j a
private theorem coeff2D_add (F G : Polynomial (Polynomial ℤ)) (j a : ℕ) : coeff2D (F + G) j a = coeff2D F j a + coeff2D G j a := by
  unfold coeff2D; rw [Polynomial.coeff_add, Polynomial.coeff_add]
private theorem coeff2D_sub (F G : Polynomial (Polynomial ℤ)) (j a : ℕ) : coeff2D (F - G) j a = coeff2D F j a - coeff2D G j a := by
  unfold coeff2D; rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
private theorem poly_sum_coeff {α R : Type*} [DecidableEq α] [Semiring R] (S : Finset α) (f : α → Polynomial R) (k : ℕ) :
    (∑ i ∈ S, f i).coeff k = ∑ i ∈ S, (f i).coeff k := by
  induction S using Finset.induction_on with | empty => simp | @insert x s hx ih => rw [Finset.sum_insert hx, Polynomial.coeff_add, ih, Finset.sum_insert hx]
private theorem coeff2D_sum {α : Type*} [DecidableEq α] (S : Finset α) (f : α → Polynomial (Polynomial ℤ)) (j a : ℕ) :
    coeff2D (∑ i ∈ S, f i) j a = ∑ i ∈ S, coeff2D (f i) j a := by unfold coeff2D; rw [poly_sum_coeff, poly_sum_coeff]
private theorem coeff1D_sum_X_pow (T : Finset ℕ) (a : ℕ) :
    (∑ b ∈ T, (Polynomial.X : Polynomial ℤ) ^ b).coeff a = if a ∈ T then 1 else 0 := by
  rw [poly_sum_coeff]
  by_cases ha : a ∈ T
  · rw [show (if a ∈ T then (1 : ℤ) else 0) = 1 from ite_eq_left_iff.mpr (fun h => absurd ha h), Finset.sum_eq_single a
      (fun b _ hba => by rw [Polynomial.coeff_X_pow, show (if a = b then (1 : ℤ) else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd h.symm hba)])
      (fun hnot => absurd ha hnot), Polynomial.coeff_X_pow_self]
  · rw [show (if a ∈ T then (1 : ℤ) else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd h ha)]
    exact Finset.sum_eq_zero fun b hb => by
      rw [Polynomial.coeff_X_pow, show (if a = b then (1 : ℤ) else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd (h ▸ hb) ha)]
private theorem coeff2D_rect (I : Finset ℕ) (S : ℕ → Finset ℕ) (j a : ℕ) :
    coeff2D (∑ k ∈ I, Polynomial.monomial k (∑ b ∈ S k, (Polynomial.X : Polynomial ℤ) ^ b)) j a =
      if j ∈ I ∧ a ∈ S j then 1 else 0 := by
  rw [coeff2D_sum]
  by_cases hj : j ∈ I
  · rw [Finset.sum_eq_single j (fun k _ hkj => by
      unfold coeff2D; rw [Polynomial.coeff_monomial, Finsupp.single_apply,
        show (if k = j then ∑ b ∈ S k, (Polynomial.X : Polynomial ℤ) ^ b else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd h hkj), Polynomial.coeff_zero])
      (fun hnot => absurd hj hnot)]
    unfold coeff2D; rw [Polynomial.coeff_monomial, Finsupp.single_eq_same, coeff1D_sum_X_pow]
    by_cases ha : a ∈ S j
    · rw [show (if a ∈ S j then (1 : ℤ) else 0) = 1 from ite_eq_left_iff.mpr (fun h => absurd ha h),
        show (if j ∈ I ∧ a ∈ S j then (1 : ℤ) else 0) = 1 from ite_eq_left_iff.mpr (fun h => absurd ⟨hj, ha⟩ h)]
    · rw [show (if a ∈ S j then (1 : ℤ) else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd h ha),
        show (if j ∈ I ∧ a ∈ S j then (1 : ℤ) else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd h.2 ha)]
  · rw [show (if j ∈ I ∧ a ∈ S j then (1 : ℤ) else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd h.1 hj)]
    exact Finset.sum_eq_zero fun k hk => by
      unfold coeff2D; rw [Polynomial.coeff_monomial, Finsupp.single_apply,
        show (if k = j then ∑ b ∈ S k, (Polynomial.X : Polynomial ℤ) ^ b else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd (h ▸ hk) hj), Polynomial.coeff_zero]
private theorem eval_poly_sum {α R : Type*} [DecidableEq α] [CommSemiring R] (S : Finset α) (f : α → Polynomial R) (x : R) :
    (∑ i ∈ S, f i).eval x = ∑ i ∈ S, (f i).eval x := by
  induction S using Finset.induction_on with | empty => simp | @insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]
noncomputable def unitCosetPoly (A δ : ℕ) : Polynomial ℤ :=
  ∑ a ∈ translatedCoset A δ, (Polynomial.X : Polynomial ℤ) ^ a
noncomputable def waveCarrierPoly (A δ K : ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ j ∈ Finset.Icc 1 K, Polynomial.monomial j (unitCosetPoly A δ)
noncomputable def wavePulsePolyRaw (A δ K : ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ j ∈ Finset.Icc 1 K, Polynomial.monomial j
    (∑ a ∈ (translatedCoset A δ).filter (fun a => Nat.Prime (j * A + δ + a)), (Polynomial.X : Polynomial ℤ) ^ a)
noncomputable def headPrimeSelfPoly (A δ K : ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ j ∈ Finset.Icc 1 K, Polynomial.monomial j
    (∑ a ∈ ((Finset.range A).filter (fun a => ¬ Nat.Coprime (δ + a) A)).filter (fun a => Nat.Prime (j * A + δ + a)),
      (Polynomial.X : Polynomial ℤ) ^ a)
noncomputable def wavePulsePolyFull (A δ K : ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ j ∈ Finset.Icc 1 K, Polynomial.monomial j
    (∑ a ∈ (Finset.range A).filter (fun a => Nat.Prime (j * A + δ + a)), (Polynomial.X : Polynomial ℤ) ^ a)
noncomputable def properPvenErasurePolyRaw (A δ K q : ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ j ∈ Finset.Icc 1 K, Polynomial.monomial j
    (∑ a ∈ (translatedCoset A δ).filter (fun a => 2 ≤ j * A + δ + a ∧ q < j * A + δ + a ∧ minDiv (j * A + δ + a) = q),
      (Polynomial.X : Polynomial ℤ) ^ a)
/-- **Exact mathematical identity:** Full prime waveform equals head-restricted waveform plus explicit head-prime-self correction. -/
theorem wavePulsePolyFull_eq_raw_add_headSelf (A δ K : ℕ) :
    wavePulsePolyFull A δ K = wavePulsePolyRaw A δ K + headPrimeSelfPoly A δ K := by
  apply coeff2D_ext; intro j a; unfold wavePulsePolyFull wavePulsePolyRaw headPrimeSelfPoly
  rw [coeff2D_add, coeff2D_rect, coeff2D_rect, coeff2D_rect]; simp only [Finset.mem_filter, Finset.mem_range, translatedCoset]
  by_cases hj : j ∈ Finset.Icc 1 K
  · by_cases ha : a < A
    · by_cases hcop : Nat.Coprime (δ + a) A
      · simp [hj, ha, hcop]; exact ite_congr (propext ⟨fun h => ⟨hcop, h⟩, fun h => h.2⟩) (fun _ => rfl) (fun _ => rfl)
      · simp [hj, ha, hcop]
    · simp [hj, ha]
  · simp [hj]

/-- **Exact mathematical identity (`PWP-GUARD-01`):** Head-self correction vanishes when `¬ Nat.Prime A ∨ 1 ≤ δ`,
    whereas `A = 2, δ = 0, K ≥ 1` retains head prime `2`. -/
theorem headPrimeSelfPoly_guard (A δ K : ℕ) :
    ((¬ Nat.Prime A ∨ 1 ≤ δ) → headPrimeSelfPoly A δ K = 0) ∧ (1 ≤ K → coeff2D (headPrimeSelfPoly 2 0 K) 1 0 = 1) := by
  refine ⟨fun hguard => coeff2D_ext fun j a => ?_, fun hK => ?_⟩
  · unfold headPrimeSelfPoly; rw [coeff2D_rect, show coeff2D 0 j a = 0 from rfl]
    by_cases hj : j ∈ Finset.Icc 1 K
    · obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj
      by_cases ha : a ∈ ((Finset.range A).filter (fun a => ¬ Nat.Coprime (δ + a) A)).filter (fun a => Nat.Prime (j * A + δ + a))
      · exfalso; simp only [Finset.mem_filter, Finset.mem_range] at ha; obtain ⟨⟨haA, hnc⟩, hpr⟩ := ha
        have hA1 : 1 ≤ A := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Nat.not_lt_zero a haA)
        have hdvd_A : j * A + δ + a ∣ A := by
          have hgj : Nat.gcd (j * A + δ + a) A = Nat.gcd (δ + a) A := by
            rw [show j * A + δ + a = (δ + a) + j * A by ring]
            exact FlickerWaveform.PrefixCoset_Definition.gcd_add_mul_self (δ + a) j A
          have hd_le : 2 ≤ Nat.gcd (j * A + δ + a) A :=
            (Nat.eq_or_lt_of_le (Nat.gcd_pos_of_pos_right _ hA1)).elim (fun h1 => absurd (hgj.symm.trans h1.symm) hnc) id
          exact ((hpr.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ _)).resolve_left (by linarith)) ▸ Nat.gcd_dvd_right _ _
        have hle_A : j * A + δ + a ≤ A := Nat.le_of_dvd hA1 hdvd_A
        rcases hguard with hnpA | hδ1
        · have hj_le : j * A ≤ 1 * A := by linarith
          have hj_eq : j = 1 := le_antisymm (Nat.le_of_mul_le_mul_right hj_le hA1) hj1
          subst hj_eq; have hδ0 : δ = 0 := by linarith
          have ha0 : a = 0 := by linarith
          subst hδ0; subst ha0; rw [show 1 * A + 0 + 0 = A by ring] at hpr; exact hnpA hpr
        · have h1A : 1 * A ≤ j * A := Nat.mul_le_mul_right A hj1; linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h.2 ha)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hj)]
  · unfold headPrimeSelfPoly; rw [coeff2D_rect]
    have hmem0 : 0 ∈ ((Finset.range 2).filter (fun a => ¬ Nat.Coprime (0 + a) 2)).filter (fun a => Nat.Prime (1 * 2 + 0 + a)) := by
      simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨⟨by norm_num, by norm_num⟩, by simpa using Nat.prime_two⟩
    exact ite_eq_left_iff.mpr (fun h => absurd ⟨Finset.mem_Icc.mpr ⟨le_rfl, hK⟩, hmem0⟩ h)

theorem waveCarrierPoly_eq_C_mul (A δ K : ℕ) :
    waveCarrierPoly A δ K = Polynomial.C (unitCosetPoly A δ) * ∑ j ∈ Finset.Icc 1 K, (Polynomial.X : Polynomial (Polynomial ℤ)) ^ j := by
  unfold waveCarrierPoly; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => (Polynomial.C_mul_X_pow_eq_monomial).symm

/-- **Exact mathematical identity:** Division-free bivariate positive balance (`PWP-GUARD-01`, valid at `y = 1`). -/
theorem prime_wave_pulse_positive_balance {B : Finset ℕ} {M cut A δ K : ℕ}
    (hB : IsCompleteBank B M) (hcut : cut ≤ M) (h2 : ∀ j ∈ Finset.Icc 1 K, 2 ≤ j * A + δ)
    (hU : (K + 1) * A + δ ≤ (cut + 1) * (cut + 1)) :
    let Q := B.filter (fun q => q ≤ cut ∧ ¬ (q ∣ A))
    wavePulsePolyRaw A δ K + ∑ q ∈ Q, properPvenErasurePolyRaw A δ K q = waveCarrierPoly A δ K ∧
    (wavePulsePolyRaw A δ K).eval 1 + ∑ q ∈ Q, (properPvenErasurePolyRaw A δ K q).eval 1 = Polynomial.C (K : ℤ) * unitCosetPoly A δ ∧
    ((wavePulsePolyRaw A δ K).eval 1).eval 1 + ∑ q ∈ Q, ((properPvenErasurePolyRaw A δ K q).eval 1).eval 1 =
      (K : ℤ) * ((translatedCoset A δ).card : ℤ) := by
  dsimp only; set Q := B.filter (fun q => q ≤ cut ∧ ¬ (q ∣ A))
  have hpoly : wavePulsePolyRaw A δ K + ∑ q ∈ Q, properPvenErasurePolyRaw A δ K q = waveCarrierPoly A δ K := by
    apply coeff2D_ext; intro j a; rw [coeff2D_add, coeff2D_sum]
    unfold wavePulsePolyRaw properPvenErasurePolyRaw waveCarrierPoly unitCosetPoly; rw [coeff2D_rect, coeff2D_rect]
    by_cases hja : j ∈ Finset.Icc 1 K ∧ a ∈ translatedCoset A δ
    · obtain ⟨hj, ha⟩ := hja
      have hx2 : 2 ≤ j * A + δ + a := le_trans (h2 j hj) (Nat.le_add_right _ a)
      have ha_lt : a < A := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hx_sq : j * A + δ + a < (cut + 1) * (cut + 1) := by
        have h1 : j * A + A ≤ (K + 1) * A := by nlinarith [Nat.mul_le_mul_right A (Finset.mem_Icc.mp hj).2]
        linarith
      have hcop_a : Nat.Coprime (δ + a) A := (Finset.mem_filter.mp ha).2
      match Nat.decidablePrime (j * A + δ + a) with
      | isTrue hxp =>
        have hsum0 : (∑ q ∈ Q, coeff2D (∑ j ∈ Finset.Icc 1 K, Polynomial.monomial j (∑ a ∈ (translatedCoset A δ).filter
            (fun a => 2 ≤ j * A + δ + a ∧ q < j * A + δ + a ∧ minDiv (j * A + δ + a) = q), (Polynomial.X : Polynomial ℤ) ^ a)) j a) = 0 :=
          Finset.sum_eq_zero fun q _ => by
            rw [coeff2D_rect]; refine ite_eq_right_iff.mpr ?_; rintro ⟨_, hmem⟩
            obtain ⟨_, _, hq_lt, hq_min⟩ := Finset.mem_filter.mp hmem; obtain ⟨hd2, _, hd_dvd, _, _⟩ := minDiv_spec hx2
            rw [hq_min] at hd2 hd_dvd
            exact False.elim (Nat.lt_irrefl q (((hxp.eq_one_or_self_of_dvd q hd_dvd).resolve_left (by linarith)) ▸ hq_lt))
        rw [show (if j ∈ Finset.Icc 1 K ∧ a ∈ (translatedCoset A δ).filter (fun a => Nat.Prime (j * A + δ + a)) then (1 : ℤ) else 0) = 1 from
            ite_eq_left_iff.mpr (fun h => absurd ⟨hj, Finset.mem_filter.mpr ⟨ha, hxp⟩⟩ h),
          show (if j ∈ Finset.Icc 1 K ∧ a ∈ translatedCoset A δ then (1 : ℤ) else 0) = 1 from
            ite_eq_left_iff.mpr (fun h => absurd ⟨hj, ha⟩ h), hsum0, add_zero]
      | isFalse hxnp =>
        set q₀ := minDiv (j * A + δ + a); obtain ⟨hq0_2, hq0_le, hq0_dvd, hq0_pr, _⟩ := minDiv_spec hx2
        have hq0_lt : q₀ < j * A + δ + a := (Nat.eq_or_lt_of_le hq0_le).elim (fun heq => absurd (heq ▸ hq0_pr) hxnp) id
        have hq0_cut : q₀ ≤ cut := (Nat.lt_or_ge cut q₀).elim
          (fun hgt => absurd (le_trans (Nat.mul_le_mul hgt hgt) (minDiv_sq_le_of_lt hx2 hq0_lt)) (Nat.not_le_of_gt hx_sq)) id
        have hq0_ndvd : ¬ (q₀ ∣ A) := fun hdA => hq0_pr.not_dvd_one
          (hcop_a.gcd_eq_one ▸ Nat.dvd_gcd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hdA j)).mp (by rw [← add_assoc]; exact hq0_dvd)) hdA)
        have hq0_Q : q₀ ∈ Q := Finset.mem_filter.mpr ⟨(hB q₀).mpr ⟨hq0_2, le_trans hq0_cut hcut, hq0_pr⟩, hq0_cut, hq0_ndvd⟩
        have hsum1 : (∑ q ∈ Q, coeff2D (∑ j ∈ Finset.Icc 1 K, Polynomial.monomial j (∑ a ∈ (translatedCoset A δ).filter
            (fun a => 2 ≤ j * A + δ + a ∧ q < j * A + δ + a ∧ minDiv (j * A + δ + a) = q), (Polynomial.X : Polynomial ℤ) ^ a)) j a) = 1 := by
          rw [Finset.sum_eq_single q₀ (fun q _ hne => by
              rw [coeff2D_rect]; refine ite_eq_right_iff.mpr ?_; rintro ⟨_, hm⟩; exact False.elim (hne (Finset.mem_filter.mp hm).2.2.2.symm))
            (fun hnot => absurd hq0_Q hnot), coeff2D_rect]
          exact ite_eq_left_iff.mpr (fun h => absurd ⟨hj, Finset.mem_filter.mpr ⟨ha, hx2, hq0_lt, rfl⟩⟩ h)
        rw [show (if j ∈ Finset.Icc 1 K ∧ a ∈ (translatedCoset A δ).filter (fun a => Nat.Prime (j * A + δ + a)) then (1 : ℤ) else 0) = 0 from
            ite_eq_right_iff.mpr (fun h => absurd (Finset.mem_filter.mp h.2).2 hxnp),
          show (if j ∈ Finset.Icc 1 K ∧ a ∈ translatedCoset A δ then (1 : ℤ) else 0) = 1 from
            ite_eq_left_iff.mpr (fun h => absurd ⟨hj, ha⟩ h), hsum1, zero_add]
    · have hsum0 : (∑ q ∈ Q, coeff2D (∑ j ∈ Finset.Icc 1 K, Polynomial.monomial j (∑ a ∈ (translatedCoset A δ).filter
          (fun a => 2 ≤ j * A + δ + a ∧ q < j * A + δ + a ∧ minDiv (j * A + δ + a) = q), (Polynomial.X : Polynomial ℤ) ^ a)) j a) = 0 :=
        Finset.sum_eq_zero fun q _ => by
          rw [coeff2D_rect]; refine ite_eq_right_iff.mpr ?_; rintro ⟨hj, hm⟩; exact False.elim (hja ⟨hj, (Finset.mem_filter.mp hm).1⟩)
      rw [show (if j ∈ Finset.Icc 1 K ∧ a ∈ (translatedCoset A δ).filter (fun a => Nat.Prime (j * A + δ + a)) then (1 : ℤ) else 0) = 0 from
          ite_eq_right_iff.mpr (fun h => absurd ⟨h.1, (Finset.mem_filter.mp h.2).1⟩ hja),
        show (if j ∈ Finset.Icc 1 K ∧ a ∈ translatedCoset A δ then (1 : ℤ) else 0) = 0 from
          ite_eq_right_iff.mpr (fun h => absurd h hja), hsum0, add_zero]
  have heval1 : (wavePulsePolyRaw A δ K).eval 1 + ∑ q ∈ Q, (properPvenErasurePolyRaw A δ K q).eval 1 = Polynomial.C (K : ℤ) * unitCosetPoly A δ := by
    have h1 := congrArg (Polynomial.eval 1) hpoly; rw [Polynomial.eval_add, eval_poly_sum] at h1; rw [h1]; unfold waveCarrierPoly; rw [eval_poly_sum]
    simp only [Polynomial.eval_monomial, one_pow, mul_one, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, map_natCast]
  have heval11 : ((wavePulsePolyRaw A δ K).eval 1).eval 1 + ∑ q ∈ Q, ((properPvenErasurePolyRaw A δ K q).eval 1).eval 1 = (K : ℤ) * ((translatedCoset A δ).card : ℤ) := by
    have h2 := congrArg (Polynomial.eval 1) heval1; rw [Polynomial.eval_add, eval_poly_sum, Polynomial.eval_mul, Polynomial.eval_C] at h2
    rw [h2]; unfold unitCosetPoly; rw [eval_poly_sum]; simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ⟨hpoly, heval1, heval11⟩

/-- **Exact mathematical identity (`PWP-GUARD-01`):** At `A = 30, δ = 0, K = 100`, `31 ≤ √3029` is prime yet NOT self-erased (`q < x` is mandatory). -/
theorem pwp_guard_01_prime31_self_erasure_control :
    Nat.Prime 31 ∧ 31 * 31 ≤ 100 * 30 + 0 + 29 ∧ 1 ∈ translatedCoset 30 0 ∧
    coeff2D (wavePulsePolyRaw 30 0 100) 1 1 = 1 ∧ coeff2D (properPvenErasurePolyRaw 30 0 100 31) 1 1 = 0 := by
  have h31 : Nat.Prime 31 := by norm_num
  have hmem1 : 1 ∈ translatedCoset 30 0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num⟩
  refine ⟨h31, by norm_num, hmem1, ?_, ?_⟩
  · unfold wavePulsePolyRaw; rw [coeff2D_rect]
    exact ite_eq_left_iff.mpr (fun h => absurd ⟨Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, Finset.mem_filter.mpr ⟨hmem1, by simpa using h31⟩⟩ h)
  · unfold properPvenErasurePolyRaw; rw [coeff2D_rect]
    exact ite_eq_right_iff.mpr (fun ⟨_, hm⟩ => by obtain ⟨_, _, hlt, _⟩ := Finset.mem_filter.mp hm; norm_num at hlt)

/-- 2D coefficientwise Hadamard product `F ⊙ G` on `Polynomial (Polynomial ℤ)`. -/
noncomputable def hadamard1D (p q : Polynomial ℤ) : Polynomial ℤ :=
  ∑ a ∈ p.support ∩ q.support, Polynomial.C (p.coeff a * q.coeff a) * (Polynomial.X : Polynomial ℤ) ^ a
noncomputable def hadamard2D (F G : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℤ) :=
  ∑ j ∈ F.support ∩ G.support, Polynomial.monomial j (hadamard1D (F.coeff j) (G.coeff j))
infixl:70 " ⊙ " => hadamard2D
theorem coeff2D_hadamard2D (F G : Polynomial (Polynomial ℤ)) (j a : ℕ) :
    coeff2D (F ⊙ G) j a = coeff2D F j a * coeff2D G j a := by
  have h1d : ∀ p q : Polynomial ℤ, (hadamard1D p q).coeff a = p.coeff a * q.coeff a := fun p q => by
    unfold hadamard1D; rw [poly_sum_coeff]
    by_cases ha : a ∈ p.support ∩ q.support
    · rw [Finset.sum_eq_single a (fun b _ hba => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show (if a = b then (1 : ℤ) else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd h.symm hba), mul_zero])
        (fun hnot => absurd ha hnot), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · have hzero : p.coeff a * q.coeff a = 0 := by
        rw [Finset.mem_inter, not_and_or] at ha; rcases ha with hp | hq
        · rw [Polynomial.notMem_support_iff.mp hp, zero_mul]
        · rw [Polynomial.notMem_support_iff.mp hq, mul_zero]
      rw [hzero]; exact Finset.sum_eq_zero fun b hb => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show (if a = b then (1 : ℤ) else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd (h ▸ hb) ha), mul_zero]
  unfold hadamard2D coeff2D; rw [poly_sum_coeff]
  by_cases hj : j ∈ F.support ∩ G.support
  · rw [Finset.sum_eq_single j (fun k _ hkj => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply,
        show (if k = j then hadamard1D (F.coeff k) (G.coeff k) else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd h hkj)])
      (fun hnot => absurd hj hnot), Polynomial.coeff_monomial, Finsupp.single_eq_same, h1d]
  · have hzero : (F.coeff j).coeff a * (G.coeff j).coeff a = 0 := by
      rw [Finset.mem_inter, not_and_or] at hj; rcases hj with hF | hG
      · rw [Polynomial.notMem_support_iff.mp hF, Polynomial.coeff_zero, zero_mul]
      · rw [Polynomial.notMem_support_iff.mp hG, Polynomial.coeff_zero, mul_zero]
    rw [hzero, poly_sum_coeff]; exact Finset.sum_eq_zero fun k hk => by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply,
        show (if k = j then hadamard1D (F.coeff k) (G.coeff k) else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd (h ▸ hk) hj), Polynomial.coeff_zero]
private theorem bool_sub_mul {u d : ℤ} (hu : u = 0 ∨ u = 1) (hd : d = 0 ∨ d = 1) :
    (u - u * d = 0 ∨ u - u * d = 1) ∧ (u * d = 0 ∨ u * d = 1) := by
  rcases hu with rfl | rfl
  · simp
  · exact hd.elim (fun h => by simp [h]) (fun h => by simp [h])

/-- Sequential Hadamard wave-erasure step `(G_i, E_i)` from initial Boolean mask `G₀` and strike masks `D`. -/
noncomputable def seqWaveErasureStep (G₀ : Polynomial (Polynomial ℤ)) (D : ℕ → Polynomial (Polynomial ℤ)) :
    ℕ → Polynomial (Polynomial ℤ) × Polynomial (Polynomial ℤ)
  | 0 => (G₀, 0)
  | i + 1 => let prev := seqWaveErasureStep G₀ D i; let E := prev.1 ⊙ D (i + 1); (prev.1 - E, E)

/-- **Exact mathematical identity:** Sequential Hadamard erasure preserves Boolean `{0, 1}` coefficients and disjointness `E_i ⊙ E_k = 0`. -/
theorem seqWaveErasure_boolean_and_disjoint (G₀ : Polynomial (Polynomial ℤ)) (D : ℕ → Polynomial (Polynomial ℤ))
    (hG₀ : IsBoolean2D G₀) (hD : ∀ i, IsBoolean2D (D i)) :
    (∀ i, IsBoolean2D (seqWaveErasureStep G₀ D i).1 ∧ IsBoolean2D (seqWaveErasureStep G₀ D i).2 ∧
      (seqWaveErasureStep G₀ D (i + 1)).2 = (seqWaveErasureStep G₀ D i).1 ⊙ D (i + 1) ∧
      (seqWaveErasureStep G₀ D (i + 1)).1 + (seqWaveErasureStep G₀ D (i + 1)).2 = (seqWaveErasureStep G₀ D i).1) ∧
    (∀ i k, 1 ≤ i → 1 ≤ k → i ≠ k → (seqWaveErasureStep G₀ D i).2 ⊙ (seqWaveErasureStep G₀ D k).2 = 0) := by
  have hstep : ∀ i, IsBoolean2D (seqWaveErasureStep G₀ D i).1 ∧ IsBoolean2D (seqWaveErasureStep G₀ D i).2 := by
    intro i; induction i with | zero => exact ⟨hG₀, fun _ _ => Or.inl rfl⟩ | succ i ih =>
      refine ⟨fun j a => ?_, fun j a => ?_⟩
      · dsimp only [seqWaveErasureStep]; rw [coeff2D_sub, coeff2D_hadamard2D]; exact (bool_sub_mul (ih.1 j a) (hD (i + 1) j a)).1
      · dsimp only [seqWaveErasureStep]; rw [coeff2D_hadamard2D]; exact (bool_sub_mul (ih.1 j a) (hD (i + 1) j a)).2
  have hvanish : ∀ i k j a : ℕ, 1 ≤ i → i ≤ k → coeff2D (seqWaveErasureStep G₀ D i).2 j a = 1 →
      coeff2D (seqWaveErasureStep G₀ D k).1 j a = 0 := by
    intro i k j a hi hik hE; induction k with | zero => linarith | succ m ih =>
      rcases Nat.eq_or_lt_of_le hik with rfl | hlt
      · dsimp only [seqWaveErasureStep] at hE ⊢
        have hG1 : coeff2D (seqWaveErasureStep G₀ D m).1 j a = 1 :=
          ((hstep m).1 j a).elim (fun h0 => by rw [coeff2D_hadamard2D, h0, zero_mul] at hE; norm_num at hE) id
        rw [coeff2D_sub, hG1, hE, sub_self]
      · have hm := ih (Nat.lt_succ_iff.mp hlt)
        dsimp only [seqWaveErasureStep]; rw [coeff2D_sub, coeff2D_hadamard2D, hm, zero_mul, sub_zero]
  refine ⟨fun i => ⟨(hstep i).1, (hstep i).2, rfl, by
    change ((seqWaveErasureStep G₀ D i).1 - (seqWaveErasureStep G₀ D i).1 ⊙ D (i + 1)) +
      (seqWaveErasureStep G₀ D i).1 ⊙ D (i + 1) = _; ring⟩, fun i k hi hk hne => coeff2D_ext fun j a => ?_⟩
  rw [coeff2D_hadamard2D, show coeff2D 0 j a = 0 from rfl]
  wlog hlt : i < k generalizing i k
  · rw [mul_comm]; exact this k i hk hi hne.symm (lt_of_le_of_ne (Nat.not_lt.mp hlt) hne.symm)
  rcases (hstep i).2 j a with h0 | h1
  · rw [h0, zero_mul]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    change coeff2D (seqWaveErasureStep G₀ D i).2 j a * coeff2D ((seqWaveErasureStep G₀ D m).1 ⊙ D (m + 1)) j a = 0
    rw [coeff2D_hadamard2D, hvanish i m j a hi (Nat.lt_succ_iff.mp hlt) h1, zero_mul, mul_zero]
/-- **Exact mathematical identity:** Telescoping sequential wave-erasure conservation. -/
theorem seqWaveErasure_telescoping_sum (G₀ : Polynomial (Polynomial ℤ)) (D : ℕ → Polynomial (Polynomial ℤ)) (m : ℕ) :
    (seqWaveErasureStep G₀ D m).1 + ∑ i ∈ Finset.Icc 1 m, (seqWaveErasureStep G₀ D i).2 = G₀ := by
  induction m with | zero => simp [seqWaveErasureStep] | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨h1, hm1⟩ => (Nat.eq_or_lt_of_le hm1).elim Or.inl (fun hl => Or.inr ⟨h1, Nat.lt_succ_iff.mp hl⟩),
        fun h => h.elim (fun e => ⟨e ▸ Nat.succ_pos m, le_of_eq e⟩) (fun ⟨h1, hm⟩ => ⟨h1, Nat.le_succ_of_le hm⟩)⟩
    rw [hIcc, Finset.sum_insert (fun h => Nat.not_succ_le_self m (Finset.mem_Icc.mp h).2)]
    have hadd : (seqWaveErasureStep G₀ D (m + 1)).1 + (seqWaveErasureStep G₀ D (m + 1)).2 = (seqWaveErasureStep G₀ D m).1 := by
      change ((seqWaveErasureStep G₀ D m).1 - (seqWaveErasureStep G₀ D m).1 ⊙ D (m + 1)) + (seqWaveErasureStep G₀ D m).1 ⊙ D (m + 1) = _; ring
    rw [← add_assoc, hadd, ih]
/-- **Exact mathematical identity:** Bilateral Goldbach Hadamard conservation (`PWP-GUARD-01`) and `(1, 1)` evaluation. -/
theorem bilateralWavePulse_positive_balance (U E_lo E_hi : Polynomial (Polynomial ℤ))
    (hU : IsBoolean2D U) (_hE_lo : IsBoolean2D E_lo) (_hE_hi : IsBoolean2D E_hi)
    (hsub_lo : E_lo ⊙ U = E_lo) (hsub_hi : E_hi ⊙ U = E_hi) :
    (U - E_lo) ⊙ (U - E_hi) + E_lo + E_hi = U + (E_lo ⊙ E_hi) ∧
    (((U - E_lo) ⊙ (U - E_hi)).eval 1).eval 1 + ((E_lo.eval 1).eval 1 + (E_hi.eval 1).eval 1) =
      (U.eval 1).eval 1 + ((E_lo ⊙ E_hi).eval 1).eval 1 := by
  have hpoly : (U - E_lo) ⊙ (U - E_hi) + E_lo + E_hi = U + (E_lo ⊙ E_hi) := by
    apply coeff2D_ext; intro j a
    rw [coeff2D_add, coeff2D_add, coeff2D_add, coeff2D_hadamard2D, coeff2D_hadamard2D, coeff2D_sub, coeff2D_sub]
    have hu2 : coeff2D U j a * coeff2D U j a = coeff2D U j a := (hU j a).elim (fun hu => by rw [hu, zero_mul]) (fun hu => by rw [hu, mul_one])
    have h1 := congrArg (fun P => coeff2D P j a) hsub_lo; rw [coeff2D_hadamard2D] at h1
    have h2 := congrArg (fun P => coeff2D P j a) hsub_hi; rw [coeff2D_hadamard2D] at h2
    rw [show (coeff2D U j a - coeff2D E_lo j a) * (coeff2D U j a - coeff2D E_hi j a) + coeff2D E_lo j a + coeff2D E_hi j a =
      coeff2D U j a * coeff2D U j a - coeff2D E_hi j a * coeff2D U j a - coeff2D E_lo j a * coeff2D U j a +
        coeff2D E_lo j a * coeff2D E_hi j a + coeff2D E_lo j a + coeff2D E_hi j a by ring, hu2, h1, h2]; ring
  have heval := congrArg (fun P => (P.eval 1).eval 1) hpoly
  simp only [Polynomial.eval_add] at heval; rw [add_assoc] at heval; exact ⟨hpoly, heval⟩
-- Section 4: Rank-Persistence Horizon, Dead Waves & `PF37-07` Guards
private theorem coeff_sum_Icc_monomial {K j : ℕ} (f : ℕ → Polynomial ℤ) (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    (∑ k ∈ Finset.Icc 1 K, Polynomial.monomial k (f k)).coeff j = f j := by
  rw [poly_sum_coeff, Finset.sum_eq_single j (fun k _ hkj => by
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, show (if k = j then f k else 0) = 0 from ite_eq_right_iff.mpr (fun h => absurd h hkj)])
    (fun hnot => absurd (Finset.mem_Icc.mpr ⟨hj1, hjK⟩) hnot), Polynomial.coeff_monomial, Finsupp.single_eq_same]
theorem waveAmplitude_eq_coeff_eval_one {A δ K j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    (waveAmplitude A δ j : ℤ) = ((wavePulsePolyRaw A δ K).coeff j).eval 1 := by
  unfold wavePulsePolyRaw; rw [coeff_sum_Icc_monomial _ hj1 hjK, eval_poly_sum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, waveAmplitude]
/-- **Exact mathematical identity:** Monotonicity of rank-`k` persistence (`k₁ ≤ k₂ → J_{k₂} ≤ J_{k₁}`). -/
theorem rankPersistence_monotone {A δ k₁ k₂ L₁ L₂ : ℕ} (hk1 : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) (hL1 : 1 ≤ L₁) (hL12 : L₁ ≤ L₂)
    (hpers : rankPersistenceHorizon A δ k₂ L₂) : rankPersistenceHorizon A δ k₁ L₁ :=
  ⟨hk1, hL1, fun j hj1 hjL => le_trans hk12 (hpers.2.2 j hj1 (lt_of_lt_of_le hjL hL12))⟩
/-- **Exact mathematical identity:** Unconditional factorial-aligned dead wave `j = (2A + δ - 1)! / A + 1` (`PGEN-GUARD-06`). -/
theorem factorial_aligned_dead_wave_exists {A δ : ℕ} (hA : 2 ≤ A) (_hδ : δ < A) :
    let M := 2 * A + δ - 1; let F := Nat.factorial M; let j := F / A + 1
    1 ≤ j ∧ (∀ a ∈ Finset.range A, ¬ Nat.Prime (j * A + δ + a)) ∧ waveIsDead A δ j ∧ waveAmplitude A δ j = 0 ∧
    (∀ k : ℕ, 1 ≤ k → ¬ rankPersistenceHorizon A δ k (j + 1)) := by
  dsimp only; set M := 2 * A + δ - 1; set F := Nat.factorial M; set j := F / A + 1
  have hAM : A ≤ M := by have := Nat.sub_add_cancel (by linarith : 1 ≤ 2 * A + δ); linarith
  have hFA : (F / A) * A = F := Nat.div_mul_cancel (Nat.dvd_factorial (by linarith) hAM)
  have hjA : j * A = F + A := by dsimp only [j]; rw [add_mul, one_mul, hFA]
  have hF_pos : 0 < F := Nat.factorial_pos M
  have hno_range : ∀ a ∈ Finset.range A, ¬ Nat.Prime (j * A + δ + a) := fun a ha hpr => by
    have ha_lt : a < A := Finset.mem_range.mp ha; set h := A + δ + a
    have hh2 : 2 ≤ h := by dsimp only [h]; linarith
    have hhM : h ≤ M := by have := Nat.sub_add_cancel (by linarith : 1 ≤ 2 * A + δ); dsimp only [h]; linarith
    have hsum_eq : j * A + δ + a = F + h := by rw [hjA]; dsimp only [h]; ring
    have hhd : h ∣ j * A + δ + a := hsum_eq ▸ dvd_add (Nat.dvd_factorial (by linarith) hhM) (dvd_refl h)
    have hh_lt : h < j * A + δ + a := by rw [hsum_eq]; exact Nat.lt_add_of_pos_left hF_pos
    exact (hpr.eq_one_or_self_of_dvd h hhd).elim (fun h1 => by linarith) (fun heq => by linarith)
  have hdead : waveIsDead A δ j := fun x hx => by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
    have ha_lt : x - (j * A + δ) < A := Nat.sub_lt_left_of_lt_add hlo (by linarith [(by ring : (j + 1) * A + δ = j * A + δ + A)])
    rw [← Nat.add_sub_of_le hlo]; exact hno_range _ (Finset.mem_range.mpr ha_lt)
  have hamp : waveAmplitude A δ j = 0 := by
    unfold waveAmplitude; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun a ha => hno_range a (Finset.mem_filter.mp ha).1
  refine ⟨Nat.le_add_left 1 _, hno_range, hdead, hamp, fun k hk hpers => ?_⟩
  have hle := hpers.2.2 j (Nat.le_add_left 1 _) (Nat.lt_succ_self j); rw [hamp] at hle; linarith
/-- **Conditional receiver / Open producer:** Discharging the per-wave erasure budget yields `rankPersistenceHorizon`. -/
theorem rankPersistence_from_erasure_budget {B : Finset ℕ} {M cut A δ K k L : ℕ}
    (hB : IsCompleteBank B M) (hcut : cut ≤ M) (hk : 1 ≤ k) (hL : 1 ≤ L) (hLK : L - 1 ≤ K)
    (h2 : ∀ j ∈ Finset.Icc 1 K, 2 ≤ j * A + δ) (hU : (K + 1) * A + δ ≤ (cut + 1) * (cut + 1))
    (hbudget : ∀ j : ℕ, 1 ≤ j → j < L →
      (∑ q ∈ B.filter (fun q => q ≤ cut ∧ ¬ (q ∣ A)), ((properPvenErasurePolyRaw A δ K q).coeff j).eval 1) + (k : ℤ) ≤
        ((translatedCoset A δ).card : ℤ)) : rankPersistenceHorizon A δ k L := by
  refine ⟨hk, hL, fun j hj1 hjL => ?_⟩; have hjK : j ≤ K := le_trans (Nat.le_pred_of_lt hjL) hLK
  have hcoeff := congrArg (fun P => (P.coeff j).eval 1) (prime_wave_pulse_positive_balance hB hcut h2 hU).1
  rw [Polynomial.coeff_add, Polynomial.eval_add, poly_sum_coeff, eval_poly_sum] at hcoeff
  have hrhs : ((waveCarrierPoly A δ K).coeff j).eval 1 = ((translatedCoset A δ).card : ℤ) := by
    unfold waveCarrierPoly; rw [coeff_sum_Icc_monomial _ hj1 hjK]; unfold unitCosetPoly; rw [eval_poly_sum]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hrhs, ← waveAmplitude_eq_coeff_eval_one hj1 hjK] at hcoeff
  exact_mod_cast (by linarith [hbudget j hj1 hjL] : (k : ℤ) ≤ (waveAmplitude A δ j : ℤ))
/-- **Exact mathematical identity:** `wave.py` whole-cofactor AP exclusion (`2 ≤ p < q`, `p ∣ u₀ + t * A`). -/
theorem whole_cofactor_ap_exclusion {A p q u₀ h : ℕ} (hp2 : 2 ≤ p) (hpq : p < q) (hdvd_ap : ∀ t ≤ h, p ∣ u₀ + t * A) :
    ∀ t ≤ h, minDiv (q * (u₀ + t * A)) < q ∧ minDiv (q * (u₀ + t * A)) ≠ q := by
  intro t ht; set x := q * (u₀ + t * A)
  have hlt : minDiv x < q := by
    rcases le_or_gt x 1 with hx1 | hx2
    · unfold minDiv; rw [ite_eq_left_iff.mpr (fun h => absurd hx1 h)]
      exact lt_of_lt_of_le (by norm_num : 1 < 2) (le_trans hp2 (le_of_lt hpq))
    · obtain ⟨_, _, _, _, hno⟩ := minDiv_spec hx2
      exact (Nat.lt_or_ge (minDiv x) q).elim id fun hge => absurd (dvd_mul_of_dvd_right (hdvd_ap t ht) q) (hno p hp2 (lt_of_lt_of_le hpq hge))
  exact ⟨hlt, ne_of_lt hlt⟩
/-- **Exact mathematical identity:** `wave.py` pairwise CRT phase cap over `[j₀, j₁]` for coprime sources `(q, p)`. -/
theorem pairwise_crt_phase_cap {q p j₀ j₁ cap : ℕ} (hq : 0 < q) (hp : 0 < p)
    (S_q S_p : ℕ → Finset ℕ) (cov_q cov_p : ℕ → Finset ℕ)
    (hq_cov : ∀ j ∈ Finset.Icc j₀ j₁, cov_q j ⊆ S_q (j % q)) (hp_cov : ∀ j ∈ Finset.Icc j₀ j₁, cov_p j ⊆ S_p (j % p))
    (hcrt : ∀ r < q, ∀ t < p, (∃ j ∈ Finset.Icc j₀ j₁, j % q = r ∧ j % p = t) → (S_q r ∪ S_p t).card ≤ cap) :
    ∀ j ∈ Finset.Icc j₀ j₁, (cov_q j ∪ cov_p j).card ≤ cap := fun j hj =>
  le_trans (Finset.card_le_card (Finset.union_subset_union (hq_cov j hj) (hp_cov j hj)))
    (hcrt (j % q) (Nat.mod_lt j hq) (j % p) (Nat.mod_lt j hp) ⟨j, hj, rfl, rfl⟩)
/-- **Exact mathematical identity:** `wave.py` disjoint-offset-subset deficiency receiver (`PF37-07`). -/
theorem disjoint_offset_subset_deficiency {ι : Type*} [DecidableEq ι] {A δ j₀ j₁ : ℕ}
    (I : Finset ι) (P : ι → Finset ℕ) (cov : ℕ → Finset ℕ) (z : ι → ℕ)
    (hP_sub : ∀ i ∈ I, P i ⊆ translatedCoset A δ) (hP_disj : Set.PairwiseDisjoint (↑I : Set ι) P)
    (hcov_prime : ∀ j ∈ Finset.Icc j₀ j₁, ∀ a ∈ translatedCoset A δ, a ∉ cov j → Nat.Prime (j * A + δ + a))
    (hz : ∀ j ∈ Finset.Icc j₀ j₁, ∀ i ∈ I, (P i ∩ cov j).card ≤ z i) :
    ∀ j ∈ Finset.Icc j₀ j₁, (∑ i ∈ I, ((P i).card - z i)) ≤ waveAmplitude A δ j := by
  intro j hj
  have hpw : Set.PairwiseDisjoint (↑I : Set ι) (fun i => P i \ cov j) := fun i₁ hi₁ i₂ hi₂ hne =>
    Finset.disjoint_left.mpr fun a h1 h2 => Finset.disjoint_left.mp (hP_disj hi₁ hi₂ hne) (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
  have hsub : I.biUnion (fun i => P i \ cov j) ⊆ (translatedCoset A δ).filter (fun a => Nat.Prime (j * A + δ + a)) := fun a ha => by
    obtain ⟨i, hi, ha_diff⟩ := Finset.mem_biUnion.mp ha; obtain ⟨haP, ha_not⟩ := Finset.mem_sdiff.mp ha_diff
    exact Finset.mem_filter.mpr ⟨hP_sub i hi haP, hcov_prime j hj a (hP_sub i hi haP) ha_not⟩
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) (le_trans (le_of_eq (Finset.card_biUnion hpw).symm) (Finset.card_le_card hsub))
  have hsplit := Finset.card_sdiff_add_card_inter (P i) (cov j); have hzi := hz j hj i hi; exact Nat.sub_le_of_le_add (by linarith)
/-- **Exact mathematical identity (`PF37-07`):** `maxend = 4 * A` is a search budget, not a mathematical ceiling. -/
theorem pf37_07_maxend_budget_guard : ¬ waveIsDead 2 1 (4 * 2 + 1) ∧ Nat.Prime ((4 * 2 + 1) * 2 + 1 + 0) := by
  have h19 : Nat.Prime ((4 * 2 + 1) * 2 + 1 + 0) := by norm_num
  refine ⟨fun hdead => hdead 19 (Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩) h19, h19⟩
end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimeWavePulseContinuanceAndRankExtinctionBridge
