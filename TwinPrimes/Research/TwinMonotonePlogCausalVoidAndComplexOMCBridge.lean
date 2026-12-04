module

public import Operations.OvercomingSelbergParity
public import Operations.OMC.NativeOmegaV4_OSPBridge
public import TwinPrimes.Research.Batch22ThreeStagePhaseVarianceAndExtensionGuard
public import Goldbach.Research.PairedContinuation.ExactFlickerInfinitePnPlusOneClosure
public import Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
public import Goldbach.Research.PairedContinuation.EisensteinComplexOMCPvenGuardAndConeBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.TwinMonotonePlogCausalVoidAndComplexOMCBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Operations.OvercomingSelbergParity (ParityBypassCertificate ParityBypassMechanism osp06_winners_pos_of_parity_bypass)
open ExactFlickerTheorem.Operations.OMC.NativeOmegaV4_OSPBridge (rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd rotor_p2_and_sqa_eq_neg_one_real_vs_depth4)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor (bigOmega5UP omegaQuarterTurnRotor)
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt gaussNormSq gaussNormSq_mul)
open ExactFlickerTheorem.TwinPrimes.Research.Batch22ThreeStagePhaseVarianceAndExtensionGuard (phaseScaledVar)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge (ProjRat projNorm_mod_ne_zero_of_mod4_eq_three)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge (toGauss normSq2D inQ1 IsGaussPrime2D exists_isGaussLPF2D gaussMul2D)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.EisensteinComplexOMCPvenGuardAndConeBridge (eisenNormSqZ2D eisenNormSq2D toEisen2D eisen_realAxis_splits_of_mod3_eq_one)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
  (EisenInt eisenConj eisenNormSq eisenNormSq_nonneg eisenNormSq_pos_iff eisenNormSq_eq_zero_iff eisenNormSq_mul eisen_mul_re eisen_mul_om eisen_one_re eisen_one_om)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge (eisenInPrimaryS6 eisenPrimaryDecompose eisenPrimaryPart eisenPrimaryUnit)

/-!
# `15-M2` — Twin Primes Monotone `Plog` (`S_mono`/`M_mono`), Zone-1 Causal Void & 2D `R5 ↔ R7` `Ω`-Even Exclusion
Pure discrete `ℕ / ℤ` (`LAW-4` & `LAW-5` clean: zero continuous imports, zero Classical).
-/

-- Section 1: Monotone `Plog` Functionals `sMono`/`mMono` & Domination over `phaseScaledVar`

def sMono (p : ℕ) (x : Fin p → ℤ) (L : ℤ) : ℤ := (∑ j : Fin p, min (x j) (L + 1)) - (p : ℤ) * L
def mMono (p : ℕ) [NeZero p] (x : Fin p → ℤ) (L : ℤ) : ℤ := (Finset.univ.image x).min' (Finset.image_nonempty.mpr Finset.univ_nonempty) - L

/-- **Theorem 1a (`sMono` Coordinatewise Monotonicity — Zero Reversals under Twin Additions):** -/
theorem sMono_monotone {p : ℕ} {x y : Fin p → ℤ} {L : ℤ} (hxy : ∀ j : Fin p, x j ≤ y j) : sMono p x L ≤ sMono p y L := by
  unfold sMono; linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ => min_le_min_right (L + 1) (hxy j)]

/-- **Theorem 1b (`mMono` Coordinatewise Monotonicity — Zero Reversals under Twin Additions):** -/
theorem mMono_monotone {p : ℕ} [NeZero p] {x y : Fin p → ℤ} {L : ℤ} (hxy : ∀ j : Fin p, x j ≤ y j) : mMono p x L ≤ mMono p y L := by
  unfold mMono
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image y) (Finset.image_nonempty.mpr Finset.univ_nonempty))
  linarith [Finset.min'_le (Finset.univ.image x) (x j₀) (Finset.mem_image_of_mem x (Finset.mem_univ j₀)), hxy j₀, hj₀]

private lemma finset_cauchy_schwarz_int {α : Type*} [DecidableEq α] (T : Finset α) (f : α → ℤ) :
    (∑ i ∈ T, f i) ^ 2 ≤ (T.card : ℤ) * ∑ i ∈ T, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ T, ∑ k ∈ T, (f i - f k) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner : ∀ i : α, ∑ k ∈ T, (f i - f k) ^ 2 = (T.card : ℤ) * (f i) ^ 2 - (2 * (∑ k ∈ T, f k)) * f i + ∑ k ∈ T, (f k) ^ 2 := fun i => by
    have h1 : ∀ k, (f i - f k) ^ 2 = (f i) ^ 2 - (2 * f i) * f k + (f k) ^ 2 := fun k => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have houter : ∑ i ∈ T, ∑ k ∈ T, (f i - f k) ^ 2 = 2 * ((T.card : ℤ) * (∑ i ∈ T, (f i) ^ 2) - (∑ i ∈ T, f i) ^ 2) := by
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  linarith

private lemma phaseScaledVar_erase_identity (p : ℕ) (x : Fin p → ℤ) (j₀ : Fin p) :
    let S := ∑ j : Fin p, x j
    (p : ℤ) * (((p : ℤ) - 1) * (∑ j ∈ Finset.univ.erase j₀, (x j) ^ 2) - (S - x j₀) ^ 2) + (S - (p : ℤ) * x j₀) ^ 2 = ((p : ℤ) - 1) * phaseScaledVar p x := by
  dsimp only [phaseScaledVar]
  rw [show ∑ j ∈ Finset.univ.erase j₀, (x j) ^ 2 = (∑ j : Fin p, (x j) ^ 2) - (x j₀) ^ 2 by linarith [Finset.add_sum_erase Finset.univ (fun j => (x j) ^ 2) (Finset.mem_univ j₀)]]; ring

/-- **Theorem 2 (`sMono` Strictly Dominates `phaseScaledVar` + `TP-GUARD-03` Witness `[5,5,5] → [15,5,5]`):** -/
theorem sMono_dominates_phaseScaledVar_and_counterexample :
    (∀ (p : ℕ) [NeZero p] (x : Fin p → ℤ) (L : ℤ), (∑ j : Fin p, x j) > (p : ℤ) * L →
      ((∑ j : Fin p, x j) - (p : ℤ) * L) ^ 2 > (p - 1 : ℤ) * phaseScaledVar p x →
      (∀ j : Fin p, L + 1 ≤ x j) ∧ sMono p x L = (p : ℤ) ∧ 1 ≤ mMono p x L) ∧
    (let x : Fin 3 → ℤ := ![5, 5, 5]; let y : Fin 3 → ℤ := ![15, 5, 5]
     (∀ j : Fin 3, x j ≤ y j) ∧ ((∑ j : Fin 3, x j) - (3 : ℤ) * 4) ^ 2 - (3 - 1 : ℤ) * phaseScaledVar 3 x = 9 ∧
     ((∑ j : Fin 3, y j) - (3 : ℤ) * 4) ^ 2 - (3 - 1 : ℤ) * phaseScaledVar 3 y = -231 ∧
     sMono 3 x 4 = 3 ∧ sMono 3 y 4 = 3 ∧ mMono 3 x 4 = 1 ∧ mMono 3 y 4 = 1) := by
  refine ⟨fun p _ x L hS_gt hvar => ?_, ?_⟩
  · have hp_pos : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
    have hall : ∀ j₀ : Fin p, L + 1 ≤ x j₀ := fun j₀ => by
      have hid := phaseScaledVar_erase_identity p x j₀
      have hcard : ((Finset.univ.erase j₀).card : ℤ) = (p : ℤ) - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]; exact Int.ofNat_sub (Nat.pos_of_ne_zero (NeZero.ne p))
      have hS_er : ∑ j ∈ Finset.univ.erase j₀, x j = (∑ j : Fin p, x j) - x j₀ := by linarith [Finset.add_sum_erase Finset.univ x (Finset.mem_univ j₀)]
      have hcs := finset_cauchy_schwarz_int (Finset.univ.erase j₀) x; rw [hcard, hS_er] at hcs
      have hsq_lt : ((∑ j : Fin p, x j) - (p : ℤ) * x j₀) ^ 2 < ((∑ j : Fin p, x j) - (p : ℤ) * L) ^ 2 := by nlinarith
      by_contra hnot; have hle : x j₀ ≤ L := by linarith
      have h1 : 0 < (∑ j : Fin p, x j) - (p : ℤ) * L := by linarith
      have h2 : (∑ j : Fin p, x j) - (p : ℤ) * L ≤ (∑ j : Fin p, x j) - (p : ℤ) * x j₀ := by nlinarith
      nlinarith
    refine ⟨hall, by unfold sMono; rw [Finset.sum_congr rfl fun j _ => min_eq_right (hall j), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring,
      by unfold mMono; linarith [Finset.le_min' (Finset.univ.image x) (Finset.image_nonempty.mpr Finset.univ_nonempty) (L + 1) fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hall j]⟩
  · dsimp only; let x0 : Fin 3 → ℤ := ![5, 5, 5]; let y0 : Fin 3 → ℤ := ![15, 5, 5]
    have hmx : mMono 3 x0 4 = 1 := by unfold mMono; rw [le_antisymm (Finset.min'_le (Finset.univ.image x0) 5 (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩)) (Finset.le_min' _ _ _ fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; fin_cases j <;> norm_num [x0])]; norm_num
    have hmy : mMono 3 y0 4 = 1 := by unfold mMono; rw [le_antisymm (Finset.min'_le (Finset.univ.image y0) 5 (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩)) (Finset.le_min' _ _ _ fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; fin_cases j <;> norm_num [y0])]; norm_num
    exact ⟨fun j => by fin_cases j <;> norm_num, by simp [phaseScaledVar, Fin.sum_univ_three], by simp [phaseScaledVar, Fin.sum_univ_three], by simp [sMono, Fin.sum_univ_three], by simp [sMono, Fin.sum_univ_three], hmx, hmy⟩

-- Section 2: Zone-1 Outer Causal Void & `R5 ↔ R7` Square-Immune Onset (`q^2 < n`)

private lemma prime_ge5_coprime_12 {q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) : Nat.Coprime q 12 := by
  have h2 : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by linarith)
  have h3 : Nat.Coprime q 3 := (Nat.coprime_primes hq Nat.prime_three).mpr (by linarith)
  simpa only [show 2 * (2 * 3) = 12 by norm_num] using Nat.coprime_mul_iff_right.mpr ⟨h2, Nat.coprime_mul_iff_right.mpr ⟨h2, h3⟩⟩

/-- **Theorem 3 (`Wall 2A` Zone-1 Outer Causal Void — Zero Multi-Period CRT Collisions for `12 q₁ q₂ > X`):** -/
theorem wall2a_zone1_outer_causal_void {q₁ q₂ X : ℕ}
    (hq₁ : Nat.Prime q₁) (hq₂ : Nat.Prime q₂) (hne : q₁ ≠ q₂)
    (h5₁ : 5 ≤ q₁) (h5₂ : 5 ≤ q₂) (hX : X < 12 * q₁ * q₂) :
    (∀ r r₁ r₂ m₁ m₂ : ℕ, 12 * m₁ + r ≤ X → 12 * m₂ + r ≤ X →
      (12 * m₁ + r₁) % q₁ = 0 → (12 * m₁ + r₂) % q₂ = 0 →
      (12 * m₂ + r₁) % q₁ = 0 → (12 * m₂ + r₂) % q₂ = 0 → m₁ = m₂) ∧
    (∀ r r₁ r₂ : ℕ, ((Finset.range (X + 1)).filter
        (fun m => 12 * m + r ≤ X ∧ (12 * m + r₁) % q₁ = 0 ∧ (12 * m + r₂) % q₂ = 0)).card ≤ 1) := by
  have hstep : ∀ r r₁ r₂ m₁ m₂ : ℕ, m₁ ≤ m₂ → 12 * m₂ + r ≤ X →
      (12 * m₁ + r₁) % q₁ = 0 → (12 * m₁ + r₂) % q₂ = 0 →
      (12 * m₂ + r₁) % q₁ = 0 → (12 * m₂ + r₂) % q₂ = 0 → m₁ = m₂ := fun r r₁ r₂ m₁ m₂ hle hm₂ h1a h1b h2a h2b => by
    have hd1 : q₁ ∣ 12 * (m₂ - m₁) := by have h := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h2a) (Nat.dvd_of_mod_eq_zero h1a); rwa [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib] at h
    have hd2 : q₂ ∣ 12 * (m₂ - m₁) := by have h := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h2b) (Nat.dvd_of_mod_eq_zero h1b); rwa [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib] at h
    have hprod : q₁ * q₂ ∣ m₂ - m₁ := ((Nat.coprime_primes hq₁ hq₂).mpr hne).mul_dvd_of_dvd_of_dvd
      ((prime_ge5_coprime_12 hq₁ h5₁).dvd_of_dvd_mul_left hd1) ((prime_ge5_coprime_12 hq₂ h5₂).dvd_of_dvd_mul_left hd2)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · exfalso; nlinarith [Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hprod, Nat.sub_le m₂ m₁]
  have huniq : ∀ r r₁ r₂ m₁ m₂ : ℕ, 12 * m₁ + r ≤ X → 12 * m₂ + r ≤ X →
      (12 * m₁ + r₁) % q₁ = 0 → (12 * m₁ + r₂) % q₂ = 0 →
      (12 * m₂ + r₁) % q₁ = 0 → (12 * m₂ + r₂) % q₂ = 0 → m₁ = m₂ := fun r r₁ r₂ m₁ m₂ hm₁ hm₂ h1a h1b h2a h2b =>
    (le_total m₁ m₂).elim (fun h => hstep r r₁ r₂ m₁ m₂ h hm₂ h1a h1b h2a h2b) (fun h => (hstep r r₁ r₂ m₂ m₁ h hm₁ h2a h2b h1a h1b).symm)
  refine ⟨huniq, fun r r₁ r₂ => Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ => ?_⟩
  obtain ⟨_, h1x, h1a, h1b⟩ := Finset.mem_filter.mp hm₁; obtain ⟨_, h2x, h2a, h2b⟩ := Finset.mem_filter.mp hm₂
  exact huniq r r₁ r₂ m₁ m₂ h1x h2x h1a h1b h2a h2b

private lemma mod_of_mod12_two (n : ℕ) : (n % 12) % 2 = n % 2 := by
  conv_rhs => rw [show n = n % 12 + (6 * (n / 12)) * 2 by linarith [Nat.div_add_mod n 12]]; rw [Nat.add_mul_mod_self_right]
private lemma mod_of_mod12_three (n : ℕ) : (n % 12) % 3 = n % 3 := by
  conv_rhs => rw [show n = n % 12 + (4 * (n / 12)) * 3 by linarith [Nat.div_add_mod n 12]]; rw [Nat.add_mul_mod_self_right]

/-- **Theorem 4 (`Wall 2A` `R5 ↔ R7` Square Immunity & Strict Onset `q^2 < n`):** -/
theorem wall2a_r5_r7_square_immune_onset_gt_qsq :
    (∀ q : ℕ, Nat.Prime q → 5 ≤ q → q ^ 2 % 12 = 1) ∧ (∀ k : ℕ, (k * k) % 12 ≠ 5 ∧ (k * k) % 12 ≠ 7) ∧
    (∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime n → (n % 12 = 5 ∨ n % 12 = 7) → 5 ≤ n.minFac ∧ n.minFac * n.minFac < n) := by
  have hsq12 : ∀ k : ℕ, (k * k) % 12 ≠ 5 ∧ (k * k) % 12 ≠ 7 := fun k => by
    have hlt := Nat.mod_lt k (by norm_num : 0 < 12); rw [Nat.mul_mod]; generalize k % 12 = r at hlt ⊢
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r'
    all_goals first | (exfalso; linarith) | exact ⟨by norm_num, by norm_num⟩
  have hqsq : ∀ q : ℕ, Nat.Prime q → 5 ≤ q → q ^ 2 % 12 = 1 := fun q hq h5 => by
    have hlt := Nat.mod_lt q (by norm_num : 0 < 12)
    have hm2 : (q % 12) % 2 ≠ 0 := by rw [mod_of_mod12_two]; intro h0; linarith [(Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.dvd_of_mod_eq_zero h0)]
    have hm3 : (q % 12) % 3 ≠ 0 := by rw [mod_of_mod12_three]; intro h0; linarith [(Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h0)]
    rw [sq, Nat.mul_mod]; generalize q % 12 = r at hlt hm2 hm3 ⊢
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r'
    all_goals first | (norm_num; done) | (exfalso; linarith) | (exfalso; apply hm2; norm_num; done) | (exfalso; apply hm3; norm_num)
  refine ⟨hqsq, hsq12, fun n hn2 hnp hrail => ?_⟩
  have hm_pr := Nat.minFac_prime (by linarith : n ≠ 1); have hm_dvd := Nat.minFac_dvd n
  have hnot2 : ¬ (2 ∣ n) := fun hd => by have h0 := Nat.mod_eq_zero_of_dvd hd; rw [← mod_of_mod12_two] at h0; rcases hrail with h | h <;> (rw [h] at h0; norm_num at h0)
  have hnot3 : ¬ (3 ∣ n) := fun hd => by have h0 := Nat.mod_eq_zero_of_dvd hd; rw [← mod_of_mod12_three] at h0; rcases hrail with h | h <;> (rw [h] at h0; norm_num at h0)
  have hge5 : 5 ≤ n.minFac := by
    rcases hm_eq : n.minFac with _ | _ | _ | _ | _ | k <;> [ (rw [hm_eq] at hm_pr; norm_num at hm_pr);
      (rw [hm_eq] at hm_pr; norm_num at hm_pr); (rw [hm_eq] at hm_dvd; exact absurd hm_dvd hnot2);
      (rw [hm_eq] at hm_dvd; exact absurd hm_dvd hnot3); (rw [hm_eq] at hm_pr; norm_num at hm_pr); linarith ]
  have hsq_le : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by linarith) hnp
  exact ⟨hge5, lt_of_le_of_ne hsq_le fun heq => hrail.elim (fun h5 => (hsq12 n.minFac).1 (by rw [heq, h5])) (fun h7 => (hsq12 n.minFac).2 (by rw [heq, h7]))⟩

-- Section 3: 2D `R5` (`ℤ[i]`) & `R7` (`ℤ[ω]`) Norm-Multiplicity Separation, OSP-06/Rotor & `R14-GUARD-TP3`
def gaussQ1Reps (n : ℕ) : Finset (ℕ × ℕ) := ((Finset.Icc 1 (Nat.sqrt n)) ×ˢ (Finset.Icc 0 (Nat.sqrt n))).filter (fun p => p.1 ^ 2 + p.2 ^ 2 = n)
def gaussPrimQ1Reps (n : ℕ) : Finset (ℕ × ℕ) := (gaussQ1Reps n).filter (fun p => Nat.Coprime p.1 p.2)
def eisenS6Reps (n : ℕ) : Finset (ℕ × ℕ) := ((Finset.Icc 1 (Nat.sqrt (2 * n))) ×ˢ (Finset.Icc 0 (Nat.sqrt (2 * n)))).filter (fun p => p.2 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 = n + p.1 * p.2)
def eisenPrimS6Reps (n : ℕ) : Finset (ℕ × ℕ) := (eisenS6Reps n).filter (fun p => Nat.Coprime p.1 p.2)

private lemma mem_gaussQ1Reps_iff {n x y : ℕ} : (x, y) ∈ gaussQ1Reps n ↔ 1 ≤ x ∧ x ^ 2 + y ^ 2 = n := by
  unfold gaussQ1Reps; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.zero_le, true_and]
  exact ⟨fun ⟨⟨⟨hx, _⟩, _⟩, h⟩ => ⟨hx, h⟩, fun ⟨hx, h⟩ => ⟨⟨⟨hx, Nat.le_sqrt.mpr (by nlinarith)⟩, Nat.le_sqrt.mpr (by nlinarith)⟩, h⟩⟩

private lemma mem_gaussPrimQ1Reps_iff {n x y : ℕ} : (x, y) ∈ gaussPrimQ1Reps n ↔ 1 ≤ x ∧ x ^ 2 + y ^ 2 = n ∧ Nat.Coprime x y := by
  unfold gaussPrimQ1Reps; rw [Finset.mem_filter, mem_gaussQ1Reps_iff, and_assoc]

private lemma mem_eisenS6Reps_iff {n x y : ℕ} : (x, y) ∈ eisenS6Reps n ↔ 1 ≤ x ∧ y < x ∧ x ^ 2 + y ^ 2 = n + x * y := by
  unfold eisenS6Reps; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.zero_le, true_and]
  refine ⟨fun ⟨⟨⟨hx, _⟩, _⟩, hlt, h⟩ => ⟨hx, hlt, h⟩, fun ⟨hx, hlt, h⟩ => ?_⟩
  have hsq : x * x ≤ 2 * n := by
    have hz : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (n : ℤ) + (x : ℤ) * (y : ℤ) := by exact_mod_cast h
    have h2 : (x : ℤ) * (x : ℤ) ≤ 2 * (n : ℤ) := by nlinarith [sq_nonneg ((x : ℤ) - 2 * (y : ℤ))]
    exact_mod_cast h2
  exact ⟨⟨⟨hx, Nat.le_sqrt.mpr hsq⟩, Nat.le_sqrt.mpr (by nlinarith)⟩, hlt, h⟩

private lemma mem_eisenPrimS6Reps_iff {n x y : ℕ} : (x, y) ∈ eisenPrimS6Reps n ↔ 1 ≤ x ∧ y < x ∧ x ^ 2 + y ^ 2 = n + x * y ∧ Nat.Coprime x y := by
  unfold eisenPrimS6Reps; rw [Finset.mem_filter, mem_eisenS6Reps_iff, and_assoc, and_assoc]

private lemma nat_eq_of_sq_eq {x y : ℕ} (h : x ^ 2 = y ^ 2) : x = y := by
  rcases lt_trichotomy x y with _ | heq | _ <;> [exact False.elim (by nlinarith); exact heq; exact False.elim (by nlinarith)]

private lemma sq_ne_prime {x p : ℕ} (hp : Nat.Prime p) : x ^ 2 ≠ p := fun h => by
  rcases hp.eq_one_or_self_of_dvd x ⟨x, by rw [← h, sq]⟩ with h1 | hxp
  · rw [h1] at h; exact hp.ne_one (by linarith)
  · rw [hxp] at h; nlinarith [hp.two_le]

private lemma gauss_inert_dvd_both {q x y : ℕ} (hq : Nat.Prime q) (hq4 : q % 4 = 3) (hd : q ∣ x ^ 2 + y ^ 2) : q ∣ x ∧ q ∣ y := by
  have hqx : q ∣ x := by
    by_cases hx0 : x = 0
    · rw [hx0]; exact dvd_zero q
    · by_contra hnd; apply projNorm_mod_ne_zero_of_mod4_eq_three q x (Nat.pos_of_ne_zero hx0) (y : ℤ) hq hq4 hnd
      unfold ProjRat.projNorm ProjRat.ofFrame; dsimp only; exact_mod_cast hd
  exact ⟨hqx, hq.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_trans hqx (dvd_pow_self x (by norm_num)))).mp hd)⟩

private lemma gaussPrimQ1Reps_empty_of_inert_dvd {n q : ℕ} (hq : Nat.Prime q) (hq4 : q % 4 = 3) (hd : q ∣ n) :
    gaussPrimQ1Reps n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hw => by
  obtain ⟨_, hsum, hcop⟩ := mem_gaussPrimQ1Reps_iff.mp hw; obtain ⟨h1, h2⟩ := gauss_inert_dvd_both hq hq4 (hsum.symm ▸ hd)
  exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)

private lemma gauss_split_prime_exists {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u < v ∧ u ^ 2 + v ^ 2 = p := by
  obtain ⟨π, _, hQ1, hpr, ⟨γ, hγ⟩, _⟩ := exists_isGaussLPF2D (by unfold normSq2D; simp; nlinarith [hp.two_le] : 2 ≤ normSq2D ((p : ℤ), 0))
  have hdvdN : normSq2D π ∣ p ^ 2 := by
    have hmul := congrArg gaussNormSq hγ; rw [gaussNormSq_mul] at hmul
    have h1 : (normSq2D π : ℤ) = gaussNormSq (toGauss π) := by unfold normSq2D gaussNormSq toGauss; push_cast; rw [sq_abs, sq_abs]; ring
    have h2 : gaussNormSq (toGauss ((p : ℤ), 0)) = ((p ^ 2 : ℕ) : ℤ) := by unfold gaussNormSq toGauss; dsimp only; push_cast; ring
    exact Int.natCast_dvd_natCast.mp ⟨gaussNormSq γ, by rw [← h2, hmul, ← h1]⟩
  rcases hpr with ⟨h10, _, _⟩ | ⟨h20, hm3, hpr1⟩ | ⟨h1ne, h2ne, hprN⟩
  · exfalso; linarith [hQ1.1]
  · exfalso; have hsq : π.1.natAbs ^ 2 ∣ p ^ 2 := by simpa [normSq2D, h20] using hdvdN
    rw [((Nat.dvd_prime hp).mp (hpr1.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ (by norm_num)) hsq))).resolve_left hpr1.ne_one] at hm3; linarith
  · have hEqp : normSq2D π = p := ((Nat.dvd_prime hp).mp (hprN.dvd_of_dvd_pow hdvdN)).resolve_left hprN.ne_one
    set a := π.1.natAbs; set b := π.2.natAbs
    have ha : 0 < a := Int.natAbs_pos.mpr h1ne; have hb : 0 < b := Int.natAbs_pos.mpr h2ne
    have hne_ab : a ≠ b := fun h => by
      have hp2 : p = 2 := (((Nat.dvd_prime hp).mp ⟨a ^ 2, by change a ^ 2 + b ^ 2 = p at hEqp; rw [← hEqp, h]; ring⟩).resolve_left (by norm_num)).symm
      rw [hp2] at hp4; norm_num at hp4
    exact (lt_or_gt_of_ne hne_ab).elim (fun h => ⟨a, b, ha, hb, h, hEqp⟩) (fun h => ⟨b, a, hb, ha, h, by rw [add_comm]; exact hEqp⟩)

private lemma gauss_prime_reps_exact_two {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    (gaussQ1Reps p).card = 2 ∧ (gaussPrimQ1Reps p).card = 2 := by
  obtain ⟨u, v, hu, hv, huv, hsum⟩ := gauss_split_prime_exists hp hp4
  have hpZne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hEq : gaussQ1Reps p = {(u, v), (v, u)} := by
    ext ⟨a, b⟩; rw [mem_gaussQ1Reps_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    refine ⟨fun ⟨ha1, hab⟩ => ?_, fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1 ▸ hu, by rw [h1, h2, hsum]⟩) (fun ⟨h1, h2⟩ => ⟨h1 ▸ hv, by rw [h1, h2, add_comm, hsum]⟩)⟩
    have hb_pos : 0 < b := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hab; simp at hab; exact sq_ne_prime hp hab
    have h1Z : (u : ℤ) ^ 2 + (v : ℤ) ^ 2 = p := by exact_mod_cast hsum
    have h2Z : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
    have hprod : ((u : ℤ) * b - v * a) * ((u : ℤ) * b + v * a) = (p : ℤ) * ((u : ℤ) ^ 2 - (a : ℤ) ^ 2) := by linear_combination (u : ℤ) ^ 2 * h2Z - (a : ℤ) ^ 2 * h1Z
    have hcs1 : ((u : ℤ) * b - v * a) ^ 2 + ((u : ℤ) * a + v * b) ^ 2 = (p : ℤ) ^ 2 := by linear_combination ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * h1Z + (p : ℤ) * h2Z
    have hcs2 : ((u : ℤ) * b + v * a) ^ 2 + ((u : ℤ) * a - v * b) ^ 2 = (p : ℤ) ^ 2 := by linear_combination ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * h1Z + (p : ℤ) * h2Z
    have hp2_pos : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos (Int.natCast_pos.mpr hp.pos)
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ⟨_, hprod⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hpos_t : (0 : ℤ) < ((u : ℤ) * a + v * b) ^ 2 := sq_pos_of_pos (add_pos (mul_pos (Int.natCast_pos.mpr hu) (Int.natCast_pos.mpr ha1)) (mul_pos (Int.natCast_pos.mpr hv) (Int.natCast_pos.mpr hb_pos)))
      have hk2_lt : k ^ 2 < 1 := by by_contra hge; have hmul := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ k ^ 2 by linarith) hp2_pos.le; rw [mul_one] at hmul; rw [hk] at hcs1; linarith [show ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 by ring]
      have hk0 : k = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      have hdiff0 : (u : ℤ) * b - v * a = 0 := by rw [hk, hk0, mul_zero]
      have ha2 : (a : ℤ) ^ 2 = (u : ℤ) ^ 2 := mul_left_cancel₀ hpZne (by linear_combination -((a : ℤ) ^ 2) * h1Z + (u : ℤ) ^ 2 * h2Z - ((u : ℤ) * b + v * a) * hdiff0)
      have hae : a = u := nat_eq_of_sq_eq (by exact_mod_cast ha2)
      exact Or.inl ⟨hae, nat_eq_of_sq_eq (by rw [hae] at hab; linarith)⟩
    · have hk_pos : 1 ≤ k := Int.add_one_le_of_lt (pos_of_mul_pos_right (hk ▸ add_pos (mul_pos (Int.natCast_pos.mpr hu) (Int.natCast_pos.mpr hb_pos)) (mul_pos (Int.natCast_pos.mpr hv) (Int.natCast_pos.mpr ha1))) (Int.natCast_nonneg p))
      have hk1 : k = 1 := by
        by_contra hne; have hk2 : 2 ≤ k := lt_of_le_of_ne hk_pos (Ne.symm hne)
        have hmul := mul_le_mul_of_nonneg_left (show (4 : ℤ) ≤ k ^ 2 by nlinarith) hp2_pos.le
        rw [hk] at hcs2; linarith [sq_nonneg ((u : ℤ) * a - v * b), show ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 by ring]
      have hdiff0 : (u : ℤ) * a - v * b = 0 := by rw [hk, hk1, mul_one] at hcs2; exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
      have hb2 : (b : ℤ) ^ 2 = (u : ℤ) ^ 2 := mul_left_cancel₀ hpZne (by linear_combination -((b : ℤ) ^ 2) * h1Z + (u : ℤ) ^ 2 * h2Z - ((u : ℤ) * a + v * b) * hdiff0)
      have hbe : b = u := nat_eq_of_sq_eq (by exact_mod_cast hb2)
      exact Or.inr ⟨nat_eq_of_sq_eq (by rw [hbe] at hab; linarith), hbe⟩
  have hcop : Nat.Coprime u v := by
    have hg2 : (Nat.gcd u v) ^ 2 ∣ p := by rw [← hsum]; exact dvd_add (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left u v) 2) (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right u v) 2)
    rcases hp.eq_one_or_self_of_dvd (Nat.gcd u v) (dvd_trans (dvd_pow_self _ (by norm_num)) hg2) with h1 | hgp
    · exact h1
    · exfalso; rw [hgp] at hg2; nlinarith [Nat.le_of_dvd hp.pos hg2, hp.two_le]
  have hEqP : gaussPrimQ1Reps p = {(u, v), (v, u)} := by
    ext ⟨x, y⟩; rw [mem_gaussPrimQ1Reps_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2, _⟩ => by have hm := mem_gaussQ1Reps_iff.mpr ⟨h1, h2⟩; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm,
      fun hx => hx.elim (fun h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨hu, hsum, hcop⟩) (fun h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨hv, by rw [add_comm]; exact hsum, hcop.symm⟩)⟩
  rw [hEq, hEqP, Finset.card_pair (fun h => by linarith [congrArg Prod.fst h])]; exact ⟨rfl, rfl⟩

private lemma gauss_semiprime_ge4 {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (h14 : p₁ % 4 = 1) (h24 : p₂ % 4 = 1) (hne : p₁ ≠ p₂) : 4 ≤ (gaussQ1Reps (p₁ * p₂)).card := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hs₁⟩ := gauss_split_prime_exists hp₁ h14
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hs₂⟩ := gauss_split_prime_exists hp₂ h24
  set m2 := gaussMul2D ((a₁ : ℤ), (b₁ : ℤ)) ((a₂ : ℤ), -(b₂ : ℤ))
  set u₁ := b₁ * b₂ - a₁ * a₂; set v₁ := a₁ * b₂ + b₁ * a₂; set u₂ := a₁ * a₂ + b₁ * b₂; set v₂ := m2.2.natAbs
  have hlt_ab : a₁ * a₂ < b₁ * b₂ := Nat.mul_lt_mul'' hab₁ hab₂
  have hsum1 : u₁ ^ 2 + v₁ ^ 2 = p₁ * p₂ := by unfold u₁ v₁; zify [le_of_lt hlt_ab]; rw [← hs₁, ← hs₂]; push_cast; ring
  have hsum2 : u₂ ^ 2 + v₂ ^ 2 = p₁ * p₂ := by unfold u₂ v₂; zify; rw [sq_abs]; unfold m2 gaussMul2D; dsimp only; rw [← hs₁, ← hs₂]; push_cast; ring
  have hv₂_pos : 0 < v₂ := Int.natAbs_pos.mpr fun h0 => by
    unfold m2 gaussMul2D at h0; dsimp only at h0; have heq0 : (a₁ : ℤ) * b₂ - b₁ * a₂ = 0 := by linarith
    have hmulZ : (a₁ : ℤ) ^ 2 * (p₂ : ℤ) = (a₂ : ℤ) ^ 2 * (p₁ : ℤ) := by
      rw [show (p₁ : ℤ) = (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 by exact_mod_cast hs₁.symm, show (p₂ : ℤ) = (a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 by exact_mod_cast hs₂.symm]
      linear_combination ((a₁ : ℤ) * b₂ + b₁ * a₂) * heq0
    have hmul : a₁ ^ 2 * p₂ = a₂ ^ 2 * p₁ := by exact_mod_cast hmulZ
    have hd2 : p₁ ∣ a₁ ^ 2 := ((Nat.coprime_primes hp₁ hp₂).mpr hne).dvd_of_dvd_mul_right ⟨a₂ ^ 2, by linarith⟩
    nlinarith [Nat.le_of_dvd ha₁ (hp₁.dvd_of_dvd_pow hd2)]
  have hodd : (p₁ * p₂) % 2 = 1 := by
    have h1 : p₁ % 2 = 1 := by rw [show p₁ = 1 + (2 * (p₁ / 4)) * 2 by linarith [Nat.div_add_mod p₁ 4], Nat.add_mul_mod_self_right]
    have h2 : p₂ % 2 = 1 := by rw [show p₂ = 1 + (2 * (p₂ / 4)) * 2 by linarith [Nat.div_add_mod p₂ 4], Nat.add_mul_mod_self_right]
    rw [Nat.mul_mod, h1, h2]
  have hne_eq : ∀ x y : ℕ, x ^ 2 + y ^ 2 = p₁ * p₂ → x ≠ y := fun x y hxy heq => by
    subst heq; have : (p₁ * p₂) % 2 = 0 := by rw [← hxy, show x ^ 2 + x ^ 2 = 2 * x ^ 2 by ring, Nat.mul_mod_right]
    linarith
  have hu₁_lt : u₁ < u₂ := by unfold u₁ u₂; nlinarith [Nat.sub_le (b₁ * b₂) (a₁ * a₂)]
  have hv₁_lt : v₁ < u₂ := by have h1 := Nat.mul_pos (Nat.sub_pos_of_lt hab₁) (Nat.sub_pos_of_lt hab₂); zify [le_of_lt hab₁, le_of_lt hab₂] at h1 ⊢; unfold v₁ u₂; push_cast; linarith
  let S4 : Finset (ℕ × ℕ) := {(u₁, v₁), (v₁, u₁), (u₂, v₂), (v₂, u₂)}
  have hsub : S4 ⊆ gaussQ1Reps (p₁ * p₂) := fun w hw => by
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact mem_gaussQ1Reps_iff.mpr ⟨Nat.sub_pos_of_lt hlt_ab, hsum1⟩
    · exact mem_gaussQ1Reps_iff.mpr ⟨by unfold v₁; nlinarith, by rw [add_comm]; exact hsum1⟩
    · exact mem_gaussQ1Reps_iff.mpr ⟨by unfold u₂; nlinarith, hsum2⟩
    · exact mem_gaussQ1Reps_iff.mpr ⟨hv₂_pos, by rw [add_comm]; exact hsum2⟩
  have hcard4 : S4.card = 4 := by
    rw [show S4 = insert (u₁, v₁) (insert (v₁, u₁) {(u₂, v₂), (v₂, u₂)}) from rfl,
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => hne_eq u₁ v₁ hsum1 h.1, fun h => by linarith [h.1], fun h => by linarith [h.2]⟩),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]; exact ⟨fun h => by linarith [h.1], fun h => by linarith [h.2]⟩),
      Finset.card_pair (fun h => hne_eq u₂ v₂ hsum2 (congrArg Prod.fst h))]
  exact hcard4 ▸ Finset.card_le_card hsub

private lemma eisen_inert_dvd_both {q x y : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hq3 : q % 3 = 2)
    (hd : (q : ℤ) ∣ (x : ℤ) ^ 2 - (x : ℤ) * (y : ℤ) + (y : ℤ) ^ 2) : q ∣ x ∧ q ∣ y := by
  have : Fact q.Prime := ⟨hq⟩
  have hqy : q ∣ y := by
    by_contra hnd; have hy0 : (y : ZMod q) ≠ 0 := fun h0 => hnd ((ZMod.natCast_eq_zero_iff y q).mp h0)
    have hq0 : ((x : ZMod q) ^ 2 - (x : ZMod q) * (y : ZMod q) + (y : ZMod q) ^ 2) = 0 := by have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd; push_cast at hz; exact hz
    set w : ZMod q := -(x : ZMod q) * (y : ZMod q)⁻¹
    have hw_poly : w ^ 2 + w + 1 = 0 := by
      have h1 : (y : ZMod q) * (y : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hy0
      calc w ^ 2 + w + 1 = ((x : ZMod q) ^ 2 - (x : ZMod q) * (y : ZMod q) + (y : ZMod q) ^ 2) * ((y : ZMod q)⁻¹) ^ 2 := by
            dsimp only [w]; linear_combination ((x : ZMod q) * (y : ZMod q)⁻¹) * h1 - ((y : ZMod q) * (y : ZMod q)⁻¹ + 1) * h1
        _ = 0 := by rw [hq0, zero_mul]
    have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw_poly
    have hw0 : w ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at hw3; exact zero_ne_one hw3
    have hw1 : w ≠ 1 := fun h1 => by rw [h1] at hw_poly; linarith [Nat.le_of_dvd (by norm_num : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 q).mp (show ((3 : ℕ) : ZMod q) = 0 by push_cast; linear_combination hw_poly))]
    have hflt : w ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hw0
    rw [show q - 1 = 3 * (q / 3) + 1 from Nat.sub_eq_of_eq_add (by linarith [Nat.div_add_mod q 3]), pow_add, pow_mul, hw3, one_pow, one_mul, pow_one] at hflt
    exact hw1 hflt
  have hqx2 : q ∣ x ^ 2 := Int.natCast_dvd_natCast.mp (by
    have h3 := dvd_sub hd (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hqy) ((y : ℤ) - (x : ℤ)))
    rw [show (x : ℤ) ^ 2 - (x : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 - (y : ℤ) * ((y : ℤ) - (x : ℤ)) = (x : ℤ) ^ 2 by ring] at h3; exact_mod_cast h3)
  exact ⟨hq.dvd_of_dvd_pow hqx2, hqy⟩

private lemma eisenPrimS6Reps_empty_of_inert_dvd {n q : ℕ} (hq : Nat.Prime q) (hq5 : 5 ≤ q) (hq3 : q % 3 = 2) (hd : q ∣ n) :
    eisenPrimS6Reps n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hw => by
  obtain ⟨_, _, hsum, hcop⟩ := mem_eisenPrimS6Reps_iff.mp hw
  obtain ⟨h1, h2⟩ := eisen_inert_dvd_both hq hq5 hq3 (by rw [show (x : ℤ) ^ 2 - (x : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 = (n : ℤ) by zify at hsum; linarith]; exact Int.natCast_dvd_natCast.mpr hd)
  exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)

private lemma eisenUnit_eq_one_of_S6 {α β u : EisenInt} (hα : eisenInPrimaryS6 α) (hβ : eisenInPrimaryS6 β)
    (hu : eisenNormSq u = 1) (heq : α = u * β) : u = 1 := by
  have h4 : (2 * u.re - u.om) ^ 2 + 3 * u.om ^ 2 = 4 := by unfold eisenNormSq at hu; linarith
  have hom_cases : u.om = -1 ∨ u.om = 0 ∨ u.om = 1 := by
    have hle : -1 ≤ u.om ∧ u.om ≤ 1 := ⟨by nlinarith [sq_nonneg (2 * u.re - u.om)], by nlinarith [sq_nonneg (2 * u.re - u.om)]⟩
    rcases eq_or_lt_of_le hle.1 with h | h; · exact Or.inl h.symm
    rcases eq_or_lt_of_le (Int.add_one_le_of_lt h) with h0 | h1; · exact Or.inr (Or.inl (by linarith))
    exact Or.inr (Or.inr (by linarith [Int.add_one_le_of_lt h1]))
  have hu_cases : u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨-1, -1⟩ := by
    rcases hom_cases with h | h | h <;> rw [h] at h4
    · exact (mul_self_eq_one_iff.mp (by linarith : (2 * u.re + 1) * (2 * u.re + 1) = 1)).elim
        (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> [linarith; exact h])))))) (fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext <;> [linarith; exact h]))))))
    · exact (mul_self_eq_one_iff.mp (by linarith : u.re * u.re = 1)).elim (fun _ => Or.inl (by ext <;> assumption)) (fun _ => Or.inr (Or.inl (by ext <;> assumption)))
    · exact (mul_self_eq_one_iff.mp (by linarith : (2 * u.re - 1) * (2 * u.re - 1) = 1)).elim
        (fun _ => Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> [linarith; exact h]))))) (fun _ => Or.inr (Or.inr (Or.inl (by ext <;> [linarith; exact h]))))
  rcases hu_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals exfalso; have hre := congrArg EisenInt.re heq; have hom := congrArg EisenInt.om heq; simp only [eisen_mul_re, eisen_mul_om] at hre hom; linarith [hα.1, hα.2, hβ.1, hβ.2]
private lemma eisen_mul_left_cancel {a b c : EisenInt} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hns : eisenNormSq a * eisenNormSq (b - c) = 0 := by rw [← eisenNormSq_mul, mul_sub, h, sub_self]; simp [eisenNormSq]
  exact sub_eq_zero.mp ((eisenNormSq_eq_zero_iff _).mp ((mul_eq_zero.mp hns).resolve_left ((eisenNormSq_pos_iff a).mpr ha).ne'))
private lemma eisen_conj_mul (z w : EisenInt) : eisenConj (z * w) = eisenConj z * eisenConj w := by ext <;> (simp [eisenConj]; ring)
private lemma eisen_mul_conj (z : EisenInt) : z * eisenConj z = ⟨eisenNormSq z, 0⟩ := by ext <;> (simp [eisenConj, eisenNormSq]; ring)
private lemma eisen_normSq_conj (z : EisenInt) : eisenNormSq (eisenConj z) = eisenNormSq z := by unfold eisenNormSq eisenConj; dsimp only; ring
private lemma eisen_conj_conj (z : EisenInt) : eisenConj (eisenConj z) = z := by ext <;> simp [eisenConj]
private lemma eisen_toNat_S6 {z : EisenInt} (hz : eisenInPrimaryS6 z) : (z.re.toNat : ℤ) = z.re ∧ (z.om.toNat : ℤ) = z.om ∧ z.om.toNat < z.re.toNat := by
  have hr : (z.re.toNat : ℤ) = z.re := Int.toNat_of_nonneg (by linarith [hz.1, hz.2]); have ho : (z.om.toNat : ℤ) = z.om := Int.toNat_of_nonneg hz.2
  exact ⟨hr, ho, Int.ofNat_lt.mp (by rw [hr, ho]; exact hz.1)⟩

private lemma eisen_eq_of_dvd_om_conj {p : ℕ} (hp : Nat.Prime p) {α β : EisenInt}
    (hα : eisenInPrimaryS6 α) (hβ : eisenInPrimaryS6 β) (hnα : eisenNormSq α = p) (hnβ : eisenNormSq β = p)
    (hd : (p : ℤ) ∣ (α * eisenConj β).om) : α = β := by
  set γ := α * eisenConj β; have hnc : eisenNormSq (eisenConj β) = p := by rw [eisen_normSq_conj, hnβ]
  have hnγ : eisenNormSq γ = (p : ℤ) ^ 2 := by rw [eisenNormSq_mul, hnα, hnc]; ring
  have hdre : (p : ℤ) ∣ γ.re := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (by
    rw [show γ.re ^ 2 = (p : ℤ) ^ 2 + γ.om * (γ.re - γ.om) by unfold eisenNormSq at hnγ; linarith]
    exact dvd_add (dvd_pow_self _ (by norm_num)) (dvd_mul_of_dvd_left hd _))
  rcases hdre with ⟨r, hr⟩; rcases hd with ⟨s, hs⟩; set u : EisenInt := ⟨r, s⟩
  have hγ_eq : γ = ⟨(p : ℤ), 0⟩ * u := by ext <;> simp [u, hr, hs]
  have hβ_eq : α * eisenConj β = (u * β) * eisenConj β := by change γ = _; rw [hγ_eq, ← hnβ, ← eisen_mul_conj]; ring
  have hα_eq : α = u * β := eisen_mul_left_cancel ((eisenNormSq_pos_iff (eisenConj β)).mp (by rw [hnc]; exact_mod_cast hp.pos)) (by rw [mul_comm, hβ_eq, mul_comm])
  have hu1 : eisenNormSq u = 1 := mul_right_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by have := congrArg eisenNormSq hα_eq; rw [eisenNormSq_mul, hnα, hnβ] at this; linarith)
  rw [hα_eq, eisenUnit_eq_one_of_S6 hα hβ hu1 hα_eq, one_mul]

private lemma eisen_prime_reps_exact_two {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 3 = 1) :
    (eisenS6Reps p).card = 2 ∧ (eisenPrimS6Reps p).card = 2 := by
  obtain ⟨π, _, hS6, hns, _, _, _, _⟩ := eisen_realAxis_splits_of_mod3_eq_one hp hp3
  set u := π.1.toNat; set v := π.2.toNat
  obtain ⟨huZ, hvZ, hvu⟩ : (u : ℤ) = π.1 ∧ (v : ℤ) = π.2 ∧ v < u := eisen_toNat_S6 (z := toEisen2D π) ⟨hS6.1, hS6.2⟩
  have hsumZ : (u : ℤ) ^ 2 - (u : ℤ) * (v : ℤ) + (v : ℤ) ^ 2 = p := by
    have hc : (eisenNormSq2D π : ℤ) = eisenNormSqZ2D π := Int.toNat_of_nonneg (eisenNormSq_nonneg (toEisen2D π))
    unfold eisenNormSqZ2D at hc; rw [hns] at hc; rw [huZ, hvZ]; linarith
  have hsum : u ^ 2 + v ^ 2 = p + u * v := by zify; linarith
  have hne_conj : v ≠ u - v := fun heq => by
    have hu2v : u = 2 * v := by linarith [Nat.sub_add_cancel (le_of_lt hvu)]
    have hp3' : p = 3 := (((Nat.dvd_prime hp).mp ⟨v ^ 2, by exact_mod_cast (show (p : ℤ) = 3 * (v : ℤ) ^ 2 by rw [← hsumZ, hu2v]; push_cast; ring)⟩).resolve_left (by norm_num)).symm
    rw [hp3'] at hp3; norm_num at hp3
  have hv_pos : 0 < v := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hsum; simp at hsum; exact sq_ne_prime hp hsum
  have hEq : eisenS6Reps p = {(u, v), (u, u - v)} := by
    ext ⟨a, b⟩; rw [mem_eisenS6Reps_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    refine ⟨fun ⟨_, hba, hab⟩ => ?_, fun h => h.elim (fun ⟨h1, h2⟩ => ⟨by linarith, by rw [h1, h2]; exact hvu, by rw [h1, h2, hsum]⟩)
      (fun ⟨h1, h2⟩ => ⟨by linarith, by rw [h1, h2]; exact Nat.sub_lt (by linarith) hv_pos, by rw [h1, h2]; zify [le_of_lt hvu]; linarith⟩)⟩
    have habZ : (a : ℤ) ^ 2 - (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 = p := by zify at hab; linarith
    have hprod : ((b : ℤ) * u - a * v) * ((b : ℤ) * u - a * ((u : ℤ) - v)) = (p : ℤ) * ((u : ℤ) ^ 2 - (a : ℤ) ^ 2) := by linear_combination (u : ℤ) ^ 2 * habZ - (a : ℤ) ^ 2 * hsumZ
    have hαS : eisenInPrimaryS6 ⟨(a : ℤ), (b : ℤ)⟩ := ⟨Int.ofNat_lt.mpr hba, Int.natCast_nonneg b⟩
    have hβ1S : eisenInPrimaryS6 ⟨(u : ℤ), (v : ℤ)⟩ := ⟨Int.ofNat_lt.mpr hvu, Int.natCast_nonneg v⟩
    have hβ2S : eisenInPrimaryS6 ⟨(u : ℤ), ((u - v : ℕ) : ℤ)⟩ := ⟨Int.ofNat_lt.mpr (Nat.sub_lt (by linarith) hv_pos), Int.natCast_nonneg _⟩
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd ⟨_, hprod⟩ with hd1 | hd2
    · have heq := eisen_eq_of_dvd_om_conj hp hαS hβ1S (by unfold eisenNormSq; linarith) (by unfold eisenNormSq; linarith)
        (by rw [show ((⟨(a : ℤ), (b : ℤ)⟩ : EisenInt) * eisenConj ⟨(u : ℤ), (v : ℤ)⟩).om = (b : ℤ) * u - a * v by simp [eisenConj]; ring]; exact hd1)
      exact Or.inl ⟨Int.ofNat.inj (congrArg EisenInt.re heq), Int.ofNat.inj (congrArg EisenInt.om heq)⟩
    · have heq := eisen_eq_of_dvd_om_conj hp hαS hβ2S (by unfold eisenNormSq; linarith)
        (by unfold eisenNormSq; dsimp only; rw [Int.ofNat_sub (le_of_lt hvu)]; linarith)
        (by rw [show ((⟨(a : ℤ), (b : ℤ)⟩ : EisenInt) * eisenConj ⟨(u : ℤ), ((u - v : ℕ) : ℤ)⟩).om = (b : ℤ) * u - a * ((u : ℤ) - v) by simp [eisenConj]; rw [Int.ofNat_sub (le_of_lt hvu)]; ring]; exact hd2)
      exact Or.inr ⟨Int.ofNat.inj (congrArg EisenInt.re heq), Int.ofNat.inj (congrArg EisenInt.om heq)⟩
  have hcop : Nat.Coprime u v := by
    set g := Nat.gcd u v
    have hgu : (g : ℤ) ∣ u := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left u v); have hgv : (g : ℤ) ∣ v := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right u v)
    have hg2N : g ^ 2 ∣ p := Int.natCast_dvd_natCast.mp (by rw [Int.natCast_pow, ← hsumZ]; exact dvd_add (dvd_sub (pow_dvd_pow_of_dvd hgu 2) (by rw [sq]; exact mul_dvd_mul hgu hgv)) (pow_dvd_pow_of_dvd hgv 2))
    rcases hp.eq_one_or_self_of_dvd g (dvd_trans (dvd_pow_self g (by norm_num)) hg2N) with h1 | hgp
    · exact h1
    · exfalso; rw [hgp] at hg2N; nlinarith [Nat.le_of_dvd hp.pos hg2N, hp.two_le]
  have hcop2 : Nat.Coprime u (u - v) := Nat.coprime_of_dvd' fun d _ hd1 hd2 => hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 ((Nat.dvd_add_right hd2).mp ((Nat.sub_add_cancel (le_of_lt hvu)).symm ▸ hd1))
  have hEqP : eisenPrimS6Reps p = {(u, v), (u, u - v)} := by
    ext ⟨x, y⟩; rw [mem_eisenPrimS6Reps_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h1, h2, h3, _⟩ => by have hm := mem_eisenS6Reps_iff.mpr ⟨h1, h2, h3⟩; rw [hEq, Finset.mem_insert, Finset.mem_singleton] at hm; exact hm,
      fun hx => hx.elim (fun h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨by linarith, hvu, hsum, hcop⟩)
        (fun h => by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨by linarith, Nat.sub_lt (by linarith) hv_pos, by zify [le_of_lt hvu]; linarith, hcop2⟩)⟩
  rw [hEq, hEqP, Finset.card_pair (fun h => hne_conj (congrArg Prod.snd h))]; exact ⟨rfl, rfl⟩

private lemma eisen_not_self_conj {p : ℕ} {z : EisenInt} (hp : Nat.Prime p) (hp3 : p % 3 = 1)
    (hzS : eisenInPrimaryS6 z) (hzN : eisenNormSq z = p) (u : EisenInt) (hu : eisenNormSq u = 1) : z ≠ u * eisenConj z := fun heq => by
  set ε : EisenInt := ⟨1, 1⟩
  have hzcS : eisenInPrimaryS6 (ε * eisenConj z) := by
    have hom_pos : 0 < z.om := by
      by_contra h0; have hz0 : z.om = 0 := le_antisymm (le_of_not_gt h0) hzS.2
      exact sq_ne_prime hp (by zify; rw [sq_abs, ← hzN]; unfold eisenNormSq; rw [hz0]; ring : z.re.natAbs ^ 2 = p)
    exact ⟨by simp [ε, eisenConj]; linarith [hzS.1], by simp [ε, eisenConj]; linarith [hzS.1]⟩
  have hrew : z = (u * eisenConj ε) * (ε * eisenConj z) := by
    calc z = u * ((eisenConj ε * ε) * eisenConj z) := by rw [show eisenConj ε * ε = 1 by ext <;> simp [ε, eisenConj], one_mul]; exact heq
      _ = (u * eisenConj ε) * (ε * eisenConj z) := by ring
  have hnu : eisenNormSq (u * eisenConj ε) = 1 := by rw [eisenNormSq_mul, hu, eisen_normSq_conj]; simp [ε, eisenNormSq]
  rw [eisenUnit_eq_one_of_S6 hzS hzcS hnu hrew, one_mul] at hrew
  have hom_eq := congrArg EisenInt.om hrew; simp [ε, eisenConj] at hom_eq
  have hp3' : p = 3 := (((Nat.dvd_prime hp).mp (Int.natCast_dvd_natCast.mp ⟨z.om ^ 2, by rw [← hzN]; unfold eisenNormSq; rw [show z.re = 2 * z.om by linarith]; ring⟩)).resolve_left (by norm_num)).symm
  rw [hp3'] at hp3; norm_num at hp3

private lemma eisen_semiprime_ge4 {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (h13 : p₁ % 3 = 1) (h23 : p₂ % 3 = 1) (hne : p₁ ≠ p₂) : 4 ≤ (eisenS6Reps (p₁ * p₂)).card := by
  obtain ⟨π₁, _, hS1, hn1, _, _, _, _⟩ := eisen_realAxis_splits_of_mod3_eq_one hp₁ h13
  obtain ⟨π₂, _, hS2, hn2, _, _, _, _⟩ := eisen_realAxis_splits_of_mod3_eq_one hp₂ h23
  set α₁ := toEisen2D π₁; set α₂ := toEisen2D π₂; set ε : EisenInt := ⟨1, 1⟩; set α₂' := ε * eisenConj α₂
  have hε1 : eisenNormSq ε = 1 := by simp [ε, eisenNormSq]
  have hα₁N : eisenNormSq α₁ = p₁ := by rw [← Int.toNat_of_nonneg (eisenNormSq_nonneg α₁)]; exact congrArg Nat.cast hn1
  have hα₂N : eisenNormSq α₂ = p₂ := by rw [← Int.toNat_of_nonneg (eisenNormSq_nonneg α₂)]; exact congrArg Nat.cast hn2
  have hα₂'N : eisenNormSq α₂' = p₂ := by rw [eisenNormSq_mul, hε1, one_mul, eisen_normSq_conj, hα₂N]
  have hα₁_ne : α₁ ≠ 0 := (eisenNormSq_pos_iff α₁).mp (by rw [hα₁N]; exact_mod_cast hp₁.pos)
  have hα₂_ne : α₂ ≠ 0 := (eisenNormSq_pos_iff α₂).mp (by rw [hα₂N]; exact_mod_cast hp₂.pos)
  set u₁ := eisenPrimaryUnit (α₁ * α₂); set z₁ := eisenPrimaryPart (α₁ * α₂)
  set u₂ := eisenPrimaryUnit (α₁ * α₂'); set z₂ := eisenPrimaryPart (α₁ * α₂')
  have hd1 := eisenPrimaryDecompose ((eisenNormSq_pos_iff (α₁ * α₂)).mp (by rw [eisenNormSq_mul, hα₁N, hα₂N]; exact_mod_cast Nat.mul_pos hp₁.pos hp₂.pos))
  have hd2 := eisenPrimaryDecompose ((eisenNormSq_pos_iff (α₁ * α₂')).mp (by rw [eisenNormSq_mul, hα₁N, hα₂'N]; exact_mod_cast Nat.mul_pos hp₁.pos hp₂.pos))
  have hz₁N : eisenNormSq z₁ = (p₁ * p₂ : ℕ) := by have := congrArg eisenNormSq hd1.2.2; rw [eisenNormSq_mul, hd1.1, one_mul, eisenNormSq_mul, hα₁N, hα₂N] at this; push_cast; exact this
  have hz₂N : eisenNormSq z₂ = (p₁ * p₂ : ℕ) := by have := congrArg eisenNormSq hd2.2.2; rw [eisenNormSq_mul, hd2.1, one_mul, eisenNormSq_mul, hα₁N, hα₂'N] at this; push_cast; exact this
  have hpack : ∀ z : EisenInt, eisenInPrimaryS6 z → eisenNormSq z = (p₁ * p₂ : ℕ) →
      (z.re.toNat, z.om.toNat) ∈ eisenS6Reps (p₁ * p₂) ∧ (z.re.toNat, z.re.toNat - z.om.toNat) ∈ eisenS6Reps (p₁ * p₂) ∧
      (z.re.toNat, z.om.toNat) ≠ (z.re.toNat, z.re.toNat - z.om.toNat) := fun z hzS hzN => by
    obtain ⟨hr, ho, hlt⟩ := eisen_toNat_S6 hzS
    have hsum : z.re.toNat ^ 2 + z.om.toNat ^ 2 = p₁ * p₂ + z.re.toNat * z.om.toNat := by zify; rw [hr, ho]; unfold eisenNormSq at hzN; push_cast at hzN; linarith
    have ho_pos : 0 < z.om.toNat := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hsum; simp at hsum
      obtain ⟨k, hk⟩ := hp₁.dvd_of_dvd_pow (show p₁ ∣ z.re.toNat ^ 2 from ⟨p₂, hsum⟩)
      exact hne (((Nat.dvd_prime hp₂).mp ⟨k ^ 2, (Nat.mul_left_cancel hp₁.pos (by rw [← hsum, hk]; ring)).symm⟩).resolve_left hp₁.ne_one)
    have hne_c : z.om.toNat ≠ z.re.toNat - z.om.toNat := fun heq => by
      have h2 : z.re.toNat = 2 * z.om.toNat := by linarith [Nat.sub_add_cancel (le_of_lt hlt)]
      rcases Nat.prime_three.dvd_mul.mp (⟨z.om.toNat ^ 2, by zify; rw [h2] at hsum; linarith⟩ : 3 ∣ p₁ * p₂) with d1 | d2
      · rw [← ((Nat.dvd_prime hp₁).mp d1).resolve_left (by norm_num)] at h13; norm_num at h13
      · rw [← ((Nat.dvd_prime hp₂).mp d2).resolve_left (by norm_num)] at h23; norm_num at h23
    exact ⟨mem_eisenS6Reps_iff.mpr ⟨by linarith, hlt, hsum⟩, mem_eisenS6Reps_iff.mpr ⟨by linarith, Nat.sub_lt (by linarith) ho_pos, by zify [le_of_lt hlt] at hsum ⊢; linarith⟩, fun h => hne_c (congrArg Prod.snd h)⟩
  obtain ⟨hm1, hm1', hne1⟩ := hpack z₁ hd1.2.1 hz₁N; obtain ⟨hm2, hm2', hne2⟩ := hpack z₂ hd2.2.1 hz₂N
  have hunit_inv : ∀ u : EisenInt, eisenNormSq u = 1 → eisenConj u * u = 1 := fun u hu => by rw [mul_comm, eisen_mul_conj, hu]; rfl
  have hz_ne12 : z₁ ≠ z₂ := fun h => by
    have hmul : α₁ * α₂ = (u₁ * eisenConj u₂) * (α₁ * α₂') := by
      calc α₁ * α₂ = u₁ * ((eisenConj u₂ * u₂) * z₂) := by rw [hunit_inv _ hd2.1, one_mul, ← h, hd1.2.2]
        _ = _ := by rw [mul_assoc (eisenConj u₂), hd2.2.2]; ring
    have hnu : eisenNormSq (u₁ * eisenConj u₂ * ε) = 1 := by rw [eisenNormSq_mul, eisenNormSq_mul, hd1.1, eisen_normSq_conj, hd2.1, hε1]; norm_num
    have hc : α₂ = (u₁ * eisenConj u₂) * α₂' := eisen_mul_left_cancel hα₁_ne (by rw [hmul]; ring)
    exact eisen_not_self_conj hp₂ h23 ⟨hS2.1, hS2.2⟩ hα₂N _ hnu (hc.trans (by dsimp only [α₂']; ring))
  have hz_ne12c : z₁ ≠ ε * eisenConj z₂ := fun h => by
    have hz2 : z₂ = eisenConj u₂ * (α₁ * α₂') := by
      calc z₂ = (eisenConj u₂ * u₂) * z₂ := by rw [hunit_inv _ hd2.1, one_mul]
        _ = eisenConj u₂ * (α₁ * α₂') := by rw [mul_assoc, hd2.2.2]
    have hmul : α₁ * α₂ = (u₁ * ε * u₂ * eisenConj ε) * (eisenConj α₁ * α₂) := by
      calc α₁ * α₂ = u₁ * (ε * eisenConj z₂) := by rw [← h, hd1.2.2]
        _ = _ := by rw [hz2]; dsimp only [α₂']; rw [eisen_conj_mul, eisen_conj_mul, eisen_conj_mul, eisen_conj_conj u₂, eisen_conj_conj α₂]; ring
    have hnu : eisenNormSq (u₁ * ε * u₂ * eisenConj ε) = 1 := by rw [eisenNormSq_mul, eisenNormSq_mul, eisenNormSq_mul, hd1.1, hε1, hd2.1, eisen_normSq_conj, hε1]; norm_num
    exact eisen_not_self_conj hp₁ h13 ⟨hS1.1, hS1.2⟩ hα₁N _ hnu (eisen_mul_left_cancel hα₂_ne (by rw [mul_comm α₂ α₁, hmul]; ring))
  have htoNat_eq : ∀ {a b : EisenInt}, eisenInPrimaryS6 a → eisenInPrimaryS6 b → (a.re.toNat, a.om.toNat) = (b.re.toNat, b.om.toNat) → a = b := fun ha hb heq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq; obtain ⟨har, hao, _⟩ := eisen_toNat_S6 ha; obtain ⟨hbr, hbo, _⟩ := eisen_toNat_S6 hb; ext <;> [ (rw [← har, ← hbr, h1]); (rw [← hao, ← hbo, h2]) ]
  have htoNat_conj : ∀ {a b : EisenInt}, eisenInPrimaryS6 a → eisenInPrimaryS6 b → (a.re.toNat, a.om.toNat) = (b.re.toNat, b.re.toNat - b.om.toNat) → a = ε * eisenConj b := fun ha hb heq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq; obtain ⟨har, hao, _⟩ := eisen_toNat_S6 ha; obtain ⟨hbr, hbo, hblt⟩ := eisen_toNat_S6 hb
    ext <;> [ (simp only [ε, eisenConj, eisen_mul_re]; rw [← har, h1, hbr]; ring); (simp only [ε, eisenConj, eisen_mul_om]; rw [← hao, h2, Int.ofNat_sub (le_of_lt hblt), hbr, hbo]; ring) ]
  set w1 := (z₁.re.toNat, z₁.om.toNat); set w1' := (z₁.re.toNat, z₁.re.toNat - z₁.om.toNat); set w2 := (z₂.re.toNat, z₂.om.toNat); set w2' := (z₂.re.toNat, z₂.re.toNat - z₂.om.toNat)
  have h12 : w1 ≠ w2 := fun h => hz_ne12 (htoNat_eq hd1.2.1 hd2.2.1 h); have h12' : w1 ≠ w2' := fun h => hz_ne12c (htoNat_conj hd1.2.1 hd2.2.1 h)
  have h1'2 : w1' ≠ w2 := fun h => hz_ne12c (by
    have hEq := htoNat_conj hd2.2.1 hd1.2.1 h.symm
    calc z₁ = (ε * eisenConj ε) * eisenConj (eisenConj z₁) := by rw [show ε * eisenConj ε = 1 by ext <;> simp [ε, eisenConj], one_mul, eisen_conj_conj]
      _ = ε * eisenConj (ε * eisenConj z₁) := by rw [eisen_conj_mul]; ring
      _ = ε * eisenConj z₂ := by rw [← hEq])
  have h1'2' : w1' ≠ w2' := fun h => hz_ne12 (htoNat_eq hd1.2.1 hd2.2.1 (by obtain ⟨hf, hs⟩ := Prod.mk.inj h; exact Prod.ext hf (by linarith [Nat.sub_add_cancel (le_of_lt (eisen_toNat_S6 hd1.2.1).2.2), Nat.sub_add_cancel (le_of_lt (eisen_toNat_S6 hd2.2.1).2.2)])))
  let S4 : Finset (ℕ × ℕ) := {w1, w1', w2, w2'}
  have hsub : S4 ⊆ eisenS6Reps (p₁ * p₂) := fun w hw => by simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : S4.card = 4 := by rw [show S4 = insert w1 (insert w1' {w2, w2'}) from rfl, Finset.card_insert_of_notMem (by simp [hne1, h12, h12']), Finset.card_insert_of_notMem (by simp [h1'2, h1'2']), Finset.card_pair hne2]
  exact hcard4 ▸ Finset.card_le_card hsub

/-- **Theorem 5 (`Wall 2C` 2D `R5`/`R7` `Ω`-Even Norm-Multiplicity Exclusion, `OSP-06`/`NativeOmegaV4` & `R14-GUARD-TP3`):** -/
theorem wall2c_r5_r7_omega_even_norm_count_exclusion :
    (∀ p : ℕ, Nat.Prime p → p % 12 = 5 → (gaussQ1Reps p).card = 2 ∧ (gaussPrimQ1Reps p).card = 2) ∧
    (∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ → (p₁ * p₂) % 12 = 5 → (p₁ % 4 = 3 ∧ p₂ % 4 = 3 → (gaussQ1Reps (p₁ * p₂)).card = 0) ∧ (p₁ % 4 = 1 ∧ p₂ % 4 = 1 → 4 ≤ (gaussQ1Reps (p₁ * p₂)).card)) ∧
    (∀ p : ℕ, Nat.Prime p → p % 12 = 7 → (eisenS6Reps p).card = 2 ∧ (eisenPrimS6Reps p).card = 2) ∧
    (∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ → (p₁ * p₂) % 12 = 7 → (p₁ % 3 = 2 ∧ p₂ % 3 = 2 → (eisenS6Reps (p₁ * p₂)).card = 0) ∧ (p₁ % 3 = 1 ∧ p₂ % 3 = 1 → 4 ≤ (eisenS6Reps (p₁ * p₂)).card)) ∧
    (∀ p p₁ p₂ : ℕ, Nat.Prime p → Nat.Prime p₁ → Nat.Prime p₂ → (omegaQuarterTurnRotor (bigOmega5UP p)).re = 0 ∧ (omegaQuarterTurnRotor (bigOmega5UP (p₁ * p₂))).im = 0) ∧
    (∀ n : ℕ, (bigOmega5UP n % 2 = 0 → (omegaQuarterTurnRotor (bigOmega5UP n)).im = 0) ∧ (bigOmega5UP n % 2 = 1 → (omegaQuarterTurnRotor (bigOmega5UP n)).re = 0)) ∧
    (∀ (S_cand : Finset ℕ) (C_asym : ℕ), (S_cand.filter (fun n => (gaussPrimQ1Reps n).card ≠ 2)).card ≤ C_asym → C_asym < S_cand.card → 1 ≤ (S_cand.filter (fun n => (gaussPrimQ1Reps n).card = 2)).card) ∧
    (∀ (S_cand : Finset ℕ) (C_asym : ℕ), (S_cand.filter (fun n => (eisenPrimS6Reps n).card ≠ 2)).card ≤ C_asym → C_asym < S_cand.card → 1 ≤ (S_cand.filter (fun n => (eisenPrimS6Reps n).card = 2)).card) ∧
    (41 * 31 ^ 2 = 39401 ∧ (155, 124) ∈ gaussQ1Reps 39401 ∧ ¬ Nat.Coprime 155 124 ∧ gaussPrimQ1Reps 39401 = ∅ ∧ (gaussPrimQ1Reps 39401).card = 0 ∧
     43 * 29 ^ 2 = 36163 ∧ (203, 29) ∈ eisenS6Reps 36163 ∧ ¬ Nat.Coprime 203 29 ∧ eisenPrimS6Reps 36163 = ∅ ∧ (eisenPrimS6Reps 36163).card = 0) := by
  have hosp : ∀ (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (C_asym : ℕ), (S.filter (fun n => ¬ P n)).card ≤ C_asym → C_asym < S.card → 1 ≤ (S.filter P).card := fun S P _ C_asym hdom hmar => by
    have hdisj : Disjoint (S.filter P) (S.filter (fun n => ¬ P n)) := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : S.filter P ∪ S.filter (fun n => ¬ P n) = S := by ext a; simp only [Finset.mem_union, Finset.mem_filter]; exact ⟨fun h => h.elim And.left And.left, fun ha => if hp : P a then Or.inl ⟨ha, hp⟩ else Or.inr ⟨ha, hp⟩⟩
    exact osp06_winners_pos_of_parity_bypass
      { mechanism := .M3_FTDMPrimeEXPolarityDeconstruct, A_supply := S.card, C_credit := 0
        O_actual := (S.filter (fun n => ¬ P n)).card, C_asym := C_asym, N_winners := (S.filter P).card
        h_conservation := by rw [add_zero, ← Finset.card_union_of_disjoint hdisj, hunion]
        h_asym_dom := hdom, h_strict_margin := by rw [add_zero]; exact hmar }
  refine ⟨fun p hp h5 => gauss_prime_reps_exact_two hp (by rw [show p = 5 + (3 * (p / 12)) * 4 by linarith [Nat.div_add_mod p 12], Nat.add_mul_mod_self_right]),
    fun p₁ p₂ hp₁ hp₂ h5 => ?_,
    fun p hp h7 => eisen_prime_reps_exact_two hp (by rw [show p = 7 + (4 * (p / 12)) * 3 by linarith [Nat.div_add_mod p 12], Nat.add_mul_mod_self_right]),
    fun p₁ p₂ hp₁ hp₂ h7 => ?_,
    fun p p₁ p₂ hp hp₁ hp₂ => ⟨by rw [(rotor_p2_and_sqa_eq_neg_one_real_vs_depth4 hp hp₁).1], by rw [(rotor_p2_and_sqa_eq_neg_one_real_vs_depth4 hp₁ hp₂).2.1]⟩,
    fun n => ⟨fun h => ((rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd n).1 h).1, fun h => ((rotor_im_eq_zero_of_even_bigOmega_and_re_zero_of_odd n).2 h).1⟩,
    fun S C h1 h2 => hosp S (fun n => (gaussPrimQ1Reps n).card = 2) C h1 h2, fun S C h1 h2 => hosp S (fun n => (eisenPrimS6Reps n).card = 2) C h1 h2, ?_⟩
  · have hne : p₁ ≠ p₂ := fun h => (wall2a_r5_r7_square_immune_onset_gt_qsq.2.1 p₁).1 (h ▸ h5)
    refine ⟨fun ⟨h13, _⟩ => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hw => ?_), fun ⟨h11, h21⟩ => gauss_semiprime_ge4 hp₁ hp₂ h11 h21 hne⟩
    have hsum : x ^ 2 + y ^ 2 = p₁ * p₂ := (mem_gaussQ1Reps_iff.mp hw).2; obtain ⟨h1, h2⟩ := gauss_inert_dvd_both hp₁ h13 ⟨p₂, hsum⟩
    have hsq : p₁ ^ 2 ∣ p₁ * p₂ := by rw [← hsum]; exact dvd_add (pow_dvd_pow_of_dvd h1 2) (pow_dvd_pow_of_dvd h2 2)
    exact hne (((Nat.dvd_prime hp₂).mp (by rcases hsq with ⟨k, hk⟩; exact ⟨k, Nat.mul_left_cancel hp₁.pos (by rw [hk]; ring)⟩)).resolve_left hp₁.ne_one)
  · have hne : p₁ ≠ p₂ := fun h => (wall2a_r5_r7_square_immune_onset_gt_qsq.2.1 p₁).2 (h ▸ h7)
    have h5₁ : 5 ≤ p₁ := by
      have hnot2 : ¬ (2 ∣ p₁ * p₂) := fun hd => by have h0 := Nat.mod_eq_zero_of_dvd hd; rw [← mod_of_mod12_two, h7] at h0; norm_num at h0
      have hnot3 : ¬ (3 ∣ p₁ * p₂) := fun hd => by have h0 := Nat.mod_eq_zero_of_dvd hd; rw [← mod_of_mod12_three, h7] at h0; norm_num at h0
      rcases h : p₁ with _ | _ | _ | _ | _ | k <;> [ (rw [h] at hp₁; norm_num at hp₁); (rw [h] at hp₁; norm_num at hp₁); (rw [h] at hnot2; exact False.elim (hnot2 (dvd_mul_right 2 p₂))); (rw [h] at hnot3; exact False.elim (hnot3 (dvd_mul_right 3 p₂))); (rw [h] at hp₁; norm_num at hp₁); linarith ]
    refine ⟨fun ⟨h12, _⟩ => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hw => ?_), fun ⟨h11, h21⟩ => eisen_semiprime_ge4 hp₁ hp₂ h11 h21 hne⟩
    have hsum : x ^ 2 + y ^ 2 = p₁ * p₂ + x * y := (mem_eisenS6Reps_iff.mp hw).2.2
    obtain ⟨h1, h2⟩ := eisen_inert_dvd_both hp₁ h5₁ h12 (show (p₁ : ℤ) ∣ (x : ℤ) ^ 2 - (x : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 from ⟨(p₂ : ℤ), by zify at hsum; linarith⟩)
    have hsq : (p₁ : ℤ) ^ 2 ∣ (p₁ : ℤ) * (p₂ : ℤ) := by
      rw [show (p₁ : ℤ) * (p₂ : ℤ) = (x : ℤ) ^ 2 - (x : ℤ) * (y : ℤ) + (y : ℤ) ^ 2 by zify at hsum; linarith]
      have h1Z : (p₁ : ℤ) ∣ x := Int.natCast_dvd_natCast.mpr h1; have h2Z : (p₁ : ℤ) ∣ y := Int.natCast_dvd_natCast.mpr h2
      exact dvd_add (dvd_sub (pow_dvd_pow_of_dvd h1Z 2) (by rw [sq]; exact mul_dvd_mul h1Z h2Z)) (pow_dvd_pow_of_dvd h2Z 2)
    have hsqN : p₁ ^ 2 ∣ p₁ * p₂ := Int.natCast_dvd_natCast.mp (by exact_mod_cast hsq)
    exact hne (((Nat.dvd_prime hp₂).mp (by rcases hsqN with ⟨k, hk⟩; exact ⟨k, Nat.mul_left_cancel hp₁.pos (by rw [hk]; ring)⟩)).resolve_left hp₁.ne_one)
  · have h31 : Nat.Prime 31 := by norm_num
    have h29 : Nat.Prime 29 := by norm_num
    have hemp1 : gaussPrimQ1Reps 39401 = ∅ := gaussPrimQ1Reps_empty_of_inert_dvd h31 (by norm_num) ⟨41 * 31, by norm_num⟩
    have hemp2 : eisenPrimS6Reps 36163 = ∅ := eisenPrimS6Reps_empty_of_inert_dvd h29 (by norm_num) (by norm_num) ⟨43 * 29, by norm_num⟩
    exact ⟨by norm_num, mem_gaussQ1Reps_iff.mpr ⟨by norm_num, by norm_num⟩, fun hcop => h31.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨5, by norm_num⟩ ⟨4, by norm_num⟩),
      hemp1, by rw [hemp1, Finset.card_empty], by norm_num, mem_eisenS6Reps_iff.mpr ⟨by norm_num, by norm_num, by norm_num⟩,
      fun hcop => h29.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨7, by norm_num⟩ ⟨1, by norm_num⟩), hemp2, by rw [hemp2, Finset.card_empty]⟩

end

end ExactFlickerTheorem.TwinPrimes.Research.TwinMonotonePlogCausalVoidAndComplexOMCBridge
