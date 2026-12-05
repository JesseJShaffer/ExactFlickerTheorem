module

public import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
public import Goldbach.Research.PairedContinuation.PrimePronicAndCubicPronicExactSpeciesCutoffBridge
public import Goldbach.Research.PairedContinuation.ZeroDriftB6SharpSqrt2DirectAnchorAndBase12Bridge
public import Goldbach.Research.PairedContinuation.GoldbachV13TwoClockMod3RenewalAndCounterexampleBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SaitoV5ExactQTransportDensityAndGuardrailsBridge

open scoped BigOperators
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred cofactorClearSet)
open Topologies.Domains.ExactExponentDomains_PrimeEx (bigOmega)
open ExactSpecies.NativeOmegaV4_QuarterTurnRotor (omega5UP)
open FourthRootGeodeFacesAndRankTwoSpeciesBridge (actualProperSources repeatedTriprimePred facePrimeFlag facePairMoment fourth_root_next_prime_clear fourth_root_per_quotient_face_sum_qsq)
open PrimePronicAndCubicPronicExactSpeciesCutoffBridge (roughFrom fourthRoot_sqCofactor_lt_sq fourthRoot_mixedTriprime_headClear_iff_prime)
open ZeroDriftB6SharpSqrt2DirectAnchorAndBase12Bridge (c6TranslateSum c6CollisionEnergy c6_collision_energy_identity_rotation_and_direct_anchor_transfer)
open GoldbachV13TwoClockMod3RenewalAndCounterexampleBridge (mod3_one_transport_phase_lock_and_step_disjointness three_frame_obstruction_disjointness_and_zero_persistence forced_mod3_phase_switch_two_arm_renewal_shears)

@[expose] public section

/-!
# `27-M5a` — Saito v5 Pure-Discrete Conformance Bridge (`0` Continuous Imports)
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`): (1) exact-`Q` (`b < P^2`) fourth-root direct-anchor transport
(`27-M2a`, `27-M3a`, `27-M4a`); (2) pure-`ℚ` upper-pinned Goldbach `> 13/500` (`> 2.6066%`) IBP & 15th-power Holder;
(3) pure-`ℕ` two-sided block anchor-spacing (`≤ m - k` & sharpness) & internal bad-run (`≤ (b + 1) / 2`);
(4) `LMT-GUARD-12` omission algebra, `81,000,068 → 81,000,069` reversal & `k`-mean;
(5) `GB-GUARD-FR-01` `15,015 ∣ H` unit coprimality, empty composite reservoir & twin-prime barrier (`27-M2b`).
-/

-- SECTION 1: EXACT-`Q` (`b < P^2`) FOURTH-ROOT DIRECT-ANCHOR TRANSPORT WRAPPER

/-- **1. Exact-`Q` Zero-Oracle Head-Clear Readout & Per-Quotient `ℚ` Face Tightening (`27-M2a` + `27-M3a`):** -/
theorem fourthRoot_exactQ_headClear_and_perQuotient_face_rat (N j z u : ℕ)
    (hj1 : 1 ≤ j) (hjN : j ≤ N * N) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False) (window : (N * N + 2 * N) / j < u ^ 4) :
    (∀ p b : ℕ, p.Prime → u ≤ p → p ^ 2 * b ≤ (N * N + 2 * N) / j → 2 ≤ b → b ≠ p →
      b < u ^ 2 ∧ (headClearPred z b ↔ roughFrom u b) ∧
      (headClearPred z b ↔ b.Prime ∧ u ≤ b ∧ repeatedTriprimePred (p ^ 2 * b) ∧ bigOmega (p ^ 2 * b) = 3 ∧ omega5UP (p ^ 2 * b) = 2)) ∧
    (let C := cofactorClearSet N z j
     let K : ℚ := ((C.filter Nat.Prime).card : ℚ); let M₀ : ℚ := (C.card : ℚ)
     let M₁ : ℚ := ((∑ q ∈ C, (actualProperSources q).card) : ℚ)
     let M₂ : ℚ := ((∑ q ∈ C, facePairMoment (actualProperSources q).card) : ℚ)
     let Q_ex : ℚ := ((C.filter repeatedTriprimePred).card : ℚ)
     K = M₀ - M₁ + (2 * M₂ + Q_ex) / 3 ∧
     ∀ Q_cap : ℚ, Q_ex ≤ Q_cap →
       (-K) - (-(M₀ - M₁ + (2 * M₂ + Q_cap) / 3)) = (Q_cap - Q_ex) / 3 ∧ 0 ≤ (Q_cap - Q_ex) / 3 ∧ (Q_ex < Q_cap → 0 < (Q_cap - Q_ex) / 3)) := by
  refine ⟨fun p b hp hup hle hb2 hne => ?_, ?_⟩
  · have hclr_iff : headClearPred z b ↔ roughFrom u b :=
      ⟨fun hclr => ⟨hb2, fun r hr hd => by by_contra hlt; exact fourth_root_next_prime_clear hclr zu next r hr (Nat.le_sub_one_of_lt (lt_of_not_ge hlt)) hd⟩,
       fun hr r hpr hrz hd => not_lt_of_ge (hr.2 r hpr hd) (lt_of_le_of_lt hrz zu)⟩
    have hsat := (fourthRoot_mixedTriprime_headClear_iff_prime window hp hup hle hb2 hne).2
    refine ⟨fourthRoot_sqCofactor_lt_sq ((N * N + 2 * N) / j) u p b window hup hle, hclr_iff, ?_⟩
    rw [hclr_iff, hsat]
    exact ⟨fun ⟨hbpr, hub, hΩ, hω⟩ => ⟨hbpr, hub, ⟨p, b, hp, hbpr, hne.symm, by ring⟩, hΩ, hω⟩, fun ⟨hbpr, hub, _, hΩ, hω⟩ => ⟨hbpr, hub, hΩ, hω⟩⟩
  · have hQ : (3 : ℚ) * ((cofactorClearSet N z j).filter Nat.Prime).card + 3 * ((∑ q ∈ cofactorClearSet N z j, (actualProperSources q).card : ℕ) : ℚ) =
        3 * ((cofactorClearSet N z j).card : ℚ) + 2 * ((∑ q ∈ cofactorClearSet N z j, facePairMoment (actualProperSources q).card : ℕ) : ℚ) +
        (((cofactorClearSet N z j).filter repeatedTriprimePred).card : ℚ) := by exact_mod_cast fourth_root_per_quotient_face_sum_qsq N j z u hj1 hjN zu next window
    dsimp only; push_cast at hQ; exact ⟨by linarith, fun _ _ => ⟨by linarith, by linarith, fun _ => by linarith⟩⟩

/-- **2. Direct-Anchor Exact-`Q` Transport Tightening from Block Floor (`27-M4a` Wired):** -/
theorem directAnchor_exactQ_transport_tightening_from_block_floor (u : Fin 6 → ℚ)
    {B_a B_b L_a h_a h_b0 T_a T_b r Q_ex Q_cap : ℚ}
    (hBa : B_a = h_a + T_a) (hBb : B_b = (h_b0 - Q_ex / 3) + T_b)
    (hT : T_b - T_a = -c6TranslateSum u 0) (hr : 0 ≤ r) (hEr : 2 * c6CollisionEnergy u ≤ r ^ 2)
    (hLa : L_a ≤ B_a) (hQ : Q_ex ≤ Q_cap) :
    let h_b_ex := h_b0 - Q_ex / 3; let h_b_cap := h_b0 - Q_cap / 3
    let lb_cap := L_a + h_b_cap - h_a - r; let lb_ex := L_a + h_b_ex - h_a - r
    lb_ex - lb_cap = (Q_cap - Q_ex) / 3 ∧ 0 ≤ (Q_cap - Q_ex) / 3 ∧ (Q_ex < Q_cap → lb_cap < lb_ex) ∧
    lb_cap ≤ lb_ex ∧ lb_ex ≤ B_a + h_b_ex - h_a - r ∧ B_a + h_b_ex - h_a - r ≤ B_b ∧ lb_cap ≤ B_b ∧ lb_ex ≤ B_b := by
  have htr := (c6_collision_energy_identity_rotation_and_direct_anchor_transfer u).2.2.2.2.2.2.2.2.1
    B_a B_b h_a (h_b0 - Q_ex / 3) T_a T_b r hBa hBb hT hr hEr
  dsimp only; exact ⟨by ring, by linarith, fun _ => by linarith, by linarith, by linarith, htr, by linarith, by linarith⟩

-- SECTION 2: PURE-`ℚ` UPPER-PINNED GOLDBACH `> 13/500` IBP & 15TH-POWER HOLDER INEQUALITY

/-- Audited `DENSITY.md` factorial-bank prefix norm, short-block parameters, and Selberg/Holder constants. -/
def saitoDensityE : ℚ := 6573568213 / 31250000000000
def saitoDensityH : ℚ := 1 / 2000
def saitoDensityW : ℚ := 2 * saitoDensityH
def saitoDensityMu : ℚ := ((1 + saitoDensityE) * (1 - saitoDensityW) * (saitoDensityW - saitoDensityE) - 4 * saitoDensityE * saitoDensityW * (1 - saitoDensityE)) / saitoDensityH
def saitoDensityTau : ℚ := (7 / 10 : ℚ) * (1 + saitoDensityH)
def saitoDensityC : ℚ := 103152459217183871757 / 9765625000000000000
def saitoDensityJ15 : ℚ := 1363394502381975746820772612467 / 1108000000000000000000000

private theorem pow_tangent_le : ∀ (n : ℕ) (x m : ℚ), 0 ≤ x → 0 ≤ m → m ^ (n + 1) + ((n + 1 : ℕ) : ℚ) * m ^ n * (x - m) ≤ x ^ (n + 1)
  | 0, _, _, _, _ => by simp
  | n + 1, x, m, hx, hm => by
      have hmul := mul_le_mul_of_nonneg_left (pow_tangent_le n x m hx hm) hx
      have hsq : 0 ≤ ((n + 1 : ℕ) : ℚ) * m ^ n * (x - m) ^ 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hm n)) (sq_nonneg _)
      have hdiff : x * (m ^ (n + 1) + ((n + 1 : ℕ) : ℚ) * m ^ n * (x - m)) - (m ^ (n + 2) + ((n + 2 : ℕ) : ℚ) * m ^ (n + 1) * (x - m)) = ((n + 1 : ℕ) : ℚ) * m ^ n * (x - m) ^ 2 := by push_cast; ring
      have hpow : x * x ^ (n + 1) = x ^ (n + 2) := by ring
      linarith
private theorem pow_convex_le (n : ℕ) {a b t : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t * a + (1 - t) * b) ^ (n + 1) ≤ t * a ^ (n + 1) + (1 - t) * b ^ (n + 1) := by
  set m := t * a + (1 - t) * b; have hm : 0 ≤ m := add_nonneg (mul_nonneg ht0 ha) (mul_nonneg (sub_nonneg.mpr ht1) hb)
  have h1 := mul_le_mul_of_nonneg_left (pow_tangent_le n a m ha hm) ht0; have h2 := mul_le_mul_of_nonneg_left (pow_tangent_le n b m hb hm) (sub_nonneg.mpr ht1)
  have hsum : t * (m ^ (n + 1) + ((n + 1 : ℕ) : ℚ) * m ^ n * (a - m)) + (1 - t) * (m ^ (n + 1) + ((n + 1 : ℕ) : ℚ) * m ^ n * (b - m)) = m ^ (n + 1) := by dsimp only [m]; ring
  linarith
private theorem holder_cert_monotone {μ μ' τ C C' J J' F : ℚ} (hC0 : 0 ≤ C) (hCC : C ≤ C') (hJ0 : 0 ≤ J) (hJJ : J ≤ J') (hF0 : 0 ≤ F)
    (hμ'0 : 0 ≤ μ' - τ * (1 - F)) (hμμ : μ' ≤ μ) (hout : C' ^ 15 * J' * F ^ 14 < (μ' - τ * (1 - F)) ^ 15) : C ^ 15 * J * F ^ 14 < (μ - τ * (1 - F)) ^ 15 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hC0 hCC 15) hJJ hJ0 (pow_nonneg (le_trans hC0 hCC) 15)) (pow_nonneg hF0 14))
    (lt_of_lt_of_le hout (pow_le_pow_left₀ hμ'0 (by linarith) 15))

/-- **3. Exact Pure-`ℚ` Upper-Pinned Goldbach IBP Identity & `> 1576361 / 1000000` Lower Bound (`DENSITY.md`):** -/
theorem saitoV5_upperPinned_ibp_mean_lower :
    (∀ e w : ℚ, let g : ℚ → ℚ := fun t => w * (1 - e) - 2 * e * (2 - t)
      2 * (1 - e) * g 2 - (1 + e) * ((1 + w) * g (1 + w) + e * (4 - (1 + w) ^ 2)) = (1 + e) * (1 - w) * (w - e) - 4 * e * w * (1 - e)) ∧
    0 < saitoDensityW * (1 - saitoDensityE) - 2 * saitoDensityE * (1 - saitoDensityW) ∧
    saitoDensityMu = 153941576333275026911339569 / 97656250000000000000000000 ∧
    (1576361 : ℚ) / 1000000 < saitoDensityMu := by
  refine ⟨fun e w => by dsimp only; ring, ?_, ?_, ?_⟩ <;> norm_num [saitoDensityMu, saitoDensityW, saitoDensityH, saitoDensityE]

private theorem pureRat_pow_holder_core (n : ℕ) (hn : 1 ≤ n) {μ τ C J F δ : ℚ}
    (hτ : 0 ≤ τ) (hC : 0 < C) (hJ : 0 < J) (hF0 : 0 ≤ F) (hpos : τ * (1 - F) < μ)
    (hmono : (((n + 1 : ℕ) : ℚ) * τ) ^ (n + 1) * F ≤ ((n : ℚ) * C) ^ (n + 1) * J)
    (hcert : C ^ (n + 1) * J * F ^ n < (μ - τ * (1 - F)) ^ (n + 1))
    (hδ0 : 0 ≤ δ) (hholder : (μ - τ * (1 - δ)) ^ (n + 1) ≤ C ^ (n + 1) * J * δ ^ n) : F < δ := by
  set N : ℚ := (n : ℚ); set M : ℚ := ((n + 1 : ℕ) : ℚ); set K : ℚ := C ^ (n + 1) * J
  have hNpos : 0 < N := Nat.cast_pos.mpr hn; have hMpos : 0 < M := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hMN : M = N + 1 := by dsimp only [M, N]; push_cast; ring
  have hK : 0 < K := mul_pos (pow_pos hC (n + 1)) hJ
  have hτμ : τ < μ := by
    rcases eq_or_lt_of_le hF0 with rfl | hFp; · linarith
    have hlt : (M * τ * F) ^ (n + 1) < (N * (μ - τ * (1 - F))) ^ (n + 1) := calc
      (M * τ * F) ^ (n + 1) = ((M * τ) ^ (n + 1) * F) * F ^ n := by rw [mul_pow, pow_succ' F n, mul_assoc]
      _ ≤ ((N * C) ^ (n + 1) * J) * F ^ n := mul_le_mul_of_nonneg_right hmono (pow_nonneg hF0 n)
      _ = N ^ (n + 1) * (K * F ^ n) := by dsimp only [K]; rw [mul_pow, mul_assoc, mul_assoc, ← mul_assoc (C ^ (n + 1))]
      _ < N ^ (n + 1) * (μ - τ * (1 - F)) ^ (n + 1) := mul_lt_mul_of_pos_left hcert (pow_pos hNpos (n + 1))
      _ = (N * (μ - τ * (1 - F))) ^ (n + 1) := (mul_pow _ _ _).symm
    have hlin : M * τ * F < N * (μ - τ * (1 - F)) := by
      by_contra hge; exact not_le_of_gt hlt (pow_le_pow_left₀ (mul_nonneg hNpos.le (by linarith)) (le_of_not_gt hge) (n + 1))
    have hNlt : N * τ < N * μ := by nlinarith [mul_nonneg hτ hF0, hMN]
    exact lt_of_mul_lt_mul_left hNlt hNpos.le
  by_contra hle; have hδF : δ ≤ F := le_of_not_gt hle
  set A : ℚ := μ - τ * (1 - δ); have hA : 0 < A := by nlinarith
  have hδp : 0 < δ := lt_of_le_of_ne hδ0 fun h0 => by
    subst h0; rw [zero_pow (Nat.ne_of_gt hn), mul_zero] at hholder; linarith [pow_pos hA (n + 1)]
  rcases eq_or_lt_of_le hδF with rfl | hδltF; · linarith
  have hFp : 0 < F := lt_trans hδp hδltF; set s : ℚ := (F - δ) / F
  have hs0 : 0 < s := div_pos (sub_pos.mpr hδltF) hFp; have hs1 : s < 1 := (div_lt_one hFp).mpr (by linarith)
  set t : ℚ := 1 - (N / M) * s
  have hNMlt : N / M < 1 := (div_lt_one hMpos).mpr (by linarith [hMN])
  have ht0 : 0 < t := by dsimp only [t]; nlinarith [div_pos hNpos hMpos]
  have ht1 : t < 1 := by dsimp only [t]; nlinarith [div_pos hNpos hMpos]
  have h1t : 1 - t = (N / M) * s := by dsimp only [t]; ring
  have hFδ : F - δ = s * F := by dsimp only [s]; exact (div_mul_cancel₀ _ (ne_of_gt hFp)).symm
  have hδeq : δ = (1 - s) * F := by linarith [hFδ]
  have hconv : (μ - τ * (1 - F)) ^ (n + 1) ≤ t * (A / t) ^ (n + 1) + (1 - t) * (τ * (F - δ) / (1 - t)) ^ (n + 1) := by
    have hcv := pow_convex_le n (a := A / t) (b := τ * (F - δ) / (1 - t)) (div_nonneg hA.le ht0.le)
      (div_nonneg (mul_nonneg hτ (sub_nonneg.mpr hδF)) (sub_nonneg.mpr ht1.le)) ht0.le ht1.le
    have hmix : t * (A / t) + (1 - t) * (τ * (F - δ) / (1 - t)) = μ - τ * (1 - F) := by
      rw [mul_div_cancel₀ _ (ne_of_gt ht0), mul_div_cancel₀ _ (ne_of_gt (sub_pos.mpr ht1))]; dsimp only [A]; ring
    simpa only [hmix] using hcv
  have hterm1_eq : t * (A / t) ^ (n + 1) = A ^ (n + 1) / t ^ n := by
    rw [div_pow, pow_succ' t n, ← mul_div_assoc, mul_div_mul_left _ _ (ne_of_gt ht0)]
  have hterm2_eq : (1 - t) * (τ * (F - δ) / (1 - t)) ^ (n + 1) = ((M * τ) ^ (n + 1) * F) * (F ^ n * s / (M * N ^ n)) := by
    rw [div_pow, pow_succ' (1 - t) n, ← mul_div_assoc, mul_div_mul_left _ _ (ne_of_gt (sub_pos.mpr ht1)),
      hFδ, h1t, mul_pow, mul_pow, mul_pow, mul_pow, pow_succ' s n, pow_succ' F n, pow_succ' M n, div_pow N M n]
    field_simp [pow_ne_zero n (ne_of_gt hNpos), pow_ne_zero n (ne_of_gt hMpos), pow_ne_zero n (ne_of_gt hs0), ne_of_gt hMpos]
  have hbern : (1 - s) ^ n ≤ t ^ (n + 1) := by
    have htan := pow_tangent_le n t (1 - s) ht0.le (by linarith)
    have htu : M * (t - (1 - s)) = s := by dsimp only [t]; field_simp [ne_of_gt hMpos]; rw [hMN]; ring
    have hid : (1 - s) ^ (n + 1) + M * (1 - s) ^ n * (t - (1 - s)) = (1 - s) ^ n := by
      rw [pow_succ' (1 - s) n, show M * (1 - s) ^ n * (t - (1 - s)) = (1 - s) ^ n * (M * (t - (1 - s))) by ring, htu]; ring
    linarith only [htan, hid]
  have hδn : δ ^ n ≤ t ^ (n + 1) * F ^ n := by rw [hδeq, mul_pow]; exact mul_le_mul_of_nonneg_right hbern (pow_nonneg hF0 n)
  have hbd1 : A ^ (n + 1) / t ^ n ≤ K * F ^ n * t := by
    have h1 := div_le_div_of_nonneg_right hholder (pow_nonneg ht0.le n)
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδn hK.le) (pow_nonneg ht0.le n)
    have h3 : K * (t ^ (n + 1) * F ^ n) / t ^ n = K * F ^ n * t := by
      rw [pow_succ' t n]; field_simp [pow_ne_zero n (ne_of_gt ht0)]
    linarith only [h1, h2, h3]
  have hbd2 : ((M * τ) ^ (n + 1) * F) * (F ^ n * s / (M * N ^ n)) ≤ K * F ^ n * (1 - t) := by
    have hfac : 0 ≤ F ^ n * s / (M * N ^ n) := div_nonneg (mul_nonneg (pow_nonneg hF0 n) hs0.le) (mul_nonneg hMpos.le (pow_nonneg hNpos.le n))
    have h1 := mul_le_mul_of_nonneg_right hmono hfac
    have h2 : ((N * C) ^ (n + 1) * J) * (F ^ n * s / (M * N ^ n)) = K * F ^ n * (1 - t) := by
      rw [mul_pow, pow_succ' N n, h1t]; dsimp only [K]; field_simp [pow_ne_zero n (ne_of_gt hNpos), ne_of_gt hMpos]
    linarith only [h1, h2]
  have hsum : K * F ^ n * t + K * F ^ n * (1 - t) = K * F ^ n := by ring
  linarith only [hconv, hterm1_eq, hterm2_eq, hbd1, hbd2, hsum, hcert]

/-- **4. General Pure-`ℚ` 15th-Power Holder Density Lower Bound (`0` Continuous Roots):** -/
theorem pureRat_fifteenth_power_holder_density_lower {μ τ C J15 F δ : ℚ}
    (hτ : 0 ≤ τ) (hC : 0 < C) (hJ : 0 < J15) (hF0 : 0 ≤ F)
    (hpos : τ * (1 - F) < μ) (hmono : (15 * τ) ^ 15 * F ≤ (14 * C) ^ 15 * J15)
    (hcert : C ^ 15 * J15 * F ^ 14 < (μ - τ * (1 - F)) ^ 15)
    (hδ0 : 0 ≤ δ) (hholder : (μ - τ * (1 - δ)) ^ 15 ≤ C ^ 15 * J15 * δ ^ 14) : F < δ :=
  pureRat_pow_holder_core 14 (by norm_num) hτ hC hJ hF0 hpos (by simpa using hmono) hcert hδ0 hholder

/-- **5. Saito v5 Goldbach Residual Midpoint Density `> 26066 / 10^6 > 13 / 500` (`DENSITY.md`):** -/
theorem saitoV5_goldbach_residual_density_gt_13_500 :
    (15 * saitoDensityTau < 14 * saitoDensityC ∧ 1 ≤ saitoDensityJ15 ∧ saitoDensityC ≤ 105629 / 10000 ∧ saitoDensityJ15 ≤ 1230501) ∧
    (saitoDensityC ^ 15 * saitoDensityJ15 * ((26066 : ℚ) / 1000000) ^ 14 < (saitoDensityMu - saitoDensityTau * (1 - (26066 : ℚ) / 1000000)) ^ 15) ∧
    (saitoDensityC ^ 15 * saitoDensityJ15 * ((13 : ℚ) / 500) ^ 14 < (saitoDensityMu - saitoDensityTau * (1 - (13 : ℚ) / 500)) ^ 15) ∧
    (∀ δ : ℚ, 0 ≤ δ → (saitoDensityMu - saitoDensityTau * (1 - δ)) ^ 15 ≤ saitoDensityC ^ 15 * saitoDensityJ15 * δ ^ 14 →
      (26066 : ℚ) / 1000000 < δ ∧ (13 : ℚ) / 500 < δ) := by
  have hC0 : (0 : ℚ) < saitoDensityC := by norm_num [saitoDensityC]
  have hJ0 : (0 : ℚ) < saitoDensityJ15 := by norm_num [saitoDensityJ15]
  have hτ0 : (0 : ℚ) ≤ saitoDensityTau := by norm_num [saitoDensityTau, saitoDensityH]
  have hmu_gt := saitoV5_upperPinned_ibp_mean_lower.2.2.2
  have hC_le : saitoDensityC ≤ 105629 / 10000 := by norm_num [saitoDensityC]
  have hJ_le : saitoDensityJ15 ≤ 1230501 := by norm_num [saitoDensityJ15]
  have hJ1 : 1 ≤ saitoDensityJ15 := by norm_num [saitoDensityJ15]
  have h1514 : 15 * saitoDensityTau < 14 * saitoDensityC := by norm_num [saitoDensityTau, saitoDensityH, saitoDensityC]
  have hcert_26066 : saitoDensityC ^ 15 * saitoDensityJ15 * ((26066 : ℚ) / 1000000) ^ 14 < (saitoDensityMu - saitoDensityTau * (1 - (26066 : ℚ) / 1000000)) ^ 15 :=
    holder_cert_monotone (μ' := 1576361 / 1000000) (C' := 105629 / 10000) (J' := 1230501) hC0.le hC_le hJ0.le hJ_le (by norm_num) (by norm_num [saitoDensityTau, saitoDensityH]) hmu_gt.le (by norm_num [saitoDensityTau, saitoDensityH])
  have hcert_13 : saitoDensityC ^ 15 * saitoDensityJ15 * ((13 : ℚ) / 500) ^ 14 < (saitoDensityMu - saitoDensityTau * (1 - (13 : ℚ) / 500)) ^ 15 :=
    holder_cert_monotone (μ' := 1576 / 1000) (C' := 1057 / 100) (J' := 1231000) hC0.le (le_trans hC_le (by norm_num)) hJ0.le (le_trans hJ_le (by norm_num)) (by norm_num) (by norm_num [saitoDensityTau, saitoDensityH]) (le_trans (by norm_num) hmu_gt.le) (by norm_num [saitoDensityTau, saitoDensityH])
  have hmono_26066 : (15 * saitoDensityTau) ^ 15 * ((26066 : ℚ) / 1000000) ≤ (14 * saitoDensityC) ^ 15 * saitoDensityJ15 := by
    have h1 := mul_le_mul_of_nonneg_left (by norm_num : ((26066 : ℚ) / 1000000) ≤ 1) (pow_nonneg (by linarith : (0 : ℚ) ≤ 15 * saitoDensityTau) 15)
    have h2 := mul_le_mul_of_nonneg_left hJ1 (pow_nonneg (by linarith : (0 : ℚ) ≤ 14 * saitoDensityC) 15)
    linarith only [pow_le_pow_left₀ (by linarith) h1514.le 15, h1, h2]
  have hpos_26066 : saitoDensityTau * (1 - (26066 : ℚ) / 1000000) < saitoDensityMu :=
    lt_trans (by norm_num [saitoDensityTau, saitoDensityH]) hmu_gt
  refine ⟨⟨h1514, hJ1, hC_le, hJ_le⟩, hcert_26066, hcert_13, fun δ hδ0 hhol =>
    let hgt := pureRat_fifteenth_power_holder_density_lower hτ0 hC0 hJ0 (by norm_num) hpos_26066 hmono_26066 hcert_26066 hδ0 hhol; ⟨hgt, by linarith⟩⟩

-- SECTION 3: PURE-`ℕ` TWO-SIDED BLOCK ANCHOR-SPACING (`≤ m - k`) & INTERNAL BAD-RUN (`≤ (b + 1) / 2`)

/-- **6. Pure-`ℕ` Two-Sided Block Anchor-Spacing (`≤ m - k`) & Boundary-Concentration Sharpness:** -/
theorem twoSided_block_anchor_spacing_and_sharpness {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (∀ S : Finset ℕ, S ⊆ Finset.range m → k ≤ S.card → ∀ i : ℕ, i < m → ∃ a ∈ S, i ≤ a + (m - k) ∧ a ≤ i + (m - k)) ∧
    (Finset.range k ⊆ Finset.range m ∧ (Finset.range k).card = k ∧ m - 1 < m ∧
      (∀ a ∈ Finset.range k, a + (m - k) ≤ m - 1) ∧ (k - 1 ∈ Finset.range k ∧ (m - 1) - (k - 1) = m - k)) := by
  have hm1 := Nat.sub_add_cancel (le_trans hk1 hkm); have hk1c := Nat.sub_add_cancel hk1; have hmk := Nat.sub_add_cancel hkm
  refine ⟨fun S hS hcard i hi => ?_, Finset.range_mono hkm, Finset.card_range k, by linarith,
    fun a ha => by have := Finset.mem_range.mp ha; linarith, Finset.mem_range.mpr (by linarith), Nat.sub_eq_of_eq_add (by linarith)⟩
  set d := m - k; set T := (Finset.range m).filter (fun a => i ≤ a + d ∧ a ≤ i + d)
  have hsub : (Finset.range m) \ T ⊆ Finset.range (i - d) ∪ Finset.Ico (i + d + 1) m := fun a ha => by
    have ham := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
    have hnot : ¬ (i ≤ a + d ∧ a ≤ i + d) := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ham, h⟩)
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    by_cases h1 : i ≤ a + d
    · exact Or.inr ⟨Nat.succ_le_of_lt (lt_of_not_ge fun h2 => hnot ⟨h1, h2⟩), ham⟩
    · exact Or.inl (by have := Nat.sub_add_cancel (by linarith : d ≤ i); linarith)
  have hcomp_lt : ((Finset.range m) \ T).card < k := by
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); rw [Finset.card_range, Nat.card_Ico] at hle
    by_cases hid : i ≤ d
    · rw [Nat.sub_eq_zero_of_le hid, zero_add] at hle
      by_cases him : m ≤ i + d + 1; · rw [Nat.sub_eq_zero_of_le him] at hle; linarith
      · linarith [Nat.sub_add_cancel (le_of_not_ge him)]
    · have := Nat.sub_add_cancel (le_of_not_ge hid)
      by_cases him : m ≤ i + d + 1; · rw [Nat.sub_eq_zero_of_le him, add_zero] at hle; linarith
      · linarith [Nat.sub_add_cancel (le_of_not_ge him)]
  by_contra hnone; linarith [Finset.card_le_card (show S ⊆ (Finset.range m) \ T from fun a ha => Finset.mem_sdiff.mpr ⟨hS ha, fun haT => hnone ⟨a, ha, (Finset.mem_filter.mp haT).2⟩⟩)]
/-- **7. Pure-`ℕ` Two-Sided Internal Bad-Run Lemma (`≤ (b + 1) / 2`) & Midpoint Sharpness:** -/
theorem twoSided_internal_bad_run_spacing_and_sharpness (L b : ℕ) :
    (∀ x : ℕ, L < x → x < L + b + 1 →
      min (x - L) (L + b + 1 - x) ≤ (b + 1) / 2 ∧ (x - L ≤ (b + 1) / 2 ∨ L + b + 1 - x ≤ (b + 1) / 2)) ∧
    (1 ≤ b → let x := L + (b + 1) / 2; L < x ∧ x < L + b + 1 ∧ min (x - L) (L + b + 1 - x) = (b + 1) / 2) := by
  have hdm := Nat.div_add_mod (b + 1) 2; have hmod : (b + 1) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt (b + 1) (by norm_num)); have hm0 := Nat.zero_le ((b + 1) % 2)
  refine ⟨fun x hLx hxR => ?_, fun hb1 => ?_⟩
  · have hsum : (x - L) + (L + b + 1 - x) = b + 1 := by linarith [Nat.sub_add_cancel hLx.le, Nat.sub_add_cancel hxR.le]
    have hmin : min (x - L) (L + b + 1 - x) ≤ (b + 1) / 2 := by
      by_contra hgt; linarith [Nat.succ_le_of_lt (lt_of_not_ge fun h => hgt (le_trans (min_le_left _ _) h)),
        Nat.succ_le_of_lt (lt_of_not_ge fun h => hgt (le_trans (min_le_right _ _) h))]
    exact ⟨hmin, (le_total (x - L) (L + b + 1 - x)).elim (fun h => Or.inl (by rwa [min_eq_left h] at hmin)) (fun h => Or.inr (by rwa [min_eq_right h] at hmin))⟩
  · dsimp only; have hdiv1 : 1 ≤ (b + 1) / 2 := Nat.div_pos (by linarith) (by norm_num)
    have hsub2 : (b + 1) / 2 ≤ L + b + 1 - (L + (b + 1) / 2) := by linarith [Nat.sub_add_cancel (by linarith : L + (b + 1) / 2 ≤ L + b + 1)]
    exact ⟨by linarith, by linarith, by rw [Nat.add_sub_cancel_left L _, min_eq_left hsub2]⟩

-- SECTION 4: FORMAL GUARDRAIL `LMT-GUARD-12` (OMISSION ALGEBRA, `81,000,068 → 81,000,069` & `k`-MEAN)

/-- **8. Formal Guardrail `LMT-GUARD-12` — Squarefree-Triple Omission Algebra (`27-M2a` Rank-3 Wired):** -/
theorem lmt_guard_12_squarefree_triple_omission_algebra
    (D C_full C_t B_0 B_6 n : ℚ) (T_all T_cred : Finset ℕ) (w : ℕ → ℚ) (hsub : T_cred ⊆ T_all) (hw : ∀ x ∈ T_all, 0 ≤ w x) :
    (∀ h : ℕ, h ≤ 3 → (1 : ℤ) - (h : ℤ) + (facePairMoment h : ℤ) - (facePrimeFlag h : ℤ) = if h = 3 then 1 else 0) ∧
    D - C_t = (D - C_full) + (C_full - C_t) ∧ (n ≠ 0 → (B_6 - 6 * (D - C_t)) / n = (B_6 - 6 * (D - C_full)) / n - 6 * (C_full - C_t) / n) ∧
    (let cFull := ∑ x ∈ T_all, w x; let cCred := ∑ x ∈ T_cred, w x; let U := cFull - cCred; let L := B_0 - U
     U = ∑ x ∈ T_all \ T_cred, w x ∧ 0 ≤ U ∧ L ≤ B_0 ∧ (L < 0 ↔ B_0 < U) ∧ (T_cred = T_all → U = 0 ∧ L = B_0) ∧
     (∀ T_cred2 : Finset ℕ, T_cred ⊆ T_cred2 → T_cred2 ⊆ T_all → cCred ≤ ∑ x ∈ T_cred2, w x ∧ B_0 - (cFull - cCred) ≤ B_0 - (cFull - ∑ x ∈ T_cred2, w x))) := by
  have hsdiff : (∑ x ∈ T_all, w x) - (∑ x ∈ T_cred, w x) = ∑ x ∈ T_all \ T_cred, w x := by linarith [Finset.sum_sdiff hsub (f := w)]
  have hU0 : 0 ≤ ∑ x ∈ T_all \ T_cred, w x := Finset.sum_nonneg fun x hx => hw x (Finset.mem_sdiff.mp hx).1
  refine ⟨fun h hh => by rcases h with _ | _ | _ | _ | k <;> first | linarith | norm_num [facePairMoment, facePrimeFlag],
    by ring, fun hn => by field_simp [hn]; ring, hsdiff, by linarith, by linarith, ⟨fun _ => by linarith, fun _ => by linarith⟩,
    fun heq => ⟨by rw [heq, sub_self], by rw [heq, sub_self, sub_zero]⟩,
    fun T2 h12 h2a => let hs := Finset.sum_le_sum_of_subset_of_nonneg h12 fun x hx _ => hw x (h2a hx); ⟨hs, by linarith⟩⟩

/-- **9. Formal Guardrail `LMT-GUARD-12` — Certified `81,000,068 → 81,000,069` Reversal & `k`-Stabilization Mean:** -/
theorem lmt_guard_12_reversal_witness_and_k_stabilization_mean :
    (81000068 + 1 = 81000069) ∧
    ((0 : ℚ) < 246393 / 10 ^ 8 ∧ (246393 : ℚ) / 10 ^ 8 < 19957884487675 / (81000068 * 10 ^ 8) ∧ (19957884487675 : ℚ) / (81000068 * 10 ^ 8) < 2464 / 10 ^ 6 ∧
      (2464 : ℚ) / 10 ^ 6 < 2465 / 10 ^ 6 ∧ (2465 : ℚ) / 10 ^ 6 < 19970400810254 / (81000068 * 10 ^ 8) ∧ (19970400810254 : ℚ) / (81000068 * 10 ^ 8) < 246548 / 10 ^ 8) ∧
    ((-1526 : ℚ) / 10 ^ 6 < -152597 / 10 ^ 8 ∧ (-152597 : ℚ) / 10 ^ 8 < -12360309020399 / (81000069 * 10 ^ 8) ∧
      (-12360309020399 : ℚ) / (81000069 * 10 ^ 8) < -12347791156454 / (81000069 * 10 ^ 8) ∧ (-12347791156454 : ℚ) / (81000069 * 10 ^ 8) < -152441 / 10 ^ 8 ∧
      (-152441 : ℚ) / 10 ^ 8 < -1524 / 10 ^ 6 ∧ (-1524 : ℚ) / 10 ^ 6 < 0) ∧
    (∀ L_68 L_69 : ℚ, (19957884487675 : ℚ) / (81000068 * 10 ^ 8) ≤ L_68 → L_68 ≤ 19970400810254 / (81000068 * 10 ^ 8) →
      (-12360309020399 : ℚ) / (81000069 * 10 ^ 8) ≤ L_69 → L_69 ≤ -12347791156454 / (81000069 * 10 ^ 8) → L_69 < 0 ∧ 0 < L_68 ∧ L_68 * L_69 < 0) ∧
    ((1 / 3 : ℚ) * 2 * (3 / 2) ^ 3 * (3 / 64) = 27 / 256 ∧ 6 * (27 / 256 : ℚ) = 81 / 128) ∧
    (∀ k : ℚ, (0 < 2 - 81 * k ^ 3 / 128 ↔ 81 * k ^ 3 < 256) ∧ (1 < 2 - 81 * k ^ 3 / 128 ↔ 81 * k ^ 3 < 128) ∧ (2 - 81 * k ^ 3 / 128 = 0 ↔ 81 * k ^ 3 = 256)) ∧
    ((1 : ℚ) < 2 - 81 * (11647 / 10000 : ℚ) ^ 3 / 128 ∧ 2 - 81 * (11648 / 10000 : ℚ) ^ 3 / 128 < 1 ∧
      (0 : ℚ) < 2 - 81 * (14675 / 10000 : ℚ) ^ 3 / 128 ∧ 2 - 81 * (14676 / 10000 : ℚ) ^ 3 / 128 < 0) :=
  ⟨by norm_num, by norm_num, by norm_num, fun _ _ h68l _ _ h69u =>
    let hp : (0 : ℚ) < _ := lt_of_lt_of_le (by norm_num) h68l; let hn : _ < (0 : ℚ) := lt_of_le_of_lt h69u (by norm_num)
    ⟨hn, hp, mul_neg_of_pos_of_neg hp hn⟩, by norm_num,
    fun _ => ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩, by norm_num⟩

-- SECTION 5: FORMAL GUARDRAIL `GB-GUARD-FR-01` (`15,015 ∣ H` UNIT COPRIMALITY & TWIN-PRIME BARRIER)

private theorem gcd_two_mul_sub_eq {M H g : ℕ} (hM : M ∣ H) (hg : g ≤ 2 * H) : Nat.gcd (2 * H - g) M = Nat.gcd g M := by
  have h2H : M ∣ 2 * H := dvd_mul_of_dvd_right hM 2
  have h1 : Nat.gcd (2 * H - g) M ∣ g := by have h := Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_right (2 * H - g) M) h2H) (Nat.gcd_dvd_left (2 * H - g) M); rwa [Nat.sub_sub_self hg] at h
  exact Nat.dvd_antisymm (Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _)) (Nat.dvd_gcd (Nat.dvd_sub (dvd_trans (Nat.gcd_dvd_right _ _) h2H) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
private theorem gcd_two_mul_add_eq {M H g : ℕ} (hM : M ∣ H) : Nat.gcd (2 * H + g) M = Nat.gcd g M := by
  have h2H : M ∣ 2 * H := dvd_mul_of_dvd_right hM 2
  exact Nat.dvd_antisymm (Nat.dvd_gcd ((Nat.dvd_add_right (dvd_trans (Nat.gcd_dvd_right _ _) h2H)).mp (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd (Nat.dvd_add (dvd_trans (Nat.gcd_dvd_right _ _) h2H) (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
private theorem coprime_15015_of_prime_gt_13 {g : ℕ} (hg : g.Prime) (h13 : 13 < g) : Nat.Coprime g 15015 := by
  rw [show (15015 : ℕ) = 3 * (5 * (7 * (11 * 13))) by norm_num]
  exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes hg (by norm_num)).mpr (by linarith), Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes hg (by norm_num)).mpr (by linarith),
    Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes hg (by norm_num)).mpr (by linarith), Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes hg (by norm_num)).mpr (by linarith), (Nat.coprime_primes hg (by norm_num)).mpr (by linarith)⟩⟩⟩⟩
private theorem no_small_prime_dvd_of_coprime_15015 {x : ℕ} (hodd : ¬ 2 ∣ x) (hcop : Nat.Coprime x 15015) :
    ∀ q : ℕ, q.Prime → q ≤ 13 → ¬ q ∣ x := fun q hq hq13 hd => by
  have hq15 : q ∣ 15015 → False := fun h15 => by have hg := Nat.dvd_gcd hd h15; rw [hcop.gcd_eq_one] at hg; linarith [Nat.le_of_dvd zero_lt_one hg, hq.two_le]
  interval_cases q <;> first | (exfalso; norm_num at hq; done) | exact hodd hd | exact hq15 (by norm_num)

/-- **10. Formal Guardrail `GB-GUARD-FR-01` — `15,015 ∣ H` Unit Coprimality & Empty `LPF ≤ 13` Composite Reservoir:** -/
theorem gb_guard_fr_01_coprime_15015_and_empty_composite_reservoir {H : ℕ} (hH : 15015 ∣ H) :
    15015 = 3 * 5 * 7 * 11 * 13 ∧ Nat.Coprime 2 15015 ∧
    (∀ g : ℕ, g ≤ 2 * H → (Nat.Coprime (2 * H - g) 15015 ↔ Nat.Coprime g 15015)) ∧ (∀ g : ℕ, Nat.Coprime (2 * H + g) 15015 ↔ Nat.Coprime g 15015) ∧
    (1 ≤ H → Nat.Coprime (2 * H - 2) 15015 ∧ Nat.Coprime (2 * H + 2) 15015) ∧
    (∀ g : ℕ, g.Prime → 13 < g → g + 2 ≤ 2 * H → Nat.Coprime (2 * H - g) 15015 ∧ ¬ 2 ∣ (2 * H - g) ∧ 13 < (2 * H - g).minFac ∧
      (((2 * H - g).Prime ∨ (¬ (2 * H - g).Prime ∧ (2 * H - g).minFac ≤ 13)) ↔ (2 * H - g).Prime)) ∧
    (15015 ≤ H → ¬ H.Prime ∧ ¬ (2 * H - 3).Prime ∧ (17 ∣ H + 1 → 19 ∣ 2 * H - 1 → ¬ (H + 1).Prime ∧ ¬ (2 * (H + 1) - 3).Prime)) := by
  have hsub : ∀ g : ℕ, g ≤ 2 * H → (Nat.Coprime (2 * H - g) 15015 ↔ Nat.Coprime g 15015) := fun g hg => by unfold Nat.Coprime; rw [gcd_two_mul_sub_eq hH hg]
  have hadd : ∀ g : ℕ, Nat.Coprime (2 * H + g) 15015 ↔ Nat.Coprime g 15015 := fun g => by unfold Nat.Coprime; rw [gcd_two_mul_add_eq hH]
  refine ⟨by norm_num, by norm_num, hsub, hadd, fun h1 => ⟨(hsub 2 (by linarith)).mpr (by norm_num), (hadd 2).mpr (by norm_num)⟩, fun g hg h13 hle => ?_, fun hbig => ?_⟩
  · have hcop := (hsub g (by linarith)).mpr (coprime_15015_of_prime_gt_13 hg h13)
    have hodd_g : ¬ 2 ∣ g := fun hd => by linarith [(Nat.prime_dvd_prime_iff_eq (by norm_num) hg).mp hd]
    have hodd_x : ¬ 2 ∣ (2 * H - g) := fun hd => hodd_g (by rw [← Nat.sub_sub_self (by linarith : g ≤ 2 * H)]; exact Nat.dvd_sub (dvd_mul_right 2 H) hd)
    have hx2 : 2 ≤ 2 * H - g := by linarith [Nat.sub_add_cancel (by linarith : g ≤ 2 * H)]
    have hm13 : 13 < (2 * H - g).minFac := by by_contra hml; exact no_small_prime_dvd_of_coprime_15015 hodd_x hcop _ (Nat.minFac_prime (by linarith)) (le_of_not_gt hml) (Nat.minFac_dvd _)
    exact ⟨hcop, hodd_x, hm13, ⟨fun h => h.elim id (fun ⟨_, hle'⟩ => absurd hle' (not_le_of_gt hm13)), Or.inl⟩⟩
  · have h3H : 3 ∣ H := dvd_trans (by norm_num : 3 ∣ 15015) hH; have h3_2H3 : 3 ∣ 2 * H - 3 := Nat.dvd_sub (dvd_mul_of_dvd_right h3H 2) (dvd_refl 3)
    refine ⟨fun hp => by linarith [(Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3H],
      fun hp => by linarith [(Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3_2H3, Nat.sub_add_cancel (by linarith : 3 ≤ 2 * H)],
      fun h17 h19 => ⟨fun hp => by linarith [(Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h17], fun hp => by
        rw [show 2 * (H + 1) - 3 = 2 * H - 1 from Nat.sub_eq_of_eq_add (by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ 2 * H)])] at hp
        linarith [(Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h19, Nat.sub_add_cancel (by linarith : 1 ≤ 2 * H)]⟩⟩

/-- **11. Formal Guardrail `GB-GUARD-FR-01` — Same-Bank Twin-Prime Barrier & `27-M2b` Mod-3 Phase Lock:** -/
theorem gb_guard_fr_01_sameBank_twinPrime_barrier_and_mod3_lock {H g : ℕ}
    (hH : 15015 ∣ H) (hg : g.Prime) (h13 : 13 < g) (hle : g + 2 ≤ 2 * H) :
    let p := 2 * H - g
    (2 * (H + 1) - g = p + 2 ∧ p % 2 = 1 ∧ Nat.Coprime p (p + 2) ∧ Nat.Coprime (p + 2) (p + 4)) ∧
    (((p.Prime ∨ (¬ p.Prime ∧ p.minFac ≤ 13)) ∧ (2 * (H + 1) - g).Prime) → p.Prime ∧ (p + 2).Prime ∧ 13 < p ∧ Nat.Coprime p (p + 2)) ∧
    ((H + 1) % 3 = 1 ∧ (2 * (H + 1)) % 6 = 2 ∧ ¬ (Nat.Coprime (2 * (H + 1) - g) 6 ∧ Nat.Coprime (2 * (H + 2) - g) 6) ∧
      ∀ δ_L δ_U : ℤ, δ_L + δ_U = 2 → ((p + 2 : ℤ) % 6 = 1 ∨ (p + 2 : ℤ) % 6 = 5) → ((g : ℤ) % 6 = 1 ∨ (g : ℤ) % 6 = 5) →
        (((p + 2 : ℤ) + δ_L) % 6 = 1 ∨ ((p + 2 : ℤ) + δ_L) % 6 = 5) → (((g : ℤ) + δ_U) % 6 = 1 ∨ ((g : ℤ) + δ_U) % 6 = 5) →
        ∃ k : ℤ, δ_L = -2 + 6 * k ∧ δ_U = 4 - 6 * k) := by
  dsimp only; set p := 2 * H - g
  have hp_add : p + g = 2 * H := Nat.sub_add_cancel (by linarith); have hstep1 : 2 * (H + 1) - g = p + 2 := Nat.sub_eq_of_eq_add (by linarith)
  have hfr := (gb_guard_fr_01_coprime_15015_and_empty_composite_reservoir hH).2.2.2.2.2.1 g hg h13 hle
  have hp_odd : p % 2 = 1 := (Nat.mod_two_eq_zero_or_one p).resolve_left fun h => hfr.2.1 (Nat.dvd_of_mod_eq_zero h)
  have hzp := (three_frame_obstruction_disjointness_and_zero_persistence H 3 p).2.2.2.2 hp_odd
  have h3H : 3 ∣ H := dvd_trans (by norm_num : 3 ∣ 15015) hH
  have hH1_mod3 : (H + 1) % 3 = 1 := by obtain ⟨m, rfl⟩ := h3H; rw [show 3 * m + 1 = 1 + 3 * m by ring, Nat.add_mul_mod_self_left]
  have hE1_mod6 : (2 * (H + 1)) % 6 = 2 := by obtain ⟨m, rfl⟩ := h3H; rw [show 2 * (3 * m + 1) = 2 + 6 * m by ring, Nat.add_mul_mod_self_left]
  have hcop6_g : Nat.Coprime g 6 := Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes hg Nat.prime_two).mpr (by linarith), (Nat.coprime_primes hg Nat.prime_three).mpr (by linarith)⟩
  have hlock := (mod3_one_transport_phase_lock_and_step_disjointness hH1_mod3).2.2.1 g (by linarith) hcop6_g
  refine ⟨⟨hstep1, hp_odd, hzp.1, hzp.2.1⟩, fun ⟨hres, hp2⟩ => ?_, hH1_mod3, hE1_mod6, hlock.1, fun δ_L δ_U hδ hp6 hg6 hp6' hg6' => ?_⟩
  · have hpr : p.Prime := hfr.2.2.2.mp hres; exact ⟨hpr, hstep1 ▸ hp2, by linarith [hfr.2.2.1, Nat.Prime.minFac_eq hpr], hzp.1⟩
  · have hsumZ : (p + 2 : ℤ) + (g : ℤ) = ((2 * (H + 1) : ℕ) : ℤ) := by exact_mod_cast (by linarith : p + 2 + g = 2 * (H + 1))
    have hE1Z : ((2 * (H + 1) : ℕ) : ℤ) % 6 = 2 := by exact_mod_cast hE1_mod6
    exact (forced_mod3_phase_switch_two_arm_renewal_shears hE1Z hsumZ hp6 hg6 hδ hp6' hg6').2.2.1

-- SECTION 6: COMPACT MASTER CONFORMANCE BUNDLE (`def`, NOT `abbrev`, FOR `.olean` BUDGET)

/-- Compact `27-M5a` Saito v5 pure-discrete conformance summary bundle (`def`, not `abbrev`). -/
def SaitoV5PureDiscreteConformanceBundle : Prop :=
  (∀ (u : Fin 6 → ℚ) {B_a B_b L_a h_a h_b0 T_a T_b r Q_ex Q_cap : ℚ}, B_a = h_a + T_a → B_b = (h_b0 - Q_ex / 3) + T_b →
    T_b - T_a = -c6TranslateSum u 0 → 0 ≤ r → 2 * c6CollisionEnergy u ≤ r ^ 2 → L_a ≤ B_a → Q_ex ≤ Q_cap →
    L_a + (h_b0 - Q_cap / 3) - h_a - r ≤ L_a + (h_b0 - Q_ex / 3) - h_a - r ∧ L_a + (h_b0 - Q_ex / 3) - h_a - r ≤ B_b) ∧
  ((1576361 : ℚ) / 1000000 < saitoDensityMu ∧ ∀ δ : ℚ, 0 ≤ δ →
    (saitoDensityMu - saitoDensityTau * (1 - δ)) ^ 15 ≤ saitoDensityC ^ 15 * saitoDensityJ15 * δ ^ 14 → (13 : ℚ) / 500 < δ) ∧
  (∀ m k : ℕ, 1 ≤ k → k ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.range m → k ≤ S.card → ∀ i : ℕ, i < m → ∃ a ∈ S, i ≤ a + (m - k) ∧ a ≤ i + (m - k)) ∧
  (∀ k : ℚ, 0 < 2 - 81 * k ^ 3 / 128 ↔ 81 * k ^ 3 < 256) ∧
  (∀ H g : ℕ, 15015 ∣ H → g ≤ 2 * H → (Nat.Coprime (2 * H - g) 15015 ↔ Nat.Coprime g 15015))

/-- **12. Master Summary Theorem (`27-M5a`):** unconditional proof of `SaitoV5PureDiscreteConformanceBundle`. -/
theorem saitoV5_pureDiscrete_conformance_master_bundle : SaitoV5PureDiscreteConformanceBundle :=
  ⟨fun u {_ _ _ _ _ _ _ _ _ _} hBa hBb hT hr hEr hLa hQ =>
      let h := directAnchor_exactQ_transport_tightening_from_block_floor u hBa hBb hT hr hEr hLa hQ; ⟨h.2.2.2.1, h.2.2.2.2.2.2.2⟩,
    ⟨saitoV5_upperPinned_ibp_mean_lower.2.2.2, fun δ hδ0 hhol => (saitoV5_goldbach_residual_density_gt_13_500.2.2.2 δ hδ0 hhol).2⟩,
    fun _ _ hk1 hkm => (twoSided_block_anchor_spacing_and_sharpness hk1 hkm).1,
    fun k => (lmt_guard_12_reversal_witness_and_k_stabilization_mean.2.2.2.2.2.1 k).1,
    fun _ g hH hg => (gb_guard_fr_01_coprime_15015_and_empty_composite_reservoir hH).2.2.1 g hg⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SaitoV5ExactQTransportDensityAndGuardrailsBridge
