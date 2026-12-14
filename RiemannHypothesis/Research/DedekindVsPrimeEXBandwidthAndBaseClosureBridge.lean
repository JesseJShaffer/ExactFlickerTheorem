module

public import RiemannHypothesis.Research.LemniscateFourQuadFPSKAndDistributedDriftBridge
public import RiemannHypothesis.Research.NativeERHSiegelSplitPrimeAndSignedFLogGridBridge
public import RiemannHypothesis.Research.AllConductorSplitPrimeWindowAndHarmonicFloorBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.DedekindVsPrimeEXBandwidthAndBaseClosureBridge

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau (splitPrimeCountUpTo)
open ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate
  (EffectiveSplitPrimeDensityContract conditional_no_siegel_zero_of_split_prime_supply)
open ExactFlickerTheorem.RiemannHypothesis.Research.AllConductorSplitPrimeWindowAndHarmonicFloorBridge
  (splitWindowPrimes)
open ExactFlickerTheorem.RiemannHypothesis.Research.NativeERHSiegelSplitPrimeAndSignedFLogGridBridge
  (splitWindowPrimes_card_le_splitPrimeCountUpTo allConductor_splitPrime_discharges_siegel_supply_contract
   no_siegel_zero_of_inert_pileup_all_conductors_ge_8192 no_siegel_zero_of_real_inert_pileup_all_conductors_ge_8192)
open ExactFlickerTheorem.RiemannHypothesis.Research.LemniscateFourQuadFPSKAndDistributedDriftBridge
  (r36_guard_w1_01_poleKilled_uniform_vs_b7_decay_separation)

@[expose] public section

/-! # Run 26 (`27-M1a`) — Dedekind vs. `PrimeEX` Bandwidth, `0_arch` Cancellation, `ERH-GUARD-01` Base Closure & Harmonic Receivers
Quarantined `ℝ`/`ℂ` bridge (`LAW-5`, `< 400`L, `.olean < 170 KB`; lean imports only):
1. `R37-GUARD-W1-02`: Even-prime-power shift `Λ_Ded(p^m) - Λ_PX(p^m) = 2 Λ_ζ(p^(m/2)) 1_{2 ∣ m}` & off-line `Re(s) = 1/4` poles;
2. Exact completed Gamma cancellation `Λ_Ded(s) / ξ(2s) ∝ (D/4)^(s/2) PrimeEX(s)` (`0 · arch_lags`, pure `log(D/4)` vs. Dedekind `log(D/(4π²)) + 2 c_ψ`);
3. `ERH-GUARD-01`-tagged `3 ≤ D < 8192` interface bridge unifying cleanly with `24-M6`'s `D ≥ 8192` exclusion;
4. `Saito v4/v4.5` `D^4` `PrimeEX` quadratic lower bound, `Saito v3` 3-Geode `(4s + 4s²)h` & `FLog` rail `J` receivers, and parameterized `8 e^γ / 31` (`η_z = 31/4`) threshold. -/

-- SECTION 1: EXACT EVEN-PRIME-POWER SHIFT (`Dedekind` vs. `PrimeEX`) & `R37-GUARD-W1-02`

noncomputable def lambdaZetaPow (p m : ℕ) : ℝ := if m = 0 then 0 else Real.log (p : ℝ)
noncomputable def lambdaDed (χ : ℤ) (p m : ℕ) : ℝ := if m = 0 then 0 else (1 + (χ : ℝ) ^ m) * Real.log (p : ℝ)
noncomputable def lambdaPX (χ : ℤ) (p m : ℕ) : ℝ :=
  if m = 0 then 0
  else if χ = 1 then (if m % 2 = 1 then 2 * Real.log (p : ℝ) else 0)
  else if χ = -1 then 0
  else if χ = 0 then (if m % 2 = 1 then Real.log (p : ℝ) else -Real.log (p : ℝ))
  else ((1 + (χ : ℝ) ^ m) - if 2 ∣ m then 2 else 0) * Real.log (p : ℝ)

private lemma neg_one_pow_of_even {m : ℕ} (hm : 2 ∣ m) : (-1 : ℝ) ^ m = 1 := by
  rcases hm with ⟨k, rfl⟩; rw [pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]

private lemma neg_one_pow_of_odd {m : ℕ} (hm : m % 2 = 1) : (-1 : ℝ) ^ m = -1 := by
  have h := Nat.div_add_mod m 2; rw [hm] at h
  rw [← h, pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, pow_one]

/-- **Exact Even-Prime-Power Shift (`Λ_Ded(p^m) - Λ_PX(p^m) = 2 Λ_ζ(p^(m/2)) 1_{2 ∣ m}`):** -/
theorem dedekind_sub_primeEX_even_prime_power_shift
    {χ : ℤ} (hχ : χ = 1 ∨ χ = -1 ∨ χ = 0) (p : ℕ) :
    (∀ m : ℕ, 1 ≤ m → lambdaDed χ p m - lambdaPX χ p m = if 2 ∣ m then 2 * lambdaZetaPow p (m / 2) else 0) ∧
    (∀ k : ℕ, lambdaDed χ p (2 * k + 1) = lambdaPX χ p (2 * k + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → lambdaDed χ p (2 * k) - lambdaPX χ p (2 * k) = 2 * Real.log (p : ℝ) ∧
      (2 ≤ p → 0 < lambdaDed χ p (2 * k) - lambdaPX χ p (2 * k))) ∧
    (∀ m : ℕ, 1 ≤ m → lambdaPX (-1) p m = 0) ∧
    (∀ k : ℕ, lambdaPX 1 p (2 * k + 1) = 2 * Real.log (p : ℝ) ∧ (1 ≤ k → lambdaPX 1 p (2 * k) = 0) ∧
      lambdaPX 0 p (2 * k + 1) = Real.log (p : ℝ) ∧ (1 ≤ k → lambdaPX 0 p (2 * k) = -Real.log (p : ℝ))) := by
  have hmain : ∀ m : ℕ, 1 ≤ m →
      lambdaDed χ p m - lambdaPX χ p m = if 2 ∣ m then 2 * lambdaZetaPow p (m / 2) else 0 := fun m hm => by
    have hm0 : m ≠ 0 := Nat.ne_of_gt hm
    rcases Nat.mod_two_eq_zero_or_one m with hmod0 | hmod1
    · have heven : 2 ∣ m := Nat.dvd_of_mod_eq_zero hmod0
      have hdiv0 : m / 2 ≠ 0 := by
        rcases heven with ⟨k, rfl⟩; cases k with | zero => exact False.elim (hm0 rfl) | succ j =>
          rw [Nat.mul_div_cancel_left (j + 1) (by norm_num : 0 < 2)]; exact Nat.succ_ne_zero j
      have hne1 : m % 2 ≠ 1 := by rw [hmod0]; norm_num
      rcases hχ with rfl | rfl | rfl
      · simp [lambdaDed, lambdaPX, lambdaZetaPow, hm0, heven, hne1, hdiv0]; exact Or.inl (by norm_num)
      · simp [lambdaDed, lambdaPX, lambdaZetaPow, hm0, heven, hdiv0, neg_one_pow_of_even heven]; exact Or.inl (by norm_num)
      · simp [lambdaDed, lambdaPX, lambdaZetaPow, hm0, heven, hne1, hdiv0, zero_pow hm0]; ring
    · have hodd : ¬ 2 ∣ m := fun hd => by rw [Nat.mod_eq_zero_of_dvd hd] at hmod1; norm_num at hmod1
      rcases hχ with rfl | rfl | rfl
      · simp [lambdaDed, lambdaPX, hm0, hodd, hmod1]; ring
      · simp [lambdaDed, lambdaPX, hm0, hodd, neg_one_pow_of_odd hmod1]
      · simp [lambdaDed, lambdaPX, hm0, hodd, hmod1, zero_pow hm0]
  refine ⟨hmain, fun k => ?_, fun k hk => ?_, fun m hm => by simp [lambdaPX, Nat.ne_of_gt hm], fun k => ?_⟩
  · have hodd : ¬ 2 ∣ (2 * k + 1) := fun hd => by
      have hm1 : (2 * k + 1) % 2 = 1 := by rw [Nat.mul_add_mod]
      rw [Nat.mod_eq_zero_of_dvd hd] at hm1; norm_num at hm1
    have h := hmain (2 * k + 1) (Nat.succ_pos (2 * k)); rw [ite_eq_right hodd] at h; linarith
  · have h := hmain (2 * k) (by linarith)
    rw [ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k (by norm_num : 0 < 2), lambdaZetaPow, ite_eq_right (Nat.ne_of_gt hk)] at h
    exact ⟨h, fun hp2 => by rw [h]; exact mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hp2))⟩
  · have hodd_mod : (2 * k + 1) % 2 = 1 := by rw [Nat.mul_add_mod]
    exact ⟨by simp [lambdaPX, hodd_mod], fun hk => by simp [lambdaPX, show 2 * k ≠ 0 by linarith],
      by simp [lambdaPX, hodd_mod], fun hk => by simp [lambdaPX, show 2 * k ≠ 0 by linarith]⟩

/-- **`R37-GUARD-W1-02` Off-Critical-Line `Re(s) = 1/4` Pole & Bandwidth Growth Mechanism:** -/
theorem primeEX_inv_zeta2_offline_pole_and_cosh_growth :
    (∀ ρ : ℂ, 2 * (ρ / 2) = ρ ∧ (ρ / 2).re = ρ.re / 2 ∧
      (ρ.re = 1 / 2 → (ρ / 2).re = 1 / 4 ∧ (ρ / 2).re ≠ 1 / 2)) ∧
    2 * ((1 / 2 : ℝ) : ℂ) = 1 ∧
    (∀ u₁ u₂ : ℝ, 0 < u₁ → u₁ < u₂ →
      1 < Real.cosh ((1 / 4 : ℝ) * u₁) ∧ Real.cosh ((1 / 4 : ℝ) * u₁) < Real.cosh ((1 / 4 : ℝ) * u₂)) := by
  refine ⟨fun ρ => ?_, by push_cast; ring, fun u₁ u₂ hu₁ hlt => ?_⟩
  · have hre : (ρ / 2).re = ρ.re / 2 := by
      rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    exact ⟨by ring, hre, fun h => ⟨by rw [hre, h]; norm_num, by rw [hre, h]; norm_num⟩⟩
  · rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
    set t₁ : ℝ := Real.exp ((1 / 4 : ℝ) * u₁); set t₂ : ℝ := Real.exp ((1 / 4 : ℝ) * u₂)
    have ht₁_gt1 : 1 < t₁ := Real.one_lt_exp_iff.mpr (by linarith)
    have ht12 : t₁ < t₂ := Real.exp_lt_exp.mpr (by linarith)
    have ht₁_pos : 0 < t₁ := by linarith
    have ht₂_pos : 0 < t₂ := by linarith
    have h1 : (t₁ + t₁⁻¹) / 2 - 1 = (t₁ - 1) ^ 2 / (2 * t₁) := by field_simp [ht₁_pos.ne']; ring
    have h2 : (t₂ + t₂⁻¹) / 2 - (t₁ + t₁⁻¹) / 2 = (t₂ - t₁) * (t₁ * t₂ - 1) / (2 * t₁ * t₂) := by field_simp [ht₁_pos.ne', ht₂_pos.ne']; ring
    exact ⟨by linarith [div_pos (sq_pos_of_pos (by linarith : 0 < t₁ - 1)) (by linarith : 0 < 2 * t₁)],
      by linarith [div_pos (mul_pos (by linarith : 0 < t₂ - t₁) (by nlinarith : 0 < t₁ * t₂ - 1)) (by positivity : 0 < 2 * t₁ * t₂)]⟩

-- SECTION 2: EXACT COMPLETED GAMMA CANCELLATION `0_arch` (`log(D / 4)`)

noncomputable def dedekindArchConst (D c_psi : ℝ) : ℝ := Real.log (D / (4 * Real.pi ^ 2)) + 2 * c_psi
noncomputable def zeta2ArchConst (c_psi : ℝ) : ℝ := -2 * Real.log Real.pi + 2 * c_psi
noncomputable def primeEXArchConst (D : ℝ) : ℝ := Real.log (D / 4)
noncomputable def dedekindArchKernel (D c_psi k0 arch_lag : ℝ) : ℝ := dedekindArchConst D c_psi * k0 + arch_lag
noncomputable def zeta2ArchKernel (c_psi k0 arch_lag : ℝ) : ℝ := zeta2ArchConst c_psi * k0 + arch_lag
noncomputable def primeEXArchKernel (D k0 : ℝ) : ℝ := primeEXArchConst D * k0

/-- **Exact Multiplicative Gamma & `π^{-s}` Cancellation (`Λ_Ded(s) / ξ(2s) ∝ (D/4)^(s/2) PrimeEX(s)`):** -/
theorem completed_dedekind_div_xi2_exact_gamma_cancellation {D s : ℝ} (hD : 0 < D) :
    (∀ Γ_s : ℝ, Γ_s ≠ 0 → ((D / (4 * Real.pi ^ 2)) ^ (s / 2) * Γ_s) / (Real.pi ^ (-s) * Γ_s) = (D / 4) ^ (s / 2)) ∧
    (0 < s → ((D / (4 * Real.pi ^ 2)) ^ (s / 2) * Real.Gamma s) / (Real.pi ^ (-s) * Real.Gamma s) = (D / 4) ^ (s / 2)) := by
  have hgen : ∀ Γ_s : ℝ, Γ_s ≠ 0 → ((D / (4 * Real.pi ^ 2)) ^ (s / 2) * Γ_s) / (Real.pi ^ (-s) * Γ_s) = (D / 4) ^ (s / 2) := fun Γ_s hΓ => by
    have hpi : 0 < Real.pi := Real.pi_pos; have hpis : Real.pi ^ s ≠ 0 := (Real.rpow_pos_of_pos hpi s).ne'
    have hpi2 : (Real.pi ^ 2) ^ (s / 2) = Real.pi ^ s := by
      rw [← Real.rpow_two Real.pi, ← Real.rpow_mul hpi.le, show (2 : ℝ) * (s / 2) = s by ring]
    rw [show D / (4 * Real.pi ^ 2) = (D / 4) / (Real.pi ^ 2) by rw [div_div],
      Real.div_rpow (by positivity) (by positivity), hpi2, Real.rpow_neg hpi.le]; field_simp [hpis, hΓ]
  exact ⟨hgen, fun hs => hgen (Real.Gamma s) (Real.Gamma_pos_of_pos hs).ne'⟩

/-- **Exact `0_arch` Cancellation (`log(D/4)`) vs. Un-Divided Dedekind & Half-`Γ` Proxy Separation:** -/
theorem primeEX_zero_arch_cancellation_vs_dedekind_and_halfGamma_proxy
    {D : ℝ} (hD : 0 < D) (c_psi k0 arch_lag : ℝ) :
    dedekindArchConst D c_psi - zeta2ArchConst c_psi = primeEXArchConst D ∧
    dedekindArchKernel D c_psi k0 arch_lag - zeta2ArchKernel c_psi k0 arch_lag = primeEXArchKernel D k0 ∧
    primeEXArchKernel D k0 - ((Real.log (D / (4 * Real.pi)) + c_psi) * k0 + (1 / 2) * arch_lag) =
      (Real.log Real.pi - c_psi) * k0 - (1 / 2) * arch_lag ∧
    (primeEXArchKernel D k0 ≠ (Real.log (D / (4 * Real.pi)) + c_psi) * k0 + (1 / 2) * arch_lag ↔
      arch_lag ≠ 2 * (Real.log Real.pi - c_psi) * k0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlogD4pi2 : Real.log (D / (4 * Real.pi ^ 2)) = Real.log (D / 4) - 2 * Real.log Real.pi := by
    rw [show D / (4 * Real.pi ^ 2) = (D / 4) / (Real.pi ^ 2) by rw [div_div], Real.log_div (by positivity) (by positivity), Real.log_pow]; norm_num
  have hlogD4pi : Real.log (D / (4 * Real.pi)) = Real.log (D / 4) - Real.log Real.pi := by
    rw [show D / (4 * Real.pi) = (D / 4) / Real.pi by rw [div_div], Real.log_div (by positivity) hpi.ne']
  have hc : dedekindArchConst D c_psi - zeta2ArchConst c_psi = primeEXArchConst D := by
    unfold dedekindArchConst zeta2ArchConst primeEXArchConst; rw [hlogD4pi2]; ring
  have hk : dedekindArchKernel D c_psi k0 arch_lag - zeta2ArchKernel c_psi k0 arch_lag = primeEXArchKernel D k0 := by
    unfold dedekindArchKernel zeta2ArchKernel primeEXArchKernel; rw [← hc]; ring
  have hdiff : primeEXArchKernel D k0 - ((Real.log (D / (4 * Real.pi)) + c_psi) * k0 + (1 / 2) * arch_lag) =
      (Real.log Real.pi - c_psi) * k0 - (1 / 2) * arch_lag := by
    unfold primeEXArchKernel primeEXArchConst; rw [hlogD4pi]; ring
  exact ⟨hc, hk, hdiff, ⟨fun hne heq => hne (by linarith), fun hne heq => hne (by linarith)⟩⟩

-- SECTION 3: `ERH-GUARD-01` `3 ≤ D < 8192` FINITE-BASE INTERFACE BRIDGE INTO `24-M6`

/-- **`ERH-GUARD-01` Finite-Base Supply Interface (`3 ≤ D < 8192`):** -/
def ERHGuard01FiniteBaseSupplyContract : Prop :=
  ∀ D : ℕ, 3 ≤ D → D < 8192 → (∀ p : ℕ, Nat.Prime p → p % 2 = 1 → p ∣ D → ¬ p ^ 2 ∣ D) →
    (D : ℝ) ^ 2 / 1600 < ((splitWindowPrimes D).card : ℝ) ∧
    1 / (18720 * (D : ℝ) ^ 3) < ∑ p ∈ splitWindowPrimes D, (1 : ℝ) / (p : ℝ)

/-- **All-Conductor (`D ≥ 3`) Split-Prime Supply Bridge (`ERH-GUARD-01` Base ∪ `24-M6` `D ≥ 8192`):** -/
theorem allConductor_splitPrime_supply_ge_3_of_erhGuard01_base
    (h_base : ERHGuard01FiniteBaseSupplyContract) (D : ℕ) (hD : 3 ≤ D)
    (hsqf : ∀ p : ℕ, Nat.Prime p → p % 2 = 1 → p ∣ D → ¬ p ^ 2 ∣ D)
    (χ : ℕ → ℤ) (hχ_split : ∀ p ∈ splitWindowPrimes D, χ p = 1) :
    EffectiveSplitPrimeDensityContract χ (D ^ 6) (D ^ 2 / 1600) ∧
    EffectiveSplitPrimeDensityContract χ (D ^ 6) (D ^ 2 / 1600 + 1) ∧
    (D : ℝ) ^ 2 / 1600 < (splitPrimeCountUpTo χ (D ^ 6) : ℝ) ∧
    1 / (18720 * (D : ℝ) ^ 3) < ∑ p ∈ splitWindowPrimes D, (1 : ℝ) / (p : ℝ) := by
  by_cases h8192 : 8192 ≤ D
  · exact allConductor_splitPrime_discharges_siegel_supply_contract D h8192 hsqf χ hχ_split
  · obtain ⟨hcard_lt, hharm⟩ := h_base D hD (Nat.lt_of_not_ge h8192) hsqf
    have hreal_gt : (D : ℝ) ^ 2 / 1600 < (splitPrimeCountUpTo χ (D ^ 6) : ℝ) :=
      lt_of_lt_of_le hcard_lt (by exact_mod_cast splitWindowPrimes_card_le_splitPrimeCountUpTo hχ_split)
    have hdiv_le : ((D ^ 2 / 1600 : ℕ) : ℝ) ≤ (D : ℝ) ^ 2 / 1600 := by
      have hR : ((D ^ 2 / 1600 : ℕ) : ℝ) * 1600 ≤ (D : ℝ) ^ 2 := by exact_mod_cast Nat.div_mul_le_self (D ^ 2) 1600
      linarith
    have hsucc_le : D ^ 2 / 1600 + 1 ≤ splitPrimeCountUpTo χ (D ^ 6) :=
      Nat.succ_le_of_lt (by exact_mod_cast lt_of_le_of_lt hdiv_le hreal_gt)
    exact ⟨le_trans (Nat.le_succ _) hsucc_le, hsucc_le, hreal_gt, hharm⟩

/-- **All-Conductor (`D ≥ 3`) Siegel-Zero Exclusion Bridge (`ERH-GUARD-01` Base ∪ `24-M6`):** -/
theorem no_siegel_zero_of_inert_pileup_all_conductors_ge_3_of_erhGuard01_base
    (h_base : ERHGuard01FiniteBaseSupplyContract) (D : ℕ) (hD : 3 ≤ D)
    (hsqf : ∀ p : ℕ, Nat.Prime p → p % 2 = 1 → p ∣ D → ¬ p ^ 2 ∣ D)
    (χ : ℕ → ℤ) (hχ_split : ∀ p ∈ splitWindowPrimes D, χ p = 1) {L_at_beta : ℂ} :
    ((L_at_beta = 0 → splitPrimeCountUpTo χ (D ^ 6) < D ^ 2 / 1600 + 1) → L_at_beta ≠ 0) ∧
    ((L_at_beta = 0 → (splitPrimeCountUpTo χ (D ^ 6) : ℝ) ≤ (D : ℝ) ^ 2 / 1600) → L_at_beta ≠ 0) := by
  by_cases h8192 : 8192 ≤ D
  · exact ⟨no_siegel_zero_of_inert_pileup_all_conductors_ge_8192 D h8192 hsqf χ hχ_split,
      no_siegel_zero_of_real_inert_pileup_all_conductors_ge_8192 D h8192 hsqf χ hχ_split⟩
  · have hsup := allConductor_splitPrime_supply_ge_3_of_erhGuard01_base h_base D hD hsqf χ hχ_split
    exact ⟨fun h_int => conditional_no_siegel_zero_of_split_prime_supply h_int hsup.2.1,
      fun h_real h0 => by linarith [h_real h0, hsup.2.2.1]⟩

/-- **`ERH-GUARD-01` / `R37-GUARD-W1-01` Separation (`1 / (18720 D^3)` Decays Below Every Constant `c > 0`):** -/
theorem erhGuard01_inv_cube_floor_not_uniform_constant :
    (∀ c : ℝ, 0 < c → ∃ D : ℕ, 8192 ≤ D ∧ 1 / (18720 * (D : ℝ) ^ 3) < c) ∧
    (¬ ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 3 ≤ D → c ≤ 1 / (18720 * (D : ℝ) ^ 3)) := by
  have hsmall : ∀ c : ℝ, 0 < c → ∃ D : ℕ, 8192 ≤ D ∧ 1 / (18720 * (D : ℝ) ^ 3) < c := fun c hc => by
    obtain ⟨k, hk⟩ := (r36_guard_w1_01_poleKilled_uniform_vs_b7_decay_separation.2 c hc).2.2.2.2
    refine ⟨k + 8192, Nat.le_add_left 8192 k, lt_of_le_of_lt ?_ hk⟩
    set D : ℝ := ((k + 8192 : ℕ) : ℝ)
    have hD_ge : ((k + 1 : ℕ) : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast Nat.add_le_add_left (by norm_num : 1 ≤ 8192) k
    have hD_ge1 : (1 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast le_trans (by norm_num : 1 ≤ 8192) (Nat.le_add_left 8192 k)
    have hD2 : D ≤ D ^ 2 := by nlinarith
    have hD3 : D ≤ D ^ 3 := by nlinarith [show D ^ 3 = D * D ^ 2 by ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact ⟨hsmall, fun ⟨c, hc, hbd⟩ => by obtain ⟨D, hD8, hlt⟩ := hsmall c hc; linarith [hbd D (le_trans (by norm_num : 3 ≤ 8192) hD8)]⟩

-- SECTION 4: `D^4` `PrimeEX` SPLIT, QUADRATIC LOWER BOUND & FINSET PAIR/TRIPLE ENVELOPES (`Saito v4/v4.5`)

private lemma finset_sq_cube_multinomial (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ x ∈ P, w x) ^ 2 - ∑ x ∈ P, w x ^ 2 = 2 * ∑ x ∈ P, ∑ y ∈ P.filter (x < ·), w x * w y ∧
    (∑ x ∈ P, w x) ^ 3 - ∑ x ∈ P, w x ^ 3 =
      6 * (∑ x ∈ P, ∑ y ∈ P.filter (x < ·), ∑ z ∈ P.filter (y < ·), w x * w y * w z) +
      3 * (∑ x ∈ P, ∑ y ∈ P.filter (· ≠ x), w x ^ 2 * w y) := by
  induction P using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hmax a h)
    have hfa : (insert a s).filter (a < ·) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx =>
      (Finset.mem_insert.mp hx).elim (fun h => h ▸ lt_irrefl a) fun hxs => not_lt_of_gt (hmax x hxs)
    have hfx : ∀ x ∈ s, (insert a s).filter (x < ·) = insert a (s.filter (x < ·)) := fun x hx => by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hy, hxy⟩ => hy.elim Or.inl fun hys => Or.inr ⟨hys, hxy⟩, fun hy => hy.elim (fun hya => ⟨Or.inl hya, hya.symm ▸ hmax x hx⟩) fun ⟨hys, hxy⟩ => ⟨Or.inr hys, hxy⟩⟩
    have hne_a : (insert a s).filter (· ≠ a) = s := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hy, hne⟩ => hy.resolve_left hne, fun hys => ⟨Or.inr hys, ne_of_lt (hmax y hys)⟩⟩
    have hne_x : ∀ x ∈ s, (insert a s).filter (· ≠ x) = insert a (s.filter (· ≠ x)) := fun x hx => by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hy, hne⟩ => hy.elim Or.inl fun hys => Or.inr ⟨hys, hne⟩, fun hy => hy.elim (fun hya => ⟨Or.inl hya, hya.symm ▸ ne_of_gt (hmax x hx)⟩) fun ⟨hys, hne⟩ => ⟨Or.inr hys, hne⟩⟩
    have ha_flt : ∀ x, a ∉ s.filter (x < ·) := fun x h => ha (Finset.mem_filter.mp h).1
    have ha_ne : ∀ x, a ∉ s.filter (· ≠ x) := fun x h => ha (Finset.mem_filter.mp h).1
    have hP2 : ∑ x ∈ insert a s, ∑ y ∈ (insert a s).filter (x < ·), w x * w y = (∑ x ∈ s, ∑ y ∈ s.filter (x < ·), w x * w y) + w a * ∑ x ∈ s, w x := by
      rw [Finset.sum_insert ha, hfa, Finset.sum_empty, zero_add]
      have h1 : ∑ x ∈ s, ∑ y ∈ (insert a s).filter (x < ·), w x * w y = ∑ x ∈ s, (w x * w a + ∑ y ∈ s.filter (x < ·), w x * w y) :=
        Finset.sum_congr rfl fun x hx => by rw [hfx x hx, Finset.sum_insert (ha_flt x)]
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
    have hM : ∑ x ∈ insert a s, ∑ y ∈ (insert a s).filter (· ≠ x), w x ^ 2 * w y =
        (∑ x ∈ s, ∑ y ∈ s.filter (· ≠ x), w x ^ 2 * w y) + w a ^ 2 * (∑ x ∈ s, w x) + (∑ x ∈ s, w x ^ 2) * w a := by
      rw [Finset.sum_insert ha, hne_a, ← Finset.mul_sum]
      have h1 : ∑ x ∈ s, ∑ y ∈ (insert a s).filter (· ≠ x), w x ^ 2 * w y = ∑ x ∈ s, (w x ^ 2 * w a + ∑ y ∈ s.filter (· ≠ x), w x ^ 2 * w y) :=
        Finset.sum_congr rfl fun x hx => by rw [hne_x x hx, Finset.sum_insert (ha_ne x)]
      rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]; ring
    have hP3 : ∑ x ∈ insert a s, ∑ y ∈ (insert a s).filter (x < ·), ∑ z ∈ (insert a s).filter (y < ·), w x * w y * w z =
        (∑ x ∈ s, ∑ y ∈ s.filter (x < ·), ∑ z ∈ s.filter (y < ·), w x * w y * w z) + w a * ∑ x ∈ s, ∑ y ∈ s.filter (x < ·), w x * w y := by
      rw [Finset.sum_insert ha, hfa, Finset.sum_empty, zero_add]
      have hrew : ∑ x ∈ s, ∑ y ∈ (insert a s).filter (x < ·), ∑ z ∈ (insert a s).filter (y < ·), w x * w y * w z =
          ∑ x ∈ s, (w a * (∑ y ∈ s.filter (x < ·), w x * w y) + ∑ y ∈ s.filter (x < ·), ∑ z ∈ s.filter (y < ·), w x * w y * w z) :=
        Finset.sum_congr rfl fun x hx => by
          rw [hfx x hx, Finset.sum_insert (ha_flt x), hfa, Finset.sum_empty, zero_add]
          have hin : ∑ y ∈ s.filter (x < ·), ∑ z ∈ (insert a s).filter (y < ·), w x * w y * w z =
              ∑ y ∈ s.filter (x < ·), (w a * (w x * w y) + ∑ z ∈ s.filter (y < ·), w x * w y * w z) :=
            Finset.sum_congr rfl fun y hy => by rw [hfx y (Finset.mem_filter.mp hy).1, Finset.sum_insert (ha_flt y)]; ring
          rw [hin, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    exact ⟨by rw [Finset.sum_insert ha, Finset.sum_insert ha, hP2]; linear_combination ih.1,
      by rw [Finset.sum_insert ha, Finset.sum_insert ha, hP3, hM]; linear_combination ih.2 + 3 * w a * ih.1⟩

/-- **`Saito v4/v4.5` `D^4`-Bisected `PrimeEX` Decomposition & Quadratic Lower Bound:** -/
theorem primeEX_D4_split_quadratic_lower_bound
    {T_PX1 T_PX2 h₁ h₂ X R₃ : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hX_nn : 0 ≤ X) (hX_le : X ≤ h₁ * h₂)
    (hR₃_nn : 0 ≤ R₃) (hR₃_le : R₃ ≤ 2 * h₁ ^ 3)
    (hT1 : T_PX1 = 2 * h₁) (hT2 : T_PX2 = 2 * h₂ + 2 * h₁ ^ 2 + 4 * X + R₃) :
    1 + T_PX1 + T_PX2 = 1 + 2 * h₁ + 2 * h₂ + 2 * h₁ ^ 2 + 4 * X + R₃ ∧
    2 * h₂ + 2 * h₁ ^ 2 ≤ T_PX2 ∧ 0 < 2 + 4 * h₁ ∧
    T_PX2 - 2 * h₁ ^ 2 - 2 * h₁ ^ 3 ≤ (2 + 4 * h₁) * h₂ ∧
    max 0 ((T_PX2 - 2 * h₁ ^ 2 - 2 * h₁ ^ 3) / (2 + 4 * h₁)) ≤ h₂ ∧
    max 0 (T_PX2 - 2 * h₁ ^ 2 - 2 * h₁ ^ 3) / (2 + 4 * h₁) ≤ h₂ ∧
    (∀ X_s h_up w : ℝ, 0 < h₁ → X_s ≤ h₁ * h_up → w ≤ 4 * X_s → w / (4 * h₁) ≤ h_up) := by
  have hden : 0 < 2 + 4 * h₁ := by linarith
  have hclear : T_PX2 - 2 * h₁ ^ 2 - 2 * h₁ ^ 3 ≤ (2 + 4 * h₁) * h₂ := by nlinarith
  exact ⟨by rw [hT1, hT2]; ring, by linarith, hden, hclear, max_le hh₂ ((div_le_iff₀' hden).mpr hclear),
    (div_le_iff₀' hden).mpr (max_le (by nlinarith) hclear),
    fun X_s h_up w hpos hXs hw => (div_le_iff₀' (by linarith : 0 < 4 * h₁)).mpr (by nlinarith)⟩

/-- **Exact `Finset` `2 h₁²` Square+Distinct Split & Rank-3 Cube-Correction Envelope (`(4/3)h₁³ + (2/3)H₃ ≤ 2h₁³`):** -/
theorem primeEX_rank2_rank3_finset_envelopes (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) :
    let h₁ := ∑ p ∈ P, w p; let H₂ := ∑ p ∈ P, w p ^ 2; let H₃ := ∑ p ∈ P, w p ^ 3
    2 * h₁ ^ 2 = 2 * H₂ + 4 * ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), w a * w b ∧
    H₃ ≤ h₁ ^ 3 ∧ (4 / 3 : ℝ) * h₁ ^ 3 + (2 / 3 : ℝ) * H₃ ≤ 2 * h₁ ^ 3 := by
  dsimp only; obtain ⟨h2, h3⟩ := finset_sq_cube_multinomial P w
  have hd_nn : 0 ≤ ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), ∑ c ∈ P.filter (b < ·), w a * w b * w c :=
    Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun c hc =>
      mul_nonneg (mul_nonneg (hw a ha) (hw b (Finset.mem_filter.mp hb).1)) (hw c (Finset.mem_filter.mp hc).1)
  have hm_nn : 0 ≤ ∑ a ∈ P, ∑ b ∈ P.filter (· ≠ a), w a ^ 2 * w b :=
    Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => mul_nonneg (sq_nonneg (w a)) (hw b (Finset.mem_filter.mp hb).1)
  have hH3 : ∑ p ∈ P, w p ^ 3 ≤ (∑ p ∈ P, w p) ^ 3 := by linarith
  exact ⟨by linarith, hH3, by linarith⟩

-- SECTION 5: 3-GEODE HARMONIC & `FLog` RAIL RECEIVERS (`Saito v3/v4`)

/-- **`Saito v3` 3-Geode Factor-Incidence Harmonic Receiver (`∑_{n ∈ A} g(n)/n ≤ (4s + 4s²) h`):** -/
theorem threeGeode_factor_incidence_harmonic_receiver
    (A S_A : Finset ℕ) (sel : ℕ → ℕ) (g g_cof : ℕ → ℝ)
    (isRank1 : ℕ → Prop) [DecidablePred isRank1] {s h : ℝ} (hs : 0 ≤ s)
    (h_sel : ∀ n ∈ A, sel n ∈ S_A ∧ sel n ∣ n) (h_mult : ∀ n ∈ A, g n ≤ 2 * g_cof (n / sel n))
    (h_r1 : ∀ p ∈ S_A, ∑ m ∈ ((A.filter (fun n => sel n = p)).image (· / p)).filter isRank1, g_cof m / (m : ℝ) ≤ 2 * s)
    (h_r2 : ∀ p ∈ S_A, ∑ m ∈ ((A.filter (fun n => sel n = p)).image (· / p)).filter (fun m => ¬ isRank1 m), g_cof m / (m : ℝ) ≤ 2 * s ^ 2)
    (h_mass : ∑ p ∈ S_A, (1 : ℝ) / (p : ℝ) ≤ h) :
    0 ≤ h ∧ ∑ n ∈ A, g n / (n : ℝ) ≤ (4 * s + 4 * s ^ 2) * ∑ p ∈ S_A, (1 : ℝ) / (p : ℝ) ∧
    ∑ n ∈ A, g n / (n : ℝ) ≤ (4 * s + 4 * s ^ 2) * h ∧
    (∀ c : ℝ, 0 < s → c ≤ ∑ n ∈ A, g n / (n : ℝ) → c / (4 * s + 4 * s ^ 2) ≤ h) := by
  have hh : 0 ≤ h := le_trans (Finset.sum_nonneg fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg p)) h_mass
  have hfib : ∑ n ∈ A, g n / (n : ℝ) = ∑ p ∈ S_A, ∑ n ∈ A.filter (fun n => sel n = p), g n / (n : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (fun n hn => (h_sel n hn).1) (fun n => g n / (n : ℝ))).symm
  have hper_p : ∀ p ∈ S_A,
      ∑ n ∈ A.filter (fun n => sel n = p), g n / (n : ℝ) ≤ (1 : ℝ) / (p : ℝ) * (4 * s + 4 * s ^ 2) := fun p hp => by
    set Fp := A.filter (fun n => sel n = p)
    have hrew : ∑ n ∈ Fp, g n / (n : ℝ) = (1 : ℝ) / (p : ℝ) * ∑ n ∈ Fp, g n / ((n / p : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
      have hdvd : p ∣ n := (Finset.mem_filter.mp hn).2 ▸ (h_sel n (Finset.mem_filter.mp hn).1).2
      rw [show (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) by exact_mod_cast (Nat.mul_div_cancel' hdvd).symm]; ring
    have hstep1 : ∑ n ∈ Fp, g n / ((n / p : ℕ) : ℝ) ≤ 2 * ∑ n ∈ Fp, g_cof (n / p) / ((n / p : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
      have hgn : g n ≤ 2 * g_cof (n / p) := (Finset.mem_filter.mp hn).2 ▸ h_mult n (Finset.mem_filter.mp hn).1
      linarith [div_le_div_of_nonneg_right hgn (Nat.cast_nonneg (n / p)),
        show (2 * g_cof (n / p)) / ((n / p : ℕ) : ℝ) = 2 * (g_cof (n / p) / ((n / p : ℕ) : ℝ)) by ring]
    have hinj : Set.InjOn (· / p) (Fp : Set ℕ) := fun n₁ h₁ n₂ h₂ hdiv => by
      dsimp only at hdiv
      have hd₁ : p ∣ n₁ := (Finset.mem_filter.mp h₁).2 ▸ (h_sel n₁ (Finset.mem_filter.mp h₁).1).2
      have hd₂ : p ∣ n₂ := (Finset.mem_filter.mp h₂).2 ▸ (h_sel n₂ (Finset.mem_filter.mp h₂).1).2
      rw [← Nat.mul_div_cancel' hd₁, hdiv, Nat.mul_div_cancel' hd₂]
    have himg : ∑ n ∈ Fp, g_cof (n / p) / ((n / p : ℕ) : ℝ) = ∑ m ∈ Fp.image (· / p), g_cof m / (m : ℝ) :=
      (Finset.sum_image (f := fun m : ℕ => g_cof m / (m : ℝ)) hinj).symm
    have hsplit : ∑ m ∈ Fp.image (· / p), g_cof m / (m : ℝ) ≤ 2 * s + 2 * s ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Fp.image (· / p)) isRank1 (fun m => g_cof m / (m : ℝ))]
      exact add_le_add (h_r1 p hp) (h_r2 p hp)
    rw [hrew]; exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg zero_le_one (Nat.cast_nonneg p))
  have hbd1 : ∑ n ∈ A, g n / (n : ℝ) ≤ (4 * s + 4 * s ^ 2) * ∑ p ∈ S_A, (1 : ℝ) / (p : ℝ) := by
    rw [hfib, mul_comm, Finset.sum_mul]; exact Finset.sum_le_sum hper_p
  have hbd2 : ∑ n ∈ A, g n / (n : ℝ) ≤ (4 * s + 4 * s ^ 2) * h := le_trans hbd1 (mul_le_mul_of_nonneg_left h_mass (by nlinarith))
  exact ⟨hh, hbd1, hbd2, fun c hs_pos hc => (div_le_iff₀' (by nlinarith : 0 < 4 * s + 4 * s ^ 2)).mpr (le_trans hc hbd2)⟩

/-- **`Saito v3` `FLog` Rail Receiver (`J ≤ 4 (h² - H₂) + (4/3) (h³ - H₃)`):** -/
theorem flog_rail_receiver_pair_triple_bound (P : Finset ℕ) (w : ℕ → ℝ) :
    let h := ∑ p ∈ P, w p; let H₂ := ∑ p ∈ P, w p ^ 2; let H₃ := ∑ p ∈ P, w p ^ 3
    let T_pair := ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), w a * w b
    let T_dist := ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), ∑ c ∈ P.filter (b < ·), w a * w b * w c
    let T_mix := ∑ a ∈ P, ∑ b ∈ P.filter (· ≠ a), w a ^ 2 * w b
    (4 * (h ^ 2 - H₂) = 8 * T_pair ∧ (4 / 3 : ℝ) * (h ^ 3 - H₃) = 8 * T_dist + 4 * T_mix) ∧
    (∀ Y a b : ℝ, 1 < Y → Y < a → a < b → a * b ≤ Y ^ 4 →
      0 < Real.log (b / a) / Real.log Y ∧ Real.log (b / a) / Real.log Y < 2) ∧
    (∀ Y a b c : ℝ, 1 < Y → Y < a → a ≤ b → b ≤ c → a * b * c ≤ Y ^ 4 →
      0 ≤ Real.log (c / a) / Real.log Y ∧ Real.log (c / a) / Real.log Y < 1) ∧
    (∀ J J₂ J₃ : ℝ, J = J₂ + J₃ → J₂ ≤ 8 * T_pair → J₃ ≤ 8 * T_dist + 4 * T_mix →
      J ≤ 4 * (h ^ 2 - H₂) + (4 / 3 : ℝ) * (h ^ 3 - H₃)) := by
  dsimp only; obtain ⟨h2, h3⟩ := finset_sq_cube_multinomial P w
  refine ⟨⟨by linarith, by linarith⟩, fun Y a b hY1 hYa hab hclip => ?_,
    fun Y a b c hY1 hYa hab hbc hclip => ?_, fun J J₂ J₃ hJ hJ2 hJ3 => by linarith⟩
  · have hlogY : 0 < Real.log Y := Real.log_pos hY1; have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hY2_lt : Y ^ 2 < a ^ 2 := by nlinarith
    have hY4_lt : Y ^ 4 < Y ^ 2 * a ^ 2 := by linarith [mul_lt_mul_of_pos_left hY2_lt (sq_pos_of_pos (by linarith : 0 < Y)), show Y ^ 4 = Y ^ 2 * Y ^ 2 by ring]
    have hlog := Real.log_lt_log (div_pos hb_pos ha_pos) ((div_lt_iff₀ ha_pos).mpr (by nlinarith : b < Y ^ 2 * a))
    rw [Real.log_pow] at hlog; norm_num at hlog
    exact ⟨div_pos (Real.log_pos ((one_lt_div ha_pos).mpr hab)) hlogY, (div_lt_iff₀ hlogY).mpr (by linarith)⟩
  · have hlogY : 0 < Real.log Y := Real.log_pos hY1; have ha_pos : 0 < a := by linarith
    have hc_pos : 0 < c := by linarith
    have hY2_lt : Y ^ 2 < a ^ 2 := by nlinarith
    have hY3_lt : Y ^ 3 < a ^ 2 * b := by
      linarith [mul_lt_mul_of_pos_right hY2_lt (by linarith : 0 < Y), mul_lt_mul_of_pos_left (by linarith : Y < b) (sq_pos_of_pos ha_pos), show Y ^ 3 = Y ^ 2 * Y by ring]
    have hY4_lt : Y ^ 4 < Y * (a ^ 2 * b) := by linarith [mul_lt_mul_of_pos_left hY3_lt (by linarith : 0 < Y), show Y ^ 4 = Y * Y ^ 3 by ring]
    have hc_lt : c < Y * a := by have hab_pos : 0 < a * b := mul_pos ha_pos (by linarith); nlinarith [show a * b * (Y * a) = Y * (a ^ 2 * b) by ring]
    exact ⟨div_nonneg (Real.log_nonneg ((one_le_div ha_pos).mpr (le_trans hab hbc))) hlogY.le,
      (div_lt_iff₀ hlogY).mpr (by simpa using Real.log_lt_log (div_pos hc_pos ha_pos) ((div_lt_iff₀ ha_pos).mpr hc_lt))⟩

-- SECTION 6: PARAMETERIZED `8 e^γ / 31` EULER-PRODUCT THRESHOLD (`η_z = 31/4`)

/-- **Parameterized `8 e^γ / 31` Euler-Product Threshold & `η_z = 31/4` Leading-Term Comparison:** -/
theorem euler_product_threshold_eight_egamma_div_31 {eγ : ℝ} (heγ : 0 < eγ) :
    (∀ η_z : ℝ, 0 < η_z → (8 * eγ / 31 < 2 * eγ / η_z ↔ η_z < 31 / 4) ∧
      (2 * eγ / η_z = 8 * eγ / 31 ↔ η_z = 31 / 4) ∧ (2 * eγ / η_z < 8 * eγ / 31 ↔ 31 / 4 < η_z)) ∧
    (∀ η_z : ℝ, 10 ≤ η_z → 2 * eγ / η_z < 8 * eγ / 31) ∧
    (1781 / 1000 < eγ → eγ < 1782 / 1000 → 459 / 1000 < 8 * eγ / 31 ∧ 8 * eγ / 31 < 460 / 1000) := by
  have hcmp : ∀ η_z : ℝ, 0 < η_z → (8 * eγ / 31 < 2 * eγ / η_z ↔ η_z < 31 / 4) ∧
      (2 * eγ / η_z = 8 * eγ / 31 ↔ η_z = 31 / 4) ∧ (2 * eγ / η_z < 8 * eγ / 31 ↔ 31 / 4 < η_z) := fun η_z hη =>
    ⟨by rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 31) hη]; exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
     by rw [div_eq_div_iff hη.ne' (by norm_num : (31 : ℝ) ≠ 0)]; exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
     by rw [div_lt_div_iff₀ hη (by norm_num : (0 : ℝ) < 31)]; exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩
  exact ⟨hcmp, fun η_z h10 => (hcmp η_z (by linarith)).2.2.mpr (by linarith), fun hlo hhi => ⟨by linarith, by linarith⟩⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.DedekindVsPrimeEXBandwidthAndBaseClosureBridge
