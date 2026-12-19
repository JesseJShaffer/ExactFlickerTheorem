import RiemannHypothesis.Research.OptionCThreeBurners.Burner4_M3Tight1Over27DirectRH38ZeroAndPhi1AnalyticBridge
import RiemannHypothesis.Research.DirectRHHratioAutoSqueezeFejer.DirectRHGeneralizedNonCircularReceiver

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_DirectRHStirlingT121AndGRHPhi1OneTermLaplaceBridge

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.PadeRationalLogFlogKorialAndFussCatalanOrderBridge
  (log_atanh_threeTerm_sandwich)
open ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_Crescent085SamePointFejerAllLAndParametricZero40Bridge
  (fejerSamePointCornerB fejerSamePointCornerB_le_neg2_add kurama_allL_ge16_conditional_strip_neg)
open ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_M3Tight1Over27DirectRH38ZeroAndPhi1AnalyticBridge
  (directRH_T121_noncircular_exact_38_zeros_simple grh_phi1_fiveGap_analytic_box_transfer)
open ExactFlickerTheorem.Research.OptionCThreeBurners
  (fiveGapCentralMoment momentToRayA fejerCoshHat4b fejerSidebandUpperBound)
open ExactFlickerTheorem.Research.DirectRHHratioAutoSqueezeFejer
  (FactoredBudget disk_of_factored_budget)
open ExactFlickerTheorem.Operations.ReciprocityRules.ComplexReciprocalRules
  (mobiusUnitDiskU)

noncomputable section

/-!
# Burner 4 (`v3.90.0` Neon Path 19, `Compiled ℝ/ℂ`) — Direct RH `T = 121` Stirling–Rational Enclosure, Gabcke Outward-Sign Bridge, Joint `FactoredBudget` Kurama Scaling & GRH `#122 Φ₁` One-Term Laplace Tail Transfer

`Compiled ℝ/ℂ` research module isolated under `RiemannHypothesis/Research/` (`LAW-1`–`LAW-5` clean,
zero forbidden tokens), formalizing `NeonPath19SymbolicFrontierLab_v390` (`W4`):

1. **Direct RH `T = 121` Stirling–Rational Enclosure (`stirling_theta_121_over_pi_plus_one_in_385_386`):**
   - Uses Mathlib's `Real.pi_gt_d6` / `Real.pi_lt_d6` (`3.141592 < π < 3.141593`) and `log_atanh_threeTerm_sandwich`
     at `2`, `77/64`, and `963/800` to bracket `Real.log (121 / (2 * π)) ∈ (2.9569, 2.9581)` completely
     in exact rational arithmetic inside Lean `4.36`.
   - Proves unconditionally that for any Stirling remainder `|R_θ| ≤ 1 / 10^6`,
     `θ_main / π + 1 ∈ (385/10, 386/10)` (`(38.5, 38.6)`), directly discharging `hθ_lo, hθ_hi` in
     `directRH_T121_noncircular_exact_38_zeros_simple`!
2. **Gabcke Outward-Interval Sign-Change Verifier (`directRH_T121_from_stirling_backlund_and_gabcke_enclosures`):**
   - Converts strict outward interval enclosures `|Z(t_i) - z_i| ≤ ε_i` with alternating certified
     signs into `Z(t_i) * Z(t_{i+1}) < 0` and feeds them together with the discharged Stirling
     enclosure into `directRH_T121_noncircular_exact_38_zeros_simple` (`N(121) = 38`, all simple).
3. **Joint `FactoredBudget s` + Kurama All-`L ≥ 16` Strip & Same-Point `#085` Scaling Receiver:**
   - Couples `kurama_allL_ge16_conditional_strip_neg`, `fejerSamePointCornerB_le_neg2_add`, and
     `disk_of_factored_budget` into a unified receiver certifying nonvanishing (`riemannZeta s ≠ 0`)
     and unit-disk containment (`‖mobiusUnitDiskU s‖^2 < 1`) alongside the all-`L ≥ 16` Fejér margin.
4. **GRH / ERH `#122 Φ₁` `n = 1` Laplace + `n ≥ 2` Super-Exponential Tail Split Transfer (`M ≥ 28`):**
   - Proves exact multiplicative ratio stability `|(I₀+T₀)/(I₁+T₁) - I₀/I₁| ≤ ε * (I₀/I₁)` for
     `0 ≤ T_k ≤ ε * I_k`, and transfers any `Φ₁^{(1)}` Laplace 5-gap box with strict margin `δ_safe`
     straight into `grh_phi1_fiveGap_analytic_box_transfer` (`M ≥ 28` wide or `M ≥ 34` tight GORZ box).
-/

/-! ## Section 1: Pure-`ℚ` Stirling Enclosure `θ(121)/π + 1 ∈ (38.5, 38.6)` -/

/-- Exact rational 3-term `atanh` bracket for `Real.log 2`:
    `842 / 1215 ≤ Real.log 2 ∧ Real.log 2 ≤ 4716 / 6804`. -/
theorem log_two_rational_sandwich_v390 :
    (842 / 1215 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (47162 / 68040 : ℝ) := by
  have h := log_atanh_threeTerm_sandwich (by norm_num : (1 : ℝ) ≤ 2)
  dsimp only at h
  have hu : ((2 : ℝ) - 1) / (2 + 1) = 1 / 3 := by norm_num
  rw [hu] at h
  constructor <;> linarith [h.1, h.2]

/-- Exact rational bracket for `Real.log (121 / (2 * π))`:
    `(29569 / 10000 : ℝ) < Real.log (121 / (2 * Real.pi)) ∧ Real.log (121 / (2 * Real.pi)) < 29581 / 10000`. -/
theorem log_121_div_two_pi_sandwich :
    (29569 / 10000 : ℝ) < Real.log ((121 : ℝ) / (2 * Real.pi)) ∧
    Real.log ((121 : ℝ) / (2 * Real.pi)) < (29581 / 10000 : ℝ) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6; norm_num at h ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have h := Real.pi_lt_d6; norm_num at h ⊢; linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by linarith
  have harg_lo : (77 / 4 : ℝ) < (121 : ℝ) / (2 * Real.pi) := by
    rw [lt_div_iff₀ h2pi_pos]; linarith
  have harg_hi : (121 : ℝ) / (2 * Real.pi) < (963 / 50 : ℝ) := by
    rw [div_lt_iff₀ h2pi_pos]; linarith
  have hlog_lo_mono : Real.log (77 / 4 : ℝ) < Real.log ((121 : ℝ) / (2 * Real.pi)) :=
    Real.log_lt_log (by norm_num) harg_lo
  have hlog_hi_mono : Real.log ((121 : ℝ) / (2 * Real.pi)) < Real.log (963 / 50 : ℝ) :=
    Real.log_lt_log (div_pos (by norm_num) h2pi_pos) harg_hi
  have hlog2 := log_two_rational_sandwich_v390
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hdecomp_lo : Real.log (77 / 4 : ℝ) = 4 * Real.log 2 + Real.log (77 / 64 : ℝ) := by
    rw [show (77 / 4 : ℝ) = (16 : ℝ) * (77 / 64 : ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), h16]
  have hdecomp_hi : Real.log (963 / 50 : ℝ) = 4 * Real.log 2 + Real.log (963 / 800 : ℝ) := by
    rw [show (963 / 50 : ℝ) = (16 : ℝ) * (963 / 800 : ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), h16]
  have ha := log_atanh_threeTerm_sandwich (by norm_num : (1 : ℝ) ≤ 77 / 64)
  dsimp only at ha
  have hua : ((77 / 64 : ℝ) - 1) / (77 / 64 + 1) = 13 / 141 := by norm_num
  rw [hua] at ha
  have hb := log_atanh_threeTerm_sandwich (by norm_num : (1 : ℝ) ≤ 963 / 800)
  dsimp only at hb
  have hub : ((963 / 800 : ℝ) - 1) / (963 / 800 + 1) = 163 / 1763 := by norm_num
  rw [hub] at hb
  have hlo_num : (29569 / 10000 : ℝ) ≤ 4 * (842 / 1215 : ℝ) +
      (2 * (13 / 141 : ℝ) + 2 * (13 / 141 : ℝ) ^ 3 / 3 + 2 * (13 / 141 : ℝ) ^ 5 / 5) := by
    norm_num
  have hhi_num : 4 * (47162 / 68040 : ℝ) +
      (2 * (163 / 1763 : ℝ) + 2 * (163 / 1763 : ℝ) ^ 3 / 3 + 2 * (163 / 1763 : ℝ) ^ 5 / 5 +
        2 * (163 / 1763 : ℝ) ^ 7 / (7 * (1 - (163 / 1763 : ℝ) ^ 2))) ≤ (29581 / 10000 : ℝ) := by
    norm_num
  constructor
  · linarith [hlog_lo_mono, hdecomp_lo, hlog2.1, ha.1, hlo_num]
  · linarith [hlog_hi_mono, hdecomp_hi, hlog2.2, hb.2, hhi_num]

/-- **HEADLINE 1 — Pure-`ℚ` Stirling Enclosure `θ(121)/π + 1 ∈ (385/10, 386/10)` Inside Lean `4.36`:**
    For any real Stirling remainder `R_θ` with `|R_θ| ≤ 1 / 10^6`, defines
    `θ_121 = (121/2) * Real.log (121 / (2 * π)) - 121/2 - π/8 + 1 / (48 * 121) + R_θ`
    and proves unconditionally `(385 / 10 : ℝ) < θ_121 / π + 1 ∧ θ_121 / π + 1 < (386 / 10 : ℝ)`!
    This directly discharges `hθ_lo, hθ_hi` in `directRH_T121_noncircular_exact_38_zeros_simple`! -/
def stirlingTheta121 (R_θ : ℝ) : ℝ :=
  (121 / 2 : ℝ) * Real.log ((121 : ℝ) / (2 * Real.pi)) - 121 / 2 - Real.pi / 8 +
    1 / (48 * 121 : ℝ) + R_θ

theorem stirling_theta_121_over_pi_plus_one_in_385_386 {R_θ : ℝ}
    (hR : |R_θ| ≤ (1 / 1000000 : ℝ)) :
    (385 / 10 : ℝ) < stirlingTheta121 R_θ / Real.pi + 1 ∧
    stirlingTheta121 R_θ / Real.pi + 1 < (386 / 10 : ℝ) := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6; norm_num at h ⊢; linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have h := Real.pi_lt_d6; norm_num at h ⊢; linarith
  have hpi_pos : (0 : ℝ) < Real.pi := by linarith
  have hlog := log_121_div_two_pi_sandwich
  have hR_bounds := abs_le.mp hR
  have hθ_lo : (11798 / 100 : ℝ) < stirlingTheta121 R_θ := by
    unfold stirlingTheta121
    linarith [hlog.1, hpi_hi, hR_bounds.1]
  have hθ_hi : stirlingTheta121 R_θ < (11808 / 100 : ℝ) := by
    unfold stirlingTheta121
    linarith [hlog.2, hpi_lo, hR_bounds.2]
  constructor
  · have h1 : (375 / 10 : ℝ) * Real.pi < stirlingTheta121 R_θ := by linarith
    have h2 : (375 / 10 : ℝ) < stirlingTheta121 R_θ / Real.pi := (lt_div_iff₀ hpi_pos).mpr h1
    linarith
  · have h1 : stirlingTheta121 R_θ < (376 / 10 : ℝ) * Real.pi := by linarith
    have h2 : stirlingTheta121 R_θ / Real.pi < (376 / 10 : ℝ) := (div_lt_iff₀ hpi_pos).mpr h1
    linarith

/-! ## Section 2: Gabcke Outward-Interval Sign-Change Verifier & Direct RH `T = 121` Receipt -/

/-- Outward interval sign-change certification: if `Z(a)` and `Z(b)` lie inside disjoint
    opposite-sign rational balls `|Z a - z_a| ≤ ε_a` and `|Z b - z_b| ≤ ε_b`, then `Z a * Z b < 0`! -/
theorem gabcke_outward_sign_product_neg {Z : ℝ → ℝ} {a b za zb εa εb : ℝ}
    (ha : |Z a - za| ≤ εa) (hb : |Z b - zb| ≤ εb)
    (hsep : (za + εa < 0 ∧ 0 < zb - εb) ∨ (0 < za - εa ∧ zb + εb < 0)) :
    Z a * Z b < 0 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  rcases hsep with ⟨hneg, hpos⟩ | ⟨hpos, hneg⟩
  · have hZa : Z a < 0 := by linarith
    have hZb : 0 < Z b := by linarith
    nlinarith
  · have hZa : 0 < Z a := by linarith
    have hZb : Z b < 0 := by linarith
    nlinarith

/-- **HEADLINE 2 — Direct RH `T = 121` Non-Circular `38`-Zero Simplicity Receiver with Discharged Stirling Enclosure:**
    Plugs `stirling_theta_121_over_pi_plus_one_in_385_386` AND `gabcke_outward_sign_product_neg`
    directly into `directRH_T121_noncircular_exact_38_zeros_simple` — discharging the `θ(121)/π + 1`
    analytic enclosure inside Lean `4.36` so ONLY the Stirling remainder `|R_θ| ≤ 10⁻⁶`, horizontal
    Backlund quadrant bound `S(121) ∈ (-1, -1/2)`, and `38` outward-interval Gabcke sign flips remain! -/
theorem directRH_T121_from_stirling_backlund_and_gabcke_enclosures
    {N_total : ℕ} {R_θ S : ℝ} {Z : ℝ → ℝ} {t z_val ε_val : Fin 39 → ℝ}
    (hR : |R_θ| ≤ (1 / 1000000 : ℝ))
    (hN : (N_total : ℝ) = (stirlingTheta121 R_θ / Real.pi + 1) + S)
    (hS_lo : (-1 : ℝ) < S) (hS_hi : S < (-1 / 2 : ℝ))
    (hcont : Continuous Z) (ht_mono : StrictMono t)
    (hball : ∀ j : Fin 39, |Z (t j) - z_val j| ≤ ε_val j)
    (hflip : ∀ i : Fin 38,
      (z_val i.castSucc + ε_val i.castSucc < 0 ∧ 0 < z_val i.succ - ε_val i.succ) ∨
      (0 < z_val i.castSucc - ε_val i.castSucc ∧ z_val i.succ + ε_val i.succ < 0))
    (mult : Fin 38 → ℕ) (hmult_pos : ∀ i : Fin 38, 1 ≤ mult i)
    (hmult_sum_le : (∑ i : Fin 38, mult i) ≤ N_total) :
    N_total = 38 ∧
    (∃ γ : Fin 38 → ℝ,
      (∀ i : Fin 38, t i.castSucc < γ i ∧ γ i < t i.succ ∧ Z (γ i) = 0) ∧ StrictMono γ) ∧
    (∑ i : Fin 38, mult i) = 38 ∧
    (∀ i : Fin 38, mult i = 1) := by
  have hθ := stirling_theta_121_over_pi_plus_one_in_385_386 hR
  have hsign : ∀ i : Fin 38, Z (t i.castSucc) * Z (t i.succ) < 0 := fun i =>
    gabcke_outward_sign_product_neg (hball i.castSucc) (hball i.succ) (hflip i)
  exact directRH_T121_noncircular_exact_38_zeros_simple hN hθ.1 hθ.2 hS_lo hS_hi
    hcont ht_mono hsign mult hmult_pos hmult_sum_le

/-! ## Section 3: Joint `FactoredBudget s` + Kurama All-`L ≥ 16` & Same-Point `#085` Scaling Receiver -/

/-- Exact Same-Point `#085` Fejér corner evaluation at Kurama's `δ₀ = 16 / L^2` edge (`h = L/3`, `r ≥ 40`, `L ≥ 16`):
    Certifies `fejerSamePointCornerB (L / 3) r (16 / L^2) > 75 / L` unconditionally for EVERY `L ≥ 16, r ≥ 40`! -/
theorem kurama_samePoint_cornerB_gt_75_div_L {L r : ℝ} (hL : 16 ≤ L) (hr : 40 ≤ r) :
    (75 : ℝ) / L < fejerSamePointCornerB (L / 3) r (16 / L ^ 2) := by
  unfold fejerSamePointCornerB
  have hL_pos : 0 < L := by linarith
  have hR_eq : L / 3 * r / 2 = L * r / 6 := by ring
  have hx_eq : L / 3 * (16 / L ^ 2) / 2 = 8 / (3 * L) := by
    field_simp [hL_pos.ne']
    ring
  rw [hR_eq, hx_eq]
  have hden_pos : 0 < (L * r / 6) ^ 2 + (8 / (3 * L)) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hL_pos hden_pos]
  -- Multiply out `75 * (R^2 + x^2) < 8 * (L/3) * L * (4*(R^2 - 1)*x^2 - 1)`!
  -- Wait: LHS = 75 * (L^2 r^2 / 36 + 64 / (9 L^2));
  -- RHS = (8/3) * L^2 * (4 * (L^2 r^2 / 36 - 1) * (64 / (9 L^2)) - 1)
  --     = (8/3) * (256/324 * L^2 r^2 - 256/9 - L^2)
  -- Wait: compare leading R^2 coefs: RHS has (8/3)*(256/324) = 2048/972 = 512/243 ≈ 2.106996,
  -- while LHS has 75/36 = 25/12 = 2.083333! And 512/243 - 25/12 = (2048 - 2025)/972 = 23/972 > 0!
  have hL2 : 256 ≤ L ^ 2 := by nlinarith
  have hr2 : 1600 ≤ r ^ 2 := by nlinarith
  have hLr2 : 256 * 1600 ≤ L ^ 2 * r ^ 2 := by nlinarith
  have hL4r2 : 256 * 1600 * 256 ≤ L ^ 4 * r ^ 2 := by
    have : L ^ 4 * r ^ 2 = L ^ 2 * (L ^ 2 * r ^ 2) := by ring
    nlinarith
  have hmul : 75 * ((L * r / 6) ^ 2 + (8 / (3 * L)) ^ 2) * L ^ 2 <
      8 * (L / 3) * (4 * ((L * r / 6) ^ 2 - 1) * (8 / (3 * L)) ^ 2 - 1) * L * L ^ 2 := by
    have hL2_ne : L ^ 2 ≠ 0 := (sq_pos_of_pos hL_pos).ne'
    have h1 : 75 * ((L * r / 6) ^ 2 + (8 / (3 * L)) ^ 2) * L ^ 2 =
        (25 / 12 : ℝ) * (L ^ 4 * r ^ 2) + (1600 / 3 : ℝ) := by
      field_simp [hL_pos.ne']; ring
    have h2 : 8 * (L / 3) * (4 * ((L * r / 6) ^ 2 - 1) * (8 / (3 * L)) ^ 2 - 1) * L * L ^ 2 =
        (512 / 243 : ℝ) * (L ^ 4 * r ^ 2) - (2048 / 27 : ℝ) * L ^ 2 - (8 / 3 : ℝ) * L ^ 4 := by
      field_simp [hL_pos.ne']; ring
    rw [h1, h2]
    -- Gap is (23 / 972) * L^4 * r^2 - (8/3) * L^4 - (2048/27) * L^2 - 1600/3!
    -- Since r^2 ≥ 1600, (23/972) * 1600 = 36800/972 > 37.86, beating 8/3 + 2048/(27*256) + 1600/(3*65536) < 3.0!
    have hlead : (37 : ℝ) * L ^ 4 ≤ (23 / 972 : ℝ) * (L ^ 4 * r ^ 2) := by
      have : (37 : ℝ) * L ^ 4 ≤ (23 / 972 : ℝ) * 1600 * L ^ 4 := by
        have hL4_pos : 0 < L ^ 4 := by positivity
        nlinarith
      nlinarith [show 1600 * L ^ 4 ≤ L ^ 4 * r ^ 2 by nlinarith]
    have hL4_ge : 256 * L ^ 2 ≤ L ^ 4 := by nlinarith
    nlinarith
  exact lt_of_mul_lt_mul_right hmul (sq_nonneg L)

/-- **HEADLINE 3 — Joint `FactoredBudget s` + Kurama All-`L ≥ 16` & Same-Point `#085` Strip Scaling Receiver:**
    Unifies Kurama's `∀ L ≥ 16` strip negativity (`kurama_allL_ge16_conditional_strip_neg`),
    the Same-Point `#085` corner margin `75 / L < fejerSamePointCornerB (L/3) r (16/L^2)`,
    and `FactoredBudget s` (`disk_of_factored_budget`) for any point `s` in the right strip `Re(s) > 1/2`! -/
theorem kurama_samePoint_allL_joint_strip_and_factoredBudget_bridge
    {L r base : ℝ} {sideband : ℝ → ℝ} {s : ℂ}
    (hL : 16 ≤ L) (hr : 40 ≤ r) (hbase : base ≤ 75 / L)
    (hside : ∀ β, 1 / 2 + 16 / L ^ 2 ≤ β → β ≤ 1 →
      sideband β ≤ 2 * fejerSidebandUpperBound (L / 3) (2 * L / 3) r (β - 1 / 2))
    (hs : 1 / 2 + 16 / L ^ 2 ≤ s.re) (hfb : FactoredBudget s) :
    (75 : ℝ) / L < fejerSamePointCornerB (L / 3) r (16 / L ^ 2) ∧
    (∀ β, 1 / 2 + 16 / L ^ 2 ≤ β → β ≤ 1 →
      base + 2 * fejerCoshHat4b (L / 3) (2 * L / 3) (β - 1 / 2) + sideband β < 0) ∧
    Complex.normSq (mobiusUnitDiskU s) < 1 ∧ riemannZeta s ≠ 0 := by
  have hre : 1 / 2 < s.re := by
    have hL_pos : 0 < L := by linarith
    have hpos : (0 : ℝ) < 16 / L ^ 2 := by positivity
    linarith
  have hdisk := disk_of_factored_budget hre hfb
  exact ⟨kurama_samePoint_cornerB_gt_75_div_L hL hr,
         kurama_allL_ge16_conditional_strip_neg hL hr hbase hside,
         hdisk.1, hdisk.2⟩

/-! ## Section 4: GRH / ERH `#122 Φ₁` One-Term Laplace + `n ≥ 2` Tail Split Transfer (`M ≥ 28`) -/

/-- **HEADLINE 4A — Exact Multiplicative Ratio Perturbation Ceiling for `Φ₁ = Φ₁^{(1)} + Φ₁^{(≥2)}`:**
    Given positive leading moments `I₀, I₁ > 0` and nonnegative `n ≥ 2` tail moments satisfying
    `0 ≤ T₀ ≤ ε * I₀` and `0 ≤ T₁ ≤ ε * I₁` (`0 ≤ ε`), proves the exact multiplicative sandwich
    `(I₀ / I₁) / (1 + ε) ≤ (I₀ + T₀) / (I₁ + T₁) ≤ (1 + ε) * (I₀ / I₁)` AND the explicit
    perturbation ceiling `|(I₀ + T₀) / (I₁ + T₁) - I₀ / I₁| ≤ ε * (I₀ / I₁)`! -/
theorem grh_phi1_ratio_perturbation_of_tail_split {I0 I1 T0 T1 ε : ℝ}
    (hI0 : 0 < I0) (hI1 : 0 < I1) (hε : 0 ≤ ε)
    (hT0_nn : 0 ≤ T0) (hT0_le : T0 ≤ ε * I0)
    (hT1_nn : 0 ≤ T1) (hT1_le : T1 ≤ ε * I1) :
    (I0 / I1) / (1 + ε) ≤ (I0 + T0) / (I1 + T1) ∧
    (I0 + T0) / (I1 + T1) ≤ (1 + ε) * (I0 / I1) ∧
    |(I0 + T0) / (I1 + T1) - I0 / I1| ≤ ε * (I0 / I1) := by
  have h1e : 0 < 1 + ε := by linarith
  have hI1T1 : 0 < I1 + T1 := by linarith
  have hlo : (I0 / I1) / (1 + ε) ≤ (I0 + T0) / (I1 + T1) := by
    rw [div_div, div_le_div_iff₀ (mul_pos hI1 h1e) hI1T1]
    nlinarith
  have hhi : (I0 + T0) / (I1 + T1) ≤ (1 + ε) * (I0 / I1) := by
    rw [mul_div_assoc', div_le_div_iff₀ hI1T1 hI1]
    nlinarith
  have habs : |(I0 + T0) / (I1 + T1) - I0 / I1| ≤ ε * (I0 / I1) := by
    rw [abs_le]
    constructor
    · -- Need `-ε * (I0 / I1) ≤ (I0 + T0)/(I1 + T1) - I0/I1`, i.e., `(1 - ε) * (I0/I1) ≤ (I0/I1)/(1+ε)`!
      have h1 : (1 - ε) * (I0 / I1) ≤ (I0 / I1) / (1 + ε) := by
        rw [le_div_iff₀ h1e]
        have hratio_pos : 0 < I0 / I1 := div_pos hI0 hI1
        have hsq : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
        nlinarith
      linarith
    · linarith
  exact ⟨hlo, hhi, habs⟩

/-- **HEADLINE 4B — `Φ₁^{(1)}` Laplace-to-Full-`Φ₁` 5-Gap Box Transfer (`M ≥ 28` Wide & `M ≥ 34` Tight GORZ Boxes):**
    Whenever the dominant `n = 1` Laplace gap tuple `(d₁⁰..d₅⁰)` lies inside the GORZ box with
    strict safety margin `δ_safe` (`|rayExpr(d⁰)| ≤ B_a - δ_safe`), and the `n ≥ 2` super-exponential
    tail perturbs the ray expression by at most `δ_tail ≤ δ_safe` while keeping `d₁ ∈ [2/(5M), 1/M)`
    and `C₃ ≠ 0`, transfers the `Φ₁^{(1)}` Laplace bound straight into `grh_phi1_fiveGap_analytic_box_transfer`! -/
theorem grh_phi1_oneTerm_laplace_box_transfer {M : ℕ}
    {d₁₀ d₂₀ d₃₀ d₄₀ d₅₀ d₁ d₂ d₃ d₄ d₅ B_a δ_safe : ℝ}
    (hM : 28 ≤ M)
    (hd1_lo : (2 : ℝ) / (5 * (M : ℝ)) ≤ d₁) (hd1_hi : d₁ < 1 / (M : ℝ))
    (ht_ne : fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 ≠ 0)
    (hlead : |((fiveGapCentralMoment d₁₀ d₂₀ d₃₀ d₄₀ d₅₀ 4 - 3 * d₁₀ ^ 2) * d₁₀) /
        (fiveGapCentralMoment d₁₀ d₂₀ d₃₀ d₄₀ d₅₀ 3) ^ 2 + 3 / 2| ≤ B_a - δ_safe)
    (htail : |(((fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 - 3 * d₁ ^ 2) * d₁) /
        (fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3) ^ 2 + 3 / 2) -
      (((fiveGapCentralMoment d₁₀ d₂₀ d₃₀ d₄₀ d₅₀ 4 - 3 * d₁₀ ^ 2) * d₁₀) /
        (fiveGapCentralMoment d₁₀ d₂₀ d₃₀ d₄₀ d₅₀ 3) ^ 2 + 3 / 2)| ≤ δ_safe) :
    let s := Real.sqrt d₁
    let t := -(fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3 / s ^ 3)
    let u := fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 / s ^ 4 - 3
    0 < d₁ ∧ d₁ < 1 / 28 ∧ |momentToRayA t u| ≤ B_a := by
  set E_full := ((fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 4 - 3 * d₁ ^ 2) * d₁) /
      (fiveGapCentralMoment d₁ d₂ d₃ d₄ d₅ 3) ^ 2 + 3 / 2
  set E_lead := ((fiveGapCentralMoment d₁₀ d₂₀ d₃₀ d₄₀ d₅₀ 4 - 3 * d₁₀ ^ 2) * d₁₀) /
      (fiveGapCentralMoment d₁₀ d₂₀ d₃₀ d₄₀ d₅₀ 3) ^ 2 + 3 / 2
  have hfull : |E_full| ≤ B_a := by
    have htri : |E_full| ≤ |E_full - E_lead| + |E_lead| := by
      simpa [sub_add_cancel] using abs_add_le (E_full - E_lead) E_lead
    linarith
  exact grh_phi1_fiveGap_analytic_box_transfer hM hd1_lo hd1_hi ht_ne hfull

end

end ExactFlickerTheorem.RiemannHypothesis.Research.OptionCThreeBurners.Burner4_DirectRHStirlingT121AndGRHPhi1OneTermLaplaceBridge
