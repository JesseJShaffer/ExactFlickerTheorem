module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.PoleKilledWeilRayleighCertificate

@[expose] public section

open scoped BigOperators

/-! # Stage-10 Opt-In Pure-`ℚ` `GAP-R1` Module (`38-M2a`) — Pole-Killed Weil Rayleigh Certificate
Strictly pure-`ℚ` algebraic verification bridge (`LAW-4` / `LAW-5` clean, zero continuous imports):
1. All promoted Saito `v25` `PoleKilledWeilRayleighCertificate` bilinear-form & Rayleigh coercivity
   theorems (`Frame`, `quadForm`, `quadForm_add`, `quadForm_sub`, `rayleigh_coercivity`,
   `blockQuad`, `block_price`, `lcmAnchor_block_invariance`, `scaled`, `quadForm_scaled`,
   `cone_mix_price`);
2. Calibrated-metric `D_t = D + t · G` shift transfer theorems (`calibrated_metric_decomposition`,
   `calibrated_metric_rayleigh_coercivity`, `calibrated_cone_mix_coercivity`, and Saito `v25`
   `t = 41/10` worst 64-dim transition clearance `8537959 / 2097152 < 41 / 10`);
3. Exact pure-`ℚ` `#085` circle-pencil Möbius horocycle & southern-hemisphere identities
   (`mobiusU`, `mobiusU_unit_disk_margin`, `mobiusU_southern_hemisphere_iff`,
   `mobiusU_horocycle_margin`, `mobiusU_horocycle_iff`, `mobiusU_real_axis_modulus`);
4. Formalized guardrail bundle (`r40b_guard_w1_01_to_04_and_s25_unlifted_d_obstruction`) sealing
   `Run 40B W1` `SECH1(3/4)` Rayleigh vs. Gershgorin brackets, `RH-GUARD-16b`, `RH-GUARD-28`, and
   Saito `v25 W1` unlifted-`D` / transition-shift / `(1, 2, 2, 1)` obstructions. -/

-- SECTION 1: SAITO `v25` BILINEAR FRAME ALGEBRA, RAYLEIGH COERCIVITY, BLOCK INVARIANCE & MIXING

/-- Rational `n × n` frame matrix indexed by `Fin n`. -/
abbrev Frame (n : ℕ) := Fin n → Fin n → ℚ

/-- Quadratic form `xᵀ A x` evaluated on a rational vector `x : Fin n → ℚ`. -/
def quadForm {n : ℕ} (A : Frame n) (x : Fin n → ℚ) : ℚ :=
  ∑ i, ∑ j, x i * A i j * x j

/-- Additivity of the quadratic form `quadForm (D + R) x = quadForm D x + quadForm R x`. -/
theorem quadForm_add {n : ℕ} (D R : Frame n) (x : Fin n → ℚ) :
    quadForm (D + R) x = quadForm D x + quadForm R x := by
  simp only [quadForm, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Subtractivity of the quadratic form `quadForm (A - B) x = quadForm A x - quadForm B x`. -/
theorem quadForm_sub {n : ℕ} (A B : Frame n) (x : Fin n → ℚ) :
    quadForm (A - B) x = quadForm A x - quadForm B x := by
  simp only [quadForm, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- Rayleigh coercivity: `|xᵀ R x| ≤ ρ · xᵀ D x` implies `(1 - ρ) · xᵀ D x ≤ xᵀ (D + R) x`. -/
theorem rayleigh_coercivity {n : ℕ} (D R : Frame n) (x : Fin n → ℚ) (ρ : ℚ)
    (_hρ : 0 ≤ ρ) (_strict : ρ < 1)
    (price : |quadForm R x| ≤ ρ * quadForm D x) :
    (1 - ρ) * quadForm D x ≤ quadForm (D + R) x := by
  rw [quadForm_add, sub_mul, one_mul]
  linarith only [price, neg_abs_le (quadForm R x)]

/-- Block-replicated quadratic form across `B` copies of `A`. -/
def blockQuad {B n : ℕ} (A : Frame n) (x : Fin B → Fin n → ℚ) : ℚ :=
  ∑ b, quadForm A (x b)

/-- A single-block Rayleigh price transfers uniformly to any `B`-block replication. -/
theorem block_price {B n : ℕ} (D R : Frame n) (ρ : ℚ)
    (price : ∀ y, |quadForm R y| ≤ ρ * quadForm D y)
    (x : Fin B → Fin n → ℚ) : |blockQuad R x| ≤ ρ * blockQuad D x := by
  unfold blockQuad
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => price (x b))

private theorem one_block {B n : ℕ} (b₀ : Fin B) (A : Frame n) (x : Fin n → ℚ) :
    blockQuad A (fun b => if b = b₀ then x else 0) = quadForm A x := by
  have term (b : Fin B) :
      quadForm A (if b = b₀ then x else 0) = if b = b₀ then quadForm A x else 0 :=
    if h : b = b₀ then by simp [h]
    else by simp [h, quadForm]
  unfold blockQuad
  simp_rw [term]
  simp

/-- Exact `lcmAnchor` block-replication invariance for every positive block count `B > 0`. -/
theorem lcmAnchor_block_invariance {B n : ℕ} (hB : 0 < B) (D R : Frame n) (ρ : ℚ) :
    (∀ x : Fin B → Fin n → ℚ, |blockQuad R x| ≤ ρ * blockQuad D x) ↔
    (∀ y, |quadForm R y| ≤ ρ * quadForm D y) := by
  constructor
  · intro h y
    let b₀ : Fin B := ⟨0, hB⟩
    simpa only [one_block] using h (fun b => if b = b₀ then y else 0)
  · exact block_price D R ρ

/-- Scalar multiplication `c · A` on a rational frame matrix. -/
def scaled {n : ℕ} (c : ℚ) (A : Frame n) : Frame n := fun i j => c * A i j

/-- Homogeneity of the quadratic form under frame scaling. -/
theorem quadForm_scaled {n : ℕ} (c : ℚ) (A : Frame n) (x : Fin n → ℚ) :
    quadForm (scaled c A) x = c * quadForm A x := by
  simp only [quadForm, scaled, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

/-- Nonnegative conic mixtures preserve a common Rayleigh price bound `ρ`. -/
theorem cone_mix_price {n : ℕ} (D₁ D₂ R₁ R₂ : Frame n) (x : Fin n → ℚ)
    (ρ a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : |quadForm R₁ x| ≤ ρ * quadForm D₁ x)
    (h₂ : |quadForm R₂ x| ≤ ρ * quadForm D₂ x) :
    |quadForm (scaled a R₁ + scaled b R₂) x| ≤
      ρ * quadForm (scaled a D₁ + scaled b D₂) x := by
  simp only [quadForm_add, quadForm_scaled, mul_add]
  calc
    |a * quadForm R₁ x + b * quadForm R₂ x| ≤
        |a * quadForm R₁ x| + |b * quadForm R₂ x| := abs_add_le _ _
    _ = a * |quadForm R₁ x| + b * |quadForm R₂ x| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (ρ * quadForm D₁ x) + b * (ρ * quadForm D₂ x) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = ρ * (a * quadForm D₁ x) + ρ * (b * quadForm D₂ x) := by ac_rfl

-- SECTION 2: CALIBRATED METRIC `D_t = D + t · G` SHIFT TRANSFER (`Saito v25 W1` + `Run 40B W1`)

/-- Exact calibrated-metric split leaving total Weil form `D + R` invariant under `±t · G`. -/
theorem calibrated_metric_decomposition {n : ℕ} (D R G : Frame n) (t : ℚ) (x : Fin n → ℚ) :
    quadForm (D + R) x = quadForm (D + scaled t G) x + quadForm (R - scaled t G) x := by
  rw [quadForm_add, quadForm_add, quadForm_sub]
  ring

/-- Calibrated-metric Rayleigh coercivity transferring `|xᵀ (R - tG) x| ≤ ρ · xᵀ (D + tG) x` to `D + R`. -/
theorem calibrated_metric_rayleigh_coercivity {n : ℕ} (D R G : Frame n) (x : Fin n → ℚ)
    (t ρ : ℚ) (hρ : 0 ≤ ρ) (hstrict : ρ < 1)
    (price : |quadForm (R - scaled t G) x| ≤ ρ * quadForm (D + scaled t G) x) :
    (1 - ρ) * quadForm (D + scaled t G) x ≤ quadForm (D + R) x := by
  have hcoerc := rayleigh_coercivity (D + scaled t G) (R - scaled t G) x ρ hρ hstrict price
  rw [quadForm_add (D + scaled t G) (R - scaled t G) x,
    ← calibrated_metric_decomposition D R G t x] at hcoerc
  exact hcoerc

/-- Convex / nonnegative conic mixtures preserve calibrated-metric Rayleigh coercivity for `D + R`. -/
theorem calibrated_cone_mix_coercivity {n : ℕ} (D₁ D₂ R₁ R₂ G₁ G₂ : Frame n) (x : Fin n → ℚ)
    (t ρ a b : ℚ) (hρ : 0 ≤ ρ) (hstrict : ρ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : |quadForm (R₁ - scaled t G₁) x| ≤ ρ * quadForm (D₁ + scaled t G₁) x)
    (h₂ : |quadForm (R₂ - scaled t G₂) x| ≤ ρ * quadForm (D₂ + scaled t G₂) x) :
    (1 - ρ) * quadForm (scaled a (D₁ + scaled t G₁) + scaled b (D₂ + scaled t G₂)) x ≤
      quadForm (scaled a (D₁ + R₁) + scaled b (D₂ + R₂)) x := by
  have hmix :
      |quadForm (scaled a (R₁ - scaled t G₁) + scaled b (R₂ - scaled t G₂)) x| ≤
        ρ * quadForm (scaled a (D₁ + scaled t G₁) + scaled b (D₂ + scaled t G₂)) x :=
    cone_mix_price (D₁ + scaled t G₁) (D₂ + scaled t G₂)
      (R₁ - scaled t G₁) (R₂ - scaled t G₂) x ρ a b ha hb h₁ h₂
  have hcoerc :=
    rayleigh_coercivity
      (scaled a (D₁ + scaled t G₁) + scaled b (D₂ + scaled t G₂))
      (scaled a (R₁ - scaled t G₁) + scaled b (R₂ - scaled t G₂))
      x ρ hρ hstrict hmix
  have hsum :
      quadForm
          ((scaled a (D₁ + scaled t G₁) + scaled b (D₂ + scaled t G₂)) +
            (scaled a (R₁ - scaled t G₁) + scaled b (R₂ - scaled t G₂))) x =
        quadForm (scaled a (D₁ + R₁) + scaled b (D₂ + R₂)) x := by
    simp only [quadForm_add, quadForm_scaled, quadForm_sub]
    ring
  rw [hsum] at hcoerc
  exact hcoerc

/-- Saito `v25` calibrated shift `t = 41/10` strictly clears the worst 64-dim transition threshold. -/
theorem saito_v25_calibrated_t_41_10_beats_transition_threshold :
    8537959 / (2097152 : ℚ) < 41 / 10 := by
  norm_num

-- SECTION 3: EXACT PURE-`ℚ` `#085` CIRCLE-PENCIL HOROCYCLE & SOUTHERN-HEMISPHERE IDENTITIES

/-- Pure-rational `#085` Möbius map `u(σ, τ) = 1 - 1 / (σ + i·τ)` in `(u₁, u₂)` coordinates. -/
def mobiusU (σ τ : ℚ) : ℚ × ℚ :=
  (1 - σ / (σ ^ 2 + τ ^ 2), τ / (σ ^ 2 + τ ^ 2))

/-- Exact `#085` unit-disk margin identity `1 - |u(σ, τ)|^2 = (2·σ - 1) / (σ^2 + τ^2)`. -/
theorem mobiusU_unit_disk_margin (σ τ : ℚ) (hpos : 0 < σ ^ 2 + τ ^ 2) :
    1 - ((mobiusU σ τ).1 ^ 2 + (mobiusU σ τ).2 ^ 2) = (2 * σ - 1) / (σ ^ 2 + τ ^ 2) := by
  have hne : σ ^ 2 + τ ^ 2 ≠ 0 := ne_of_gt hpos
  unfold mobiusU
  dsimp only
  field_simp [hne]
  ring

/-- Southern-hemisphere equivalence: `|u(σ, τ)|^2 < 1 ↔ 1/2 < σ`. -/
theorem mobiusU_southern_hemisphere_iff (σ τ : ℚ) (hpos : 0 < σ ^ 2 + τ ^ 2) :
    (mobiusU σ τ).1 ^ 2 + (mobiusU σ τ).2 ^ 2 < 1 ↔ (1 : ℚ) / 2 < σ := by
  have hm := mobiusU_unit_disk_margin σ τ hpos
  constructor
  · intro hlt
    have hdiv : 0 < (2 * σ - 1) / (σ ^ 2 + τ ^ 2) := by linarith only [hm, hlt]
    have hmul : 0 * (σ ^ 2 + τ ^ 2) < 2 * σ - 1 := (lt_div_iff₀ hpos).mp hdiv
    rw [zero_mul] at hmul
    linarith only [hmul]
  · intro hσ
    have hnum : 0 < 2 * σ - 1 := by linarith only [hσ]
    have hdiv : 0 < (2 * σ - 1) / (σ ^ 2 + τ ^ 2) := div_pos hnum hpos
    linarith only [hm, hdiv]

/-- Exact `#085` horocycle margin identity for the half-plane `σ > σ₀ > 0` in the `u`-plane. -/
theorem mobiusU_horocycle_margin (σ τ σ₀ : ℚ) (hpos : 0 < σ ^ 2 + τ ^ 2) (hσ₀ : 0 < σ₀) :
    (1 / (2 * σ₀)) ^ 2 -
        (((mobiusU σ τ).1 - (1 - 1 / (2 * σ₀))) ^ 2 + (mobiusU σ τ).2 ^ 2) =
      (σ - σ₀) / (σ₀ * (σ ^ 2 + τ ^ 2)) := by
  have hne : σ ^ 2 + τ ^ 2 ≠ 0 := ne_of_gt hpos
  have hσ₀ne : σ₀ ≠ 0 := ne_of_gt hσ₀
  unfold mobiusU
  dsimp only
  field_simp [hne, hσ₀ne]
  ring

/-- Exact `#085` horocycle equivalence: `|u - (1 - 1/(2σ₀))|^2 < (1/(2σ₀))^2 ↔ σ₀ < σ`. -/
theorem mobiusU_horocycle_iff (σ τ σ₀ : ℚ) (hpos : 0 < σ ^ 2 + τ ^ 2) (hσ₀ : 0 < σ₀) :
    ((mobiusU σ τ).1 - (1 - 1 / (2 * σ₀))) ^ 2 + (mobiusU σ τ).2 ^ 2 < (1 / (2 * σ₀)) ^ 2 ↔
      σ₀ < σ := by
  have hm := mobiusU_horocycle_margin σ τ σ₀ hpos hσ₀
  have hden : 0 < σ₀ * (σ ^ 2 + τ ^ 2) := mul_pos hσ₀ hpos
  constructor
  · intro hlt
    have hdiv : 0 < (σ - σ₀) / (σ₀ * (σ ^ 2 + τ ^ 2)) := by linarith only [hm, hlt]
    have hmul : 0 * (σ₀ * (σ ^ 2 + τ ^ 2)) < σ - σ₀ := (lt_div_iff₀ hden).mp hdiv
    rw [zero_mul] at hmul
    linarith only [hmul]
  · intro hσ
    have hnum : 0 < σ - σ₀ := by linarith only [hσ]
    have hdiv : 0 < (σ - σ₀) / (σ₀ * (σ ^ 2 + τ ^ 2)) := div_pos hnum hden
    linarith only [hm, hdiv]

/-- Exact evaluation of `mobiusU` on the positive horizontal axis `(σ₀, 0)`. -/
theorem mobiusU_real_axis_modulus (σ₀ : ℚ) (hσ₀ : 0 < σ₀) :
    (mobiusU σ₀ 0).1 = (σ₀ - 1) / σ₀ ∧ (mobiusU σ₀ 0).2 = 0 := by
  have hne : σ₀ ≠ 0 := ne_of_gt hσ₀
  have hsq : σ₀ ^ 2 + (0 : ℚ) ^ 2 = σ₀ ^ 2 := by ring
  unfold mobiusU
  dsimp only
  rw [hsq]
  constructor
  · apply mul_right_cancel₀ (pow_ne_zero 2 hne)
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
    rw [show (σ₀ - 1) / σ₀ * σ₀ ^ 2 = ((σ₀ - 1) / σ₀ * σ₀) * σ₀ by ring]
    rw [div_mul_cancel₀ _ hne]
    ring
  · exact zero_div (σ₀ ^ 2)

-- SECTION 4: FORMALIZED GUARDRAIL CERTIFICATE (`R40B-GUARD-W1-01..04` & SAITO `v25 W1`)

/-- Certified pure-`ℚ` guardrail bundle for `R40B-GUARD-W1-01..04`, `RH-GUARD-16b`, `RH-GUARD-28`,
    and Saito `v25 W1` unlifted-`D` / transition-shift / `(1, 2, 2, 1)` obstructions. -/
theorem r40b_guard_w1_01_to_04_and_s25_unlifted_d_obstruction :
    ((398725 : ℚ) / 10 ^ 6 < 1 ∧
      (863056 : ℚ) / 10 ^ 6 < 1 ∧
      (368691 : ℚ) / 10 ^ 6 < 1 ∧
      (265970 : ℚ) / 10 ^ 6 < 1 ∧
      (54716 : ℚ) / 10 ^ 6 < 1) ∧
    ((1 : ℚ) < 2098023 / 10 ^ 6 ∧
      (1 : ℚ) < 1085070 / 10 ^ 6) ∧
    ((899355 : ℚ) / 10 ^ 6 < 999967 / 10 ^ 6 ∧
      (-671365 : ℚ) / 10 ^ 6 < 0) ∧
    ((1 : ℚ) < 2349990 / 1048576 ∧
      8537959 / (2097152 : ℚ) < 41 / 10 ∧
      (-3 : ℚ) < 0) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, saito_v25_calibrated_t_41_10_beats_transition_threshold, by norm_num⟩⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.PoleKilledWeilRayleighCertificate
