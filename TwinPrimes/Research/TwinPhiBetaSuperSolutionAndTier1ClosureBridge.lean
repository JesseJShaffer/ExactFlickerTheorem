module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import TwinPrimes.TwinSegmentRelayAndBisection

set_option autoImplicit false

namespace ExactFlickerTheorem.TwinPrimes.Research.TwinPhiBetaSuperSolutionAndTier1ClosureBridge

@[expose] public section

/-!
# Twin Primes `Φ_β(θ)` Discrete Super-Solution, Tier-1 `HM2` Identity & Uniform-`λ` Closure Bridge

Pure rational and natural-number bridge module (zero real/complex imports, zero non-constructive choice):
1. Exact `#049` rational deficit cascade identities (`R_n < 2`, `S_3`, `S_4`) linked to Burau energy transitions;
2. Exact `HM2` Tier-1 `M_Markov2 - M_indep` algebraic identity (`< 0 ↔ R_span < 1`) and `mIndep` monotonicity;
3. Bridge 1's exact five-line pure-`ℚ` `Φ_β(θ)` discrete super-solution identity and strict positivity;
4. `T1` direct four-line master contraction identity, `O(1/p)` restoring drag (`τ_obs ≤ β(1 + β(M - 1))`),
   `v3.27-GUARD-TWIN-01` uniform-`λ` induction receiver, and `#118`-compatible unbounded twin-prime closure.
-/

-- ============================================================================
-- SECTION 1: EXACT #049 RATIONAL DEFICIT CASCADE IDENTITIES (R_n, S_3, S_4)
-- ============================================================================

/-- One-step `#049` normalized second-moment transition `R_{n-1} ↦ R_n` driven by `α_n`. -/
def deficitCascadeStepR (p R_prev α : ℚ) : ℚ :=
  (1 - 2 / p) * R_prev + (4 / p) * (1 - 2 / p) * α

/-- One-step `#049` normalized third-moment transition `S_3(n - 1) ↦ S_3(n)` driven by `β_n^(3)`. -/
def deficitCascadeStepS3 (p S3_prev β3 : ℚ) : ℚ :=
  (1 - 2 / p) ^ 2 * S3_prev + (24 / p) * (1 - 2 / p) ^ 2 * β3

/-- One-step `#049` normalized fourth-moment transition `S_4(n - 1) ↦ S_4(n)` driven by `γ_n^(4)`. -/
def deficitCascadeStepS4 (p S4_prev γ4 : ℚ) : ℚ :=
  (1 - 2 / p) ^ 3 * S4_prev + (144 / p) * (1 - 2 / p) ^ 3 * γ4

/-- **Exact `#049` Rational Deficit Cascade Identity (`R_n < 2` Self-Reinforcing Preservation):**
    For `p ≠ 0`, `2 - R_n = (1 - 2/p) * (2 - R_{n-1}) + (4/p) * (1 - (1 - 2/p) * α_n)`.
    Whenever `p ≥ 5`, `α_n ≤ 1`, and `R_{n-1} < 2`, strictly `R_n < 2` holds unconditionally. -/
theorem burau049_rational_deficit_cascade_R (p R_prev α : ℚ) :
    (p ≠ 0 →
      2 - deficitCascadeStepR p R_prev α =
        (1 - 2 / p) * (2 - R_prev) + (4 / p) * (1 - (1 - 2 / p) * α)) ∧
    (5 ≤ p → α ≤ 1 → R_prev < 2 → deficitCascadeStepR p R_prev α < 2) := by
  have hid : p ≠ 0 → 2 - deficitCascadeStepR p R_prev α =
      (1 - 2 / p) * (2 - R_prev) + (4 / p) * (1 - (1 - 2 / p) * α) := fun hp0 => by
    unfold deficitCascadeStepR; field_simp [hp0]; ring
  refine ⟨hid, fun hp5 hα hR => ?_⟩
  have hp_pos : (0 : ℚ) < p := by linarith
  have h1 : 2 - deficitCascadeStepR p R_prev α =
      (1 - 2 / p) * (2 - R_prev) + (4 / p) * (1 - (1 - 2 / p) * α) := hid (ne_of_gt hp_pos)
  have hq_pos : (0 : ℚ) < 2 / p := div_pos (by norm_num) hp_pos
  have h4_pos : (0 : ℚ) < 4 / p := div_pos (by norm_num) hp_pos
  have h1q_pos : (0 : ℚ) < 1 - 2 / p := by
    rw [show 1 - 2 / p = (p - 2) / p by field_simp [ne_of_gt hp_pos]]
    exact div_pos (by linarith) hp_pos
  have hterm1 : 0 < (1 - 2 / p) * (2 - R_prev) := mul_pos h1q_pos (by linarith)
  have hbrack : 0 < 1 - (1 - 2 / p) * α := by
    have heq : 1 - (1 - 2 / p) * α = 2 / p + (1 - 2 / p) * (1 - α) := by ring
    have hnn : 0 ≤ (1 - 2 / p) * (1 - α) := mul_nonneg (le_of_lt h1q_pos) (by linarith)
    linarith
  have hterm2 : 0 < (4 / p) * (1 - (1 - 2 / p) * α) := mul_pos h4_pos hbrack
  linarith

/-- **Raw `#049` Burau Energy Transition Link:**
    Under `E_n = p * E_{n-1} + dE`, `O_n = (p - 2) * O_{n-1}`, and `μ_n = (p / (p - 2)) * μ_{n-1}`,
    the normalized ratio `E_n / (O_n * μ_n^2)` equals `deficitCascadeStepR p R_{n-1} α_n` identically. -/
theorem burau049_energy_transition_gives_deficit_cascade
    (p E_prev dE O_prev μ_prev R_prev α : ℚ)
    (hp0 : p ≠ 0) (hp2 : p - 2 ≠ 0) (hO : O_prev ≠ 0) (hμ : μ_prev ≠ 0)
    (hR : R_prev = E_prev / (O_prev * μ_prev ^ 2))
    (hα : α = dE / (4 * O_prev * μ_prev ^ 2)) :
    (p * E_prev + dE) / (((p - 2) * O_prev) * ((p / (p - 2)) * μ_prev) ^ 2) =
      deficitCascadeStepR p R_prev α := by
  have hden : ((p - 2) * O_prev) * ((p / (p - 2)) * μ_prev) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hp2 hO) (pow_ne_zero 2 (mul_ne_zero (div_ne_zero hp0 hp2) hμ))
  rw [hR, hα]; unfold deficitCascadeStepR; field_simp [hp0, hp2, hO, hμ, hden]

/-- **Higher-Order `#049` Rational Deficit Cascade Identities (`S_3` & `S_4`):** -/
theorem burau049_higher_deficit_cascade_S3_S4 (p S3_prev β3 S4_prev γ4 : ℚ) (hp0 : p ≠ 0) :
    6 - deficitCascadeStepS3 p S3_prev β3 =
      (1 - 2 / p) ^ 2 * (6 - S3_prev) + (24 / p) * ((1 - 1 / p) - (1 - 2 / p) ^ 2 * β3) ∧
    24 - deficitCascadeStepS4 p S4_prev γ4 =
      (1 - 2 / p) ^ 3 * (24 - S4_prev) +
        (144 / p) * ((1 - 2 / p + 4 / (3 * p ^ 2)) - (1 - 2 / p) ^ 3 * γ4) := by
  refine ⟨?_, ?_⟩
  · unfold deficitCascadeStepS3; field_simp [hp0]; ring
  · unfold deficitCascadeStepS4; field_simp [hp0]; ring

-- ============================================================================
-- SECTION 2: EXACT TIER-1 IDENTITY (HM2, v3.26) & mIndep OPERATOR LAWS
-- ============================================================================

/-- One-step independent geometric thinning MGF operator `u ↦ (1 - q) * u / (1 - q * u)`. -/
def mIndep (u q : ℚ) : ℚ := (1 - q) * u / (1 - q * u)

/-- Order-`0` survivor contribution of the two-state `±6⁻¹ mod p` Markov renewal operator. -/
def mMarkov2C0 (p M A B Z : ℚ) : ℚ := ((p - 4) * M + A + B + 2 * Z) / (p - 2)

/-- Order-`≥ 1` merge contribution of the two-state `±6⁻¹ mod p` Markov renewal operator. -/
def mMarkov2Ge1 (p M A B Z : ℚ) : ℚ :=
  let eMinus := M - Z - A
  let ePlus := M - Z - B
  (2 * (1 - Z) * eMinus * ePlus + A * ePlus ^ 2 + B * eMinus ^ 2) /
    ((p - 2) * ((1 - Z) ^ 2 - A * B))

/-- Closed-form two-state `±6⁻¹ mod p` Markov/CRT renewal MGF `M_Markov2`. -/
def mMarkov2 (p M A B Z : ℚ) : ℚ := mMarkov2C0 p M A B Z + mMarkov2Ge1 p M A B Z

/-- Residue-span numerator `N_span(A, B, Z)` in `HM2`'s exact Tier-1 identity. -/
def nSpan (A B Z : ℚ) : ℚ := (A + B + 2 * Z * (1 - Z) + 2 * A * B) / ((1 - Z) ^ 2 - A * B)

/-- Independent thinning benchmark denominator `D_indep(p, M) = 4 M / (p - 2 M)`. -/
def dIndep (p M : ℚ) : ℚ := (4 * M) / (p - 2 * M)

/-- Dimensionless Tier-1 span contraction ratio `R_span = N_span / D_indep`. -/
def rSpan (p M A B Z : ℚ) : ℚ := nSpan A B Z / dIndep p M

private theorem mIndep_two_div_p {p M : ℚ} (hp0 : p ≠ 0) (hp2M : p - 2 * M ≠ 0) :
    mIndep M (2 / p) = (p - 2) * M / (p - 2 * M) := by
  have h1q : 1 - (2 / p) * M ≠ 0 := by
    rw [show 1 - (2 / p) * M = (p - 2 * M) / p by field_simp [hp0]]
    exact div_ne_zero hp2M hp0
  unfold mIndep; field_simp [hp0, hp2M, h1q]

/-- **Exact Tier-1 Identity (`HM2`, `v3.26`):**
    1. `M_Markov2 - M_indep = ((M - 1)^2 / (p - 2)) * (N_span - D_indep)` identically in `ℚ`;
    2. For `p > 2`, `M > 1`, `p - 2 * M > 0`, and `(1 - Z)^2 - A * B > 0`,
       `M_Markov2 - M_indep < 0 ↔ R_span < 1`. -/
theorem hm2_tier1_exact_identity_and_rSpan_iff (p M A B Z : ℚ) :
    (p ≠ 0 → p - 2 ≠ 0 → p - 2 * M ≠ 0 → (1 - Z) ^ 2 - A * B ≠ 0 →
      mMarkov2 p M A B Z - mIndep M (2 / p) =
        ((M - 1) ^ 2 / (p - 2)) * (nSpan A B Z - dIndep p M)) ∧
    (2 < p → 1 < M → 0 < p - 2 * M → 0 < (1 - Z) ^ 2 - A * B →
      (mMarkov2 p M A B Z - mIndep M (2 / p) < 0 ↔ rSpan p M A B Z < 1)) := by
  have hid : p ≠ 0 → p - 2 ≠ 0 → p - 2 * M ≠ 0 → (1 - Z) ^ 2 - A * B ≠ 0 →
      mMarkov2 p M A B Z - mIndep M (2 / p) =
        ((M - 1) ^ 2 / (p - 2)) * (nSpan A B Z - dIndep p M) := fun hp0 hp2 hp2M hden => by
    rw [mIndep_two_div_p hp0 hp2M]
    unfold mMarkov2 mMarkov2C0 mMarkov2Ge1 nSpan dIndep
    dsimp only
    set Dp : ℚ := p - 2
    set Dm : ℚ := p - 2 * M
    set Dz : ℚ := (1 - Z) ^ 2 - A * B
    have hDp : Dp ≠ 0 := hp2; have hDm : Dm ≠ 0 := hp2M; have hDz : Dz ≠ 0 := hden
    field_simp [hDp, hDm, hDz]; dsimp only [Dp, Dm, Dz]; ring
  refine ⟨hid, fun hp2 hM1 hp2M hden => ?_⟩
  rw [hid (by linarith) (by linarith) (ne_of_gt hp2M) (ne_of_gt hden)]
  have hc_pos : (0 : ℚ) < (M - 1) ^ 2 / (p - 2) :=
    div_pos (sq_pos_of_pos (by linarith)) (by linarith)
  have hd_pos : (0 : ℚ) < dIndep p M := div_pos (by linarith) hp2M
  unfold rSpan
  rw [div_lt_one hd_pos]
  constructor
  · intro hneg; by_contra hge
    have hnn : 0 ≤ ((M - 1) ^ 2 / (p - 2)) * (nSpan A B Z - dIndep p M) :=
      mul_nonneg (le_of_lt hc_pos) (by linarith)
    linarith
  · intro hlt
    have hpos : 0 < ((M - 1) ^ 2 / (p - 2)) * (dIndep p M - nSpan A B Z) :=
      mul_pos hc_pos (by linarith)
    linarith

/-- **`mIndep` Fixed-Point & Monotonicity Laws in Pure `ℚ`:**
    1. `mIndep (1 / (1 - (1 - q) * θ)) q = 1 / (1 - θ)` (exact geometric fixed-point family);
    2. For `0 < q < 1` and `u₁ ≤ u₂` with `0 < 1 - q * u₂`, `0 < 1 - q * u₁` and
       `mIndep u₁ q ≤ mIndep u₂ q`. -/
theorem mIndep_fixed_point_and_monotone :
    (∀ q θ : ℚ, 1 - q ≠ 0 → 1 - θ ≠ 0 → 1 - (1 - q) * θ ≠ 0 →
      mIndep (1 / (1 - (1 - q) * θ)) q = 1 / (1 - θ)) ∧
    (∀ q u₁ u₂ : ℚ, 0 < q → q < 1 → u₁ ≤ u₂ → 0 < 1 - q * u₂ →
      0 < 1 - q * u₁ ∧ mIndep u₁ q ≤ mIndep u₂ q) := by
  refine ⟨fun q θ h1q h1t h1qt => ?_, fun q u₁ u₂ hq0 hq1 hle hden2 => ?_⟩
  · have hden_eq : 1 - q * (1 / (1 - (1 - q) * θ)) = (1 - q) * (1 - θ) / (1 - (1 - q) * θ) := by
      have h1 : 1 - (1 - q) * θ ≠ 0 := h1qt
      field_simp [h1]; ring
    unfold mIndep; rw [hden_eq]; field_simp [h1q, h1t, h1qt]
  · have hden1 : 0 < 1 - q * u₁ := by nlinarith
    refine ⟨hden1, ?_⟩
    have hdiff : mIndep u₂ q - mIndep u₁ q =
        (1 - q) * (u₂ - u₁) / ((1 - q * u₂) * (1 - q * u₁)) := by
      unfold mIndep; field_simp [ne_of_gt hden2, ne_of_gt hden1]; ring
    have hnn : 0 ≤ (1 - q) * (u₂ - u₁) / ((1 - q * u₂) * (1 - q * u₁)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt (mul_pos hden2 hden1))
    linarith

-- ============================================================================
-- SECTION 3: BRIDGE 1'S 5-LINE PURE-RAT Φ_β(θ) DISCRETE SUPER-SOLUTION THEOREM
-- ============================================================================

/-- Parametric rational super-solution profile `Φ_β(θ) = (1 - β * θ) / (1 - (1 + β) * θ)`. -/
def phiBeta (β θ : ℚ) : ℚ := (1 - β * θ) / (1 - (1 + β) * θ)

/-- Exact discrete super-solution margin `Δ_Φ_β(p, θ) = Φ_β(θ) - [M_indep(u, 2/p) + (q/(1-q))*β*(u-1)^2]`. -/
def deltaPhiBeta (β p θ : ℚ) : ℚ :=
  let q := 2 / p
  let u := phiBeta β ((1 - q) * θ)
  phiBeta β θ - (mIndep u q + (q / (1 - q)) * β * (u - 1) ^ 2)

/-- **Bridge 1's 5-Line Pure-`ℚ` `Φ_β(θ)` Discrete Super-Solution Theorem (`v3.27`):**
    For ALL `β > 0`, ALL `p ≥ 5` (`q = 2 / p`), and ALL `θ > 0` with `(1 + β) * θ < 1`,
    setting `u = Φ_β((1 - q) * θ)` and `D0 = 1 - (1 + β) * θ`, we have IDENTICALLY in `ℚ`:
      `Φ_β(θ) - (M_indep(u, q) + (q / (1 - q)) * β * (u - 1)^2)`
      `= q * β * θ^2 * (1 / (D0 * (D0 + q * β * θ)) - (1 - q) / (D0 + q * (1 + β) * θ)^2) > 0`. -/
theorem phiBeta_discrete_super_solution_exact_and_pos
    (β p θ : ℚ) (hβ : 0 < β) (hp : 5 ≤ p) (hθ : 0 < θ) (hdom : (1 + β) * θ < 1) :
    let q := 2 / p
    let u := phiBeta β ((1 - q) * θ)
    let D0 := 1 - (1 + β) * θ
    (0 < D0 ∧ 0 < D0 + q * β * θ ∧ 0 < D0 + q * (1 + β) * θ ∧ 1 < u ∧ 0 < 1 - q * u) ∧
    phiBeta β θ - (mIndep u q + (q / (1 - q)) * β * (u - 1) ^ 2) =
      q * β * θ ^ 2 * (1 / (D0 * (D0 + q * β * θ)) - (1 - q) / (D0 + q * (1 + β) * θ) ^ 2) ∧
    q / (1 - q) = 2 / (p - 2) ∧
    0 < phiBeta β θ - (mIndep u q + (q / (1 - q)) * β * (u - 1) ^ 2) := by
  dsimp only
  set q : ℚ := 2 / p
  set D0 : ℚ := 1 - (1 + β) * θ
  set u : ℚ := phiBeta β ((1 - q) * θ)
  have hp_pos : (0 : ℚ) < p := by linarith
  have hq_pos : (0 : ℚ) < q := div_pos (by norm_num) hp_pos
  have h1q_pos : (0 : ℚ) < 1 - q := by
    rw [show 1 - q = (p - 2) / p by dsimp only [q]; field_simp [ne_of_gt hp_pos]]
    exact div_pos (by linarith) hp_pos
  have hD0_pos : 0 < D0 := by dsimp only [D0]; linarith
  have hD1_pos : 0 < D0 + q * β * θ := by
    have : 0 < q * β * θ := mul_pos (mul_pos hq_pos hβ) hθ; linarith
  have hD2_pos : 0 < D0 + q * (1 + β) * θ := by
    have : 0 < q * (1 + β) * θ := mul_pos (mul_pos hq_pos (by linarith)) hθ; linarith
  have hDu_eq : 1 - (1 + β) * ((1 - q) * θ) = D0 + q * (1 + β) * θ := by dsimp only [D0]; ring
  have hu_eq : u = (1 - β * ((1 - q) * θ)) / (D0 + q * (1 + β) * θ) := by
    dsimp only [u]; unfold phiBeta; rw [hDu_eq]
  have hu_sub1 : u - 1 = (1 - q) * θ / (D0 + q * (1 + β) * θ) := by
    rw [hu_eq]; field_simp [ne_of_gt hD2_pos]; dsimp only [D0]; ring
  have hu_gt1 : 1 < u := by
    have hpos : 0 < (1 - q) * θ / (D0 + q * (1 + β) * θ) := div_pos (mul_pos h1q_pos hθ) hD2_pos
    linarith
  have h1qu_eq : 1 - q * u = (1 - q) * (D0 + q * β * θ) / (D0 + q * (1 + β) * θ) := by
    rw [hu_eq]; field_simp [ne_of_gt hD2_pos]; dsimp only [D0]; ring
  have h1qu_pos : 0 < 1 - q * u := by
    rw [h1qu_eq]; exact div_pos (mul_pos h1q_pos hD1_pos) hD2_pos
  have hm_eq : mIndep u q = (1 - β * ((1 - q) * θ)) / (D0 + q * β * θ) := by
    unfold mIndep; rw [h1qu_eq, hu_eq]
    field_simp [ne_of_gt h1q_pos, ne_of_gt hD1_pos, ne_of_gt hD2_pos]
  have hstep1 : phiBeta β θ - mIndep u q = q * β * θ ^ 2 / (D0 * (D0 + q * β * θ)) := by
    rw [hm_eq]; unfold phiBeta
    rw [show 1 - (1 + β) * θ = D0 from rfl]
    field_simp [ne_of_gt hD0_pos, ne_of_gt hD1_pos]; dsimp only [D0]; ring
  have hstep2 : (q / (1 - q)) * β * (u - 1) ^ 2 =
      q * β * θ ^ 2 * ((1 - q) / (D0 + q * (1 + β) * θ) ^ 2) := by
    rw [hu_sub1]; field_simp [ne_of_gt h1q_pos, ne_of_gt hD2_pos]
  have hid : phiBeta β θ - (mIndep u q + (q / (1 - q)) * β * (u - 1) ^ 2) =
      q * β * θ ^ 2 * (1 / (D0 * (D0 + q * β * θ)) - (1 - q) / (D0 + q * (1 + β) * θ) ^ 2) := by
    rw [show phiBeta β θ - (mIndep u q + (q / (1 - q)) * β * (u - 1) ^ 2) =
      (phiBeta β θ - mIndep u q) - (q / (1 - q)) * β * (u - 1) ^ 2 by ring, hstep1, hstep2]
    ring
  have hq_ratio : q / (1 - q) = 2 / (p - 2) := by
    have h1q_eq : 1 - q = (p - 2) / p := by dsimp only [q]; field_simp [ne_of_gt hp_pos]
    rw [h1q_eq]; dsimp only [q]; field_simp [ne_of_gt hp_pos, show p - 2 ≠ 0 by linarith]
  have hbrack_pos : 0 < 1 / (D0 * (D0 + q * β * θ)) - (1 - q) / (D0 + q * (1 + β) * θ) ^ 2 := by
    have hnum_eq : (D0 + q * (1 + β) * θ) ^ 2 - (1 - q) * (D0 * (D0 + q * β * θ)) =
        q * D0 ^ 2 + q * (2 + β) * θ * D0 + q ^ 2 * β * θ * D0 + q ^ 2 * (1 + β) ^ 2 * θ ^ 2 := by ring
    have hnum_pos : 0 < (D0 + q * (1 + β) * θ) ^ 2 - (1 - q) * (D0 * (D0 + q * β * θ)) := by
      rw [hnum_eq]
      have t1 : 0 < q * D0 ^ 2 := mul_pos hq_pos (sq_pos_of_pos hD0_pos)
      have t2 : 0 < q * (2 + β) * θ * D0 := mul_pos (mul_pos (mul_pos hq_pos (by linarith)) hθ) hD0_pos
      have t3 : 0 < q ^ 2 * β * θ * D0 := mul_pos (mul_pos (mul_pos (sq_pos_of_pos hq_pos) hβ) hθ) hD0_pos
      have t4 : 0 < q ^ 2 * (1 + β) ^ 2 * θ ^ 2 :=
        mul_pos (mul_pos (sq_pos_of_pos hq_pos) (sq_pos_of_pos (by linarith))) (sq_pos_of_pos hθ)
      linarith
    have hden_pos : 0 < (D0 * (D0 + q * β * θ)) * (D0 + q * (1 + β) * θ) ^ 2 :=
      mul_pos (mul_pos hD0_pos hD1_pos) (sq_pos_of_pos hD2_pos)
    have hrew : 1 / (D0 * (D0 + q * β * θ)) - (1 - q) / (D0 + q * (1 + β) * θ) ^ 2 =
        ((D0 + q * (1 + β) * θ) ^ 2 - (1 - q) * (D0 * (D0 + q * β * θ))) /
          ((D0 * (D0 + q * β * θ)) * (D0 + q * (1 + β) * θ) ^ 2) := by
      field_simp [ne_of_gt hD0_pos, ne_of_gt hD1_pos, ne_of_gt hD2_pos]
    rw [hrew]; exact div_pos hnum_pos hden_pos
  have hpos : 0 < q * β * θ ^ 2 *
      (1 / (D0 * (D0 + q * β * θ)) - (1 - q) / (D0 + q * (1 + β) * θ) ^ 2) :=
    mul_pos (mul_pos (mul_pos hq_pos hβ) (sq_pos_of_pos hθ)) hbrack_pos
  exact ⟨⟨hD0_pos, hD1_pos, hD2_pos, hu_gt1, h1qu_pos⟩, hid, hq_ratio, hid.symm ▸ hpos⟩

/-- **Boundary-Safe Nonnegativity of `deltaPhiBeta` on `0 ≤ θ < 1 / (1 + β)`:** -/
theorem deltaPhiBeta_nonneg_of_nonneg
    (β p θ : ℚ) (hβ : 0 < β) (hp : 5 ≤ p) (hθ : 0 ≤ θ) (hdom : (1 + β) * θ < 1) :
    let q := 2 / p
    let u := phiBeta β ((1 - q) * θ)
    1 ≤ u ∧ 0 < 1 - q * u ∧ 0 ≤ deltaPhiBeta β p θ := by
  dsimp only
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · have h1q_pos : (0 : ℚ) < 1 - 2 / p := by
      have hp_pos : (0 : ℚ) < p := by linarith
      rw [show 1 - 2 / p = (p - 2) / p by field_simp [ne_of_gt hp_pos]]
      exact div_pos (by linarith) hp_pos
    have hphi0 : phiBeta β 0 = 1 := by unfold phiBeta; norm_num
    have hu1 : phiBeta β ((1 - 2 / p) * 0) = 1 := by rw [mul_zero]; exact hphi0
    have hm1 : mIndep 1 (2 / p) = 1 := by
      unfold mIndep; rw [mul_one, mul_one]; exact div_self (ne_of_gt h1q_pos)
    refine ⟨by rw [hu1], by rw [hu1, mul_one]; exact h1q_pos, ?_⟩
    unfold deltaPhiBeta; dsimp only; rw [hphi0, hu1, hm1]
    have hzero : (1 : ℚ) - (1 + 2 / p / (1 - 2 / p) * β * (1 - 1) ^ 2) = 0 := by ring
    linarith
  · obtain ⟨⟨_, _, _, hu_gt1, h1qu_pos⟩, _, _, hpos⟩ :=
      phiBeta_discrete_super_solution_exact_and_pos β p θ hβ hp hθ_pos hdom
    exact ⟨le_of_lt hu_gt1, h1qu_pos, le_of_lt hpos⟩

/-- **Operating-Point Cap `Φ_β(θ_0) ≤ 4` & Monotonicity on `[0, 1/(1 + β))`:**
    At `θ_0 = (3 / 4) / (1 + β)` (`β ≥ 0`), `Φ_β(θ_0) = (4 + β) / (1 + β) ≤ 4`. -/
theorem phiBeta_operating_point_cap_le_four (β : ℚ) (hβ : 0 ≤ β) :
    let θ₀ : ℚ := (3 / 4 : ℚ) / (1 + β)
    (0 < θ₀ ∧ (1 + β) * θ₀ < 1 ∧ phiBeta β θ₀ = (4 + β) / (1 + β) ∧ phiBeta β θ₀ ≤ 4) ∧
    (∀ θ₁ θ₂ : ℚ, 0 ≤ θ₁ → θ₁ ≤ θ₂ → (1 + β) * θ₂ < 1 →
      1 ≤ phiBeta β θ₁ ∧ phiBeta β θ₁ ≤ phiBeta β θ₂) := by
  dsimp only
  have h1b_pos : (0 : ℚ) < 1 + β := by linarith
  have hθ0_pos : (0 : ℚ) < (3 / 4 : ℚ) / (1 + β) := div_pos (by norm_num) h1b_pos
  have hprod : (1 + β) * ((3 / 4 : ℚ) / (1 + β)) = 3 / 4 := mul_div_cancel₀ _ (ne_of_gt h1b_pos)
  have hval : phiBeta β ((3 / 4 : ℚ) / (1 + β)) = (4 + β) / (1 + β) := by
    unfold phiBeta; rw [hprod]; field_simp [ne_of_gt h1b_pos]; ring
  have hle4 : (4 + β) / (1 + β) ≤ 4 := (div_le_iff₀ h1b_pos).mpr (by linarith)
  refine ⟨⟨hθ0_pos, by linarith, hval, by rw [hval]; exact hle4⟩, fun θ₁ θ₂ h1 h12 h2dom => ?_⟩
  have hD2 : 0 < 1 - (1 + β) * θ₂ := by linarith
  have hD1 : 0 < 1 - (1 + β) * θ₁ := by nlinarith
  refine ⟨?_, ?_⟩
  · have hsub : phiBeta β θ₁ - 1 = θ₁ / (1 - (1 + β) * θ₁) := by
      unfold phiBeta
      exact (eq_div_iff (ne_of_gt hD1)).mpr (by rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hD1)]; ring)
    have hnn : 0 ≤ θ₁ / (1 - (1 + β) * θ₁) := div_nonneg h1 (le_of_lt hD1)
    linarith
  · have hsub : phiBeta β θ₂ - phiBeta β θ₁ =
        (θ₂ - θ₁) / ((1 - (1 + β) * θ₂) * (1 - (1 + β) * θ₁)) := by
      unfold phiBeta
      rw [div_sub_div _ _ (ne_of_gt hD2) (ne_of_gt hD1)]
      congr 1; ring
    have hnn : 0 ≤ (θ₂ - θ₁) / ((1 - (1 + β) * θ₂) * (1 - (1 + β) * θ₁)) :=
      div_nonneg (by linarith) (le_of_lt (mul_pos hD2 hD1))
    linarith

-- ============================================================================
-- SECTION 4: T1 DIRECT MASTER IDENTITY, O(1/p) DRAG, UNIFORM-λ INDUCTION & #118 CLOSURE
-- ============================================================================

/-- Pure Tier-1 independent thinning cushion `D_pure = 4 M (M - 1)^2 / ((p - 2) (p - 2 M))`. -/
def dPureCushion (p M : ℚ) : ℚ := 4 * M * (M - 1) ^ 2 / ((p - 2) * (p - 2 * M))

/-- Direct four-line child MGF decomposition bypassing `M_Markov2`. -/
def directMasterM (p M cov ab2z c1ArcDirect mCge2 : ℚ) : ℚ :=
  ((p - 4) / (p - 2)) * M + ab2z / (p - 2) + ((2 / (p - 2)) * (M ^ 2 + cov) + c1ArcDirect) + mCge2

private theorem one_step_phiBeta_contraction_core
    {β p θ M M_next cov tailNet : ℚ}
    (hβ : 0 < β) (hp : 5 ≤ p) (hθ : 0 ≤ θ) (hdom : (1 + β) * θ < 1)
    (hM1 : 1 ≤ M) (hMu : M ≤ phiBeta β ((1 - 2 / p) * θ))
    (hcov : cov ≤ β * (M - 1) ^ 2) (htail : tailNet ≤ deltaPhiBeta β p θ)
    (hstep : M_next ≤ mIndep M (2 / p) + (2 / (p - 2)) * cov + tailNet) :
    M_next ≤ phiBeta β θ := by
  set q : ℚ := 2 / p
  set u : ℚ := phiBeta β ((1 - q) * θ)
  have hp_pos : (0 : ℚ) < p := by linarith
  have hq_pos : (0 : ℚ) < q := div_pos (by norm_num) hp_pos
  have hq_lt1 : q < 1 := by
    have : 2 / p < 1 := (div_lt_one hp_pos).mpr (by linarith)
    exact this
  have h2p_pos : (0 : ℚ) < 2 / (p - 2) := div_pos (by norm_num) (by linarith)
  have hq_ratio : q / (1 - q) = 2 / (p - 2) := by
    have h1q_eq : 1 - q = (p - 2) / p := by dsimp only [q]; field_simp [ne_of_gt hp_pos]
    rw [h1q_eq]; dsimp only [q]; field_simp [ne_of_gt hp_pos, show p - 2 ≠ 0 by linarith]
  obtain ⟨_, h1qu_pos, _⟩ := deltaPhiBeta_nonneg_of_nonneg β p θ hβ hp hθ hdom
  have hm_le : mIndep M q ≤ mIndep u q :=
    (mIndep_fixed_point_and_monotone.2 q M u hq_pos hq_lt1 hMu h1qu_pos).2
  have hsq_le : (M - 1) ^ 2 ≤ (u - 1) ^ 2 := by
    have hfac : (u - 1) ^ 2 - (M - 1) ^ 2 = (u - M) * (u + M - 2) := by ring
    have hnn : 0 ≤ (u - M) * (u + M - 2) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hcov_le : (2 / (p - 2)) * cov ≤ (q / (1 - q)) * β * (u - 1) ^ 2 := by
    rw [hq_ratio, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans hcov (mul_le_mul_of_nonneg_left hsq_le (le_of_lt hβ)))
      (le_of_lt h2p_pos)
  have hdef : deltaPhiBeta β p θ = phiBeta β θ - (mIndep u q + (q / (1 - q)) * β * (u - 1) ^ 2) := rfl
  linarith

/-- **`T1` Direct 4-Line Master Contraction Identity & One-Step `Φ_β` Preservation:** -/
theorem t1_direct_four_line_master_contraction_identity
    (p M cov ab2z c1ArcDirect mCge2 : ℚ) :
    (p ≠ 0 → p - 2 ≠ 0 → p - 2 * M ≠ 0 →
      directMasterM p M cov ab2z c1ArcDirect mCge2 - mIndep M (2 / p) =
        (2 / (p - 2)) * cov - dPureCushion p M + ab2z / (p - 2) + c1ArcDirect + mCge2) ∧
    (∀ β θ : ℚ, 0 < β → 5 ≤ p → 0 ≤ θ → (1 + β) * θ < 1 →
      1 ≤ M → M ≤ phiBeta β ((1 - 2 / p) * θ) → cov ≤ β * (M - 1) ^ 2 →
      ab2z / (p - 2) + c1ArcDirect + mCge2 ≤ dPureCushion p M + deltaPhiBeta β p θ →
      directMasterM p M cov ab2z c1ArcDirect mCge2 ≤ phiBeta β θ) := by
  have hid : p ≠ 0 → p - 2 ≠ 0 → p - 2 * M ≠ 0 →
      directMasterM p M cov ab2z c1ArcDirect mCge2 - mIndep M (2 / p) =
        (2 / (p - 2)) * cov - dPureCushion p M + ab2z / (p - 2) + c1ArcDirect + mCge2 :=
    fun hp0 hp2 hp2M => by
      rw [mIndep_two_div_p hp0 hp2M]; unfold directMasterM dPureCushion
      field_simp [hp2, hp2M]; ring
  refine ⟨hid, fun β θ hβ hp hθ hdom hM1 hMu hcov habs => ?_⟩
  have hp_pos : (0 : ℚ) < p := by linarith
  have h1qu_pos : 0 < 1 - (2 / p) * phiBeta β ((1 - 2 / p) * θ) :=
    (deltaPhiBeta_nonneg_of_nonneg β p θ hβ hp hθ hdom).2.1
  have h1qM_pos : 0 < 1 - (2 / p) * M := by
    have hq_pos : (0 : ℚ) < 2 / p := div_pos (by norm_num) hp_pos
    nlinarith
  have hp2M_ne : p - 2 * M ≠ 0 := by
    have hrew : (p - 2 * M) / p = 1 - (2 / p) * M := by field_simp [ne_of_gt hp_pos]
    intro h0; rw [h0, zero_div] at hrew; linarith
  have heq := hid (ne_of_gt hp_pos) (by linarith) hp2M_ne
  exact one_step_phiBeta_contraction_core hβ hp hθ hdom hM1 hMu hcov
    (show ab2z / (p - 2) + c1ArcDirect + mCge2 - dPureCushion p M ≤ deltaPhiBeta β p θ by linarith)
    (by linarith)

/-- **Exact `O(1/p)` Restoring Drag Identity & `τ_obs ≤ β * (1 + β * (M - 1))` Inductive Step:** -/
theorem t1_restoring_drag_and_tau_obs_inductive_step
    (p M C2 tilted delta_M span_sum β : ℚ) :
    let pm2 := p - 2
    let M_main := M + (2 / pm2) * (M * (M - 1) + C2)
    let M_n := M_main + delta_M
    let Cov_n := C2 * (1 + 4 * (M - 1) / pm2) + (4 / pm2) * tilted -
      (4 / pm2 ^ 2) * (M * (M - 1) + C2) ^ 2 + span_sum
    let tau_cap := β * (1 + β * (M - 1))
    let drag_coeff := 1 + 4 * (1 - β) * (M - 1) / pm2
    (pm2 ≠ 0 →
      Cov_n - β * (M_n - 1) ^ 2 =
        (C2 - β * (M - 1) ^ 2) * drag_coeff +
        (4 / pm2) * (tilted - tau_cap * (M - 1) ^ 2) -
        (4 * (1 + β) / pm2 ^ 2) * (M * (M - 1) + C2) ^ 2 +
        (span_sum - β * (2 * (M_main - 1) * delta_M + delta_M ^ 2))) ∧
    (2 < p → 0 ≤ β → 1 < M → 0 ≤ drag_coeff →
      C2 ≤ β * (M - 1) ^ 2 →
      tilted / (M - 1) ^ 2 ≤ tau_cap →
      span_sum - β * (2 * (M_main - 1) * delta_M + delta_M ^ 2) ≤
        (4 * (1 + β) / pm2 ^ 2) * (M * (M - 1) + C2) ^ 2 →
      Cov_n ≤ β * (M_n - 1) ^ 2) := by
  dsimp only
  have hid : p - 2 ≠ 0 →
      (C2 * (1 + 4 * (M - 1) / (p - 2)) + 4 / (p - 2) * tilted -
          4 / (p - 2) ^ 2 * (M * (M - 1) + C2) ^ 2 + span_sum) -
        β * (M + 2 / (p - 2) * (M * (M - 1) + C2) + delta_M - 1) ^ 2 =
      (C2 - β * (M - 1) ^ 2) * (1 + 4 * (1 - β) * (M - 1) / (p - 2)) +
      4 / (p - 2) * (tilted - β * (1 + β * (M - 1)) * (M - 1) ^ 2) -
      4 * (1 + β) / (p - 2) ^ 2 * (M * (M - 1) + C2) ^ 2 +
      (span_sum - β * (2 * (M + 2 / (p - 2) * (M * (M - 1) + C2) - 1) * delta_M + delta_M ^ 2)) :=
    fun hpm2 => by field_simp [hpm2]; ring
  refine ⟨hid, fun hp2 _hβ hM1 hdrag hC2 htau hspan => ?_⟩
  have hpm2_pos : (0 : ℚ) < p - 2 := by linarith
  have hsq_pos : (0 : ℚ) < (M - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have htilted_le : tilted ≤ β * (1 + β * (M - 1)) * (M - 1) ^ 2 :=
    (div_le_iff₀ hsq_pos).mp htau
  have ht1 : (C2 - β * (M - 1) ^ 2) * (1 + 4 * (1 - β) * (M - 1) / (p - 2)) ≤ 0 := by
    have hnn := mul_nonneg (show 0 ≤ β * (M - 1) ^ 2 - C2 by linarith) hdrag; linarith
  have ht2 : 4 / (p - 2) * (tilted - β * (1 + β * (M - 1)) * (M - 1) ^ 2) ≤ 0 := by
    have hnn := mul_nonneg (le_of_lt (div_pos (by norm_num : (0 : ℚ) < 4) hpm2_pos))
      (show 0 ≤ β * (1 + β * (M - 1)) * (M - 1) ^ 2 - tilted by linarith)
    linarith
  have heq := hid (ne_of_gt hpm2_pos)
  linarith

/-- **`v3.27-GUARD-TWIN-01` Uniform-`λ` `Φ_β` Induction Receiver (`∀ lam ∈ Set.Icc 0 (θ₀ / μ n)`):**
    Any uniform constant covariance bound `Cov n lam ≤ β * (M n lam - 1)^2` paired with span-tail
    absorption `tailNet n lam ≤ deltaPhiBeta β (p (n + 1)) (lam * μ (n + 1))` preserves
    `M n lam ≤ Φ_β(lam * μ n)` for all `n ≥ n₀` and all `lam ∈ Set.Icc 0 (θ₀ / μ n)`. -/
theorem twin_uniform_lambda_phiBeta_induction_receiver
    {β θ₀ : ℚ} (hβ : 0 < β) (_hθ₀ : 0 < θ₀) (hdom : (1 + β) * θ₀ < 1)
    {n₀ : ℕ} {p : ℕ → ℕ} {μ : ℕ → ℚ} {M Cov tailNet : ℕ → ℚ → ℚ}
    (hp : ∀ n : ℕ, n₀ ≤ n → 5 ≤ p (n + 1))
    (hμ_pos : ∀ n : ℕ, n₀ ≤ n → 0 < μ n)
    (hμ_step : ∀ n : ℕ, n₀ ≤ n → μ (n + 1) = μ n / (1 - 2 / (p (n + 1) : ℚ)))
    (h_base : ∀ lam ∈ Set.Icc (0 : ℚ) (θ₀ / μ n₀), 1 ≤ M n₀ lam ∧ M n₀ lam ≤ phiBeta β (lam * μ n₀))
    (h_ge1 : ∀ n : ℕ, n₀ ≤ n → ∀ lam ∈ Set.Icc (0 : ℚ) (θ₀ / μ (n + 1)), 1 ≤ M (n + 1) lam)
    (h_cov : ∀ n : ℕ, n₀ ≤ n → ∀ lam ∈ Set.Icc (0 : ℚ) (θ₀ / μ (n + 1)),
      Cov n lam ≤ β * (M n lam - 1) ^ 2)
    (h_tail : ∀ n : ℕ, n₀ ≤ n → ∀ lam ∈ Set.Icc (0 : ℚ) (θ₀ / μ (n + 1)),
      tailNet n lam ≤ deltaPhiBeta β (p (n + 1) : ℚ) (lam * μ (n + 1)))
    (h_step : ∀ n : ℕ, n₀ ≤ n → ∀ lam ∈ Set.Icc (0 : ℚ) (θ₀ / μ (n + 1)),
      M (n + 1) lam ≤ mIndep (M n lam) (2 / (p (n + 1) : ℚ)) +
        (2 / ((p (n + 1) : ℚ) - 2)) * Cov n lam + tailNet n lam) :
    ∀ n : ℕ, n₀ ≤ n → ∀ lam ∈ Set.Icc (0 : ℚ) (θ₀ / μ n),
      1 ≤ M n lam ∧ M n lam ≤ phiBeta β (lam * μ n) := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero => simpa only [Nat.add_zero] using h_base
  | succ d ih =>
    have hn_ge : n₀ ≤ n₀ + d := Nat.le_add_right n₀ d
    intro lam hlam
    obtain ⟨hlam0, hlam_hi⟩ := Set.mem_Icc.mp hlam
    have hpn5 : (5 : ℚ) ≤ (p ((n₀ + d) + 1) : ℚ) := by exact_mod_cast hp (n₀ + d) hn_ge
    have hpn_pos : (0 : ℚ) < (p ((n₀ + d) + 1) : ℚ) := by linarith
    set q : ℚ := 2 / (p ((n₀ + d) + 1) : ℚ)
    have hq_pos : (0 : ℚ) < q := div_pos (by norm_num) hpn_pos
    have h1q_pos : (0 : ℚ) < 1 - q := by
      rw [show 1 - q = ((p ((n₀ + d) + 1) : ℚ) - 2) / (p ((n₀ + d) + 1) : ℚ) by
        dsimp only [q]; field_simp [ne_of_gt hpn_pos]]
      exact div_pos (by linarith) hpn_pos
    have hμn_pos : 0 < μ (n₀ + d) := hμ_pos (n₀ + d) hn_ge
    have hμ1_pos : 0 < μ ((n₀ + d) + 1) := hμ_pos ((n₀ + d) + 1) (Nat.le_add_right n₀ (d + 1))
    have hμ_eq : μ (n₀ + d) = (1 - q) * μ ((n₀ + d) + 1) := by
      rw [hμ_step (n₀ + d) hn_ge]
      change μ (n₀ + d) = (1 - q) * (μ (n₀ + d) / (1 - q))
      exact (mul_div_cancel₀ _ (ne_of_gt h1q_pos)).symm
    set θ : ℚ := lam * μ ((n₀ + d) + 1)
    have hθ_nn : 0 ≤ θ := mul_nonneg hlam0 (le_of_lt hμ1_pos)
    have hθ_le : θ ≤ θ₀ := (le_div_iff₀ hμ1_pos).mp hlam_hi
    have hθ_dom : (1 + β) * θ < 1 := by nlinarith
    have hprev_arg : lam * μ (n₀ + d) = (1 - q) * θ := by rw [hμ_eq]; dsimp only [θ]; ring
    have hlam_prev : lam ∈ Set.Icc (0 : ℚ) (θ₀ / μ (n₀ + d)) := by
      refine Set.mem_Icc.mpr ⟨hlam0, (le_div_iff₀ hμn_pos).mpr ?_⟩
      rw [hprev_arg]; nlinarith
    obtain ⟨hM_ge1, hM_le⟩ := ih hn_ge lam hlam_prev
    rw [hprev_arg] at hM_le
    refine ⟨h_ge1 (n₀ + d) hn_ge lam hlam, ?_⟩
    exact one_step_phiBeta_contraction_core hβ hpn5 hθ_nn hθ_dom hM_ge1 hM_le
      (h_cov (n₀ + d) hn_ge lam hlam) (h_tail (n₀ + d) hn_ge lam hlam)
      (h_step (n₀ + d) hn_ge lam hlam)

/-- Global phase-independent max-void bound `J_twin(P_n#) ≤ J`: no run of `J + 1` consecutive
    twin-rail indices is completely obstructed by active prime waves `5 ≤ q ≤ p_curr`. -/
def MaxObstructedRunBound (p_curr J : ℕ) : Prop :=
  ∀ k_start : ℕ, ∃ j : ℕ, j ≤ J ∧ ¬ TwinWaveFunctions.ObstructedByActiveWave p_curr (k_start + j)

/-- **Single-Anchor Survival from `J_twin < W_twin` (`#118` Hook):** -/
theorem flicker_survival_of_max_void_lt_window
    (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
    {K0 k_lo W_twin J : ℕ} (hK0 : K0 ≤ k_lo)
    (h_win : ∀ j : ℕ, j < W_twin → TwinWaveFunctions.InFirstWaveSegment A (k_lo + j))
    (h_void : MaxObstructedRunBound A.p_curr J) (h_lt : J < W_twin) :
    TwinSegmentRelayAndBisection.FlickerWindowSurvival A K0 := by
  obtain ⟨j, hj_le, hnot_obs⟩ := h_void k_lo
  exact ⟨k_lo + j, le_trans hK0 (Nat.le_add_right k_lo j), h_win j (lt_of_le_of_lt hj_le h_lt), hnot_obs⟩

/-- **Unbounded Twin-Prime Closure from `J_twin(P_n#) < W_twin(n)` (`#118` Compatible):** -/
theorem unbounded_twin_primes_from_max_void_lt_window
    (h_family : ∀ K0 : ℕ, ∃ (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
      (k_lo W_twin J : ℕ), 5 ≤ A.p_curr ∧ K0 ≤ k_lo ∧
      (∀ j : ℕ, j < W_twin → TwinWaveFunctions.InFirstWaveSegment A (k_lo + j)) ∧
      MaxObstructedRunBound A.p_curr J ∧ J < W_twin) :
    ∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ TwinWaveFunctions.IsTwinPrimeSlot k := by
  intro K0
  obtain ⟨A, k_lo, W_twin, J, hp5, hK0, h_win, h_void, h_lt⟩ := h_family K0
  obtain ⟨k, hk0, hk_seg, hnot_obs⟩ :=
    flicker_survival_of_max_void_lt_window A hK0 h_win h_void h_lt
  refine ⟨k, hk0, ?_⟩
  by_contra hnot_twin
  exact hnot_obs (TwinReciprocalSegmentReduction.reciprocal_segment_reduction_proved A hp5 k hk_seg hnot_twin)

/-- **End-to-End `Φ_β` Uniform-`λ` Unbounded Twin-Prime Closure Receiver (`#118` Compatible):**
    Combines `twin_uniform_lambda_phiBeta_induction_receiver` at `θ₀ = (3 / 4) / (1 + β)`
    (yielding `M n (θ₀ / μ n) ≤ Φ_β(θ₀) ≤ 4` for all `n ≥ n₀`) with any anchor extraction turning
    `M n (θ₀ / μ n) ≤ 4` into `J_twin(P_n#) < W_twin(n)` to deduce infinitely many twin primes. -/
theorem unbounded_twin_primes_from_phiBeta_closure
    {β : ℚ} (hβ : 0 < β) {n₀ : ℕ} {p : ℕ → ℕ} {μ : ℕ → ℚ} {M Cov tailNet : ℕ → ℚ → ℚ}
    (hp : ∀ n : ℕ, n₀ ≤ n → 5 ≤ p (n + 1))
    (hμ_pos : ∀ n : ℕ, n₀ ≤ n → 0 < μ n)
    (hμ_step : ∀ n : ℕ, n₀ ≤ n → μ (n + 1) = μ n / (1 - 2 / (p (n + 1) : ℚ)))
    (h_base : ∀ lam ∈ Set.Icc (0 : ℚ) (((3 / 4 : ℚ) / (1 + β)) / μ n₀),
      1 ≤ M n₀ lam ∧ M n₀ lam ≤ phiBeta β (lam * μ n₀))
    (h_ge1 : ∀ n : ℕ, n₀ ≤ n → ∀ lam ∈ Set.Icc (0 : ℚ) (((3 / 4 : ℚ) / (1 + β)) / μ (n + 1)),
      1 ≤ M (n + 1) lam)
    (h_cov : ∀ n : ℕ, n₀ ≤ n → ∀ lam ∈ Set.Icc (0 : ℚ) (((3 / 4 : ℚ) / (1 + β)) / μ (n + 1)),
      Cov n lam ≤ β * (M n lam - 1) ^ 2)
    (h_tail : ∀ n : ℕ, n₀ ≤ n → ∀ lam ∈ Set.Icc (0 : ℚ) (((3 / 4 : ℚ) / (1 + β)) / μ (n + 1)),
      tailNet n lam ≤ deltaPhiBeta β (p (n + 1) : ℚ) (lam * μ (n + 1)))
    (h_step : ∀ n : ℕ, n₀ ≤ n → ∀ lam ∈ Set.Icc (0 : ℚ) (((3 / 4 : ℚ) / (1 + β)) / μ (n + 1)),
      M (n + 1) lam ≤ mIndep (M n lam) (2 / (p (n + 1) : ℚ)) +
        (2 / ((p (n + 1) : ℚ) - 2)) * Cov n lam + tailNet n lam)
    (h_anchor_of_cap : ∀ K0 : ℕ, ∃ (n : ℕ)
      (A : FlickerWaveform.WaveSegmentDefinition.ConsecutivePrimeSegmentAnchor)
      (k_lo W_twin J : ℕ), n₀ ≤ n ∧ 5 ≤ A.p_curr ∧ K0 ≤ k_lo ∧
      (∀ j : ℕ, j < W_twin → TwinWaveFunctions.InFirstWaveSegment A (k_lo + j)) ∧
      (M n (((3 / 4 : ℚ) / (1 + β)) / μ n) ≤ 4 → MaxObstructedRunBound A.p_curr J ∧ J < W_twin)) :
    ∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧ TwinWaveFunctions.IsTwinPrimeSlot k := by
  set θ₀ : ℚ := (3 / 4 : ℚ) / (1 + β)
  obtain ⟨⟨hθ₀_pos, hθ₀_dom, _, hphi_le4⟩, _⟩ := phiBeta_operating_point_cap_le_four β (le_of_lt hβ)
  have hind := twin_uniform_lambda_phiBeta_induction_receiver hβ hθ₀_pos hθ₀_dom
    hp hμ_pos hμ_step h_base h_ge1 h_cov h_tail h_step
  refine unbounded_twin_primes_from_max_void_lt_window fun K0 => ?_
  obtain ⟨n, A, k_lo, W_twin, J, hn, hp5, hK0, h_win, h_void_of_cap⟩ := h_anchor_of_cap K0
  have hμn_pos : 0 < μ n := hμ_pos n hn
  have hmem : θ₀ / μ n ∈ Set.Icc (0 : ℚ) (θ₀ / μ n) :=
    Set.mem_Icc.mpr ⟨le_of_lt (div_pos hθ₀_pos hμn_pos), le_rfl⟩
  have hM_le : M n (θ₀ / μ n) ≤ 4 := by
    have h1 := (hind n hn (θ₀ / μ n) hmem).2
    rw [div_mul_cancel₀ θ₀ (ne_of_gt hμn_pos)] at h1
    exact le_trans h1 hphi_le4
  obtain ⟨h_void, h_lt⟩ := h_void_of_cap hM_le
  exact ⟨A, k_lo, W_twin, J, hp5, hK0, h_win, h_void, h_lt⟩

end
end ExactFlickerTheorem.TwinPrimes.Research.TwinPhiBetaSuperSolutionAndTier1ClosureBridge
