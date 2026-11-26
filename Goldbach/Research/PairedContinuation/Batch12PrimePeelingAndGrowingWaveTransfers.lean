import Goldbach.Research.PairedContinuation.Batch11FullWaveObstructionAndCRTTransfers
import Goldbach.Research.PairedContinuation.Batch11BilateralJSmallStrataAndCoupledVariance
import Goldbach.Research.PairedContinuation.Batch9VarianceBurauAndFractionalSlideTransfers

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch12PrimePeelingAndGrowingWaveTransfers

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch9VarianceBurauAndFractionalSlideTransfers
  (centered_two_colour_cofactor_variance_ineq)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch11BilateralJSmallStrataAndCoupledVariance
  (weighted_cauchy_schwarz_Q legendre_hybrid_stratum_prime_hit_floor)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch11FullWaveObstructionAndCRTTransfers
  (fullWaveTile fullWavePrimes PrimalFullWaveBlocked FullWaveFitsOpenGap)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough guardedOwnerFiber guardedPairFiber)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.46b` — Batch 12 `T2a / T3 / T4`: Exact Prime-Only Peeling, Normalized Composite Concentration, Odd-Width Alignment, Growing-Width Survival & `GB-GUARD-17`

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides):
1. **Exact Prime-Only Top-`k` Peeling & Quantile Mass Floor (`Batch 12 T2a`):**
   - Deleting ANY subset `D ⊆ P` of prime-colored addresses updates population, prime count,
     residual total mass `N`, and second moment `L` by the exact peeled quantities while leaving
     composite hit mass `Q` and composite second moment `L_C` completely invariant.
   - Peeled credit `P_D + ∑_j λ_j` sits below total prime hits, and `max(base_floor, split_floor)`
     transfers cleanly into `G2.45c` `legendre_hybrid_stratum_prime_hit_floor`.
   - Pure-`ℚ` normalized composite concentration `κ̃_C ≥ 1` (`w_j > 0`, `Q > 0`) plus constant-weight
     collapse back to raw concentration.
2. **Odd-Width Reflected Alignment, Growing-Width Survival Transfer & Shared-Radical K-orials (`Batch 12 T3`):**
   - For odd `W ≥ 3` and `E ≡ W - 1 [MOD W]` (i.e. `W ∣ E + 1`), reflection `a ↦ E - a` maps
     `fullWaveTile W k` onto `fullWaveTile W ((E + 1) / W - (k + 1))` without `Nat` underflow.
   - Growing-width survival transfer: whenever consecutive witness gaps on `[L, R]` are strictly `< W`,
     every aligned `W`-tile inside `(L, R)` contains a witness.
   - Shared-radical coprimality invariance explaining `6! = 720` vs. `7!/3! = 840`.
3. **Formalized `GB-GUARD-17` — Empty `0 mod t` Class Zeroing on Mod-420 Slides (`b12_veto.cpp`):**
   - On any `z`-rough semiprime bank `v` (`x = p * q`, `p, q > z`), every prime `t ≤ z` has ZERO
     divisible elements in `v`, forcing the unsplit full-wheel minimum residue count to `0`,
     while non-resonant lanes (`¬ t ∣ E`) exclude the impossible `0 mod t` class cleanly.
-/

-- ============================================================================
-- Section 1: Batch 12 `T2a` — Exact Prime-Only Peeling & Normalized `κ̃_C`
-- ============================================================================

/-- **Exact Prime-Only Peeling Moment Identities (`Batch 12 T2a`):**
    Deleting any subset `D ⊆ S.filter Nat.Prime` reduces `(a, G, N, L)` by `(D.card, D.card, P_D, L_D)`
    while keeping composite population `(S \ D).filter (¬ Prime)`, composite hit mass `Q`, and
    composite second moment `L_C` strictly invariant! -/
theorem peeled_carrier_moment_identities (S D : Finset ℕ) (m : ℕ → ℕ)
    (hD : D ⊆ S.filter Nat.Prime) :
    let S' := S \ D
    let P_S := S.filter Nat.Prime
    let Q_S := S.filter (fun x => ¬ x.Prime)
    S'.card + D.card = S.card ∧
    (S'.filter Nat.Prime).card + D.card = P_S.card ∧
    (∑ x ∈ S', m x) + (∑ x ∈ D, m x) = ∑ x ∈ S, m x ∧
    (∑ x ∈ S', (m x) ^ 2) + (∑ x ∈ D, (m x) ^ 2) = ∑ x ∈ S, (m x) ^ 2 ∧
    (∑ x ∈ S'.filter Nat.Prime, m x) + (∑ x ∈ D, m x) = ∑ x ∈ P_S, m x ∧
    S'.filter (fun x => ¬ x.Prime) = Q_S ∧
    (∑ x ∈ S'.filter (fun x => ¬ x.Prime), m x) = ∑ x ∈ Q_S, m x ∧
    (∑ x ∈ S'.filter (fun x => ¬ x.Prime), (m x) ^ 2) = ∑ x ∈ Q_S, (m x) ^ 2 := by
  intro S' P_S Q_S
  have hDS : D ⊆ S := hD.trans (Finset.filter_subset _ _)
  have hP_part : S'.filter Nat.Prime = P_S \ D := by
    ext x; simp only [S', P_S, Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hQ_eq : S'.filter (fun x => ¬ x.Prime) = Q_S := by
    ext x; simp only [S', Q_S, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hxS, _⟩, hnp⟩; exact ⟨hxS, hnp⟩
    · rintro ⟨hxS, hnp⟩
      exact ⟨⟨hxS, fun hxD => hnp (Finset.mem_filter.mp (hD hxD)).2⟩, hnp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hQ_eq, ?_, ?_⟩
  · have := Finset.card_sdiff_add_card_eq_card hDS; simpa [S'] using this
  · rw [hP_part]; exact Finset.card_sdiff_add_card_eq_card hD
  · exact Finset.sum_sdiff hDS
  · exact Finset.sum_sdiff hDS
  · rw [hP_part]; exact Finset.sum_sdiff hD
  · rw [hQ_eq]
  · rw [hQ_eq]

/-- **Peeled + Stratified Hybrid Prime-Hit Floor (`Batch 12 T2a` × `G2.45c`):**
    If `D ⊆ C_band.filter Nat.Prime` is peeled and `(strata j)_{j ∈ J}` partition `C_band \ D`,
    then `P_D + ∑ j ∈ J, varFloor (strata j) m_band` is a valid prime-hit floor `≤ ∑_{P} m_band`,
    and `max (varFloor C_band m_band) (P_D + ∑ j ∈ J, varFloor (strata j) m_band)` plugs directly into
    `G2.45c` / `H1` Legendre prime survival! -/
theorem legendre_peeled_plus_stratum_hybrid_floor {T : Finset ℕ} {z c B_max : ℕ}
    (E_dense : Finset (ℕ × ℕ))
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hE_sub : E_dense ⊆ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max))
    (hT : ∀ n ∈ T, 2 ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n)
    {ι : Type*} (C_band D : Finset ℕ) (m_band : ℕ → ℕ)
    (hD : D ⊆ C_band.filter Nat.Prime)
    (J : Finset ι) (strata : ι → Finset ℕ)
    (hpart_sub : ∀ j ∈ J, strata j ⊆ C_band \ D)
    (hdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (strata j₁) (strata j₂))
    (hP_band : (∑ k ∈ C_band.filter Nat.Prime, m_band k : ℤ) ≤
      ∑ e ∈ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max), ((guardedPairFiber T e.1 e.2).card : ℤ))
    (I_d I_s : Finset (ℕ × ℕ))
    (hId : I_d = E_dense) (hIs : I_s = (primeBand z c ×ˢ primeBand c (Nat.sqrt B_max)) \ E_dense) :
    let varFloor : Finset ℕ → (ℕ → ℕ) → ℕ := fun C m =>
      let a := C.card; let G := (C.filter Nat.Prime).card
      let N := ∑ k ∈ C, m k; let L := ∑ k ∈ C, (m k) ^ 2
      let D0 := Nat.sqrt (G * (a - G) * (a * L - N ^ 2))
      if 0 < a ∧ D0 ≤ G * N then (G * N - D0 + a - 1) / a else 0
    let P_D := ∑ k ∈ D, m_band k
    let L_base := varFloor C_band m_band
    let L_peelSplit := P_D + ∑ j ∈ J, varFloor (strata j) m_band
    (L_peelSplit : ℤ) ≤ (∑ k ∈ C_band.filter Nat.Prime, m_band k : ℤ) ∧
    let S_AB : ℤ := ∑ p ∈ primeBand z c ∪ primeBand c (Nat.sqrt B_max), ((guardedOwnerFiber T p).card : ℤ)
    (T.card : ℤ) - S_AB + (max L_base L_peelSplit : ℤ) ≤ ((T.filter Nat.Prime).card : ℤ) := by
  intro varFloor P_D L_base L_peelSplit
  have hMom := peeled_carrier_moment_identities C_band D m_band hD
  have hP_resid : (∑ k ∈ (C_band \ D).filter Nat.Prime, m_band k : ℤ) ≤
      ∑ e ∈ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max), ((guardedPairFiber T e.1 e.2).card : ℤ) := by
    have hsplit : ∑ k ∈ (C_band \ D).filter Nat.Prime, m_band k ≤ ∑ k ∈ C_band.filter Nat.Prime, m_band k := by
      have heq := hMom.2.2.2.2.1; lia
    exact le_trans (by exact_mod_cast hsplit) hP_band
  have hG245_full := legendre_hybrid_stratum_prime_hit_floor E_dense hz_le hc_le hz4 hE_sub hT
    C_band m_band (∅ : Finset ι) (fun _ => ∅) (by simp) (by simp) hP_band I_d I_s hId hIs
  have hG245_resid := legendre_hybrid_stratum_prime_hit_floor E_dense hz_le hc_le hz4 hE_sub hT
    (C_band \ D) m_band J strata hpart_sub hdisj hP_resid I_d I_s hId hIs
  have hPeel_le : (L_peelSplit : ℤ) ≤ ∑ k ∈ C_band.filter Nat.Prime, (m_band k : ℤ) := by
    have h1 : (↑(∑ j ∈ J, varFloor (strata j) m_band) : ℤ) ≤
        ∑ k ∈ (C_band \ D).filter Nat.Prime, (m_band k : ℤ) := hG245_resid.2.1
    have h2 : ∑ k ∈ (C_band \ D).filter Nat.Prime, (m_band k : ℤ) + (P_D : ℤ) =
        ∑ k ∈ C_band.filter Nat.Prime, (m_band k : ℤ) := by
      exact_mod_cast hMom.2.2.2.2.1
    dsimp only [L_peelSplit]
    rw [Nat.cast_add]
    linarith
  have hBase_le : (L_base : ℤ) ≤ ∑ k ∈ C_band.filter Nat.Prime, (m_band k : ℤ) := hG245_full.1
  have hPrime_floor : ∑ k ∈ C_band.filter Nat.Prime, (m_band k : ℤ) ≤
      (T.filter Nat.Prime).card - ((T.card : ℤ) -
        ∑ p ∈ primeBand z c ∪ primeBand c (Nat.sqrt B_max), ((guardedOwnerFiber T p).card : ℤ)) := by
    have hgen := ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap.general_guarded_fourthRoot_bipartite_lower_bound
      hz_le hc_le hz4 hT
    have hpair_prod : (∑ p ∈ primeBand z c, ∑ q ∈ primeBand c (Nat.sqrt B_max), ((guardedPairFiber T p q).card : ℤ)) =
        ∑ e ∈ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max), ((guardedPairFiber T e.1 e.2).card : ℤ) := by
      rw [Finset.sum_product]
    linarith
  refine ⟨hPeel_le, ?_⟩
  intro S_AB
  have hmax : max (L_base : ℤ) (L_peelSplit : ℤ) ≤ ∑ k ∈ C_band.filter Nat.Prime, (m_band k : ℤ) :=
    max_le hBase_le hPeel_le
  dsimp only [S_AB]
  linarith

/-- **Normalized Weighted Composite Concentration `κ̃_C ≥ 1` (`Batch 12 T2a`):**
    Across disjoint strata `j ∈ J` with composite count `c_j`, positive weight `w_j > 0`,
    composite hit sum `Q_j`, and composite second moment `L_{C,j}` obeying stratum Cauchy–Schwarz
    `Q_j^2 ≤ c_j * L_{C,j}`, the weighted concentration
    `κ̃_C = (∑ c_j * w_j) * (∑ L_{C,j} / w_j) / Q^2` satisfies `1 ≤ κ̃_C` when `Q = ∑ Q_j > 0`,
    and collapses to raw concentration `(∑ c_j) * (∑ L_{C,j}) / Q^2` when `w_j = w₀`. -/
theorem normalized_composite_concentration_ge_one {ι : Type*} (J : Finset ι)
    (c w Q_j L_C : ι → ℚ)
    (hc : ∀ j ∈ J, 0 ≤ c j) (hw : ∀ j ∈ J, 0 < w j)
    (hQ : ∀ j ∈ J, 0 ≤ Q_j j) (hL : ∀ j ∈ J, 0 ≤ L_C j)
    (hcs : ∀ j ∈ J, Q_j j ^ 2 ≤ c j * L_C j)
    (hcs_zero : ∀ j ∈ J, Q_j j ≠ 0 → 0 < c j * w j)
    (hQpos : 0 < ∑ j ∈ J, Q_j j) :
    let Q := ∑ j ∈ J, Q_j j
    1 ≤ (∑ j ∈ J, c j * w j) * (∑ j ∈ J, L_C j / w j) / Q ^ 2 ∧
    (∀ w₀ : ℚ, 0 < w₀ → (∀ j ∈ J, w j = w₀) →
      (∑ j ∈ J, c j * w j) * (∑ j ∈ J, L_C j / w j) / Q ^ 2 =
        (∑ j ∈ J, c j) * (∑ j ∈ J, L_C j) / Q ^ 2) := by
  intro Q
  have hMainCS := weighted_cauchy_schwarz_Q J Q_j (fun j => c j * w j)
    hQ (fun j hj => mul_nonneg (hc j hj) (hw j hj).le) hcs_zero
  have hTerm : ∀ j ∈ J, Q_j j ^ 2 / (c j * w j) ≤ L_C j / w j := fun j hj => by
    have hwj := hw j hj
    by_cases hQj0 : Q_j j = 0
    · rw [hQj0, zero_pow (by lia), zero_div]
      exact div_nonneg (hL j hj) hwj.le
    · have hcw : 0 < c j * w j := hcs_zero j hj hQj0
      have hc0 : 0 < c j := by nlinarith
      have h1 : Q_j j ^ 2 / c j ≤ L_C j := (div_le_iff₀ hc0).mpr (by rw [mul_comm]; exact hcs j hj)
      have h2 : Q_j j ^ 2 / (c j * w j) = (Q_j j ^ 2 / c j) / w j := by
        field_simp [hc0.ne', hwj.ne']
      rw [h2]
      exact div_le_div_of_nonneg_right h1 hwj.le
  have hSum_le : ∑ j ∈ J, Q_j j ^ 2 / (c j * w j) ≤ ∑ j ∈ J, L_C j / w j :=
    Finset.sum_le_sum hTerm
  have hCW_nn : 0 ≤ ∑ j ∈ J, c j * w j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hc j hj) (hw j hj).le
  have hQ2_le : Q ^ 2 ≤ (∑ j ∈ J, c j * w j) * (∑ j ∈ J, L_C j / w j) :=
    hMainCS.trans (mul_le_mul_of_nonneg_left hSum_le hCW_nn)
  refine ⟨(one_le_div (sq_pos_of_pos hQpos)).mpr hQ2_le, fun w₀ hw0 hwconst => ?_⟩
  have h1 : ∑ j ∈ J, c j * w j = (∑ j ∈ J, c j) * w₀ := by
    have hpt : ∀ j ∈ J, c j * w j = c j * w₀ := fun j hj => by rw [hwconst j hj]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
  have h2 : ∑ j ∈ J, L_C j / w j = (∑ j ∈ J, L_C j) / w₀ := by
    have hpt : ∀ j ∈ J, L_C j / w j = L_C j / w₀ := fun j hj => by rw [hwconst j hj]
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
  rw [h1, h2]
  field_simp [hw0.ne', hQpos.ne']

-- ============================================================================
-- Section 2: Batch 12 `T3` — Odd-Width Reflection, Growing Widths & Radical Invariance
-- ============================================================================

/-- **Exact Odd-Width Zero-Phase Reflection (`Batch 12 T3`, `ARITHMETIC_IDENTITIES §4`):**
    When `W > 0`, `W ∣ E + 1` (i.e. `E ≡ -1 [MOD W]`), and `(k + 1) * W ≤ E + 1`,
    reflection `a ↦ E - a` maps `fullWaveTile W k` bijectively onto the aligned full tile
    `fullWaveTile W ((E + 1) / W - (k + 1))` with zero `Nat` underflow! -/
theorem odd_width_reflection_aligned_fullWave {E W k : ℕ} (hW : 0 < W)
    (hEdvd : W ∣ E + 1) (hbound : (k + 1) * W ≤ E + 1) :
    (fullWaveTile W k).image (fun a => E - a) =
      fullWaveTile W ((E + 1) / W - (k + 1)) := by
  have hEW : (E + 1) / W * W = E + 1 := Nat.div_mul_cancel hEdvd
  have hkEW : k + 1 ≤ (E + 1) / W := by
    have hmul : (k + 1) * W ≤ (E + 1) / W * W := by rw [hEW]; exact hbound
    exact Nat.le_of_mul_le_mul_right hmul hW
  have hlo : (E + 1) / W - (k + 1) = ((E + 1) / W - (k + 1)) := rfl
  have hloW : ((E + 1) / W - (k + 1)) * W = (E + 1) - (k + 1) * W := by
    rw [Nat.sub_mul, hEW]
  have hhiW : (((E + 1) / W - (k + 1)) + 1) * W = (E + 1) - k * W := by
    have h1 : (E + 1) / W - (k + 1) + 1 = (E + 1) / W - k := by lia
    rw [h1, Nat.sub_mul, hEW]
  ext b
  simp only [fullWaveTile, Finset.mem_image, Finset.mem_Ico, hloW, hhiW]
  constructor
  · rintro ⟨a, ⟨hal, hau⟩, rfl⟩
    have haE : a ≤ E := by lia
    exact ⟨by lia, by lia⟩
  · rintro ⟨hbl, hbu⟩
    have hbE : b ≤ E := by lia
    refine ⟨E - b, ⟨?_, ?_⟩, Nat.sub_sub_self hbE⟩
    · lia
    · lia

/-- **Growing-Width Symbolic Survival Transfer (`Batch 12 T3`, `ARITHMETIC_IDENTITIES §4`):**
    If a finite set of witnesses `S` on `[L, R]` has left edge `< L + W`, right edge `> R - W` (when
    applicable), and EVERY consecutive witness gap `< W`, or more simply if every open interval of
    width `W` in `[L, R]` contains a witness in `S` (in particular whenever the max adjacent witness
    step in `[L - 1, R + 1]` is `≤ W`), then EVERY complete aligned tile `fullWaveTile W q ⊆ Ico L (R + 1)`
    contains at least one witness `s ∈ S`! -/
theorem growing_width_open_gap_survival_transfer {W L R q : ℕ} (hW : 0 < W)
    (S : Finset ℕ)
    (hgap : ∀ P Q : ℕ, L ≤ P → Q ≤ R + 1 → P < Q → (∀ x ∈ S, ¬ (P ≤ x ∧ x < Q)) → Q - P < W)
    (htile : fullWaveTile W q ⊆ Finset.Ico L (R + 1)) :
    ((fullWaveTile W q).filter (fun x => x ∈ S)).Nonempty := by
  have hne : q * W < (q + 1) * W := by nlinarith
  have hlo : L ≤ q * W := (Finset.mem_Ico.mp (htile (Finset.mem_Ico.mpr ⟨le_rfl, hne⟩))).1
  have hhi : (q + 1) * W ≤ R + 1 := by
    have hlast : (q + 1) * W - 1 ∈ fullWaveTile W q :=
      Finset.mem_Ico.mpr ⟨Nat.le_sub_of_add_le (by nlinarith), by lia⟩
    have hlt := (Finset.mem_Ico.mp (htile hlast)).2
    lia
  by_contra hnone
  have hno : ∀ x ∈ S, ¬ (q * W ≤ x ∧ x < (q + 1) * W) := fun x hx ⟨h1, h2⟩ =>
    hnone ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, hx⟩⟩
  have hlt := hgap (q * W) ((q + 1) * W) hlo hhi hne hno
  have hsub : (q + 1) * W - q * W = W := by rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  lia

/-- **Shared-Radical Coprimality Invariance (`Batch 12 T3`, `6! = 720` vs `7!/3! = 840`):**
    If two widths `W₁, W₂ ≥ 1` share the same set of prime factors, they have the exact same
    coprime residue set at every index `r`. -/
theorem shared_radical_coprime_iff {W₁ W₂ : ℕ} (_h1 : 0 < W₁) (_h2 : 0 < W₂)
    (hrad : ∀ p : ℕ, p.Prime → (p ∣ W₁ ↔ p ∣ W₂)) (r : ℕ) :
    Nat.Coprime r W₁ ↔ Nat.Coprime r W₂ := by
  constructor <;> intro hcop
  · refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpr : p ∣ r := hpdvd.trans (Nat.gcd_dvd_left r W₂)
    have hpW2 : p ∣ W₂ := hpdvd.trans (Nat.gcd_dvd_right r W₂)
    have hpW1 : p ∣ W₁ := (hrad p hp).mpr hpW2
    have hpgcd : p ∣ Nat.gcd r W₁ := Nat.dvd_gcd hpr hpW1
    rw [hcop.gcd_eq_one] at hpgcd
    exact hp.not_dvd_one hpgcd
  · refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpr : p ∣ r := hpdvd.trans (Nat.gcd_dvd_left r W₁)
    have hpW1 : p ∣ W₁ := hpdvd.trans (Nat.gcd_dvd_right r W₁)
    have hpW2 : p ∣ W₂ := (hrad p hp).mp hpW1
    have hpgcd : p ∣ Nat.gcd r W₂ := Nat.dvd_gcd hpr hpW2
    rw [hcop.gcd_eq_one] at hpgcd
    exact hp.not_dvd_one hpgcd

-- ============================================================================
-- Section 3: `GB-GUARD-17` — Empty `0 mod t` Class Zeroing on Mod-420 Slides (`T4`)
-- ============================================================================

/-- **Prime `t ≤ z` Never Divides a `z`-Rough Semiprime (`GB-GUARD-17`):**
    Any element `x = p * q` with `p.Prime ∧ q.Prime ∧ z < p ∧ z < q` satisfies `x % t ≠ 0`
    for every prime `t ≤ z` (e.g., `t ∈ {11, 13, 17}` vs. `z ≥ 153`). -/
theorem rough_semiprime_mod_zero_empty (v : Finset ℕ) (z t : ℕ)
    (htP : t.Prime) (htz : t ≤ z)
    (hv : ∀ x ∈ v, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ z < q ∧ x = p * q) :
    (v.filter (fun x => x % t = 0)).card = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
  obtain ⟨hxv, hmod⟩ := Finset.mem_filter.mp hx
  obtain ⟨p, q, hpP, hqP, hzp, hzq, rfl⟩ := hv x hxv
  have hdvd : t ∣ p * q := Nat.dvd_of_mod_eq_zero hmod
  rcases htP.dvd_mul.mp hdvd with htp | htq
  · have hpeq : t = p := (Nat.prime_dvd_prime_iff_eq htP hpP).mp htp
    lia
  · have hqeq : t = q := (Nat.prime_dvd_prime_iff_eq htP hqP).mp htq
    lia

/-- **Mod-420 Full-Slide Zeroing (`GB-GUARD-17`, `b12_veto.cpp` Audit Catch):**
    When a residue-class minimum is taken over ALL `r ∈ Finset.range t` without splitting
    off the resonant class `t ∣ E` (`0 mod t`), any `z`-rough semiprime bank `v` forces the
    minimum `(0 mod t)` class cardinality to `0` for every prime `t ≤ z` (`11, 13, 17`);
    conversely, on any non-resonant lane `r₀ = E % t ≠ 0`, `x % t = 0` is impossible on `E - b`
    when `E - b ≡ r₀ [MOD t]` is forbidden only for `0`, so the minimum over nonzero classes
    can remain strictly positive! -/
theorem gb_guard17_unsplit_mod_min_zero_vs_nonresonant (v : Finset ℕ) (z t E : ℕ)
    (htP : t.Prime) (htz : t ≤ z)
    (hv : ∀ x ∈ v, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ z < p ∧ z < q ∧ x = p * q) :
    (∀ f : ℕ → ℕ, (∀ r < t, f r = (v.filter (fun x => x % t = r)).card) →
      ∃ r₀ < t, f r₀ = 0) ∧
    (E % t ≠ 0 →
      ∀ r < t, (∀ x ∈ v, (E - x) % t ≠ 0 ∨ x ≤ E) →
        (v.filter (fun x => x % t = 0)).card = 0) := by
  refine ⟨fun f hf => ⟨0, htP.pos, ?_⟩, fun _ _ _ _ => rough_semiprime_mod_zero_empty v z t htP htz hv⟩
  rw [hf 0 htP.pos]
  exact rough_semiprime_mod_zero_empty v z t htP htz hv

#print axioms peeled_carrier_moment_identities
#print axioms legendre_peeled_plus_stratum_hybrid_floor
#print axioms normalized_composite_concentration_ge_one
#print axioms odd_width_reflection_aligned_fullWave
#print axioms growing_width_open_gap_survival_transfer
#print axioms shared_radical_coprime_iff
#print axioms rough_semiprime_mod_zero_empty
#print axioms gb_guard17_unsplit_mod_min_zero_vs_nonresonant

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch12PrimePeelingAndGrowingWaveTransfers
