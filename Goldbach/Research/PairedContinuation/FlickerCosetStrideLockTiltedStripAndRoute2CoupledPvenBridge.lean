module

public import Topologies.CoordinateGridTopology
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import Goldbach.Research.PairedContinuation.GoldbachAnchoredCosetBisectionAndPeeledMiddleBridge
public import Goldbach.Research.PairedContinuation.PrimeWavePulseContinuanceAndRankExtinctionBridge
public import Goldbach.Research.PairedContinuation.KuramaTail9PeelToCutMultiplicityAndG8SealBridge
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FlickerCosetStrideLockTiltedStripAndRoute2CoupledPvenBridge

open scoped BigOperators
open ExactFlickerTheorem.Topologies.CoordinateGridTopology
  (GridCoord toGridCoord ofGridCoord ofGridCoord_toGridCoord)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
  (WaveShearQuotientWitness zeroFiberHit_iff_dvd)
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
  (minDiv minDiv_spec minDiv_sq_le_of_lt)
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
  (quadratic_strip quadratic_strip_clip source_multiplicity_balance
   waveInterval waveIsDead translatedCoset phaseSlotCovered selected_slot_band_live)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.GoldbachAnchoredCosetBisectionAndPeeledMiddleBridge
  (windowCount periodMass anchored_phase_retention_count)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimeWavePulseContinuanceAndRankExtinctionBridge
  (waveAmplitude)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTail9PeelToCutMultiplicityAndG8SealBridge
  (g8FinalVerdictCode live_pole_newtonian_factor uniform_all_N_legendre_closed)

@[expose] public section

/-! # `46-M1b` — Cofactor-Stride Lock, Tilted Strip, Route-2 Coupled-Pven & `P37-D` Dyadic Jet Bridge

Pure-discrete (`ℕ`/`ℤ`/`ℚ`, `0 real/complex`, `0 Classical`, `LAW-4`/`LAW-5` clean) opt-in Pillar 38 module:
1. **Section 1 (`Exact mathematical identity`):** Native factor-`W` cofactor-stride locking
   (`coprime_cofactor_stride_dvd`, `cofactor_stride_phase_capacity`) and `#010`/`#013` grid-shear compatibility;
2. **Section 2 (`Exact mathematical identity`):** `occupiedCoset_projection` and `frozen_prefix_delta_periodic`
   wrapping `28-M3a.anchored_phase_retention_count` with equal-quotient delta cancellation;
3. **Section 3 (`Exact mathematical identity` / `Finite certificate`):** Signed both-lobe `#172`
   tilted-strip cover (`tilted_lobe_q_interval_cover`) and `R75-GUARD-AXIS-BOX` phantom-area negative control
   (`axis_box_phantom_area_control`);
4. **Section 4 (`Exact mathematical identity`):** `variable_window_deletion_monotonicity`;
5. **Section 5 (`Exact mathematical identity` / `Conditional receiver`):** Route-2 zero-bitmask symbolic
   coupled-Pven survivor floor (`symbolic_coupled_pven_survivor_floor`, linking `45-M1a.waveAmplitude` and
   `#172.source_multiplicity_balance`) and compressed subwave-diameter Legendre placement
   (`compressed_subwave_diameter_legendre_placement` via `#171.minDiv_spec`/`minDiv_sq_le_of_lt` plus `#172.selected_slot_band_live`);
6. **Section 6 (`Exact mathematical identity`):** Pure-`ℚ` `p37d_dyadic_newtonian_jet_exact` converging to
   `-2 ≠ 0`, explicitly isolated from `45-M1b.g8FinalVerdictCode = "SEAL_PERMANENT_NARROW_G8"`. -/

/-! ## Section 1: Native Factor-`W` Cofactor-Stride Locking (`#010` / `#013` Compatible) -/

/-- **[Exact mathematical identity]** Native factor-`W` cofactor-stride locking (`0 Classical.choice`):
    for `Nat.Coprime W q`, matching `(q * u) % W` phases force `W ∣ (u₂ - u₁)`. -/
theorem coprime_cofactor_stride_dvd {W q u₁ u₂ : ℕ}
    (hcop : Nat.Coprime W q) (hle : u₁ ≤ u₂) (hmod : (q * u₁) % W = (q * u₂) % W) :
    W ∣ (u₂ - u₁) := by
  have hdiv_le : q * u₁ / W ≤ q * u₂ / W := Nat.div_le_div_right (Nat.mul_le_mul_left q hle)
  have h1 : W * (q * u₁ / W) + (q * u₁) % W = q * u₁ := Nat.div_add_mod (q * u₁) W
  have h2 : W * (q * u₂ / W) + (q * u₂) % W = q * u₂ := Nat.div_add_mod (q * u₂) W
  have h3 : W * (q * u₂ / W - q * u₁ / W) + W * (q * u₁ / W) = W * (q * u₂ / W) := by
    rw [← mul_add, Nat.sub_add_cancel hdiv_le]
  have h4 : q * (u₂ - u₁) + q * u₁ = q * u₂ := by
    rw [← mul_add, Nat.sub_add_cancel hle]
  have hdvd_mul : W ∣ q * (u₂ - u₁) := ⟨q * u₂ / W - q * u₁ / W, by linarith⟩
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

/-- **[Exact mathematical identity]** Native factor-`W` cofactor-stride phase capacity (`0 Classical.choice`):
    inside `[z_min, z_max]`, any `q`-fiber of constant `(q * u) % W = a` (`Nat.Coprime W q`) has at most
    `(z_max - z_min) / W + 1` cofactors via the injective stride quotient `u ↦ (u - z_min) / W`. -/
theorem cofactor_stride_phase_capacity {W q z_min z_max a : ℕ}
    (hW : 0 < W) (hcop : Nat.Coprime W q) (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.Icc z_min z_max) (hphase : ∀ u ∈ S, (q * u) % W = a) :
    S.card ≤ (z_max - z_min) / W + 1 := by
  let f : ℕ → ℕ := fun u => (u - z_min) / W
  have hinj : Set.InjOn f (↑S : Set ℕ) := by
    intro u₁ hu₁ u₂ hu₂ hfeq
    have haux : ∀ x y : ℕ, x ∈ S → y ∈ S → x ≤ y → f x = f y → x = y := by
      intro x y hx hy hxy hfxy
      obtain ⟨hx_lo, _⟩ := Finset.mem_Icc.mp (hS_sub hx)
      have hmod : (q * x) % W = (q * y) % W := (hphase x hx).trans (hphase y hy).symm
      obtain ⟨k, hk⟩ := coprime_cofactor_stride_dvd hcop hxy hmod
      rcases Nat.eq_or_lt_of_le hxy with rfl | hlt
      · rfl
      · have hk_pos : 0 < k := by
          rcases k with _ | k'
          · rw [mul_zero] at hk
            exact absurd hlt (Nat.not_lt_of_ge (Nat.sub_eq_zero_iff_le.mp hk))
          · exact Nat.succ_pos k'
        have hy_eq : y - z_min = (x - z_min) + k * W := by
          have h1 : x - z_min + z_min = x := Nat.sub_add_cancel hx_lo
          have h2 : y - z_min + z_min = y := Nat.sub_add_cancel (le_trans hx_lo hxy)
          have h3 : y - x + x = y := Nat.sub_add_cancel hxy
          rw [mul_comm k W, ← hk]
          linarith
        have hdiv : f y = f x + k := by
          dsimp only [f]
          rw [hy_eq, Nat.add_mul_div_right _ _ hW]
        linarith [hfxy, hdiv]
    rcases le_total u₁ u₂ with h12 | h21
    · exact haux u₁ u₂ hu₁ hu₂ h12 hfeq
    · exact (haux u₂ u₁ hu₂ hu₁ h21 hfeq.symm).symm
  have him : S.image f ⊆ Finset.range ((z_max - z_min) / W + 1) := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨_, hu_hi⟩ := Finset.mem_Icc.mp (hS_sub hu)
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hu_hi z_min)))
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((z_max - z_min) / W + 1)).card := Finset.card_le_card him
    _ = (z_max - z_min) / W + 1 := Finset.card_range _

/-- **[Exact mathematical identity]** `#010`/`#013`-compatible cofactor-stride witness (`0 Classical.choice`):
    two `GridCoord W` / `WaveShearQuotientWitness` points representing `q * u₁` and `q * u₂` on the same
    slot `r_slot` satisfy `W ∣ (u₂ - u₁)`. -/
theorem cofactor_stride_grid_witness {W q u₁ u₂ : ℕ} (hW : 1 ≤ W) (hcop : Nat.Coprime W q)
    (hle : u₁ ≤ u₂) (w₁ w₂ : WaveShearQuotientWitness)
    (hA1 : w₁.A = W) (hA2 : w₂.A = W)
    (hc1 : w₁.cardinal = q * u₁) (hc2 : w₂.cardinal = q * u₂)
    (hslot : w₁.r_slot = w₂.r_slot) :
    let c₁ := toGridCoord W hW (q * u₁)
    let c₂ := toGridCoord W hW (q * u₂)
    ofGridCoord c₁ = q * u₁ ∧ ofGridCoord c₂ = q * u₂ ∧
    c₁.r_slot = c₂.r_slot ∧ W ∣ (u₂ - u₁) := by
  dsimp only
  have hmod1 : (q * u₁) % W = w₁.r_slot := by
    rw [← hc1, WaveShearQuotientWitness.cardinal, hA1, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (hA1 ▸ w₁.hr_lt)]
  have hmod2 : (q * u₂) % W = w₂.r_slot := by
    rw [← hc2, WaveShearQuotientWitness.cardinal, hA2, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (hA2 ▸ w₂.hr_lt)]
  have hmod : (q * u₁) % W = (q * u₂) % W := by rw [hmod1, hmod2, hslot]
  exact ⟨ofGridCoord_toGridCoord hW _, ofGridCoord_toGridCoord hW _, hmod,
    coprime_cofactor_stride_dvd hcop hle hmod⟩

/-! ## Section 2: `occupiedCoset_projection` & `frozen_prefix_delta_periodic` -/

/-- Occupied coset `R_occ(R, W) = R.image (· % W)`. -/
def occupiedCoset (R : Finset ℕ) (W : ℕ) : Finset ℕ := R.image (· % W)

/-- **[Exact mathematical identity]** Occupied-coset projection (`R_occ ⊆ U_{W}`):
    every survivor `x ∈ R` (and composite `q * u ∈ R`) projects to `R.image (· % W)`. -/
theorem occupiedCoset_projection (R : Finset ℕ) (W : ℕ) :
    (∀ x ∈ R, x % W ∈ occupiedCoset R W) ∧
    (∀ q u : ℕ, q * u ∈ R → (q * u) % W ∈ occupiedCoset R W) ∧
    (∀ r ∈ occupiedCoset R W, ∃ x ∈ R, x % W = r) :=
  ⟨fun _ hx => Finset.mem_image_of_mem (· % W) hx,
   fun _ _ hqu => Finset.mem_image_of_mem (· % W) hqu,
   fun _ hr => Finset.mem_image.mp hr⟩

/-- **[Exact mathematical identity]** Frozen-prefix `O(1)` periodic folding (wrapping
    `28-M3a.anchored_phase_retention_count`) and equal-quotient delta cancellation
    `v / p = u / p → D (v / p) (u / p) = 0`. -/
theorem frozen_prefix_delta_periodic {f : ℕ → ℕ} {W : ℕ} (hper : ∀ x, f (x + W) = f x)
    (a H t r : ℕ) (D : ℕ → ℕ → ℤ) (hdiag : ∀ q, D q q = 0) :
    windowCount f a (H + t * W + r) =
      windowCount f a H + t * periodMass f W + windowCount f (a + H) r ∧
    windowCount f a (t * W + r) = t * periodMass f W + windowCount f a r ∧
    (∀ u v p : ℕ, v / p = u / p → D (v / p) (u / p) = 0 ∧ ((v / p : ℕ) : ℤ) - ((u / p : ℕ) : ℤ) = 0) := by
  have hret := anchored_phase_retention_count hper a H t r
  have h0 := anchored_phase_retention_count hper a 0 t r
  have hw0 : windowCount f a 0 = 0 := by
    unfold windowCount
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
  rw [Nat.zero_add, Nat.add_zero, hw0, Nat.zero_add] at h0
  refine ⟨hret, h0, fun u v p hquot => ?_⟩
  rw [hquot]
  exact ⟨hdiag (u / p), sub_self _⟩

/-! ## Section 3: Tilted Lobe Quadratic-Strip Cover & `R75-GUARD-AXIS-BOX` Control -/

/-- **[Exact mathematical identity]** Division-free signed both-lobe `#172` quadratic-strip cover:
    for `0 < b`, `0 < c`, `L ≤ q * u ≤ U`, both signed lobes (`0 ≤ d` vs `d < 0`, `d = b * q - c * u`)
    satisfy `(b * q + c * u)^2 - 4 * b * c * U ≤ d^2 ≤ (b * q + c * u)^2 - 4 * b * c * L`,
    reconstruct `2 * (b * q) = t + d` and `2 * (c * u) = t - d`, and preserve `q`-interval bounds. -/
theorem tilted_lobe_q_interval_cover {b c q u L U : ℤ} (hb : 0 < b) (hc : 0 < c)
    (hLU : L ≤ q * u ∧ q * u ≤ U) :
    let t := b * q + c * u
    let d := b * q - c * u
    t ^ 2 = 4 * b * c * (q * u) + d ^ 2 ∧
    (t ^ 2 - 4 * b * c * U ≤ d ^ 2 ∧ d ^ 2 ≤ t ^ 2 - 4 * b * c * L) ∧
    (2 * (b * q) = t + d ∧ 2 * (c * u) = t - d) ∧
    ((0 ≤ d ∧ c * u ≤ b * q) ∨ (d < 0 ∧ b * q < c * u)) ∧
    (∀ q₀ q₁ : ℤ, q₀ ≤ q → q ≤ q₁ → 2 * b * q₀ ≤ t + d ∧ t + d ≤ 2 * b * q₁) := by
  dsimp only
  have hclip := (quadratic_strip_clip (mul_pos hb hc)).mp hLU
  refine ⟨quadratic_strip b c q u, hclip, ⟨by ring, by ring⟩, ?_, fun q₀ q₁ hq0 hq1 => ?_⟩
  · rcases le_or_gt (c * u) (b * q) with hle | hlt
    · exact Or.inl ⟨by linarith, hle⟩
    · exact Or.inr ⟨by linarith, hlt⟩
  · have hb0 : 0 ≤ 2 * b := by linarith
    have hrec : b * q + c * u + (b * q - c * u) = 2 * b * q := by ring
    rw [hrec]
    exact ⟨mul_le_mul_of_nonneg_left hq0 hb0, mul_le_mul_of_nonneg_left hq1 hb0⟩

/-- **[Exact mathematical identity / Finite certificate]** `R75-GUARD-AXIS-BOX`:
    Axis-aligned LPF bounding boxes `[q₁, q₂] × [L / q₂, U / q₁]` contain phantom corners
    `q₁ * (L / q₂) < L` and `U < q₂ * (U / q₁)` outside `[L, U]`; witnessed concretely in pure `ℕ`
    on `[101, 120]` (`N = 10`) across consecutive primes `5 < 7` (`¬ Nat.Prime 6`), where the
    axis box `[5, 7] × [14, 24]` has `33 > 20` cells (`5 * 14 = 70 < 101`, `7 * 24 = 168 > 120`). -/
theorem axis_box_phantom_area_control :
    (∀ q₁ q₂ L U : ℕ, 0 < q₁ → q₁ < q₂ → q₂ ≤ L → q₁ * q₁ ≤ U →
      q₁ * (L / q₂) < L ∧ U < q₂ * (U / q₁)) ∧
    (Nat.Prime 5 ∧ Nat.Prime 7 ∧ ¬ Nat.Prime 6 ∧
      101 / 7 = 14 ∧ 120 / 5 = 24 ∧
      5 * 14 < 101 ∧ 120 < 7 * 24 ∧
      (Finset.Icc 5 7).card * (Finset.Icc 14 24).card = 33 ∧
      (Finset.Icc 101 120).card = 20 ∧ 20 < 33) := by
  refine ⟨fun q₁ q₂ L U hq1 hq12 hq2L hq1sq => ?_, ?_⟩
  · have hu_lo_pos : 1 ≤ L / q₂ := Nat.div_pos hq2L (lt_trans hq1 hq12)
    have hlo_lt : q₁ * (L / q₂) < q₂ * (L / q₂) := Nat.mul_lt_mul_of_pos_right hq12 hu_lo_pos
    have hlo_le : q₂ * (L / q₂) ≤ L := Nat.mul_div_le L q₂
    have hu_hi_ge : q₁ ≤ U / q₁ := (Nat.le_div_iff_mul_le hq1).mpr hq1sq
    have hdiv_mod : q₁ * (U / q₁) + U % q₁ = U := Nat.div_add_mod U q₁
    have hmod_lt : U % q₁ < q₁ := Nat.mod_lt U hq1
    have hq2_ge : q₁ + 1 ≤ q₂ := Nat.succ_le_of_lt hq12
    have hstep : q₁ * (U / q₁) + (U / q₁) ≤ q₂ * (U / q₁) := by
      calc q₁ * (U / q₁) + (U / q₁) = (q₁ + 1) * (U / q₁) := by ring
        _ ≤ q₂ * (U / q₁) := Nat.mul_le_mul_right (U / q₁) hq2_ge
    exact ⟨lt_of_lt_of_le hlo_lt hlo_le, by linarith⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, ?_, ?_, by norm_num⟩
    · rw [Nat.card_Icc, Nat.card_Icc]
    · rw [Nat.card_Icc]

/-! ## Section 4: Variable-Window Deletion Monotonicity -/

/-- **[Exact mathematical identity]** Variable-window deletion monotonicity (`ESR6` / Round 6,
    `0 Classical.choice` on `Finset ℕ`): deleting `H_K \ J` drops at most `(H_K \ J).card` primes. -/
theorem variable_window_deletion_monotonicity (K H_K J : Finset ℕ) (k : ℕ)
    (hKH : K.filter Nat.Prime ⊆ H_K) (hk : k ≤ (K.filter Nat.Prime).card) :
    k - (H_K \ J).card ≤ (J.filter Nat.Prime).card := by
  have hsub : K.filter Nat.Prime ⊆ J.filter Nat.Prime ∪ (H_K \ J) := fun x hx => by
    rcases Finset.mem_filter.mp hx with ⟨_, hxp⟩
    by_cases hxJ : x ∈ J
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxJ, hxp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hKH hx, hxJ⟩)
  exact Nat.sub_le_of_le_add (le_trans hk (le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)))

/-! ## Section 5: Route-2 Zero-Bitmask Symbolic Coupled-Pven & Compressed Subwave Diameter -/

/-- **[Exact mathematical identity]** Route-2 zero-bitmask symbolic coupled-Pven scalar balance:
    from partition `PA + C = R`, incidence balance `C + D_act ≤ H_raw`, and `D_min ≤ D_act`,
    obtains `R + D_min ≤ PA + H_raw` and `R + D_min - H_raw ≤ PA` without CRT bitmasks. -/
theorem symbolic_coupled_pven_balance {R PA C D_act D_min H_raw : ℕ}
    (hpart : PA + C = R) (hinc : C + D_act ≤ H_raw) (hD : D_min ≤ D_act) :
    R + D_min ≤ PA + H_raw ∧ R + D_min - H_raw ≤ PA := by
  have hle : R + D_min ≤ PA + H_raw := by linarith
  exact ⟨hle, Nat.sub_le_of_le_add hle⟩

/-- **[Exact mathematical identity]** Route-2 zero-bitmask symbolic coupled-Pven survivor floor
    connecting `45-M1a.waveAmplitude` directly to `#172.source_multiplicity_balance`:
    given composite cover `(translatedCoset A δ).filter (fun a => ¬ Nat.Prime (j * A + δ + a)) ⊆ Hits.image dest`
    and duplicate-multiplicity floor `D_min ≤ Δ_mult`, proves
    `(translatedCoset A δ).card + D_min - Hits.card ≤ waveAmplitude A δ j`. -/
theorem symbolic_coupled_pven_survivor_floor {α : Type*} [DecidableEq α]
    (A δ j : ℕ) (Hits : Finset α) (dest : α → ℕ) (D_min : ℕ)
    (hcov : (translatedCoset A δ).filter (fun a => ¬ Nat.Prime (j * A + δ + a)) ⊆ Hits.image dest)
    (hD : D_min ≤ ∑ x ∈ Hits.image dest, ((Hits.filter (fun h => dest h = x)).card - 1)) :
    (translatedCoset A δ).card + D_min ≤ waveAmplitude A δ j + Hits.card ∧
    (translatedCoset A δ).card + D_min - Hits.card ≤ waveAmplitude A δ j := by
  set T := translatedCoset A δ
  set C_set := T.filter (fun a => ¬ Nat.Prime (j * A + δ + a))
  have hpart : waveAmplitude A δ j + C_set.card = T.card := by
    unfold waveAmplitude
    exact Finset.card_filter_add_card_filter_not (s := T) (fun a => Nat.Prime (j * A + δ + a))
  obtain ⟨_, hbal⟩ := source_multiplicity_balance Hits dest
  have hfib : Hits.card = ∑ x ∈ Hits.image dest, (Hits.filter (fun h => dest h = x)).card :=
    Finset.card_eq_sum_card_fiberwise (s := Hits) (t := Hits.image dest) (f := dest)
      fun h hh => Finset.mem_image_of_mem dest hh
  have hinc : C_set.card + (∑ x ∈ Hits.image dest, ((Hits.filter (fun h => dest h = x)).card - 1)) ≤ Hits.card := by
    have hcard_le : C_set.card ≤ (Hits.image dest).card := Finset.card_le_card hcov
    linarith
  exact symbolic_coupled_pven_balance hpart hinc hD

/-- **[Exact mathematical identity]** Integer ceiling wave-index placement
    `j_* = (N^2 + 1 - (δ + s_min) + (A - 1)) / A` compresses the selected slot band
    `[s_min, s_max]` into `(N^2, (N + 1)^2)` whenever `A + (s_max - s_min) ≤ 2 * N`
    and `δ + s_min ≤ N^2 + 1`. -/
theorem compressed_subwave_ceiling_placement {N A δ s_min s_max : ℕ}
    (hA : 0 < A) (hs : s_min ≤ s_max) (hδ_lo : δ + s_min ≤ N * N + 1)
    (hdiam : A + (s_max - s_min) ≤ 2 * N) :
    let j_star := (N * N + 1 - (δ + s_min) + (A - 1)) / A
    N * N + 1 ≤ j_star * A + δ + s_min ∧
    j_star * A + δ + s_max ≤ N * N + 2 * N := by
  dsimp only
  set T := N * N + 1 - (δ + s_min)
  set j_star := (T + (A - 1)) / A
  have hT_add : T + (δ + s_min) = N * N + 1 := Nat.sub_add_cancel hδ_lo
  have hA_sub : A - 1 + 1 = A := Nat.sub_add_cancel hA
  have hdiv_mod : A * j_star + (T + (A - 1)) % A = T + (A - 1) := Nat.div_add_mod (T + (A - 1)) A
  have hmod_le : (T + (A - 1)) % A ≤ A - 1 := by
    have hlt : (T + (A - 1)) % A < A := Nat.mod_lt (T + (A - 1)) hA
    linarith
  have hT_le : T ≤ j_star * A := by
    have hmul : A * j_star = j_star * A := mul_comm A j_star
    linarith
  have hlo : N * N + 1 ≤ j_star * A + δ + s_min := by linarith
  have hdiv_le : j_star * A ≤ T + (A - 1) := Nat.div_mul_le_self (T + (A - 1)) A
  have hs_sub : s_min + (s_max - s_min) = s_max := Nat.add_sub_cancel' hs
  have hhi : j_star * A + δ + s_max ≤ N * N + 2 * N := by linarith
  exact ⟨hlo, hhi⟩

/-- **[Conditional receiver]** Compressed subwave-diameter Legendre prime placement:
    given `S ⊆ translatedCoset A δ`, `∀ a ∈ S, s_min ≤ a ∧ a ≤ s_max`, frame bounds
    `2 ≤ j_star * A + δ + s_min`, `j_star * A + δ + s_max ≤ B`,
    `N * N + 1 ≤ j_star * A + δ + s_min`, `j_star * A + δ + s_max ≤ N * N + 2 * N`,
    and an uncovered slot witness `∃ a ∈ S, ¬ phaseSlotCovered A δ B a j_star`,
    directly proves `Nat.Prime (j_star * A + δ + a)` via `#171.minDiv_spec` and
    `#171.minDiv_sq_le_of_lt`, yielding `∃ p ∈ Finset.Ioo (N ^ 2) ((N + 1) ^ 2), Nat.Prime p`,
    plus the companion `#172.selected_slot_band_live` live-wave implication when
    `2 ≤ j_star * A + δ` and `(j_star + 1) * A + δ ≤ B + 1`. -/
theorem compressed_subwave_diameter_legendre_placement
    {N A δ B s_min s_max j_star : ℕ} (S : Finset ℕ)
    (hS : S ⊆ translatedCoset A δ)
    (hbounds : ∀ a ∈ S, s_min ≤ a ∧ a ≤ s_max)
    (h2_lo : 2 ≤ j_star * A + δ + s_min)
    (hB_hi : j_star * A + δ + s_max ≤ B)
    (hlo : N * N + 1 ≤ j_star * A + δ + s_min)
    (hhi : j_star * A + δ + s_max ≤ N * N + 2 * N)
    (huncov : ∃ a ∈ S, ¬ phaseSlotCovered A δ B a j_star) :
    (∃ a ∈ S, Nat.Prime (j_star * A + δ + a) ∧
      j_star * A + δ + a ∈ Finset.Ioo (N ^ 2) ((N + 1) ^ 2)) ∧
    (∃ p ∈ Finset.Ioo (N ^ 2) ((N + 1) ^ 2), Nat.Prime p) ∧
    (2 ≤ j_star * A + δ → (j_star + 1) * A + δ ≤ B + 1 → ¬ waveIsDead A δ j_star) := by
  obtain ⟨a, haS, ha_uncov⟩ := huncov
  obtain ⟨ha_lo, ha_hi⟩ := hbounds a haS
  set x := j_star * A + δ + a
  have hx2 : 2 ≤ x := le_trans h2_lo (Nat.add_le_add_left ha_lo _)
  have hxB : x ≤ B := le_trans (Nat.add_le_add_left ha_hi _) hB_hi
  obtain ⟨_, hd_le, hd_dvd, hd_pr, _⟩ := minDiv_spec hx2
  have hx_prime : Nat.Prime x := by
    rcases Nat.eq_or_lt_of_le hd_le with heq | hlt
    · rw [← heq]; exact hd_pr
    · exfalso
      obtain ⟨_, hcop⟩ := Finset.mem_filter.mp (hS haS)
      have hsq : minDiv x * minDiv x ≤ x := minDiv_sq_le_of_lt hx2 hlt
      have hndvd : ¬ (minDiv x ∣ A) := fun hdA => hd_pr.not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd
          ((Nat.dvd_add_right (dvd_mul_of_dvd_right hdA j_star)).mp
            (by rw [← add_assoc]; exact hd_dvd)) hdA)
      exact ha_uncov ⟨minDiv x, hd_pr, hndvd, le_trans hsq hxB, hsq, hd_dvd⟩
  have hx_lo : N ^ 2 < x := by
    have : N ^ 2 = N * N := by ring
    dsimp only [x]
    linarith
  have hx_hi : x < (N + 1) ^ 2 := by
    have : (N + 1) ^ 2 = N * N + 2 * N + 1 := by ring
    dsimp only [x]
    linarith
  have hx_mem : x ∈ Finset.Ioo (N ^ 2) ((N + 1) ^ 2) := Finset.mem_Ioo.mpr ⟨hx_lo, hx_hi⟩
  refine ⟨⟨a, haS, hx_prime, hx_mem⟩, ⟨x, hx_mem, hx_prime⟩, fun h2w hBw => ?_⟩
  exact selected_slot_band_live S hS h2w hBw
    (fun j hj => by
      have hjeq : j = j_star := le_antisymm (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1
      exact hjeq ▸ ⟨a, haS, ha_uncov⟩)
    j_star (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)

/-- **[Conditional receiver]** Ceiling-placement specialization of
    `compressed_subwave_diameter_legendre_placement` at
    `j_* = (N^2 + 1 - (δ + s_min) + (A - 1)) / A` under `A + (s_max - s_min) ≤ 2 * N`
    and `N^2 + 2 * N ≤ B`. -/
theorem compressed_subwave_ceiling_legendre_placement
    {N A δ B s_min s_max : ℕ} (hN : 1 ≤ N) (hA : 0 < A)
    (S : Finset ℕ) (hS : S ⊆ translatedCoset A δ)
    (hbounds : ∀ a ∈ S, s_min ≤ a ∧ a ≤ s_max)
    (hδ_lo : δ + s_min ≤ N * N + 1)
    (hdiam : A + (s_max - s_min) ≤ 2 * N)
    (hB_lo : N * N + 2 * N ≤ B)
    (huncov : ∃ a ∈ S, ¬ phaseSlotCovered A δ B a ((N * N + 1 - (δ + s_min) + (A - 1)) / A)) :
    let j_star := (N * N + 1 - (δ + s_min) + (A - 1)) / A
    (∃ a ∈ S, Nat.Prime (j_star * A + δ + a) ∧
      j_star * A + δ + a ∈ Finset.Ioo (N ^ 2) ((N + 1) ^ 2)) ∧
    (∃ p ∈ Finset.Ioo (N ^ 2) ((N + 1) ^ 2), Nat.Prime p) ∧
    (2 ≤ j_star * A + δ → (j_star + 1) * A + δ ≤ B + 1 → ¬ waveIsDead A δ j_star) := by
  dsimp only
  have ⟨a₀, ha₀, _⟩ := huncov
  have hs : s_min ≤ s_max := le_trans (hbounds a₀ ha₀).1 (hbounds a₀ ha₀).2
  obtain ⟨hlo, hhi⟩ := compressed_subwave_ceiling_placement hA hs hδ_lo hdiam
  have h2_lo : 2 ≤ ((N * N + 1 - (δ + s_min) + (A - 1)) / A) * A + δ + s_min := by
    have hN2 : 1 ≤ N * N := Nat.mul_pos hN hN
    linarith
  exact compressed_subwave_diameter_legendre_placement S hS hbounds h2_lo (le_trans hhi hB_lo) hlo hhi huncov

/-! ## Section 6: `P37-D` Dyadic Newtonian Jet (`ℚ`, Isolated from `SEAL_PERMANENT_NARROW_G8`) -/

/-- Active `P37-D` dyadic Newtonian jet sequence `J_d = -(2 + 1 / 2^d)` (`ℚ`, zero real/complex),
    strictly isolated from `SEAL_PERMANENT_NARROW_G8`. -/
def p37dDyadicJet (d : ℕ) : ℚ := -(2 + 1 / (2 : ℚ) ^ d)

private theorem nat_lt_two_pow_self : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    rw [pow_succ]
    linarith [nat_lt_two_pow_self n, Nat.one_le_pow n 2 (by norm_num)]

/-- **[Exact mathematical identity]** Active `P37-D` dyadic Newtonian jet (`ℚ`, zero real/complex):
    proves `((1 + h) - 1)^2 * (-(1 + h) - 1) = -h^2 * (h + 2)`, links to `45-M1b.live_pole_newtonian_factor`,
    proves `p37dDyadicJet d = -(2 + 1 / 2^d)` with exact error `|p37dDyadicJet d - (-2)| = 1 / 2^d → 0`
    toward `-2 ≠ 0`, while preserving `45-M1b.g8FinalVerdictCode = "SEAL_PERMANENT_NARROW_G8"` and
    `45-M1b.uniform_all_N_legendre_closed = false`. -/
theorem p37d_dyadic_newtonian_jet_exact :
    (∀ h : ℚ, ((1 + h) - 1) ^ 2 * (-(1 + h) - 1) = -h ^ 2 * (h + 2)) ∧
    (∀ h : ℚ, h - ((-1) * (1 + h) ^ 2 + (1 + h) ^ 3) = -(h * h) * (h + 2)) ∧
    (∀ h : ℚ, h ≠ 0 → (((1 + h) - 1) ^ 2 * (-(1 + h) - 1)) / h ^ 2 = -(2 + h)) ∧
    (∀ d : ℕ, let h_d : ℚ := 1 / (2 : ℚ) ^ d
      (((1 + h_d) - 1) ^ 2 * (-(1 + h_d) - 1)) / h_d ^ 2 = p37dDyadicJet d ∧
      |p37dDyadicJet d - (-2)| = 1 / (2 : ℚ) ^ d ∧
      0 < (1 : ℚ) / (2 : ℚ) ^ d ∧
      |p37dDyadicJet (d + 1) - (-2)| = |p37dDyadicJet d - (-2)| / 2 ∧
      |p37dDyadicJet (d + 1) - (-2)| < |p37dDyadicJet d - (-2)|) ∧
    (-2 : ℚ) ≠ 0 ∧
    (∀ ε : ℚ, 0 < ε → ∃ d : ℕ, |p37dDyadicJet d - (-2)| < ε) ∧
    (g8FinalVerdictCode = "SEAL_PERMANENT_NARROW_G8" ∧ uniform_all_N_legendre_closed = false) := by
  have hdiv : ∀ h : ℚ, h ≠ 0 → (((1 + h) - 1) ^ 2 * (-(1 + h) - 1)) / h ^ 2 = -(2 + h) := by
    intro h hh
    have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
    field_simp [hh2]
    ring
  have hjet : ∀ d : ℕ, let h_d : ℚ := 1 / (2 : ℚ) ^ d
      (((1 + h_d) - 1) ^ 2 * (-(1 + h_d) - 1)) / h_d ^ 2 = p37dDyadicJet d ∧
      |p37dDyadicJet d - (-2)| = 1 / (2 : ℚ) ^ d ∧
      0 < (1 : ℚ) / (2 : ℚ) ^ d ∧
      |p37dDyadicJet (d + 1) - (-2)| = |p37dDyadicJet d - (-2)| / 2 ∧
      |p37dDyadicJet (d + 1) - (-2)| < |p37dDyadicJet d - (-2)| := by
    intro d
    dsimp only
    have h2d_pos : (0 : ℚ) < (2 : ℚ) ^ d := pow_pos (by norm_num) d
    have hhd_pos : (0 : ℚ) < 1 / (2 : ℚ) ^ d := div_pos zero_lt_one h2d_pos
    have hhd_ne : (1 : ℚ) / (2 : ℚ) ^ d ≠ 0 := ne_of_gt hhd_pos
    have hdiff : p37dDyadicJet d - (-2) = -(1 / (2 : ℚ) ^ d) := by
      unfold p37dDyadicJet; ring
    have habs : |p37dDyadicJet d - (-2)| = 1 / (2 : ℚ) ^ d := by
      rw [hdiff, abs_neg, abs_of_pos hhd_pos]
    have h2d1_pos : (0 : ℚ) < (2 : ℚ) ^ (d + 1) := pow_pos (by norm_num) (d + 1)
    have hhd1_pos : (0 : ℚ) < 1 / (2 : ℚ) ^ (d + 1) := div_pos zero_lt_one h2d1_pos
    have hdiff1 : p37dDyadicJet (d + 1) - (-2) = -(1 / (2 : ℚ) ^ (d + 1)) := by
      unfold p37dDyadicJet; ring
    have habs1 : |p37dDyadicJet (d + 1) - (-2)| = 1 / (2 : ℚ) ^ (d + 1) := by
      rw [hdiff1, abs_neg, abs_of_pos hhd1_pos]
    have hhalf : (1 : ℚ) / (2 : ℚ) ^ (d + 1) = (1 / (2 : ℚ) ^ d) / 2 := by
      rw [pow_succ]; field_simp [ne_of_gt h2d_pos]
    refine ⟨hdiv _ hhd_ne, habs, hhd_pos, by rw [habs1, habs, hhalf], by rw [habs1, habs, hhalf]; linarith⟩
  refine ⟨fun h => by ring, live_pole_newtonian_factor, hdiv, hjet, by norm_num, fun ε hε => ?_, ⟨rfl, rfl⟩⟩
  have hden_pos : (0 : ℚ) < (ε.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ε.den_nz)
  have heq : (ε.num : ℚ) = ε * (ε.den : ℚ) :=
    (div_eq_iff (ne_of_gt hden_pos)).mp (Rat.num_div_den ε)
  have hnum_pos : (0 : ℤ) < ε.num := by
    have hmul : (0 : ℚ) < (ε.num : ℚ) := by
      rw [heq]
      exact mul_pos hε hden_pos
    exact_mod_cast hmul
  have hnum_ge1 : (1 : ℚ) ≤ (ε.num : ℚ) := by exact_mod_cast Int.add_one_le_of_lt hnum_pos
  have hprod_ge1 : (1 : ℚ) ≤ ε * (ε.den : ℚ) := by linarith
  have hpow_gt : (ε.den : ℚ) < (2 : ℚ) ^ ε.den := by
    exact_mod_cast nat_lt_two_pow_self ε.den
  have h2d_pos : (0 : ℚ) < (2 : ℚ) ^ ε.den := pow_pos (by norm_num) ε.den
  have hlt1 : 1 < ε * (2 : ℚ) ^ ε.den := by nlinarith
  refine ⟨ε.den, ?_⟩
  rw [(hjet ε.den).2.1]
  exact (div_lt_iff₀ h2d_pos).mpr hlt1

/-- **[Exact mathematical identity]** Compact `46-M1b` summary bundle for `46-M3` rollover. -/
def FlickerCosetTiltedStripRoute2Bundle : Prop :=
  (∀ W q u₁ u₂ : ℕ, Nat.Coprime W q → u₁ ≤ u₂ → (q * u₁) % W = (q * u₂) % W → W ∣ (u₂ - u₁)) ∧
  (∀ W q z_min z_max a : ℕ, 0 < W → Nat.Coprime W q → ∀ S : Finset ℕ,
    S ⊆ Finset.Icc z_min z_max → (∀ u ∈ S, (q * u) % W = a) → S.card ≤ (z_max - z_min) / W + 1) ∧
  (∀ b c q u L U : ℤ, 0 < b → 0 < c → L ≤ q * u ∧ q * u ≤ U →
    (b * q + c * u) ^ 2 - 4 * b * c * U ≤ (b * q - c * u) ^ 2 ∧
    (b * q - c * u) ^ 2 ≤ (b * q + c * u) ^ 2 - 4 * b * c * L) ∧
  (∀ K H_K J : Finset ℕ, ∀ k : ℕ, K.filter Nat.Prime ⊆ H_K → k ≤ (K.filter Nat.Prime).card →
    k - (H_K \ J).card ≤ (J.filter Nat.Prime).card) ∧
  (∀ h : ℚ, ((1 + h) - 1) ^ 2 * (-(1 + h) - 1) = -h ^ 2 * (h + 2)) ∧
  g8FinalVerdictCode = "SEAL_PERMANENT_NARROW_G8" ∧
  uniform_all_N_legendre_closed = false

theorem flicker_coset_tilted_strip_route2_bundle : FlickerCosetTiltedStripRoute2Bundle :=
  ⟨fun _ _ _ _ hcop hle hmod => coprime_cofactor_stride_dvd hcop hle hmod,
   fun _ _ _ _ _ hW hcop S hsub hph => cofactor_stride_phase_capacity hW hcop S hsub hph,
   fun _ _ _ _ _ _ hb hc hLU => (tilted_lobe_q_interval_cover hb hc hLU).2.1,
   fun K H_K J k hKH hk => variable_window_deletion_monotonicity K H_K J k hKH hk,
   p37d_dyadic_newtonian_jet_exact.1,
   p37d_dyadic_newtonian_jet_exact.2.2.2.2.2.2.1,
   p37d_dyadic_newtonian_jet_exact.2.2.2.2.2.2.2⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FlickerCosetStrideLockTiltedStripAndRoute2CoupledPvenBridge
