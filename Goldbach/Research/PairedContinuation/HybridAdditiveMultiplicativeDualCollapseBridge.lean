module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HybridAdditiveMultiplicativeDualCollapseBridge

set_option autoImplicit false
@[expose] public section

open scoped BigOperators

/-!
# `30-M2c` — `Saito v13` W3 Shared-Source Hybrid Additive–Multiplicative Dual-Collapse Bridge
Pure discrete (`ℕ / ℤ / ℚ`, `LAW-4` / `LAW-5` clean, zero continuous or choice imports): (1) blueprint
`mixed_price_bound`, `target_positive`, `ℚ` dual bound & ceiling receiver; (2) 3-family shared-source
conservation `(x_{∅,prime}, x_d, x_{S,smooth})`, dual transfer, `C < C*` exclusion, & convex robustness;
(3) residual envelope `0 ≤ R < 2 + 1 / N`, 6 LP breakpoints, & native prefix certs (`80/156/394 → ≥ 1`, `24/53/79`);
(4) `#412` `LMT-GUARD-22` twin-prime slice witnesses (`110:{149,151}`, `211:{311,313}`, `425:{617,619}`)
refuting pointwise cap `C ≤ 2` while preserving dyadic-band & `rad(S) ≤ U` pathways, plus master bundle. -/

-- SECTION 1: VERIFIED BLUEPRINT CORE (`mixed_price_bound`, `target_positive`) & DISCRETE HELPERS
/-- Common positive denominators can be cleared in directed endpoint certificates. -/
theorem mixed_price_bound {ι : Type*} (s : Finset ι) (x cap r slack : ι → ℤ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hc : ∀ i ∈ s, x i ≤ cap i) (hr : ∀ i ∈ s, r i ≤ slack i) (hs : ∀ i ∈ s, 0 ≤ slack i) :
    (∑ i ∈ s, x i * r i) ≤ ∑ i ∈ s, cap i * slack i :=
  Finset.sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hr i hi) (hx i hi)).trans (mul_le_mul_of_nonneg_right (hc i hi) (hs i hi))
/-- The moment equations price occupied smooth atoms at a nonnegative total; remaining budget fits target + mixed. -/
theorem target_positive {ι : Type*} (s : Finset ι) (x cap r slack : ι → ℤ) (b priced smooth target targetPrice : ℤ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hc : ∀ i ∈ s, x i ≤ cap i) (hr : ∀ i ∈ s, r i ≤ slack i) (hs : ∀ i ∈ s, 0 ≤ slack i)
    (balance : b = priced - smooth + target * targetPrice + ∑ i ∈ s, x i * r i)
    (hsm : 0 ≤ smooth) (hp : 0 ≤ target) (cost : priced + (∑ i ∈ s, cap i * slack i) < b) : 0 < target := by
  by_contra bad; have hz : target = 0 := le_antisymm (le_of_not_gt bad) hp
  rw [hz, zero_mul, add_zero] at balance; linarith [mixed_price_bound s x cap r slack hx hc hr hs]
/-- Rational counterpart of `mixed_price_bound` for exact `ℚ` shared-source dual certificates. -/
theorem mixed_price_bound_rat {ι : Type*} (s : Finset ι) (x cap r slack : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hc : ∀ i ∈ s, x i ≤ cap i) (hr : ∀ i ∈ s, r i ≤ slack i) (hs : ∀ i ∈ s, 0 ≤ slack i) :
    (∑ i ∈ s, x i * r i) ≤ ∑ i ∈ s, cap i * slack i :=
  Finset.sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hr i hi) (hx i hi)).trans (mul_le_mul_of_nonneg_right (hc i hi) (hs i hi))
/-- Exact integer ceiling prime-count lower bound from any positive rational dual gap. -/
theorem prime_count_ceiling_lower {gap denom : ℚ} {c P : ℕ}
    (hden : 0 < denom) (hlo : ((c : ℚ) - 1) * denom < gap) (hcap : gap ≤ (P : ℚ) * denom) : c ≤ P := by
  rcases Nat.lt_or_ge P c with hlt | hge
  · have hle : (P : ℚ) + 1 ≤ (c : ℚ) := by
      have h2 : ((P + 1 : ℕ) : ℚ) ≤ (c : ℚ) := Nat.cast_le.mpr hlt; rwa [Nat.cast_add, Nat.cast_one] at h2
    have hmul := mul_le_mul_of_nonneg_right (by linarith only [hle] : (P : ℚ) ≤ (c : ℚ) - 1) (le_of_lt hden)
    exfalso; linarith only [hlo, hcap, hmul]
  · exact hge
private theorem sum_lt_sum_of_nonempty {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℚ)
    (h : ∀ i ∈ s, f i < g i) : (∑ i ∈ s, f i) < ∑ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | cons a t ha ih =>
    rw [Finset.sum_cons ha, Finset.sum_cons ha]; have ha_lt := h a (Finset.mem_cons_self a t)
    rcases t.eq_empty_or_nonempty with rfl | ht
    · rw [Finset.sum_empty, Finset.sum_empty, add_zero, add_zero]; exact ha_lt
    · have ht_lt := ih ht (fun i hi => h i (Finset.mem_cons_of_mem hi)); linarith
private theorem sum_Icc_id_rat (m : ℕ) : (∑ u ∈ Finset.Icc 1 m, (u : ℚ)) = (m : ℚ) * ((m : ℚ) + 1) / 2 := by
  induction m with
  | zero =>
    have h0 : Finset.Icc 1 0 = ∅ := by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; intro h; linarith
    rw [h0, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_div]
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih, Nat.cast_add, Nat.cast_one]; ring
private theorem nat_eq_three_of_Ioc {a x : ℕ} (h1 : a < x) (h2 : x ≤ a + 3) : x = a + 1 ∨ x = a + 2 ∨ x = a + 3 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1) with rfl | h1'
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h1') with rfl | h2'
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (le_antisymm h2 (Nat.succ_le_of_lt h2')))

-- SECTION 2: 3-FAMILY SHARED-SOURCE CONSERVATION `(x_{∅,prime}, x_d, x_{S,smooth})` & DUAL COLLAPSE
/-- Legendre square shell `(N², N² + 2N]`, cardinality `2N`, and exact 3-family address conservation. -/
def shellIoc (N : ℕ) : Finset ℕ := Finset.Ioc (N * N) (N * N + 2 * N)
theorem shellIoc_card (N : ℕ) : (shellIoc N).card = 2 * N := by unfold shellIoc; rw [Nat.card_Ioc, Nat.add_sub_cancel_left]
theorem shell_three_family_card_conservation {N : ℕ} (PSet MSet SSet : Finset ℕ)
    (hPM : Disjoint PSet MSet) (hPS : Disjoint PSet SSet) (hMS : Disjoint MSet SSet)
    (hcov : PSet ∪ MSet ∪ SSet = shellIoc N) : PSet.card + MSet.card + SSet.card = 2 * N := by
  rw [← Finset.card_union_of_disjoint hPM, ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hPS, hMS⟩), hcov, shellIoc_card]
/-- **Exact 3-Family Shared-Source Log-Charge Conservation (`HYBRID.md` & `PHYSICAL.md`).** -/
theorem shared_source_three_family_charge_conservation {ιM ιS : Type*} (Mix : Finset ιM) (Sm : Finset ιS)
    (xPrime totalMass logL K_tot R : ℚ) (xMix logD : ιM → ℚ) (xSm : ιS → ℚ)
    (hnorm : xPrime + (∑ d ∈ Mix, xMix d) + (∑ S ∈ Sm, xSm S) = totalMass)
    (hsmall : (∑ d ∈ Mix, xMix d * logD d) + (∑ S ∈ Sm, xSm S * logL) + R = K_tot) :
    xPrime * logL + (∑ d ∈ Mix, xMix d * (logL - logD d)) = (totalMass * logL - K_tot) + R := by
  have hmix : (∑ d ∈ Mix, xMix d * (logL - logD d)) = (∑ d ∈ Mix, xMix d) * logL - ∑ d ∈ Mix, xMix d * logD d := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  have hsm : (∑ S ∈ Sm, xSm S * logL) = (∑ S ∈ Sm, xSm S) * logL := by rw [Finset.sum_mul]
  have htot : xPrime * logL + (∑ d ∈ Mix, xMix d) * logL + (∑ S ∈ Sm, xSm S) * logL = totalMass * logL := by rw [← add_mul, ← add_mul, hnorm]
  rw [hmix]; rw [hsm] at hsmall; linarith
/-- **Full Shared-Source Dual-Collapse Transfer (`HYBRID.md` & `PHYSICAL.md`):** forces `x_{∅,prime} ≥ (B + R - U) / (log L - y₁) ≥ (B - U) / (log L - y₁)`. -/
theorem shared_source_dual_collapse_lower_bound {ιD ιM ιS : Type*}
    (Vis : Finset ιD) (Mix : Finset ιM) (Sm : Finset ιS) (APrime b y : ιD → ℚ)
    (AMix : ιD → ιM → ℚ) (ASm : ιD → ιS → ℚ) (xPrime logL B R : ℚ) (xMix cap ell slack : ιM → ℚ) (xSm : ιS → ℚ)
    (hmom : ∀ D ∈ Vis, xPrime * APrime D + (∑ d ∈ Mix, xMix d * AMix D d) + (∑ S ∈ Sm, xSm S * ASm D S) = b D)
    (hcharge : xPrime * logL + (∑ d ∈ Mix, xMix d * ell d) = B + R)
    (hx_nn : ∀ d ∈ Mix, 0 ≤ xMix d) (hx_cap : ∀ d ∈ Mix, xMix d ≤ cap d)
    (hsm_nn : ∀ S ∈ Sm, 0 ≤ xSm S) (hY_sm : ∀ S ∈ Sm, 0 ≤ ∑ D ∈ Vis, y D * ASm D S)
    (hslack : ∀ d ∈ Mix, ell d - (∑ D ∈ Vis, y D * AMix D d) ≤ slack d) (hslack_nn : ∀ d ∈ Mix, 0 ≤ slack d) (hR : 0 ≤ R) :
    let y₁ : ℚ := ∑ D ∈ Vis, y D * APrime D
    let U : ℚ := (∑ D ∈ Vis, b D * y D) + ∑ d ∈ Mix, cap d * slack d
    (B - U ≤ B + R - U ∧ B + R - U ≤ xPrime * (logL - y₁)) ∧
    (0 < logL - y₁ → (B - U) / (logL - y₁) ≤ (B + R - U) / (logL - y₁) ∧
      (B + R - U) / (logL - y₁) ≤ xPrime ∧ (U < B → 0 < xPrime)) ∧ (xPrime = 0 → B + R ≤ U) := by
  dsimp only
  have hstep1 : (∑ D ∈ Vis, b D * y D) = (∑ D ∈ Vis, xPrime * (y D * APrime D)) +
      (∑ D ∈ Vis, ∑ d ∈ Mix, xMix d * (y D * AMix D d)) + (∑ D ∈ Vis, ∑ S ∈ Sm, xSm S * (y D * ASm D S)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun D hD => ?_
    rw [← hmom D hD, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun d _ => by ring : ∀ d ∈ Mix, xMix d * AMix D d * y D = xMix d * (y D * AMix D d)),
        Finset.sum_congr rfl (fun S _ => by ring : ∀ S ∈ Sm, xSm S * ASm D S * y D = xSm S * (y D * ASm D S))]; ring
  have hp_swap : (∑ D ∈ Vis, xPrime * (y D * APrime D)) = xPrime * ∑ D ∈ Vis, y D * APrime D := by rw [Finset.mul_sum]
  have hm_swap : (∑ D ∈ Vis, ∑ d ∈ Mix, xMix d * (y D * AMix D d)) = ∑ d ∈ Mix, xMix d * (∑ D ∈ Vis, y D * AMix D d) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
  have hs_swap : (∑ D ∈ Vis, ∑ S ∈ Sm, xSm S * (y D * ASm D S)) = ∑ S ∈ Sm, xSm S * (∑ D ∈ Vis, y D * ASm D S) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum]
  have hpriced : (∑ D ∈ Vis, b D * y D) = xPrime * (∑ D ∈ Vis, y D * APrime D) +
      (∑ d ∈ Mix, xMix d * (∑ D ∈ Vis, y D * AMix D d)) + (∑ S ∈ Sm, xSm S * (∑ D ∈ Vis, y D * ASm D S)) := by
    rw [hstep1, hp_swap, hm_swap, hs_swap]
  have hsm_ge : 0 ≤ ∑ S ∈ Sm, xSm S * (∑ D ∈ Vis, y D * ASm D S) := Finset.sum_nonneg fun S hS => mul_nonneg (hsm_nn S hS) (hY_sm S hS)
  have hred := mixed_price_bound_rat Mix xMix cap (fun d => ell d - ∑ D ∈ Vis, y D * AMix D d) slack hx_nn hx_cap hslack hslack_nn
  have hsplit : (∑ d ∈ Mix, xMix d * (ell d - ∑ D ∈ Vis, y D * AMix D d)) =
      (∑ d ∈ Mix, xMix d * ell d) - ∑ d ∈ Mix, xMix d * (∑ D ∈ Vis, y D * AMix D d) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  have hxp : xPrime * (logL - ∑ D ∈ Vis, y D * APrime D) = xPrime * logL - xPrime * (∑ D ∈ Vis, y D * APrime D) := by ring
  have hmain : B + R - ((∑ D ∈ Vis, b D * y D) + ∑ d ∈ Mix, cap d * slack d) ≤ xPrime * (logL - ∑ D ∈ Vis, y D * APrime D) := by linarith
  refine ⟨⟨by linarith, hmain⟩, fun hden => ?_, fun h0 => by rw [h0, zero_mul] at hmain; linarith⟩
  have hq1 := div_le_div_of_nonneg_right (by linarith : B - ((∑ D ∈ Vis, b D * y D) + ∑ d ∈ Mix, cap d * slack d) ≤
    B + R - ((∑ D ∈ Vis, b D * y D) + ∑ d ∈ Mix, cap d * slack d)) (le_of_lt hden)
  have hq2 := (div_le_iff₀ hden).mpr hmain
  exact ⟨hq1, hq2, fun hUB => by have hpos := div_pos (by linarith : 0 < B - ((∑ D ∈ Vis, b D * y D) + ∑ d ∈ Mix, cap d * slack d)) hden; linarith⟩
/-- **Parametric Breakpoint `C < C*` Exclusion (`HYBRID.md`):** any `C < (B - P) / ∑ a_d slack_d` forces `0 < xPrime`. -/
theorem parametric_cap_below_critical_forces_positive_target {ιM : Type*} (Mix : Finset ιM)
    (a slack : ιM → ℚ) (xPrime logL y₁ B R P C : ℚ) (hR : 0 ≤ R) (hden_log : 0 < logL - y₁)
    (hden_C : 0 < ∑ d ∈ Mix, a d * slack d) (hbal : B + R - (P + ∑ d ∈ Mix, (C * a d) * slack d) ≤ xPrime * (logL - y₁))
    (hC_lt : C < (B - P) / (∑ d ∈ Mix, a d * slack d)) : 0 < xPrime := by
  have hscale : (∑ d ∈ Mix, (C * a d) * slack d) = C * ∑ d ∈ Mix, a d * slack d := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
  have hmul := (lt_div_iff₀ hden_C).mp hC_lt; have hpos : 0 < xPrime * (logL - y₁) := by rw [hscale] at hbal; linarith
  by_contra hle; have hxp : xPrime ≤ 0 := le_of_not_gt hle; nlinarith
/-- **Zero-Prime Convex-Interpolation Robustness (`PHYSICAL.md`):** interpolates zero-prime laws across all `R ∈ [0, R_cap]`. -/
theorem zero_prime_convex_interpolation_robustness {ιD ιM ιS : Type*}
    (Vis : Finset ιD) (Mix : Finset ιM) (Sm : Finset ιS) (b : ιD → ℚ) (AMix : ιD → ιM → ℚ) (ASm : ιD → ιS → ℚ)
    (xMix cap ell : ιM → ℚ) (xSm xSm0 : ιS → ℚ) (B R_cap R : ℚ)
    (hmom1 : ∀ D ∈ Vis, (∑ d ∈ Mix, xMix d * AMix D d) + (∑ S ∈ Sm, xSm S * ASm D S) = b D)
    (hmom0 : ∀ D ∈ Vis, (∑ S ∈ Sm, xSm0 S * ASm D S) = b D)
    (hx_nn : ∀ d ∈ Mix, 0 ≤ xMix d) (hx_cap : ∀ d ∈ Mix, xMix d ≤ cap d)
    (hsm1_nn : ∀ S ∈ Sm, 0 ≤ xSm S) (hsm0_nn : ∀ S ∈ Sm, 0 ≤ xSm0 S)
    (hB : 0 ≤ B) (hR_nn : 0 ≤ R) (hR_le : R ≤ R_cap)
    (hL_pos : 0 < ∑ d ∈ Mix, xMix d * ell d) (hsurplus : B + R_cap ≤ ∑ d ∈ Mix, xMix d * ell d) :
    let t : ℚ := (B + R) / (∑ d ∈ Mix, xMix d * ell d)
    (0 ≤ t ∧ t ≤ 1) ∧ (∀ d ∈ Mix, 0 ≤ t * xMix d ∧ t * xMix d ≤ cap d) ∧
    (∀ S ∈ Sm, 0 ≤ t * xSm S + (1 - t) * xSm0 S) ∧
    (∀ D ∈ Vis, (∑ d ∈ Mix, (t * xMix d) * AMix D d) + (∑ S ∈ Sm, (t * xSm S + (1 - t) * xSm0 S) * ASm D S) = b D) ∧
    (∑ d ∈ Mix, (t * xMix d) * ell d) = B + R := by
  dsimp only
  have ht_nn : 0 ≤ (B + R) / (∑ d ∈ Mix, xMix d * ell d) := div_nonneg (by linarith) (le_of_lt hL_pos)
  have ht_le : (B + R) / (∑ d ∈ Mix, xMix d * ell d) ≤ 1 := (div_le_iff₀ hL_pos).mpr (by linarith)
  refine ⟨⟨ht_nn, ht_le⟩, fun d hd => ⟨mul_nonneg ht_nn (hx_nn d hd),
      ((mul_le_mul_of_nonneg_right ht_le (hx_nn d hd)).trans (le_of_eq (one_mul (xMix d)))).trans (hx_cap d hd)⟩,
    fun S hS => add_nonneg (mul_nonneg ht_nn (hsm1_nn S hS)) (mul_nonneg (by linarith) (hsm0_nn S hS)), fun D hD => ?_, ?_⟩
  · have hM : (∑ d ∈ Mix, ((B + R) / (∑ j ∈ Mix, xMix j * ell j) * xMix d) * AMix D d) =
        (B + R) / (∑ j ∈ Mix, xMix j * ell j) * ∑ d ∈ Mix, xMix d * AMix D d := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
    have hS : (∑ S ∈ Sm, ((B + R) / (∑ j ∈ Mix, xMix j * ell j) * xSm S + (1 - (B + R) / (∑ j ∈ Mix, xMix j * ell j)) * xSm0 S) * ASm D S) =
        (B + R) / (∑ j ∈ Mix, xMix j * ell j) * (∑ S ∈ Sm, xSm S * ASm D S) +
        (1 - (B + R) / (∑ j ∈ Mix, xMix j * ell j)) * (∑ S ∈ Sm, xSm0 S * ASm D S) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun S _ => by ring
    rw [hM, hS, ← add_assoc, ← mul_add, hmom1 D hD, hmom0 D hD]; ring
  · have hC : (∑ d ∈ Mix, ((B + R) / (∑ j ∈ Mix, xMix j * ell j) * xMix d) * ell d) =
        (B + R) / (∑ j ∈ Mix, xMix j * ell j) * ∑ d ∈ Mix, xMix d * ell d := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ => by ring
    rw [hC, div_mul_cancel₀ _ (ne_of_gt hL_pos)]

-- SECTION 3: SMOOTH-OCTAVE RESIDUAL ENVELOPE `0 ≤ R < 2 + 1/N` & NATIVE PREFIX CERTIFICATIONS
/-- Exact linear-offset sum on `(N², N² + 2N]`: `∑_{u=1}^{2N} u / N² = 2 + 1 / N`. -/
theorem offset_linear_sum_eq {N : ℕ} (hN : 1 ≤ N) :
    (∑ u ∈ Finset.Icc 1 (2 * N), (u : ℚ) / ((N : ℚ) ^ 2)) = 2 + 1 / (N : ℚ) := by
  have hN0 : (N : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN))
  have hN2 : ((N : ℚ) ^ 2) ≠ 0 := pow_ne_zero 2 hN0
  rw [← Finset.sum_div, sum_Icc_id_rat (2 * N), Nat.cast_mul, Nat.cast_ofNat]
  apply mul_right_cancel₀ hN2; rw [div_mul_cancel₀ _ hN2, add_mul, sq, ← mul_assoc (1 / (N : ℚ)), div_mul_cancel₀ 1 hN0]; ring
/-- **Smooth-Octave Residual Envelope (`PHYSICAL.md`):** any `SmOff ⊆ [1, 2N]` with `0 ≤ r(u) < u / N²` obeys `0 ≤ R < 2 + 1 / N`. -/
theorem smooth_octave_residual_envelope {N : ℕ} (hN : 1 ≤ N) (SmOff : Finset ℕ) (hsub : SmOff ⊆ Finset.Icc 1 (2 * N))
    (r : ℕ → ℚ) (hr_nn : ∀ u ∈ SmOff, 0 ≤ r u) (hr_lt : ∀ u ∈ SmOff, r u < (u : ℚ) / ((N : ℚ) ^ 2)) :
    0 ≤ (∑ u ∈ SmOff, r u) ∧ (∑ u ∈ SmOff, r u) < 2 + 1 / (N : ℚ) := by
  refine ⟨Finset.sum_nonneg hr_nn, ?_⟩
  rcases SmOff.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]
    have hinv : (0 : ℚ) < 1 / (N : ℚ) := div_pos zero_lt_one (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)); linarith
  · exact lt_of_lt_of_le (sum_lt_sum_of_nonempty SmOff hne r (fun u => (u : ℚ) / ((N : ℚ) ^ 2)) hr_lt)
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ =>
        div_nonneg (Nat.cast_nonneg u) (sq_nonneg (N : ℚ))).trans (le_of_eq (offset_linear_sum_eq hN)))
/-- Dyadic `2^66` tick denominator, certified native-prefix dual receiver (`c ≤ P`), and 6-certificate predicate. -/
def tick66 : ℚ := 73786976294838206464
def NativePrefixDualCert (N h : ℕ) (B_lo U_hi den_hi : ℚ) (c obs : ℕ) : Prop :=
  0 < den_hi ∧ 0 < B_lo - U_hi ∧ ((c : ℚ) - 1) * den_hi < B_lo - U_hi ∧
  B_lo - U_hi ≤ (c : ℚ) * den_hi ∧ h ≤ N ∧ c ≤ obs ∧ ∀ P : ℕ, B_lo - U_hi ≤ (P : ℚ) * den_hi → c ≤ P
theorem nativePrefixDualCert_of_arith {N h : ℕ} {B_lo U_hi den_hi : ℚ} {c obs : ℕ}
    (hden : 0 < den_hi) (hgap : 0 < B_lo - U_hi) (hlo : ((c : ℚ) - 1) * den_hi < B_lo - U_hi)
    (hhi : B_lo - U_hi ≤ (c : ℚ) * den_hi) (hh : h ≤ N) (hobs : c ≤ obs) : NativePrefixDualCert N h B_lo U_hi den_hi c obs :=
  ⟨hden, hgap, hlo, hhi, hh, hobs, fun _ hcap => prime_count_ceiling_lower hden hlo hcap⟩
def NativePrefixCerts128_256_512 : Prop :=
  NativePrefixDualCert 128 80 101845062951795045385063 101342673281040925822538 721316581569194963643 1 24 ∧
  NativePrefixDualCert 128 128 101845062951795045385063 84697994200095707268812 716033284131348716949 24 24 ∧
  NativePrefixDualCert 256 156 229546094903746683057523 229319455235863309137373 829103485612825886811 1 53 ∧
  NativePrefixDualCert 256 256 229546094903746683057523 186214560739540434395789 818323753292969962227 53 53 ∧
  NativePrefixDualCert 512 394 509102869150422275295613 508695188420342440249697 920614222380804231210 1 79 ∧
  NativePrefixDualCert 512 512 509102869150422275295613 436414929891353072532877 920614222454591207505 79 79
/-- **Exact Native Prefix Certifications (`80/156/394 → ≥ 1`, Full Native `24/53/79`) & Smooth-Residual Robustness.** -/
theorem saito_v13_native_prefix_and_residual_certs :
    tick66 = (2 : ℚ) ^ 66 ∧ (24 + 167 + 65 = 2 * 128 ∧ 53 + 322 + 137 = 2 * 256 ∧ 79 + 664 + 281 = 2 * 512) ∧
    NativePrefixCerts128_256_512 ∧
    ((37730067424111429760 : ℚ) / tick66 < 2 + 1 / 128 ∧ 2 + 1 / (128 : ℚ) < (650295931478748785009 : ℚ) / tick66 ∧
     (39624760308419355484 : ℚ) / tick66 < 2 + 1 / 256 ∧ 2 + 1 / (256 : ℚ) < (248244774466038567037 : ℚ) / tick66 ∧
     (40584314841973495634 : ℚ) / tick66 < 2 + 1 / 512 ∧ 2 + 1 / (512 : ℚ) < (436397319907321354955 : ℚ) / tick66) := by
  refine ⟨by unfold tick66; norm_num, by norm_num, ?_, by unfold tick66; norm_num⟩
  unfold NativePrefixCerts128_256_512; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact nativePrefixDualCert_of_arith (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- **Six Finite Prospective LP Breakpoints (`HYBRID.md`):** `C*` enclosures in `(1, 2)`, rows `134/271/549`, & prefixes. -/
theorem saito_v13_six_prospective_breakpoints_cert :
    ((12021708 / 10000000 : ℚ) < (88704554863383211359 : ℚ) / tick66 ∧ (88704554863383211360 : ℚ) / tick66 < 12021709 / 10000000 ∧
     (12335865 / 10000000 : ℚ) < (91022621329385861610 : ℚ) / tick66 ∧ (91022621329385861611 : ℚ) / tick66 < 12335866 / 10000000 ∧
     (11822874 / 10000000 : ℚ) < (87237419533254420271 : ℚ) / tick66 ∧ (87237419533254420272 : ℚ) / tick66 < 11822875 / 10000000 ∧
     (11860039 / 10000000 : ℚ) < (87511648385590934061 : ℚ) / tick66 ∧ (87511648385590934062 : ℚ) / tick66 < 11860040 / 10000000 ∧
     (11611896 / 10000000 : ℚ) < (85680676631430171025 : ℚ) / tick66 ∧ (85680676631430171026 : ℚ) / tick66 < 11611897 / 10000000 ∧
     (11584116 / 10000000 : ℚ) < (85475691111947811503 : ℚ) / tick66 ∧ (85475691111947811504 : ℚ) / tick66 < 11584117 / 10000000) ∧
    ((88704554863383211360 : ℕ) < 91022621329385861610 ∧ (87237419533254420272 : ℕ) < 87511648385590934061 ∧
     (85475691111947811504 : ℕ) < 85680676631430171025 ∧ 80 < 88 ∧ 156 < 165 ∧ 392 < 394 ∧ 134 < 271 ∧ 271 < 549) := by
  unfold tick66; exact ⟨by norm_num, by norm_num⟩

-- SECTION 4: `#412` `LMT-GUARD-22` — POINTWISE SINGLE-SLICE TWIN-PRIME CAP REFUTATION (SCOPED)
/-- Prime quotient slice, pure-`ℚ` `artanh` lower logarithm, slice load `C_d`, pattern radical `rad(S)`, & witness predicate. -/
def primeQuotSlice (N d : ℕ) : Finset ℕ := (Finset.Ioc (N * N / d) ((N * N + 2 * N) / d)).filter Nat.Prime
def artanh2 (t : ℚ) : ℚ := 2 * (t + t ^ 3 / 3)
def ln2RatLo : ℚ := 2 * ((1 : ℚ) / 3 + ((1 : ℚ) / 3) ^ 3 / 3 + ((1 : ℚ) / 3) ^ 5 / 5 + ((1 : ℚ) / 3) ^ 7 / 7)
def ratLnDyadicLo (k : ℕ) (a b : ℚ) : ℚ := (k : ℚ) * ln2RatLo + artanh2 ((a - b) / (a + b))
def sliceLoadRat (N d cnt : ℕ) (ell : ℚ) : ℚ := ((cnt * d : ℕ) : ℚ) / (2 * (N : ℚ)) * ell
def patternRad (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
def TwinPrimeSliceWitness (N d q₁ q₂ k : ℕ) (a b thr : ℚ) : Prop :=
  primeQuotSlice N d = {q₁, q₂} ∧ (primeQuotSlice N d).card = 2 ∧ Nat.Prime q₁ ∧ Nat.Prime q₂ ∧
  d * q₁ ∈ shellIoc N ∧ d * q₂ ∈ shellIoc N ∧ thr < sliceLoadRat N d 2 (ratLnDyadicLo k a b) ∧
  ∀ C ell : ℚ, C ≤ 2 → ratLnDyadicLo k a b ≤ ell → C < sliceLoadRat N d (primeQuotSlice N d).card ell ∧
    ¬ (((primeQuotSlice N d).card : ℚ) ≤ C * (2 * (N : ℚ) / ((d : ℚ) * ell)))
/-- Any length-3 quotient interval bracketing twin primes `{q₁, q₁ + 2}` has exact prime slice `{q₁, q₁ + 2}`. -/
theorem twin_prime_slice_exact_pair {N d q₁ : ℕ} (hlo : N * N / d + 1 = q₁) (hhi : (N * N + 2 * N) / d = q₁ + 2)
    (hp1 : Nat.Prime q₁) (hp2 : Nat.Prime (q₁ + 2)) (hmid : ¬ Nat.Prime (q₁ + 1)) :
    primeQuotSlice N d = {q₁, q₁ + 2} ∧ (primeQuotSlice N d).card = 2 := by
  have heq : primeQuotSlice N d = {q₁, q₁ + 2} := by
    ext x; simp only [primeQuotSlice, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hxp⟩
      rcases nat_eq_three_of_Ioc hx1 (by linarith : x ≤ N * N / d + 3) with rfl | rfl | rfl
      · exact Or.inl hlo
      · exfalso
        have heqmid : N * N / d + 2 = q₁ + 1 := by linarith
        rw [heqmid] at hxp
        exact hmid hxp
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl)
      · exact ⟨⟨by linarith, by linarith⟩, hp1⟩
      · exact ⟨⟨by linarith, by linarith⟩, hp2⟩
  exact ⟨heq, by rw [heq]; exact Finset.card_pair (fun h => by linarith : q₁ ≠ q₁ + 2)⟩
/-- Any slice with `|(primeQuotSlice N d)| = 2` and `C_cap < sliceLoadRat N d 2 ell_lo` violates `x_d ≤ C_cap * 2N / (d * ell)`. -/
theorem slice_count_two_refutes_pointwise_cap {N d : ℕ} {ell ell_lo C_cap : ℚ}
    (hN : 1 ≤ N) (hd : 2 ≤ d) (hcard : (primeQuotSlice N d).card = 2)
    (hell_lo : ell_lo ≤ ell) (hell_pos : 0 < ell) (hgt : C_cap < sliceLoadRat N d 2 ell_lo) :
    C_cap < sliceLoadRat N d (primeQuotSlice N d).card ell ∧
    ¬ (((primeQuotSlice N d).card : ℚ) ≤ C_cap * (2 * (N : ℚ) / ((d : ℚ) * ell))) := by
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hdpos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : 0 < 2) hd)
  have hmono : sliceLoadRat N d 2 ell_lo ≤ sliceLoadRat N d 2 ell := by
    unfold sliceLoadRat; exact mul_le_mul_of_nonneg_left hell_lo (div_nonneg (Nat.cast_nonneg (2 * d)) (by linarith))
  have hstrict : C_cap < sliceLoadRat N d (primeQuotSlice N d).card ell := by rw [hcard]; exact lt_of_lt_of_le hgt hmono
  refine ⟨hstrict, fun hcap => ?_⟩
  rw [hcard] at hcap; have hden : 0 < (d : ℚ) * ell := mul_pos hdpos hell_pos
  have hmul := mul_le_mul_of_nonneg_right hcap (le_of_lt hden)
  rw [show C_cap * (2 * (N : ℚ) / ((d : ℚ) * ell)) * ((d : ℚ) * ell) = C_cap * (2 * (N : ℚ)) by rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hden)]] at hmul
  have hdiv : ((2 : ℕ) : ℚ) * ((d : ℚ) * ell) / (2 * (N : ℚ)) ≤ C_cap := (div_le_iff₀ (by linarith : (0 : ℚ) < 2 * (N : ℚ))).mpr hmul
  have hload_eq : sliceLoadRat N d 2 ell = ((2 : ℕ) : ℚ) * ((d : ℚ) * ell) / (2 * (N : ℚ)) := by unfold sliceLoadRat; rw [Nat.cast_mul]; ring
  rw [hcard, hload_eq] at hstrict; linarith
private theorem twin_prime_witness_of_arith {N d q₁ q₂ k : ℕ} {a b thr : ℚ}
    (hN : 1 ≤ N) (hd : 2 ≤ d) (hq : q₂ = q₁ + 2) (hlo : N * N / d + 1 = q₁) (hhi : (N * N + 2 * N) / d = q₂)
    (hp1 : Nat.Prime q₁) (hp2 : Nat.Prime q₂) (hmid : ¬ Nat.Prime (q₁ + 1)) (hm1 : d * q₁ ∈ shellIoc N)
    (hm2 : d * q₂ ∈ shellIoc N) (hell_pos : 0 < ratLnDyadicLo k a b) (hthr_ge : (2 : ℚ) ≤ thr)
    (hgt : thr < sliceLoadRat N d 2 (ratLnDyadicLo k a b)) : TwinPrimeSliceWitness N d q₁ q₂ k a b thr := by
  subst hq; have hpair := twin_prime_slice_exact_pair hlo hhi hp1 hp2 hmid
  exact ⟨hpair.1, hpair.2, hp1, hp2, hm1, hm2, hgt, fun C ell hC hell =>
    slice_count_two_refutes_pointwise_cap hN hd hpair.2 hell (lt_of_lt_of_le hell_pos hell) (lt_of_le_of_lt (le_trans hC hthr_ge) hgt)⟩
/-- **Scope Preservation 1 (Dyadic-Band Aggregation):** a pointwise spike `C * a(d₀) < x(d₀)` stays compatible with `∑_{Band} x ≤ C ∑_{Band} a`. -/
theorem dyadic_band_cap_compatible_with_pointwise_spike {ι : Type*} [DecidableEq ι]
    (Band : Finset ι) (d₀ : ι) (hd₀ : d₀ ∈ Band) (x a : ι → ℚ) (C : ℚ)
    (hspike : C * a d₀ < x d₀) (habsorb : x d₀ - C * a d₀ ≤ ∑ d ∈ Band.erase d₀, (C * a d - x d)) :
    C * a d₀ < x d₀ ∧ (∑ d ∈ Band, x d) ≤ C * ∑ d ∈ Band, a d := by
  refine ⟨hspike, ?_⟩
  have hband_x := Finset.add_sum_erase Band x hd₀; have hband_a := Finset.add_sum_erase Band a hd₀
  have hrem : (∑ d ∈ Band.erase d₀, (C * a d - x d)) = C * (∑ d ∈ Band.erase d₀, a d) - ∑ d ∈ Band.erase d₀, x d := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hrem] at habsorb; rw [← hband_x, ← hband_a, mul_add]; linarith
/-- **Scope Preservation 2 (Physical-Support `rad(S) ≤ U`):** filtering smooth patterns preserves `Y ≥ 0` & dual lower bounds. -/
theorem physical_support_rad_le_upper_preserved (Sm : Finset (Finset ℕ)) (U : ℕ) (Y xSm : Finset ℕ → ℚ)
    (xPrime logL y₁ B R U_dual : ℚ) (hY : ∀ S ∈ Sm, 0 ≤ Y S)
    (hxSm : ∀ S ∈ Sm.filter (fun S => patternRad S ≤ U), 0 ≤ xSm S) (hR : 0 ≤ R) (hden : 0 < logL - y₁)
    (hbal : B + R - U_dual ≤ xPrime * (logL - y₁) - ∑ S ∈ Sm.filter (fun S => patternRad S ≤ U), xSm S * Y S) :
    Sm.filter (fun S => patternRad S ≤ U) ⊆ Sm ∧
    (∀ S ∈ Sm.filter (fun S => patternRad S ≤ U), patternRad S ≤ U ∧ 0 ≤ Y S) ∧ (B - U_dual) / (logL - y₁) ≤ xPrime := by
  have hsub : Sm.filter (fun S => patternRad S ≤ U) ⊆ Sm := Finset.filter_subset _ _
  have hsm_nn : 0 ≤ ∑ S ∈ Sm.filter (fun S => patternRad S ≤ U), xSm S * Y S :=
    Finset.sum_nonneg fun S hS => mul_nonneg (hxSm S hS) (hY S (hsub hS))
  exact ⟨hsub, fun S hS => ⟨(Finset.mem_filter.mp hS).2, hY S (hsub hS)⟩, (div_le_iff₀ hden).mpr (by linarith)⟩
/-- **`#412` Guardrail `LMT-GUARD-22`:** twin-prime witnesses refute pointwise `C ≤ 2`; preserves dyadic-band & `rad(S) ≤ U`. -/
def LMTGuard22PointwiseSliceTwinPrimeCapRefutation : Prop :=
  TwinPrimeSliceWitness 128 110 149 151 7 16384 14080 (4299 / 1000) ∧
  TwinPrimeSliceWitness 256 211 311 313 8 65536 54016 (4729 / 1000) ∧
  TwinPrimeSliceWitness 512 425 617 619 9 262144 217600 (5332 / 1000) ∧
  ((429995 / 100000 : ℚ) < (317280434286639380541 : ℚ) / tick66 ∧
   (472977 / 100000 : ℚ) < (348995915537812723020 : ℚ) / tick66 ∧
   (533288 / 100000 : ℚ) < (393497590870098116205 : ℚ) / tick66 ∧
   260257812941714419039 < 317280434286639380541 ∧ 318606078569545169225 < 348995915537812723020 ∧ 380945447655911065382 < 393497590870098116205) ∧
  (∀ (Band : Finset ℕ) (d₀ : ℕ) (x a : ℕ → ℚ) (C : ℚ), d₀ ∈ Band → C * a d₀ < x d₀ →
    x d₀ - C * a d₀ ≤ (∑ d ∈ Band.erase d₀, (C * a d - x d)) → (∑ d ∈ Band, x d) ≤ C * ∑ d ∈ Band, a d) ∧
  (∀ (Sm : Finset (Finset ℕ)) (U : ℕ), Sm.filter (fun S => patternRad S ≤ U) ⊆ Sm ∧ ∀ S ∈ Sm.filter (fun S => patternRad S ≤ U), patternRad S ≤ U)
/-- Unconditional proof of `#412` **`LMT-GUARD-22`** (`lmt_guard_22_pointwise_slice_twin_prime_cap_refutation`). -/
theorem lmt_guard_22_pointwise_slice_twin_prime_cap_refutation : LMTGuard22PointwiseSliceTwinPrimeCapRefutation := by
  refine ⟨?_, ?_, ?_, by unfold tick66; norm_num,
    fun Band d₀ x a C hd₀ hsp hab => (dyadic_band_cap_compatible_with_pointwise_spike Band d₀ hd₀ x a C hsp hab).2,
    fun Sm U => ⟨Finset.filter_subset _ _, fun S hS => (Finset.mem_filter.mp hS).2⟩⟩
  · exact twin_prime_witness_of_arith (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (149 + 1 : ℕ) = 2 * 75 by norm_num]; exact Nat.not_prime_mul (by norm_num : (2 : ℕ) ≠ 1) (by norm_num : (75 : ℕ) ≠ 1))
      (by unfold shellIoc; rw [Finset.mem_Ioc]; norm_num) (by unfold shellIoc; rw [Finset.mem_Ioc]; norm_num)
      (by unfold ratLnDyadicLo ln2RatLo artanh2; norm_num) (by norm_num) (by unfold sliceLoadRat ratLnDyadicLo ln2RatLo artanh2; norm_num)
  · exact twin_prime_witness_of_arith (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (311 + 1 : ℕ) = 2 * 156 by norm_num]; exact Nat.not_prime_mul (by norm_num : (2 : ℕ) ≠ 1) (by norm_num : (156 : ℕ) ≠ 1))
      (by unfold shellIoc; rw [Finset.mem_Ioc]; norm_num) (by unfold shellIoc; rw [Finset.mem_Ioc]; norm_num)
      (by unfold ratLnDyadicLo ln2RatLo artanh2; norm_num) (by norm_num) (by unfold sliceLoadRat ratLnDyadicLo ln2RatLo artanh2; norm_num)
  · exact twin_prime_witness_of_arith (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [show (617 + 1 : ℕ) = 2 * 309 by norm_num]; exact Nat.not_prime_mul (by norm_num : (2 : ℕ) ≠ 1) (by norm_num : (309 : ℕ) ≠ 1))
      (by unfold shellIoc; rw [Finset.mem_Ioc]; norm_num) (by unfold shellIoc; rw [Finset.mem_Ioc]; norm_num)
      (by unfold ratLnDyadicLo ln2RatLo artanh2; norm_num) (by norm_num) (by unfold sliceLoadRat ratLnDyadicLo ln2RatLo artanh2; norm_num)

-- SECTION 5: COMPACT MASTER EXPORT BUNDLE (`30-M4` WIRING)
/-- Compact `30-M2c` export bundle (`def`, not `abbrev`) uniting all `Saito v13` W3 hybrid theorems & `#412` `LMT-GUARD-22`. -/
def HybridAdditiveMultiplicativeBundle : Prop :=
  (∀ (s : Finset ℕ) (x cap r slack : ℕ → ℤ), (∀ i ∈ s, 0 ≤ x i) → (∀ i ∈ s, x i ≤ cap i) →
    (∀ i ∈ s, r i ≤ slack i) → (∀ i ∈ s, 0 ≤ slack i) → (∑ i ∈ s, x i * r i) ≤ ∑ i ∈ s, cap i * slack i) ∧
  (∀ (s : Finset ℕ) (x cap r slack : ℕ → ℤ) (b priced smooth target targetPrice : ℤ),
    (∀ i ∈ s, 0 ≤ x i) → (∀ i ∈ s, x i ≤ cap i) → (∀ i ∈ s, r i ≤ slack i) → (∀ i ∈ s, 0 ≤ slack i) →
    b = priced - smooth + target * targetPrice + (∑ i ∈ s, x i * r i) → 0 ≤ smooth → 0 ≤ target →
    priced + (∑ i ∈ s, cap i * slack i) < b → 0 < target) ∧
  (∀ (N : ℕ) (PSet MSet SSet : Finset ℕ), Disjoint PSet MSet → Disjoint PSet SSet → Disjoint MSet SSet →
    PSet ∪ MSet ∪ SSet = shellIoc N → PSet.card + MSet.card + SSet.card = 2 * N) ∧
  (∀ (N : ℕ) (SmOff : Finset ℕ) (r : ℕ → ℚ), 1 ≤ N → SmOff ⊆ Finset.Icc 1 (2 * N) →
    (∀ u ∈ SmOff, 0 ≤ r u) → (∀ u ∈ SmOff, r u < (u : ℚ) / ((N : ℚ) ^ 2)) →
    0 ≤ (∑ u ∈ SmOff, r u) ∧ (∑ u ∈ SmOff, r u) < 2 + 1 / (N : ℚ)) ∧
  NativePrefixCerts128_256_512 ∧ LMTGuard22PointwiseSliceTwinPrimeCapRefutation
/-- Unconditional proof of `HybridAdditiveMultiplicativeBundle`. -/
theorem hybrid_additive_multiplicative_bundle : HybridAdditiveMultiplicativeBundle :=
  ⟨fun s x cap r slack hx hc hr hs => mixed_price_bound s x cap r slack hx hc hr hs,
   fun s x cap r slack b priced smooth target targetPrice hx hc hr hs hbal hsm hp hcost =>
     target_positive s x cap r slack b priced smooth target targetPrice hx hc hr hs hbal hsm hp hcost,
   fun _ PSet MSet SSet hPM hPS hMS hcov => shell_three_family_card_conservation PSet MSet SSet hPM hPS hMS hcov,
   fun _ SmOff r hN hsub hnn hlt => smooth_octave_residual_envelope hN SmOff hsub r hnn hlt,
   saito_v13_native_prefix_and_residual_certs.2.2.1, lmt_guard_22_pointwise_slice_twin_prime_cap_refutation⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.HybridAdditiveMultiplicativeDualCollapseBridge
