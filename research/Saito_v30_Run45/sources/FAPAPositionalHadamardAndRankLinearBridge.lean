module

public import LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
public import Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge
public import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
public import Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge
public import Goldbach.Research.PairedContinuation.PureGeodeQuotientAndCatalanChiralWickChainBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# `40-M1a` — Pillar 32 (`v3.15.0`) FAPA Positional Hadamard Set Algebra, Rank-Linear Compiler & 3-Zone Bridge
Pure-discrete (`ℕ`/`ℤ`/`ℚ`, zero continuous/RH imports, zero forbidden tokens) unifying Saito `v28`
positional Hadamard set algebra, hardened `#165` (`PhysicalSupportAndPointwiseFlicker`), Run 43
`W1`/`W_SET` `R43-LEAN-01`, the Legendre Flicker specialization, and periodic `Φ_p(t)` / `C_{p,k}`.
-/

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FAPAPositionalHadamardAndRankLinearBridge

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker
  (ProperFlicker HeadRough bandPass bandPass_inside bandPass_before bandPass_after
   multiplicative_switch two_sources_force_cubic_onset high_source_isolated coupled_cut)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge
  (threeFactorBand threeFactorBand_exact)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
  (actualProperSources mem_actualProperSources_iff actualProperSources_squarefree_triprime_rank)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SpeciesResolvedFussGeodeAndCototientBoundaryBridge
  (A Q void rank_four_negative_control)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PureGeodeQuotientAndCatalanChiralWickChainBridge
  (native_wheel_product_lift_shear)

@[expose] public section

/-! ## Section 1: Positional Hadamard Set Algebra & Species-Resolved Rank-Linear Compiler -/

/-- Bivariate outer-wave / inner-slot address `(t_wave, r_slot)` and unit positional mask (separate from signed Catalan weights). -/
abbrev Address := ℕ × ℕ
def maskCoeff (S : Finset Address) (k : Address) : ℤ := if k ∈ S then 1 else 0

/-- Positional Hadamard Boolean-ring laws (`∩`, `∪`, `\`, readout, idempotence, distributivity, disjoint additivity, orthogonality). -/
theorem mask_inter (S T : Finset Address) (k : Address) :
    maskCoeff (S ∩ T) k = maskCoeff S k * maskCoeff T k := by
  unfold maskCoeff
  by_cases hS : k ∈ S <;> by_cases hT : k ∈ T <;> simp [hS, hT]
theorem mask_union (S T : Finset Address) (k : Address) :
    maskCoeff (S ∪ T) k = maskCoeff S k + maskCoeff T k - maskCoeff S k * maskCoeff T k := by
  unfold maskCoeff
  by_cases hS : k ∈ S <;> by_cases hT : k ∈ T <;> simp [hS, hT]
theorem mask_difference (S T : Finset Address) (k : Address) :
    maskCoeff (S \ T) k = maskCoeff S k - maskCoeff S k * maskCoeff T k := by
  unfold maskCoeff
  by_cases hS : k ∈ S <;> by_cases hT : k ∈ T <;> simp [hS, hT]
theorem mask_readout (S : Finset Address) : ∑ k ∈ S, maskCoeff S k = (S.card : ℤ) := by
  calc ∑ k ∈ S, maskCoeff S k = ∑ _ ∈ S, (1 : ℤ) :=
        Finset.sum_congr rfl fun k hk => by simp [maskCoeff, hk]
    _ = (S.card : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
theorem mask_idemp (S : Finset Address) (k : Address) :
    maskCoeff S k * maskCoeff S k = maskCoeff S k := by
  unfold maskCoeff; by_cases hS : k ∈ S <;> simp [hS]
theorem mask_distrib (S T U : Finset Address) (k : Address) :
    maskCoeff (S ∩ (T ∪ U)) k =
      maskCoeff S k * maskCoeff T k + maskCoeff S k * maskCoeff U k -
        maskCoeff S k * maskCoeff T k * maskCoeff U k := by rw [mask_inter, mask_union]; ring
theorem mask_disjoint_add {S T : Finset Address} (hd : Disjoint S T) (k : Address) :
    maskCoeff (S ∪ T) k = maskCoeff S k + maskCoeff T k := by
  have hmul : maskCoeff S k * maskCoeff T k = 0 := by
    unfold maskCoeff
    by_cases hS : k ∈ S
    · simp [hS, Finset.disjoint_left.mp hd hS]
    · simp [hS]
  rw [mask_union, hmul, sub_zero]
theorem mask_sdiff_disjoint (S T : Finset Address) (k : Address) :
    maskCoeff (S \ T) k * maskCoeff T k = 0 := by
  unfold maskCoeff
  by_cases hT : k ∈ T <;> simp [hT]
theorem mask_sdiff_add_inter (S T : Finset Address) (k : Address) :
    maskCoeff (S \ T) k + maskCoeff (S ∩ T) k = maskCoeff S k := by rw [mask_difference, mask_inter]; ring

/-- Rank-three triprime flag (`[r = 3]`) and fourth-root rank-linear prime receiver `1 - r + Q + 2 * [r = 3]`. -/
def rankThreeFlag (r : ℕ) : ℤ := if r = 3 then 1 else 0
def linearVoid (r : ℕ) : ℤ := 1 - (r : ℤ) + Q r + 2 * rankThreeFlag r
theorem linearVoid_eq_void : ∀ r : ℕ, r ≤ 3 → linearVoid r = void r
  | 0, _ => by norm_num [linearVoid, Q, rankThreeFlag, void]
  | 1, _ => by norm_num [linearVoid, Q, rankThreeFlag, void]
  | 2, _ => by norm_num [linearVoid, Q, rankThreeFlag, void]
  | 3, _ => by norm_num [linearVoid, Q, rankThreeFlag, void]
  | _ + 4, h => by exfalso; linarith
theorem bilateral_linear (a b : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) :
    linearVoid a * linearVoid b = void a * void b := by rw [linearVoid_eq_void a ha, linearVoid_eq_void b hb]
theorem properFlicker_eq_actualSource {x p : ℕ} (hx : 1 ≤ x) :
    ProperFlicker p x ↔ p ∈ actualProperSources x := by
  rw [mem_actualProperSources_iff hx]
  exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
/-- Cubic source-band identity & exact rank `3` wired to `threeFactorBand_exact` & `actualProperSources_squarefree_triprime_rank`. -/
theorem cubic_source_band_rank (u a b c : ℕ) (hu : 0 < u)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : u ≤ a) (hb : u ≤ b) (hc : u ≤ c) (short : a * b * c < u ^ 4) :
    threeFactorBand (a : ℤ) ((b : ℤ) - a) ((c : ℤ) - a) = ((a * b * c : ℕ) : ℤ) ∧
    (actualProperSources (a * b * c)).card = 3 := by
  refine ⟨?_, actualProperSources_squarefree_triprime_rank hu pa pb pc hab hac hbc ha hb hc short⟩
  rw [threeFactorBand_exact]; simp only [Nat.cast_mul]; ring
/-- Square-face exit past `q^2 * q_0`, native quotient-shear tile lift, and `#165.coupled_cut` wrapper. -/
theorem square_face_exits (q q0 u U : ℕ) (hu : q0 ≤ u) (exit : U < q * q * q0) :
    U < q * q * u := exit.trans_le (Nat.mul_le_mul_left (q * q) hu)
theorem source_tile_lift (n p d : ℕ) :
    n % (p * d) = n % d + d * ((n / d) % p) := (native_wheel_product_lift_shear n p d).2.1
theorem typed_cut {ι α : Type} [DecidableEq ι] [DecidableEq α]
    (I J : Finset ι) (T V : ι → Finset α) (k : ι → ℕ)
    (cover : ∀ i ∈ I, T i ⊆ V i) (cap : ∀ i ∈ I, (T i).card ≤ k i) :
    (I.biUnion T).card ≤ (J.biUnion V).card + ∑ i ∈ I \ J, min (k i) (V i).card :=
  coupled_cut I J T V k cover cap

/-! ## Section 2: Legendre Flicker Reference Specialization -/

/-- Legendre Flicker bivariate species-offset evaluation over any finite carrier `I : Finset ℕ`. -/
def legendreFlickerPolyEval (I : Finset ℕ) (R_z w : ℕ → ℤ) (h_N : ℕ → ℕ) (X T : ℤ) : ℤ :=
  ∑ u ∈ I, R_z u * w u * X ^ u * (1 + (T - 1) * (h_N u : ℤ))
/-- Binary switch form, `T = 0` (`PA`), `T = 1` (rough carrier), `eval(1) - eval(0)` (`T`-coeff), and linear expansion. -/
theorem legendreFlickerPolyEval_switch_form (I : Finset ℕ) (R_z w : ℕ → ℤ)
    (h_N : ℕ → ℕ) (X T : ℤ) (hbin : ∀ u ∈ I, h_N u = 0 ∨ h_N u = 1) :
    legendreFlickerPolyEval I R_z w h_N X T = ∑ u ∈ I, R_z u * w u * X ^ u * T ^ (h_N u) := by
  unfold legendreFlickerPolyEval
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [multiplicative_switch T (h_N u) (hbin u hu)]; ring
theorem legendreFlickerPolyEval_at_zero (I : Finset ℕ) (R_z w : ℕ → ℤ) (h_N : ℕ → ℕ) (X : ℤ) :
    legendreFlickerPolyEval I R_z w h_N X 0 = ∑ u ∈ I, R_z u * w u * X ^ u * (1 - (h_N u : ℤ)) := by
  unfold legendreFlickerPolyEval; exact Finset.sum_congr rfl fun _ _ => by ring
theorem legendreFlickerPolyEval_at_zero_filter (I : Finset ℕ) (R_z w : ℕ → ℤ)
    (h_N : ℕ → ℕ) (X : ℤ) (hbin : ∀ u ∈ I, h_N u = 0 ∨ h_N u = 1) :
    legendreFlickerPolyEval I R_z w h_N X 0 = ∑ u ∈ I.filter (fun u => h_N u = 0), R_z u * w u * X ^ u := by
  rw [legendreFlickerPolyEval_at_zero, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u hu => ?_
  rcases hbin u hu with h0 | h1
  · simp [h0]
  · simp [h1]
theorem legendreFlickerPolyEval_at_one (I : Finset ℕ) (R_z w : ℕ → ℤ) (h_N : ℕ → ℕ) (X : ℤ) :
    legendreFlickerPolyEval I R_z w h_N X 1 = ∑ u ∈ I, R_z u * w u * X ^ u := by
  unfold legendreFlickerPolyEval; exact Finset.sum_congr rfl fun _ _ => by ring
theorem legendreFlickerPolyEval_diff_one_zero (I : Finset ℕ) (R_z w : ℕ → ℤ) (h_N : ℕ → ℕ) (X : ℤ) :
    legendreFlickerPolyEval I R_z w h_N X 1 - legendreFlickerPolyEval I R_z w h_N X 0 =
      ∑ u ∈ I, R_z u * w u * X ^ u * (h_N u : ℤ) := by
  rw [legendreFlickerPolyEval_at_one, legendreFlickerPolyEval_at_zero, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem legendreFlickerPolyEval_diff_filter (I : Finset ℕ) (R_z w : ℕ → ℤ)
    (h_N : ℕ → ℕ) (X : ℤ) (hbin : ∀ u ∈ I, h_N u = 0 ∨ h_N u = 1) :
    legendreFlickerPolyEval I R_z w h_N X 1 - legendreFlickerPolyEval I R_z w h_N X 0 =
      ∑ u ∈ I.filter (fun u => h_N u = 1), R_z u * w u * X ^ u := by
  rw [legendreFlickerPolyEval_diff_one_zero, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u hu => ?_
  rcases hbin u hu with h0 | h1
  · simp [h0]
  · simp [h1]
theorem legendreFlickerPolyEval_linear_in_T (I : Finset ℕ) (R_z w : ℕ → ℤ) (h_N : ℕ → ℕ) (X T : ℤ) :
    legendreFlickerPolyEval I R_z w h_N X T =
      legendreFlickerPolyEval I R_z w h_N X 0 +
        T * (legendreFlickerPolyEval I R_z w h_N X 1 - legendreFlickerPolyEval I R_z w h_N X 0) := by
  rw [legendreFlickerPolyEval_diff_one_zero, legendreFlickerPolyEval_at_zero, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  unfold legendreFlickerPolyEval; exact Finset.sum_congr rfl fun _ _ => by ring
/-- Primary square-cutoff guard: `h_N` is governed strictly by pointwise square-onset `ProperFlicker p x` (`p^2 ≤ x`). -/
theorem composite_iff_exists_properFlicker {x : ℕ} (hx : 2 ≤ x) :
    ¬ x.Prime ↔ ∃ p : ℕ, ProperFlicker p x := by
  constructor
  · intro hcomp
    have hsq : x.minFac * x.minFac ≤ x := by
      have h := Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hx) hcomp; rwa [pow_two] at h
    exact ⟨x.minFac, Nat.minFac_prime (Nat.ne_of_gt (lt_of_lt_of_le (Nat.lt_succ_self 1) hx)),
      Nat.minFac_dvd x, hsq⟩
  · rintro ⟨p, hp, hdvd, hsq⟩ hxp
    rw [(Nat.prime_dvd_prime_iff_eq hp hxp).mp hdvd] at hsq
    exact Nat.not_le_of_gt (calc x = x * 1 := (Nat.mul_one x).symm
      _ < x * x := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (Nat.lt_succ_self 1) hx) hxp.pos) hsq
/-- Secondary restriction guard: on `q_0`-rough `x ≤ U < q_0^3`, proper strikes satisfy `p^2 ≤ x` and are unique. -/
theorem cubic_rough_unique_properFlicker {p q q0 x U : ℕ}
    (hp : ProperFlicker p x) (hq : ProperFlicker q x)
    (clear : HeadRough q0 x) (top : x ≤ U) (hcubic : U < q0 ^ 3) : p * p ≤ x ∧ p = q := by
  refine ⟨hp.2.2, ?_⟩
  rcases lt_trichotomy p q with hlt | heq | hgt
  · exact False.elim (Nat.not_lt_of_ge (calc q0 ^ 3 = q0 * q0 * q0 := by ring
      _ ≤ q * q0 * q0 := Nat.mul_le_mul_right q0 (Nat.mul_le_mul_right q0 (clear q hq.1 hq.2.1))
      _ ≤ x := two_sources_force_cubic_onset hp hq hlt clear
      _ ≤ U := top) hcubic)
  · exact heq
  · exact False.elim (Nat.not_lt_of_ge (calc q0 ^ 3 = q0 * q0 * q0 := by ring
      _ ≤ p * q0 * q0 := Nat.mul_le_mul_right q0 (Nat.mul_le_mul_right q0 (clear p hp.1 hp.2.1))
      _ ≤ x := two_sources_force_cubic_onset hq hp hgt clear
      _ ≤ U := top) hcubic)

/-! ## Section 3: Exact Periodic Exponent Budget Continuation Recurrence (`Φ_p(t)` & `C_{p,k}`) -/

/-- Exact `ℤ`-lifted periodic rough-count recurrence `Φ_{i+1}(t) = Φ_i(t) - Φ_i(⌊t / p_i⌋)` and multi-step telescope. -/
theorem phi_periodic_step_int (Φ : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (i t : ℕ)
    (hrec : Φ (i + 1) t = Φ i t - Φ i (t / p i)) (hmono : Φ i (t / p i) ≤ Φ i t) :
    (Φ (i + 1) t : ℤ) = (Φ i t : ℤ) - (Φ i (t / p i) : ℤ) := by rw [hrec, Nat.cast_sub hmono]
theorem phi_periodic_telescope_int (Φ : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (n t : ℕ)
    (hsteps : ∀ i < n, Φ (i + 1) t = Φ i t - Φ i (t / p i) ∧ Φ i (t / p i) ≤ Φ i t) :
    (Φ n t : ℤ) = (Φ 0 t : ℤ) - ∑ i ∈ Finset.range n, (Φ i (t / p i) : ℤ) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, sub_zero]
  | succ k ih =>
    have hk := hsteps k (Nat.lt_succ_self k)
    rw [phi_periodic_step_int Φ p k t hk.1 hk.2, ih fun i hi => hsteps i (Nat.lt_succ_of_lt hi),
      Finset.sum_range_succ]; ring
/-- Prime-seed corrected exponent-`k` window count `C_{p,k}[a, U]`: exact `k = 1` self-hit removal vs `k ≥ 2` zero correction. -/
def C_pk (Φ_p : ℕ → ℕ) (p k a U : ℕ) : ℤ :=
  (Φ_p (U / p ^ k) : ℤ) - (Φ_p ((a - 1) / p ^ k) : ℤ) - (if k = 1 ∧ a ≤ p ∧ p ≤ U then 1 else 0)
theorem C_pk_k1_self_hit_removed (Φ_p : ℕ → ℕ) (p a U : ℕ) (ha : a ≤ p) (hU : p ≤ U) :
    C_pk Φ_p p 1 a U = (Φ_p (U / p) : ℤ) - (Φ_p ((a - 1) / p) : ℤ) - 1 := by
  unfold C_pk; simp [ha, hU]
theorem C_pk_k1_outside_window (Φ_p : ℕ → ℕ) (p a U : ℕ) (hout : p < a ∨ U < p) :
    C_pk Φ_p p 1 a U = (Φ_p (U / p) : ℤ) - (Φ_p ((a - 1) / p) : ℤ) := by
  unfold C_pk
  have hneg : ¬ (a ≤ p ∧ p ≤ U) := fun h =>
    hout.elim (fun hlt => Nat.not_le_of_gt hlt h.1) (fun hlt => Nat.not_le_of_gt hlt h.2)
  rw [pow_one, ite_eq_right (fun h => False.elim (hneg h.2)), sub_zero]
theorem C_pk_ge_two_zero_correction (Φ_p : ℕ → ℕ) (p k a U : ℕ) (hk : 2 ≤ k) :
    C_pk Φ_p p k a U = (Φ_p (U / p ^ k) : ℤ) - (Φ_p ((a - 1) / p ^ k) : ℤ) := by
  unfold C_pk
  have hne : k ≠ 1 := fun h => by rw [h] at hk; exact Nat.not_succ_le_self 1 hk
  simp [hne]

/-! ## Section 4: `R43-LEAN-01` 3-Zone Ordering, Negative Controls, Receipts & Guardrails -/

/-- Zone 1 (`B_1 = ⌊√⌊U / q_0⌋⌋`), Zone 2 (`B_2 = ⌊U / q_0^2⌋`), and Zone 3 (`B_3 = ⌊√U⌋`) walls & exact inequalities. -/
def zone1Bound (q0 U : ℕ) : ℕ := Nat.sqrt (U / q0)
def zone2Bound (q0 U : ℕ) : ℕ := U / (q0 * q0)
def zone3Bound (U : ℕ) : ℕ := Nat.sqrt U
theorem le_zone1Bound_iff {q q0 U : ℕ} (hq0 : 0 < q0) : q ≤ zone1Bound q0 U ↔ q * q * q0 ≤ U := by
  rw [zone1Bound, Nat.le_sqrt, Nat.le_div_iff_mul_le hq0]
theorem le_zone2Bound_iff {q q0 U : ℕ} (hq0 : 0 < q0) : q ≤ zone2Bound q0 U ↔ q * q0 * q0 ≤ U := by
  rw [zone2Bound, Nat.le_div_iff_mul_le (Nat.mul_pos hq0 hq0), Nat.mul_assoc]
theorem le_zone3Bound_iff (q U : ℕ) : q ≤ zone3Bound U ↔ q * q ≤ U := Nat.le_sqrt
/-- Exact 3-zone weak ordering under `q_0^3 ≤ U < q_0^4`: `q_0 ≤ B_1 ≤ B_2 ≤ B_3`. -/
theorem zone_bounds_weak_order {q0 U : ℕ} (hq0 : 1 ≤ q0) (hlo : q0 ^ 3 ≤ U) (hhi : U < q0 ^ 4) :
    q0 ≤ zone1Bound q0 U ∧ zone1Bound q0 U ≤ zone2Bound q0 U ∧ zone2Bound q0 U ≤ zone3Bound U := by
  have hq0p : 0 < q0 := lt_of_lt_of_le (Nat.succ_pos 0) hq0
  refine ⟨(le_zone1Bound_iff hq0p).mpr (by rw [show q0 * q0 * q0 = q0 ^ 3 by ring]; exact hlo), ?_, ?_⟩
  · refine (Nat.lt_or_ge (zone2Bound q0 U) (zone1Bound q0 U)).elim (fun hlt => False.elim ?_) id
    have h1 := (le_zone1Bound_iff hq0p).mp (Nat.succ_le_of_lt hlt)
    have h2 : U < (zone2Bound q0 U + 1) * (q0 * q0) :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos hq0p hq0p)).mp (Nat.lt_succ_self (zone2Bound q0 U))
    have h3 : ((zone2Bound q0 U + 1) * q0) * (zone2Bound q0 U + 1) < ((zone2Bound q0 U + 1) * q0) * q0 := calc
      ((zone2Bound q0 U + 1) * q0) * (zone2Bound q0 U + 1) = (zone2Bound q0 U + 1) * (zone2Bound q0 U + 1) * q0 := by ring
      _ ≤ U := h1
      _ < (zone2Bound q0 U + 1) * (q0 * q0) := h2
      _ = ((zone2Bound q0 U + 1) * q0) * q0 := by ring
    have hle_q0 : zone2Bound q0 U + 1 ≤ q0 := Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left h3)
    have hmul_le : (zone2Bound q0 U + 1) * (q0 * q0) ≤ q0 ^ 3 := by
      calc (zone2Bound q0 U + 1) * (q0 * q0)
          ≤ q0 * (q0 * q0) := Nat.mul_le_mul_right (q0 * q0) hle_q0
        _ = q0 ^ 3 := by ring
    exact Nat.not_le_of_gt (lt_of_lt_of_le h2 hmul_le) hlo
  · refine (Nat.lt_or_ge (zone3Bound U) (zone2Bound q0 U)).elim (fun hlt => False.elim ?_) id
    have h1 := (le_zone2Bound_iff hq0p).mp (Nat.succ_le_of_lt hlt)
    have h3 : (zone3Bound U + 1) * (q0 * q0) < (zone3Bound U + 1) * (zone3Bound U + 1) := by
      rw [← Nat.mul_assoc]; exact lt_of_le_of_lt h1 (Nat.lt_succ_sqrt U)
    exact Nat.not_lt_of_ge (calc q0 ^ 4 = (q0 * q0) * (q0 * q0) := by ring
      _ ≤ U := (le_zone3Bound_iff (q0 * q0) U).mp (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h3))) hhi
/-- Strict 3-zone separation `q_0 ≤ B_1 < B_2 < B_3` on `(q_0 + 1) * q_0^2 ≤ U < (q_0^2 - 2)^2`. -/
theorem zone_bounds_strict_order {q0 U : ℕ} (hq0 : 2 ≤ q0)
    (hlo : (q0 + 1) * q0 * q0 ≤ U) (hhi : U < (q0 * q0 - 2) ^ 2) :
    q0 ≤ zone1Bound q0 U ∧ zone1Bound q0 U < zone2Bound q0 U ∧ zone2Bound q0 U < zone3Bound U := by
  have hq0p : 0 < q0 := lt_of_lt_of_le (Nat.succ_pos 1) hq0
  have hq3 : q0 ^ 3 ≤ U := calc q0 ^ 3 = q0 * q0 * q0 := by ring
    _ ≤ (q0 + 1) * q0 * q0 := Nat.mul_le_mul_right q0 (Nat.mul_le_mul_right q0 (Nat.le_succ q0))
    _ ≤ U := hlo
  refine ⟨(le_zone1Bound_iff hq0p).mpr (by rw [show q0 * q0 * q0 = q0 ^ 3 by ring]; exact hq3), ?_, ?_⟩
  · have hq1B2 : q0 + 1 ≤ zone2Bound q0 U := (le_zone2Bound_iff hq0p).mpr hlo
    refine (Nat.lt_or_ge (zone1Bound q0 U) (zone2Bound q0 U)).elim id (fun hge => False.elim ?_)
    have h1 := (le_zone1Bound_iff hq0p).mp hge
    have h2 : U < (zone2Bound q0 U + 1) * (q0 * q0) :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos hq0p hq0p)).mp (Nat.lt_succ_self (zone2Bound q0 U))
    have hlt_sq : zone2Bound q0 U * zone2Bound q0 U < (zone2Bound q0 U + 1) * q0 := Nat.lt_of_mul_lt_mul_left (calc
      q0 * (zone2Bound q0 U * zone2Bound q0 U) = zone2Bound q0 U * zone2Bound q0 U * q0 := by ring
      _ ≤ U := h1
      _ < (zone2Bound q0 U + 1) * (q0 * q0) := h2
      _ = q0 * ((zone2Bound q0 U + 1) * q0) := by ring)
    have hlin : (zone2Bound q0 U + 1) * q0 + zone2Bound q0 U + 1 ≤ zone2Bound q0 U * zone2Bound q0 U + zone2Bound q0 U := calc
      (zone2Bound q0 U + 1) * q0 + zone2Bound q0 U + 1 = (zone2Bound q0 U + 1) * (q0 + 1) := by ring
      _ ≤ (zone2Bound q0 U + 1) * zone2Bound q0 U := Nat.mul_le_mul_left _ hq1B2
      _ = zone2Bound q0 U * zone2Bound q0 U + zone2Bound q0 U := by ring
    linarith
  · have hq1 : 1 ≤ q0 := by linarith
    have hB3_ge1 : 1 ≤ zone3Bound U := (le_zone3Bound_iff 1 U).mpr (calc 1 * 1 = 1 * 1 * 1 := by norm_num
      _ ≤ q0 * q0 * q0 := Nat.mul_le_mul (Nat.mul_le_mul hq1 hq1) hq1
      _ = q0 ^ 3 := by ring
      _ ≤ U := hq3)
    have hB3_lt : zone3Bound U < q0 * q0 - 2 :=
      (Nat.lt_or_ge (zone3Bound U) (q0 * q0 - 2)).elim id fun hge => False.elim (Nat.not_lt_of_ge (calc
        (q0 * q0 - 2) ^ 2 = (q0 * q0 - 2) * (q0 * q0 - 2) := by ring
        _ ≤ zone3Bound U * zone3Bound U := Nat.mul_le_mul hge hge
        _ ≤ U := Nat.sqrt_le U) hhi)
    have hqsq2 : 2 ≤ q0 * q0 := le_trans (by norm_num : 2 ≤ 2 * 2) (Nat.mul_le_mul hq0 hq0)
    have hB3_add3 : zone3Bound U + 3 ≤ q0 * q0 := by
      have hsucc := Nat.succ_le_of_lt hB3_lt; have hsub := Nat.sub_add_cancel hqsq2; linarith
    refine (Nat.lt_or_ge (zone2Bound q0 U) (zone3Bound U)).elim id (fun hge => False.elim ?_)
    have h1 : zone3Bound U * (q0 * q0) ≤ U := by rw [← Nat.mul_assoc]; exact (le_zone2Bound_iff hq0p).mp hge
    have h3 : zone3Bound U * (zone3Bound U + 3) ≤ zone3Bound U * (q0 * q0) := Nat.mul_le_mul_left (zone3Bound U) hB3_add3
    have h4 : (zone3Bound U + 1) * (zone3Bound U + 1) ≤ zone3Bound U * (zone3Bound U + 3) := by
      rw [show (zone3Bound U + 1) * (zone3Bound U + 1) = zone3Bound U * zone3Bound U + 2 * zone3Bound U + 1 by ring,
          show zone3Bound U * (zone3Bound U + 3) = zone3Bound U * zone3Bound U + 3 * zone3Bound U by ring]; linarith
    exact Nat.not_lt_of_ge (le_trans h4 (le_trans h3 h1)) (Nat.lt_succ_sqrt U)
/-- Zone-3 collapse past `q_0^4`, `#165.bandPass` 3-zone partition, Zone 2/3 square-face exit, and Zone 3 isolation. -/
theorem zone3_collapses_at_fourth_power {q0 U : ℕ} (hq0 : 1 ≤ q0) (h4 : q0 ^ 4 ≤ U) :
    zone3Bound U ≤ zone2Bound q0 U := by
  have hqsq : q0 * q0 ≤ zone3Bound U :=
    (le_zone3Bound_iff (q0 * q0) U).mpr (by rw [show (q0 * q0) * (q0 * q0) = q0 ^ 4 by ring]; exact h4)
  exact (le_zone2Bound_iff (lt_of_lt_of_le (Nat.succ_pos 0) hq0)).mpr (calc
    zone3Bound U * q0 * q0 = zone3Bound U * (q0 * q0) := by ring
    _ ≤ zone3Bound U * zone3Bound U := Nat.mul_le_mul_left (zone3Bound U) hqsq
    _ ≤ U := Nat.sqrt_le U)
theorem three_zone_bandPass_partition {q q0 U : ℕ}
    (h2 : zone1Bound q0 U ≤ zone2Bound q0 U) (hq_lo : q0 ≤ q) (hq_hi : q ≤ zone3Bound U) :
    bandPass q q0 (zone1Bound q0 U) + bandPass q (zone1Bound q0 U + 1) (zone2Bound q0 U) +
      bandPass q (zone2Bound q0 U + 1) (zone3Bound U) = 1 := by
  rcases Nat.lt_or_ge (zone1Bound q0 U) q with hgt1 | hle1
  · rcases Nat.lt_or_ge (zone2Bound q0 U) q with hgt2 | hle2
    · simp only [bandPass_after hgt1, bandPass_after hgt2, bandPass_inside (Nat.succ_le_of_lt hgt2) hq_hi, zero_add]
    · simp only [bandPass_after hgt1, bandPass_inside (Nat.succ_le_of_lt hgt1) hle2, bandPass_before (Nat.lt_succ_of_le hle2), zero_add, add_zero]
  · simp only [bandPass_inside hq_lo hle1, bandPass_before (Nat.lt_succ_of_le hle1), bandPass_before (Nat.lt_succ_of_le (le_trans hle1 h2)), add_zero]
theorem zone2_and_zone3_square_face_exit {q q0 u U : ℕ} (hq0 : 0 < q0)
    (hgt : zone1Bound q0 U < q) (hu : q0 ≤ u) : U < q * q * u :=
  square_face_exits q q0 u U hu ((Nat.lt_or_ge U (q * q * q0)).elim id
    fun h => False.elim (Nat.not_le_of_gt hgt ((le_zone1Bound_iff hq0).mpr h)))
theorem zone3_source_isolated {p q q0 x U : ℕ} (hq0 : 0 < q0)
    (hp : ProperFlicker p x) (hq : ProperFlicker q x) (hne : p ≠ q)
    (clear : HeadRough q0 x) (top : x ≤ U) (hz3 : zone2Bound q0 U < q) : False :=
  high_source_isolated hq hp hne.symm clear top ((Nat.lt_or_ge U (q * q0 * q0)).elim id
    fun h => False.elim (Nat.not_le_of_gt hz3 ((le_zone2Bound_iff hq0).mpr h)))

/-- Mandatory negative controls (`175` vs `245` cross-zone LPF/GPF; `5005` `r = 4` cubic break), Run 43 + Saito `v28` receipts & guardrails. -/
def Control175Vs245 : Prop :=
  (175 = 5 ^ 2 * 7 ∧ 245 = 5 * 7 ^ 2 ∧ 5 * 5 * 5 ≤ 180 ∧ 180 < 7 * 7 * 5 ∧ 7 * 5 * 5 ≤ 180) ∧
  5 ≤ zone1Bound 5 180 ∧ zone1Bound 5 180 < 7 ∧ 7 ≤ zone2Bound 5 180 ∧
  ProperFlicker 5 175 ∧ ProperFlicker 7 175 ∧ ProperFlicker 5 245 ∧ ProperFlicker 7 245
theorem control_175_vs_245_lpf_and_cross_zone : Control175Vs245 := by
  have hz1_lt : zone1Bound 5 180 < 7 := (Nat.lt_or_ge (zone1Bound 5 180) 7).elim id fun hge => by
    have hle := (le_zone1Bound_iff (by norm_num : 0 < 5)).mp hge; norm_num at hle
  exact ⟨by norm_num, (le_zone1Bound_iff (by norm_num : 0 < 5)).mpr (by norm_num), hz1_lt,
    (le_zone2Bound_iff (by norm_num : 0 < 5)).mpr (by norm_num),
    ⟨by norm_num, ⟨35, by norm_num⟩, by norm_num⟩, ⟨by norm_num, ⟨25, by norm_num⟩, by norm_num⟩,
    ⟨by norm_num, ⟨49, by norm_num⟩, by norm_num⟩, ⟨by norm_num, ⟨35, by norm_num⟩, by norm_num⟩⟩
def Control5005R4Excluded : Prop :=
  (5005 = 5 * 7 * 11 * 13 ∧ 5 ^ 4 = 625 ∧ 5 ^ 4 < 5005) ∧
  A 4 = 3 ∧ A 4 ≠ 0 ∧ linearVoid 4 = -3 ∧ linearVoid 4 ≠ void 4 ∧ bandPass 5005 5 624 = 0 ∧
  ProperFlicker 5 5005 ∧ ProperFlicker 7 5005 ∧ ProperFlicker 11 5005 ∧ ProperFlicker 13 5005
theorem control_5005_r4_excluded : Control5005R4Excluded :=
  ⟨by norm_num, rank_four_negative_control.1, by rw [rank_four_negative_control.1]; norm_num,
   by norm_num [linearVoid, Q, rankThreeFlag], by norm_num [linearVoid, Q, rankThreeFlag, void],
   bandPass_after (by norm_num : 624 < 5005),
   ⟨by norm_num, ⟨1001, by norm_num⟩, by norm_num⟩, ⟨by norm_num, ⟨715, by norm_num⟩, by norm_num⟩,
   ⟨by norm_num, ⟨455, by norm_num⟩, by norm_num⟩, ⟨by norm_num, ⟨385, by norm_num⟩, by norm_num⟩⟩
def R43SaitoV28MatchedReceipts : Prop :=
  (1293 : ℕ) + 4423 + 72231 = 77947 ∧ (7101 : ℕ) + 42346 + 613621 = 663068 ∧
  (37331 : ℕ) + 387101 + 5332820 = 5757252 ∧ (624 : ℕ) < 5 ^ 4 ∧
  (207 : ℤ) - 110 + 9 + 2 * 3 = 112 ∧ (207 : ℤ) - 95 = 112 ∧
  (278 : ℤ) - 134 + 12 = 156 ∧ (116 : ℕ) + 3 * 6 = 134 ∧ (116 : ℕ) + 6 = 122 ∧
  (2152 : ℤ) - 1143 + 102 = 1111 ∧ (990 : ℕ) + 3 * 51 = 1143 ∧ (990 : ℕ) + 51 = 1041
theorem r43_saito_v28_matched_receipts_holds : R43SaitoV28MatchedReceipts := by
  unfold R43SaitoV28MatchedReceipts; norm_num
/-- Certified `R43-GUARD-W1-01..02` & `R43-GUARD-WSET-01..04` receipts. -/
def R43GuardW1CoreAndBandPass : Prop :=
  (4 ∣ (24 : ℕ) ∧ 6 ∣ (24 : ℕ) ∧ 4 ∣ (60 : ℕ) ∧ 30 ∣ (60 : ℕ) ∧ 4 ∣ (720 : ℕ) ∧ 30 ∣ (720 : ℕ)) ∧
  ((1897 : ℕ) + 2253 + 13 + 166 + 28 + 2 + 3 + 6 = 4368 ∧
    (4 : ℤ) - 1 = 3 ∧ (6 : ℤ) - 2 = 4 ∧ (12 : ℤ) - 3 = 9 ∧ (29 : ℤ) - 12 = 17 ∧
    (491 : ℕ) + 2242 + 5459 = 2 * 4096 ∧ (15805 : ℕ) < 62406 ∧ (62406 : ℕ) < 1000000 ∧
    5 * 7 * 11 * 13 = (5005 : ℕ) ∧ 5 * 7 * 11 * 17 = (6545 : ℕ) ∧ 5 * 7 * 11 * 19 = (7315 : ℕ) ∧
    5 * 7 * 13 * 17 = (7735 : ℕ) ∧ 5 * 7 * 13 * 19 = (8645 : ℕ) ∧ 5 * 7 * 11 * 23 = (8855 : ℕ))
def R43GuardWSetAuditAndLift : Prop :=
  (24925 : ℕ) + 34118 + 28706 + 26057 = 113806 ∧
  73 * 1531 = (111763 : ℕ) ∧ 53 * 5471 = (289963 : ℕ) ∧ 5 * 11 * 11941 = (656755 : ℕ) ∧
  (5 : ℕ) + 4 + 6 = 15 ∧ (0 : ℕ) < 298 ∧ (4 : ℕ) + 1 = 5 ∧
  3889 * 2797273 = (10878594697 : ℕ) ∧ (10878594680 : ℕ) ≤ 10878594697 ∧
  (10878594697 : ℕ) ≤ 10878594712 ∧ (15811 : ℕ) ^ 2 ≤ 250000000 ∧ (250000000 : ℕ) < 15812 ^ 2 ∧
  (15001 : ℕ) < 15811 ∧ (368 : ℕ) + 1167 + 230 + 638 + 29 + 15 + 8 + 22 + 26 + 6 + 4 + 2 + 4 + 1 = 2520 ∧
  (10 ^ 6 + 1 : ℕ) ^ 2 < 4003 ^ 4 ∧ (10 ^ 12 + 1 : ℕ) ^ 2 < 4000003 ^ 4 ∧
  (10 ^ 24 + 1 : ℕ) ^ 2 < (4 * 10 ^ 12 + 3) ^ 4 ∧ (7 : ℕ) + 2 + 2 + 3 + 4 + 4 = 22
theorem r43_w1_and_wset_guardrails_holds : R43GuardW1CoreAndBandPass ∧ R43GuardWSetAuditAndLift :=
  ⟨⟨⟨⟨6, by norm_num⟩, ⟨4, by norm_num⟩, ⟨15, by norm_num⟩, ⟨2, by norm_num⟩,
     ⟨180, by norm_num⟩, ⟨24, by norm_num⟩⟩, by norm_num⟩,
   by unfold R43GuardWSetAuditAndLift; norm_num⟩

/-! ## Section 5: Top-Level Pure-Discrete `40-M1a` Master Bundle (for `40-M3`) -/

/-- Master pure-discrete `40-M1a` bundle unifying Sections 1–4 for `40-M3`. -/
def FAPAPositionalHadamardBundle : Prop :=
  (∀ S T : Finset Address, ∀ k : Address,
    maskCoeff (S ∩ T) k = maskCoeff S k * maskCoeff T k ∧
    maskCoeff (S ∪ T) k = maskCoeff S k + maskCoeff T k - maskCoeff S k * maskCoeff T k ∧
    maskCoeff (S \ T) k = maskCoeff S k - maskCoeff S k * maskCoeff T k ∧
    maskCoeff S k * maskCoeff S k = maskCoeff S k ∧ maskCoeff (S \ T) k * maskCoeff T k = 0) ∧
  (∀ S T U : Finset Address, ∀ k : Address, maskCoeff (S ∩ (T ∪ U)) k =
    maskCoeff S k * maskCoeff T k + maskCoeff S k * maskCoeff U k - maskCoeff S k * maskCoeff T k * maskCoeff U k) ∧
  (∀ S T : Finset Address, Disjoint S T → ∀ k : Address, maskCoeff (S ∪ T) k = maskCoeff S k + maskCoeff T k) ∧
  (∀ S : Finset Address, ∑ k ∈ S, maskCoeff S k = (S.card : ℤ)) ∧
  (∀ r : ℕ, r ≤ 3 → linearVoid r = void r) ∧
  (∀ a b : ℕ, a ≤ 3 → b ≤ 3 → linearVoid a * linearVoid b = void a * void b) ∧
  (∀ x p : ℕ, 1 ≤ x → (ProperFlicker p x ↔ p ∈ actualProperSources x)) ∧
  (∀ u a b c : ℕ, 0 < u → a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c →
    u ≤ a → u ≤ b → u ≤ c → a * b * c < u ^ 4 →
    threeFactorBand (a : ℤ) ((b : ℤ) - a) ((c : ℤ) - a) = ((a * b * c : ℕ) : ℤ) ∧
      (actualProperSources (a * b * c)).card = 3) ∧
  (∀ q q0 u U : ℕ, q0 ≤ u → U < q * q * q0 → U < q * q * u) ∧
  (∀ n p d : ℕ, n % (p * d) = n % d + d * ((n / d) % p)) ∧
  (∀ (I : Finset ℕ) (R_z w : ℕ → ℤ) (h_N : ℕ → ℕ) (X T : ℤ),
    legendreFlickerPolyEval I R_z w h_N X 0 = ∑ u ∈ I, R_z u * w u * X ^ u * (1 - (h_N u : ℤ)) ∧
    legendreFlickerPolyEval I R_z w h_N X 1 = ∑ u ∈ I, R_z u * w u * X ^ u ∧
    legendreFlickerPolyEval I R_z w h_N X 1 - legendreFlickerPolyEval I R_z w h_N X 0 =
      ∑ u ∈ I, R_z u * w u * X ^ u * (h_N u : ℤ) ∧
    legendreFlickerPolyEval I R_z w h_N X T = legendreFlickerPolyEval I R_z w h_N X 0 +
      T * (legendreFlickerPolyEval I R_z w h_N X 1 - legendreFlickerPolyEval I R_z w h_N X 0)) ∧
  (∀ x : ℕ, 2 ≤ x → (¬ x.Prime ↔ ∃ p : ℕ, ProperFlicker p x)) ∧
  (∀ (Φ : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (i t : ℕ), Φ (i + 1) t = Φ i t - Φ i (t / p i) →
    Φ i (t / p i) ≤ Φ i t → (Φ (i + 1) t : ℤ) = (Φ i t : ℤ) - (Φ i (t / p i) : ℤ)) ∧
  (∀ (Φ_p : ℕ → ℕ) (p a U : ℕ), a ≤ p → p ≤ U →
    C_pk Φ_p p 1 a U = (Φ_p (U / p) : ℤ) - (Φ_p ((a - 1) / p) : ℤ) - 1) ∧
  (∀ (Φ_p : ℕ → ℕ) (p k a U : ℕ), 2 ≤ k →
    C_pk Φ_p p k a U = (Φ_p (U / p ^ k) : ℤ) - (Φ_p ((a - 1) / p ^ k) : ℤ)) ∧
  (∀ q0 U : ℕ, 1 ≤ q0 → q0 ^ 3 ≤ U → U < q0 ^ 4 →
    q0 ≤ zone1Bound q0 U ∧ zone1Bound q0 U ≤ zone2Bound q0 U ∧ zone2Bound q0 U ≤ zone3Bound U) ∧
  (∀ q0 U : ℕ, 2 ≤ q0 → (q0 + 1) * q0 * q0 ≤ U → U < (q0 * q0 - 2) ^ 2 →
    q0 ≤ zone1Bound q0 U ∧ zone1Bound q0 U < zone2Bound q0 U ∧ zone2Bound q0 U < zone3Bound U) ∧
  Control175Vs245 ∧ Control5005R4Excluded ∧ R43SaitoV28MatchedReceipts ∧
  R43GuardW1CoreAndBandPass ∧ R43GuardWSetAuditAndLift
theorem fapaPositionalHadamardBundle_holds : FAPAPositionalHadamardBundle :=
  ⟨fun S T k => ⟨mask_inter S T k, mask_union S T k, mask_difference S T k, mask_idemp S k,
      mask_sdiff_disjoint S T k⟩,
   mask_distrib, fun _ _ hd k => mask_disjoint_add hd k, mask_readout,
   linearVoid_eq_void, bilateral_linear, fun _ _ hx => properFlicker_eq_actualSource hx,
   cubic_source_band_rank, square_face_exits, source_tile_lift,
   fun I R_z w h_N X T =>
     ⟨legendreFlickerPolyEval_at_zero I R_z w h_N X, legendreFlickerPolyEval_at_one I R_z w h_N X,
      legendreFlickerPolyEval_diff_one_zero I R_z w h_N X,
      legendreFlickerPolyEval_linear_in_T I R_z w h_N X T⟩,
   fun _ hx => composite_iff_exists_properFlicker hx, phi_periodic_step_int,
   C_pk_k1_self_hit_removed, C_pk_ge_two_zero_correction,
   fun _ _ hq0 hlo hhi => zone_bounds_weak_order hq0 hlo hhi,
   fun _ _ hq0 hlo hhi => zone_bounds_strict_order hq0 hlo hhi,
   control_175_vs_245_lpf_and_cross_zone, control_5005_r4_excluded,
   r43_saito_v28_matched_receipts_holds,
   r43_w1_and_wset_guardrails_holds.1, r43_w1_and_wset_guardrails_holds.2⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FAPAPositionalHadamardAndRankLinearBridge
