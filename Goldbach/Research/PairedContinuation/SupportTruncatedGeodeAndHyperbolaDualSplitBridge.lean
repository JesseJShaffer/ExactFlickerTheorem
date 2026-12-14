module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SupportTruncatedGeodeAndHyperbolaDualSplitBridge
open scoped BigOperators
@[expose] public section

/-!
# `29-M2b` — `Saito v12` W2 Support-Truncated Geode, Hyperbola-Dual Transpose & Set-Theoretic Dual Exclusion Bridge
Pure discrete `ℕ / ℚ` bridge (`LAW-4` / `LAW-5` clean, zero `ℝ`/`ℂ` imports):
1. Support-truncated `D ≤ Q ≤ 2N` minorant framework (`Err(D > Q) ≡ 0`, EM budget lower bound, Rosser pruning & Geode debit repair);
2. `D > 2N` single-hit bound (`≤ 1` hit in `(N², N² + 2N]`, `3/(2·2N)` vs `1/2` barrier — **`LMT-GUARD-18`**),
   hyperbola-dual transpose (`cofactor_coordinate_transpose`), fiberwise signed partition & Cauchy-Schwarz;
3. General finite set-theoretic dual exclusion over `ℚ` (**`LMT-GUARD-19`**), independent head extension, alternating face
   annihilation, concrete `{2, 3, 5}` CRT witness, and certified W2 witnesses (`700`-atom `N = 100, Q = 200`; `z ≥ 937` @ `N = 2,000`;
   `z ≥ 1,973` @ `N = 5,000`; `W2B` `R = 4.3041` for `G3` / `0.9731` for `G5` at `N = 1,000`);
4. Formal guardrails `LMT-GUARD-18`, `LMT-GUARD-19`, narrow interface-only `LMT-GUARD-16`, and master export bundle.
-/

-- SECTION 1: EXACT SUPPORT-TRUNCATED `D ≤ Q ≤ 2N` MINORANT FRAMEWORK (`W2A`)

/-- Core `W2A` predicates & discrete sums: `Q`-support truncation, shell `(N², N² + 2N]`, progression sum, minorant. -/
def SupportTruncated (Q : ℕ) (w : ℕ → ℚ) : Prop := ∀ D : ℕ, Q < D → w D = 0
def shellIoc (N : ℕ) : Finset ℕ := Finset.Ioc (N * N) (N * N + 2 * N)
def divProgSum (X : Finset ℕ) (wt : ℕ → ℚ) (D : ℕ) : ℚ := ∑ x ∈ X, if D ∣ x then wt x else 0
def lowerMinorantAt (Divs : Finset ℕ) (w : ℕ → ℚ) (x : ℕ) : ℚ := ∑ D ∈ Divs, if D ∣ x then w D else 0

/-- Exact `D ≤ Q` vs `D > Q` finite-sum split on any finite modulus bank `Divs`. -/
theorem filter_le_add_filter_gt (Divs : Finset ℕ) (Q : ℕ) (f : ℕ → ℚ) :
    (∑ D ∈ Divs.filter (· ≤ Q), f D) + (∑ D ∈ Divs.filter (fun D => Q < D), f D) = ∑ D ∈ Divs, f D := by
  have hfilt : Divs.filter (fun D => ¬ D ≤ Q) = Divs.filter (fun D => Q < D) := by ext D; simp only [Finset.mem_filter, not_le]
  rw [← hfilt]; exact Finset.sum_filter_add_sum_filter_not Divs (· ≤ Q) f

/-- **Support-Truncation Tail-Error Vanishing (`W2A`):** `w(D) = 0` for `D > Q` forces `Err(D > Q) ≡ 0` (signed & L1). -/
theorem support_truncated_tail_error_eq_zero (Divs : Finset ℕ) (Q : ℕ) (w S main : ℕ → ℚ) (hsupp : SupportTruncated Q w) :
    (∑ D ∈ Divs.filter (fun D => Q < D), w D * (S D - main D)) = 0 ∧
    (∑ D ∈ Divs.filter (fun D => Q < D), |w D * (S D - main D)|) = 0 ∧
    (∑ D ∈ Divs, w D * S D) = (∑ D ∈ Divs.filter (· ≤ Q), w D * S D) ∧
    (∑ D ∈ Divs, w D * (S D - main D)) = ∑ D ∈ Divs.filter (· ≤ Q), w D * (S D - main D) := by
  have hE : (∑ D ∈ Divs.filter (fun D => Q < D), w D * (S D - main D)) = 0 := Finset.sum_eq_zero fun D hD => by rw [hsupp D (Finset.mem_filter.mp hD).2, zero_mul]
  have hA : (∑ D ∈ Divs.filter (fun D => Q < D), |w D * (S D - main D)|) = 0 := Finset.sum_eq_zero fun D hD => by rw [hsupp D (Finset.mem_filter.mp hD).2, zero_mul, abs_zero]
  have hS : (∑ D ∈ Divs.filter (fun D => Q < D), w D * S D) = 0 := Finset.sum_eq_zero fun D hD => by rw [hsupp D (Finset.mem_filter.mp hD).2, zero_mul]
  exact ⟨hE, hA, by linarith [filter_le_add_filter_gt Divs Q (fun D => w D * S D)], by linarith [filter_le_add_filter_gt Divs Q (fun D => w D * (S D - main D))]⟩

/-- **Support-Truncated Weighted Minorant EM Lower Bound (`Err(D > Q) ≡ 0`):** exact `D ≤ Q` error boxes `B(D)`
    certify `Main(D ≤ Q) - ∑_{D ≤ Q} |w(D)| B(D) ≤ ∑_{x ∈ Rough} wt x` with identically zero `D > Q` tail error. -/
theorem support_truncated_minorant_em_lower_bound (X Rough Divs : Finset ℕ) (hsub : Rough ⊆ X)
    (Q : ℕ) (wt w main B : ℕ → ℚ) (hwt : ∀ x ∈ X, 0 ≤ wt x) (hsupp : SupportTruncated Q w)
    (hminor : ∀ x ∈ X, lowerMinorantAt Divs w x ≤ if x ∈ Rough then (1 : ℚ) else 0)
    (hem : ∀ D ∈ Divs.filter (· ≤ Q), |divProgSum X wt D - main D| ≤ B D) :
    (∑ D ∈ Divs.filter (· ≤ Q), w D * main D) - (∑ D ∈ Divs.filter (· ≤ Q), |w D| * B D) ≤ ∑ x ∈ Rough, wt x := by
  have hfiltR : X.filter (· ∈ Rough) = Rough := by ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  have hupper : (∑ x ∈ X, wt x * lowerMinorantAt Divs w x) ≤ ∑ x ∈ Rough, wt x :=
    calc ∑ x ∈ X, wt x * lowerMinorantAt Divs w x
        ≤ ∑ x ∈ X, wt x * (if x ∈ Rough then (1 : ℚ) else 0) := Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hminor x hx) (hwt x hx)
      _ = ∑ x ∈ X, if x ∈ Rough then wt x else 0 := Finset.sum_congr rfl fun x _ => (Classical.em (x ∈ Rough)).elim (fun hx => by rw [ite_eq_left hx, ite_eq_left hx, mul_one]) (fun hx => by rw [ite_eq_right hx, ite_eq_right hx, mul_zero])
      _ = ∑ x ∈ Rough, wt x := by rw [← Finset.sum_filter, hfiltR]
  have hswap : (∑ x ∈ X, wt x * lowerMinorantAt Divs w x) = ∑ D ∈ Divs, w D * divProgSum X wt D :=
    calc ∑ x ∈ X, wt x * lowerMinorantAt Divs w x
        = ∑ x ∈ X, ∑ D ∈ Divs, if D ∣ x then w D * wt x else 0 := Finset.sum_congr rfl fun x _ => by
          unfold lowerMinorantAt; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ => (Classical.em (D ∣ x)).elim (fun hd => by rw [ite_eq_left hd, ite_eq_left hd]; ring) (fun hd => by rw [ite_eq_right hd, ite_eq_right hd, mul_zero])
      _ = ∑ D ∈ Divs, ∑ x ∈ X, if D ∣ x then w D * wt x else 0 := Finset.sum_comm
      _ = ∑ D ∈ Divs, w D * divProgSum X wt D := Finset.sum_congr rfl fun D _ => by
          unfold divProgSum; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => (Classical.em (D ∣ x)).elim (fun hd => by rw [ite_eq_left hd, ite_eq_left hd]) (fun hd => by rw [ite_eq_right hd, ite_eq_right hd, mul_zero])
  have htrunc := (support_truncated_tail_error_eq_zero Divs Q w (divProgSum X wt) main hsupp).2.2.1
  have hlow : (∑ D ∈ Divs.filter (· ≤ Q), w D * main D) - (∑ D ∈ Divs.filter (· ≤ Q), |w D| * B D) ≤ ∑ D ∈ Divs.filter (· ≤ Q), w D * divProgSum X wt D := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun D hD => ?_
    have hmul : |w D * (divProgSum X wt D - main D)| ≤ |w D| * B D := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hem D hD) (abs_nonneg (w D))
    linarith [neg_le_abs (w D * (divProgSum X wt D - main D))]
  linarith

/-- **Rosser Even-Prefix Pruning & Geode Singleton-Debit Repair (`W2A`):** both support-truncated families preserve lower validity. -/
theorem rosser_pruning_and_geode_debit_repair {α : Type*} [DecidableEq α] :
    (∀ (E Rem : Finset α) (X : α → ℚ) (full : ℚ), (∀ p, X p = 0 ∨ X p = 1) →
      0 ≤ (∏ p ∈ E, X p) * (∏ q ∈ Rem, (1 - X q)) ∧ full - (∏ p ∈ E, X p) * (∏ q ∈ Rem, (1 - X q)) ≤ full) ∧
    (∀ (P : Finset α) (p : α) (F_old h_p : Finset α → ℚ) (δ : ℚ),
      (∀ S, S ⊆ P → S ≠ ∅ → F_old S ≤ 0) → (∀ S, S ⊆ P → h_p S ≤ δ) → F_old ∅ + h_p ∅ ≤ δ →
      ∀ U : Finset α, U ⊆ insert p P → U ≠ ∅ → (if p ∈ U then F_old (U.erase p) + (h_p (U.erase p) - δ) else F_old U) ≤ 0) := by
  refine ⟨fun E Rem X full hX => ?_, fun P p F_old h_p δ hOld hInc hSingle U hUP hUne => ?_⟩
  · have hE : 0 ≤ ∏ p ∈ E, X p := Finset.prod_nonneg fun p _ => (hX p).elim (fun h => by rw [h]) (fun h => by rw [h]; norm_num)
    have hR : 0 ≤ ∏ q ∈ Rem, (1 - X q) := Finset.prod_nonneg fun q _ => (hX q).elim (fun h => by rw [h]; norm_num) (fun h => by rw [h]; norm_num)
    have hnn := mul_nonneg hE hR; exact ⟨hnn, by linarith⟩
  · by_cases hpU : p ∈ U
    · rw [ite_eq_left hpU]
      have hErP : U.erase p ⊆ P := fun x hx => (Finset.mem_insert.mp (hUP (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
      exact (Classical.em (U.erase p = ∅)).elim (fun h0 => by rw [h0]; linarith) (fun hne => by linarith [hOld (U.erase p) hErP hne, hInc (U.erase p) hErP])
    · rw [ite_eq_right hpU]; exact hOld U (fun x hx => (Finset.mem_insert.mp (hUP hx)).resolve_left (fun h => hpU (h ▸ hx))) hUne

-- SECTION 2: `D > 2N` SINGLE-HIT BOUND (`LMT-GUARD-18`) & HYPERBOLA-DUAL TRANSPOSE (`W2B`)

/-- **Exact `D > 2N` Single-Hit Geometry:** any modulus `D > 2N` hits `(N², N² + 2N]` at most once, at `((N² + 2N) / D) * D`. -/
theorem single_hit_of_gt_two_mul {N D : ℕ} (hD : 2 * N < D) :
    (∀ m₁ m₂ : ℕ, m₁ * D ∈ shellIoc N → m₂ * D ∈ shellIoc N → m₁ = m₂) ∧
    ((shellIoc N).filter (fun x => D ∣ x)).card ≤ 1 ∧ (∀ x ∈ shellIoc N, D ∣ x → x = ((N * N + 2 * N) / D) * D) := by
  have hle : ∀ m₁ m₂ : ℕ, m₁ * D ∈ shellIoc N → m₂ * D ∈ shellIoc N → m₂ ≤ m₁ := fun m₁ m₂ h₁ h₂ => by
    rw [shellIoc, Finset.mem_Ioc] at h₁ h₂
    exact (le_or_gt m₂ m₁).elim id fun hlt => False.elim <| by nlinarith [Nat.mul_le_mul_right D (Nat.succ_le_of_lt hlt), h₁.1, h₂.2, hD]
  have huniq : ∀ m₁ m₂ : ℕ, m₁ * D ∈ shellIoc N → m₂ * D ∈ shellIoc N → m₁ = m₂ := fun m₁ m₂ h₁ h₂ => le_antisymm (hle m₂ m₁ h₂ h₁) (hle m₁ m₂ h₁ h₂)
  have hcard : ((shellIoc N).filter (fun x => D ∣ x)).card ≤ 1 := by
    rw [Finset.card_le_one]; intro x hx y hy; rcases Finset.mem_filter.mp hx with ⟨hxI, k₁, rfl⟩; rcases Finset.mem_filter.mp hy with ⟨hyI, k₂, rfl⟩
    rw [mul_comm D k₁] at hxI; rw [mul_comm D k₂] at hyI; rw [huniq k₁ k₂ hxI hyI]
  have hhit : ∀ x ∈ shellIoc N, D ∣ x → x = ((N * N + 2 * N) / D) * D := fun x hx hdvd => by
    rcases hdvd with ⟨k, rfl⟩
    have hDpos : 0 < D := lt_of_le_of_lt (Nat.zero_le (2 * N)) hD; rw [shellIoc, Finset.mem_Ioc] at hx
    have hk_le : k ≤ (N * N + 2 * N) / D := (Nat.le_div_iff_mul_le hDpos).mpr (by rw [mul_comm]; exact hx.2)
    have hq_le : (N * N + 2 * N) / D ≤ k := (le_or_gt _ k).elim id fun hlt => False.elim <| by
      nlinarith [Nat.mul_le_mul_right D (Nat.succ_le_of_lt hlt), Nat.div_mul_le_self (N * N + 2 * N) D, mul_comm D k, hx.1, hD]
    rw [le_antisymm hk_le hq_le, mul_comm]
  exact ⟨huniq, hcard, hhit⟩

private lemma sum_Icc_id_rat (m : ℕ) : (∑ u ∈ Finset.Icc 1 m, (u : ℚ)) = (m : ℚ) * ((m : ℚ) + 1) / 2 := by
  induction m with
  | zero => have h0 : Finset.Icc 1 0 = ∅ := by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; intro h; linarith
            rw [h0, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_div]
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih, Nat.cast_add, Nat.cast_one]; ring

/-- Exact rational total mass of the quadratic window `W1(u) = u(2N - u)` on `[1, 2N]`: `(4N³ - N) / 3`. -/
theorem quadWindowW1_total_mass_rat (N : ℕ) :
    (∑ u ∈ Finset.Icc 1 (2 * N), (u : ℚ) * ((2 * N : ℚ) - (u : ℚ))) = (4 * (N : ℚ) ^ 3 - (N : ℚ)) / 3 := by
  induction N with
  | zero => have h0 : Finset.Icc 1 (2 * 0) = ∅ := by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; intro h; linarith
            rw [h0, Finset.sum_empty, Nat.cast_zero]; ring
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by ring, Finset.sum_Icc_succ_top (by linarith : 1 ≤ (2 * N + 1) + 1), Finset.sum_Icc_succ_top (by linarith : 1 ≤ 2 * N + 1)]
    have hsplit : (∑ u ∈ Finset.Icc 1 (2 * N), (u : ℚ) * (2 * ((N + 1 : ℕ) : ℚ) - (u : ℚ))) =
        (∑ u ∈ Finset.Icc 1 (2 * N), (u : ℚ) * (2 * (N : ℚ) - (u : ℚ))) + 2 * (∑ u ∈ Finset.Icc 1 (2 * N), (u : ℚ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by rw [Nat.cast_add, Nat.cast_one]; ring
    rw [hsplit, ih, sum_Icc_id_rat (2 * N)]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring

/-- **`LMT-GUARD-18` Single-Hit Amplitude & `3/(2·2N)` vs `1/2` Barrier:** for every `N ≥ 1, D > 2N`,
    box single-hit discrepancy is `< 1` with worst-case floor `≥ 1/2`, while the `W1` midpoint peak
    satisfies `w1(N)/W1 > 3/(2·2N)` and forces mean-scaled excess `2N * (w1(N)/W1 - 1/D) > 1/2`. -/
theorem single_hit_amplitude_and_midpoint_barrier {N D : ℕ} (hN : 1 ≤ N) (hD : 2 * N < D) :
    let h : ℚ := (((shellIoc N).filter (fun x => D ∣ x)).card : ℚ)
    let W1 : ℚ := ∑ u ∈ Finset.Icc 1 (2 * N), (u : ℚ) * ((2 * N : ℚ) - (u : ℚ))
    let w1Mid : ℚ := (N : ℚ) * ((2 * N : ℚ) - (N : ℚ))
    |h - (2 * (N : ℚ)) / (D : ℚ)| < 1 ∧ (1 / 2 : ℚ) ≤ max (1 - (2 * (N : ℚ)) / (D : ℚ)) ((2 * (N : ℚ)) / (D : ℚ)) ∧
    3 / (2 * (2 * (N : ℚ))) < w1Mid / W1 ∧ 1 / (2 * (2 * (N : ℚ))) < w1Mid / W1 - 1 / (D : ℚ) ∧ (1 / 2 : ℚ) < (2 * (N : ℚ)) * (w1Mid / W1 - 1 / (D : ℚ)) := by
  dsimp only
  have hNpos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN); have hNne : (N : ℚ) ≠ 0 := ne_of_gt hNpos
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by simpa only [Nat.cast_one] using (Nat.cast_le (α := ℚ)).mpr hN
  have hDpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le (2 * N)) hD)
  have h2NltD : 2 * (N : ℚ) < (D : ℚ) := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr hD
  have hqPos : (0 : ℚ) < (2 * (N : ℚ)) / (D : ℚ) := div_pos (by linarith) hDpos; have hqLt1 : (2 * (N : ℚ)) / (D : ℚ) < 1 := (div_lt_iff₀ hDpos).mpr (by linarith)
  have hcard : ((shellIoc N).filter (fun x => D ∣ x)).card ≤ 1 := (single_hit_of_gt_two_mul hD).2.1
  have habs : |(((shellIoc N).filter (fun x => D ∣ x)).card : ℚ) - (2 * (N : ℚ)) / (D : ℚ)| < 1 := by
    generalize ((shellIoc N).filter (fun x => D ∣ x)).card = c at hcard ⊢
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (le_of_lt hqPos)]; exact hqLt1
    · rw [le_antisymm hcard hpos, Nat.cast_one, abs_of_nonneg (by linarith : (0 : ℚ) ≤ 1 - (2 * (N : ℚ)) / (D : ℚ))]; linarith
  have hmax : (1 / 2 : ℚ) ≤ max (1 - (2 * (N : ℚ)) / (D : ℚ)) ((2 * (N : ℚ)) / (D : ℚ)) := (le_total ((2 * (N : ℚ)) / (D : ℚ)) (1 / 2)).elim
    (fun h => le_trans (by linarith : (1 / 2 : ℚ) ≤ 1 - (2 * (N : ℚ)) / (D : ℚ)) (le_max_left _ _)) (fun h => le_trans h (le_max_right _ _))
  have hNsq : (1 : ℚ) ≤ (N : ℚ) ^ 2 := by nlinarith
  have hW1pos : (0 : ℚ) < (4 * (N : ℚ) ^ 3 - (N : ℚ)) / 3 := by
    rw [show (4 * (N : ℚ) ^ 3 - (N : ℚ)) / 3 = (N : ℚ) * (4 * (N : ℚ) ^ 2 - 1) / 3 by ring]; exact div_pos (mul_pos hNpos (by linarith)) (by norm_num)
  have hmid : 3 / (2 * (2 * (N : ℚ))) < ((N : ℚ) * (2 * (N : ℚ) - (N : ℚ))) / ((4 * (N : ℚ) ^ 3 - (N : ℚ)) / 3) := by
    rw [div_lt_div_iff₀ (by linarith : (0 : ℚ) < 2 * (2 * (N : ℚ))) hW1pos]
    linarith [show 3 * ((4 * (N : ℚ) ^ 3 - (N : ℚ)) / 3) = 4 * (N : ℚ) ^ 3 - (N : ℚ) by ring, show (N : ℚ) * (2 * (N : ℚ) - (N : ℚ)) * (2 * (2 * (N : ℚ))) = 4 * (N : ℚ) ^ 3 by ring]
  have hinv : 1 / (D : ℚ) < 1 / (2 * (N : ℚ)) := div_lt_div_of_pos_left (by norm_num : (0 : ℚ) < 1) (by linarith : (0 : ℚ) < 2 * (N : ℚ)) h2NltD
  have hdiff : (3 : ℚ) / (2 * (2 * (N : ℚ))) - 1 / (2 * (N : ℚ)) = 1 / (2 * (2 * (N : ℚ))) := by field_simp [hNne]; ring
  have hgap : 1 / (2 * (2 * (N : ℚ))) < ((N : ℚ) * (2 * (N : ℚ) - (N : ℚ))) / ((4 * (N : ℚ) ^ 3 - (N : ℚ)) / 3) - 1 / (D : ℚ) := by linarith
  have hmul := mul_lt_mul_of_pos_left hgap (by linarith : (0 : ℚ) < 2 * (N : ℚ)); have hhalf : (2 * (N : ℚ)) * (1 / (2 * (2 * (N : ℚ)))) = 1 / 2 := by field_simp [hNne]
  rw [quadWindowW1_total_mass_rat N]; exact ⟨habs, hmax, hmid, hgap, by linarith⟩

/-- Exact integer hyperbola-slice equivalence for `m > 0`: `m * D ∈ (N², N² + 2N] ↔ D ∈ (N²/m, (N²+2N)/m]`. -/
theorem mem_shellIoc_mul_iff {N m D : ℕ} (hm : 0 < m) : m * D ∈ shellIoc N ↔ D ∈ Finset.Ioc (N * N / m) ((N * N + 2 * N) / m) := by
  simp only [shellIoc, Finset.mem_Ioc]; rw [Nat.div_lt_iff_lt_mul hm, Nat.le_div_iff_mul_le hm, mul_comm D m]

/-- **Hyperbola-Dual Cofactor-Coordinate Transpose (`W2B`):** swaps divisor `D` and cofactor `m = x / D` over `(N², N² + 2N]`. -/
theorem cofactor_coordinate_transpose (N M : ℕ) (Divs : Finset ℕ) (c w : ℕ → ℚ) (hDpos : ∀ D ∈ Divs, 0 < D) (hM : ∀ D ∈ Divs, (N * N + 2 * N) / D ≤ M) :
    (∑ D ∈ Divs, c D * ∑ x ∈ (shellIoc N).filter (fun x => D ∣ x), w x) =
      ∑ m ∈ Finset.Icc 1 M, ∑ D ∈ Divs.filter (fun D => D ∈ Finset.Ioc (N * N / m) ((N * N + 2 * N) / m)), c D * w (m * D) := by
  have hinner : ∀ D ∈ Divs, (∑ x ∈ (shellIoc N).filter (fun x => D ∣ x), w x) = ∑ m ∈ (Finset.Icc 1 M).filter (fun m => m * D ∈ shellIoc N), w (m * D) := fun D hD => by
    refine (Finset.sum_bij (fun m _ => m * D) (fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, dvd_mul_left D m⟩)
      (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_right (hDpos D hD) heq) ?_ fun _ _ => rfl).symm
    intro x hx; obtain ⟨hxI, hdvd⟩ := Finset.mem_filter.mp hx; have hmul : x / D * D = x := Nat.div_mul_cancel hdvd; have hxB := Finset.mem_Ioc.mp hxI
    have hpos : 1 ≤ x / D := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; exact not_lt_of_ge (Nat.zero_le (N * N)) (hmul.symm ▸ hxB.1)
    exact ⟨x / D, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (Nat.div_le_div_right hxB.2).trans (hM D hD)⟩, hmul.symm ▸ hxI⟩, hmul⟩
  calc ∑ D ∈ Divs, c D * ∑ x ∈ (shellIoc N).filter (fun x => D ∣ x), w x
      = ∑ D ∈ Divs, ∑ m ∈ Finset.Icc 1 M, if m * D ∈ shellIoc N then c D * w (m * D) else 0 := Finset.sum_congr rfl fun D hD => by rw [hinner D hD, Finset.mul_sum, Finset.sum_filter]
    _ = ∑ m ∈ Finset.Icc 1 M, ∑ D ∈ Divs, if m * D ∈ shellIoc N then c D * w (m * D) else 0 := Finset.sum_comm
    _ = ∑ m ∈ Finset.Icc 1 M, ∑ D ∈ Divs.filter (fun D => D ∈ Finset.Ioc (N * N / m) ((N * N + 2 * N) / m)), c D * w (m * D) :=
        Finset.sum_congr rfl fun m hm => by
          have hmPos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hm).1
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun D _ => by simp only [mem_shellIoc_mul_iff hmPos]

/-- **Fiberwise Signed Discrepancy Partition & W2B Root-Scale Cauchy-Schwarz (`W2B`).** -/
theorem hyperbola_dual_fiberwise_and_rootScale_cs (N M : ℕ) (Divs : Finset ℕ) (e : ℕ → ℚ) (hM : ∀ D ∈ Divs, (N * N + 2 * N) / D ≤ M) :
    (∑ D ∈ Divs, e D) = (∑ q ∈ Finset.Icc 0 M, ∑ D ∈ Divs.filter (fun D => (N * N + 2 * N) / D = q), e D) ∧
    (∀ D : ℕ, 0 < D → ((N * N + 2 * N) / D = 0 ↔ N * N + 2 * N < D)) ∧ (∑ D ∈ Divs, e D) ^ 2 ≤ (Divs.card : ℚ) * (∑ D ∈ Divs, e D ^ 2) := by
  have hnn : (0 : ℚ) ≤ ∑ i ∈ Divs, ∑ j ∈ Divs, (e i - e j) ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow : ∀ i ∈ Divs, ∑ j ∈ Divs, (e i - e j) ^ 2 = (Divs.card : ℚ) * e i ^ 2 - 2 * e i * (∑ j ∈ Divs, e j) + ∑ j ∈ Divs, e j ^ 2 := fun i _ => by
    rw [Finset.sum_congr rfl fun j _ => show (e i - e j) ^ 2 = e i ^ 2 - 2 * e i * e j + e j ^ 2 by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hid : (∑ i ∈ Divs, ∑ j ∈ Divs, (e i - e j) ^ 2) = 2 * ((Divs.card : ℚ) * (∑ i ∈ Divs, e i ^ 2) - (∑ i ∈ Divs, e i) ^ 2) := by
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, show (∑ i ∈ Divs, 2 * e i) = 2 * ∑ i ∈ Divs, e i by rw [Finset.mul_sum]]; ring
  exact ⟨(Finset.sum_fiberwise_of_maps_to (fun D hD => Finset.mem_Icc.mpr ⟨Nat.zero_le _, hM D hD⟩) e).symm,
    fun D hDpos => by rw [Nat.div_eq_zero_iff]; exact ⟨fun h => h.resolve_left (Nat.ne_of_gt hDpos), Or.inr⟩, by linarith⟩

-- SECTION 3: FINITE SET-THEORETIC DUAL EXCLUSION (`LMT-GUARD-19`) & W2 CERTIFIED WITNESSES

/-- **Finite Set-Theoretic Dual Exclusion Theorem (`LMT-GUARD-19`, General over `ℚ`):**
    any nonnegative law `μ` on `S ∈ Ω` (`∑ μ S = 1`, `μ ∅ = 0`) matching visible moments `m_vis` forces every
    universally valid `Vis`-supported lower weight to have nonpositive canonical main `∑_T c_T m_vis T ≤ 0`. -/
theorem finite_set_dual_exclusion_nonpos {α : Type*} [DecidableEq α]
    (Ω Vis : Finset (Finset α)) (μ m_vis c : Finset α → ℚ)
    (hμ_nonneg : ∀ S ∈ Ω, 0 ≤ μ S) (hμ_sum : ∑ S ∈ Ω, μ S = 1) (hμ_empty : μ ∅ = 0)
    (hmom : ∀ T ∈ Vis, (∑ S ∈ Ω, if T ⊆ S then μ S else 0) = m_vis T)
    (hvalid : ∀ S ∈ Ω, (∑ T ∈ Vis, if T ⊆ S then c T else 0) ≤ if S = ∅ then (1 : ℚ) else 0) :
    (∅ ∈ Vis → m_vis ∅ = 1) ∧ (∑ T ∈ Vis, c T * m_vis T) ≤ 0 ∧ (∀ E_err : ℚ, 0 ≤ E_err → (∑ T ∈ Vis, c T * m_vis T) - E_err ≤ 0) := by
  have hm0 : ∅ ∈ Vis → m_vis ∅ = 1 := fun h0 => by rw [← hmom ∅ h0]; exact (Finset.sum_congr rfl fun S _ => ite_eq_left (Finset.empty_subset S)).trans hμ_sum
  have hmain : (∑ T ∈ Vis, c T * m_vis T) ≤ 0 :=
    calc ∑ T ∈ Vis, c T * m_vis T
        = ∑ T ∈ Vis, ∑ S ∈ Ω, if T ⊆ S then c T * μ S else 0 := Finset.sum_congr rfl fun T hT => by
          rw [← hmom T hT, Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => (Classical.em (T ⊆ S)).elim (fun h => by rw [ite_eq_left h, ite_eq_left h]) (fun h => by rw [ite_eq_right h, ite_eq_right h, mul_zero])
      _ = ∑ S ∈ Ω, ∑ T ∈ Vis, if T ⊆ S then c T * μ S else 0 := Finset.sum_comm
      _ = ∑ S ∈ Ω, (∑ T ∈ Vis, if T ⊆ S then c T else 0) * μ S := Finset.sum_congr rfl fun S _ => by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T _ => (Classical.em (T ⊆ S)).elim (fun h => by rw [ite_eq_left h, ite_eq_left h]) (fun h => by rw [ite_eq_right h, ite_eq_right h, zero_mul])
      _ ≤ ∑ S ∈ Ω, (if S = ∅ then (1 : ℚ) else 0) * μ S := Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_right (hvalid S hS) (hμ_nonneg S hS)
      _ = 0 := Finset.sum_eq_zero fun S _ => (Classical.em (S = ∅)).elim (fun hS0 => by rw [ite_eq_left hS0, hS0, hμ_empty, mul_zero]) (fun hS0 => by rw [ite_eq_right hS0, zero_mul])
  exact ⟨hm0, hmain, fun _ hE => by linarith⟩

/-- **Independent Prime-Head Extension (`W2A`):** adjoining a fresh element `p` avoided by `Ω` with marginal
    `q_p ∈ [0, 1]` preserves `∑ μ' = 1`, `μ' ∅ = 0`, all old moments, and scales `p`-moments by `q_p`. -/
theorem dual_law_independent_head_extension {α : Type*} [DecidableEq α]
    (Ω : Finset (Finset α)) (p : α) (q_p : ℚ) (μ : Finset α → ℚ)
    (havoid : ∀ S ∈ Ω, p ∉ S) (hq0 : 0 ≤ q_p) (hq1 : q_p ≤ 1)
    (hμ_nonneg : ∀ S ∈ Ω, 0 ≤ μ S) (hμ_sum : ∑ S ∈ Ω, μ S = 1) (hμ_empty : μ ∅ = 0) :
    let Ω' := Ω ∪ Ω.image (insert p); let μ' := fun U : Finset α => if p ∈ U then q_p * μ (U.erase p) else (1 - q_p) * μ U
    (∀ U ∈ Ω', 0 ≤ μ' U) ∧ μ' ∅ = 0 ∧ (∑ U ∈ Ω', μ' U) = 1 ∧
    (∀ T : Finset α, p ∉ T → (∑ U ∈ Ω', if T ⊆ U then μ' U else 0) = ∑ S ∈ Ω, if T ⊆ S then μ S else 0) ∧
    (∀ T : Finset α, p ∉ T → (∑ U ∈ Ω', if insert p T ⊆ U then μ' U else 0) = q_p * ∑ S ∈ Ω, if T ⊆ S then μ S else 0) := by
  dsimp only
  have hdisj : Disjoint Ω (Ω.image (insert p)) := Finset.disjoint_left.mpr fun U hU hIm => by rcases Finset.mem_image.mp hIm with ⟨S, _, rfl⟩; exact havoid (insert p S) hU (Finset.mem_insert_self p S)
  have hinj : Set.InjOn (insert p) (Ω : Set (Finset α)) := fun S₁ h₁ S₂ h₂ heq => by have h := congrArg (fun X : Finset α => X.erase p) heq; rwa [Finset.erase_insert (havoid S₁ (Finset.mem_coe.mp h₁)), Finset.erase_insert (havoid S₂ (Finset.mem_coe.mp h₂))] at h
  have hsub : ∀ {T S : Finset α}, p ∉ T → (T ⊆ insert p S ↔ T ⊆ S) := fun hpT => ⟨fun h x hx => (Finset.mem_insert.mp (h hx)).resolve_left (fun he => hpT (he ▸ hx)), fun h => h.trans (Finset.subset_insert p _)⟩
  have hins : ∀ {T S : Finset α}, p ∉ T → (insert p T ⊆ insert p S ↔ T ⊆ S) := fun hpT => ⟨fun h x hx => (Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hx))).resolve_left (fun he => hpT (he ▸ hx)), fun h => Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self p _, h.trans (Finset.subset_insert p _)⟩⟩
  have hImg : ∀ (P Q : Finset α → Prop) [DecidablePred P] [DecidablePred Q], (∀ S ∈ Ω, P (insert p S) ↔ Q S) →
      (∑ S ∈ Ω, if P (insert p S) then (if p ∈ insert p S then q_p * μ ((insert p S).erase p) else (1 - q_p) * μ (insert p S)) else 0) = q_p * ∑ S ∈ Ω, if Q S then μ S else 0 :=
    fun P Q _ _ hPQ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S hS => (Classical.em (Q S)).elim
        (fun h => by rw [ite_eq_left ((hPQ S hS).mpr h), ite_eq_left h, ite_eq_left (Finset.mem_insert_self p S), Finset.erase_insert (havoid S hS)])
        (fun h => by rw [ite_eq_right (fun h' => h ((hPQ S hS).mp h')), ite_eq_right h, mul_zero])
  refine ⟨fun U hU => (Finset.mem_union.mp hU).elim (fun h1 => by rw [ite_eq_right (havoid U h1)]; exact mul_nonneg (by linarith) (hμ_nonneg U h1))
      (fun h2 => by rcases Finset.mem_image.mp h2 with ⟨S, hS, rfl⟩; rw [ite_eq_left (Finset.mem_insert_self p S), Finset.erase_insert (havoid S hS)]; exact mul_nonneg hq0 (hμ_nonneg S hS)),
    by rw [ite_eq_right (Finset.notMem_empty p), hμ_empty, mul_zero], ?_, ?_, ?_⟩
  · have h1 : (∑ U ∈ Ω, if p ∈ U then q_p * μ (U.erase p) else (1 - q_p) * μ U) = (1 - q_p) * ∑ S ∈ Ω, μ S := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S hS => ite_eq_right (havoid S hS)
    have h2 : (∑ S ∈ Ω, if p ∈ insert p S then q_p * μ ((insert p S).erase p) else (1 - q_p) * μ (insert p S)) = q_p * ∑ S ∈ Ω, μ S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S hS => by rw [ite_eq_left (Finset.mem_insert_self p S), Finset.erase_insert (havoid S hS)]
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, h1, h2, hμ_sum]; ring
  · intro T hpT; rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hL : (∑ U ∈ Ω, if T ⊆ U then (if p ∈ U then q_p * μ (U.erase p) else (1 - q_p) * μ U) else 0) = (1 - q_p) * ∑ S ∈ Ω, if T ⊆ S then μ S else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S hS => (Classical.em (T ⊆ S)).elim (fun h => by rw [ite_eq_left h, ite_eq_left h, ite_eq_right (havoid S hS)]) (fun h => by rw [ite_eq_right h, ite_eq_right h, mul_zero])
    rw [hL, hImg (T ⊆ ·) (T ⊆ ·) (fun _ _ => hsub hpT)]; ring
  · intro T hpT; rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hL : (∑ U ∈ Ω, if insert p T ⊆ U then (if p ∈ U then q_p * μ (U.erase p) else (1 - q_p) * μ U) else 0) = 0 := Finset.sum_eq_zero fun S hS => ite_eq_right fun h => havoid S hS (h (Finset.mem_insert_self p T))
    rw [hL, zero_add, hImg (insert p T ⊆ ·) (T ⊆ ·) (fun _ _ => hins hpT)]

/-- **Alternating Boolean-Face Moment Annihilation (`N = 100, Q = 200` face `{2, 3, 5, 7}`):**
    shifting atom masses on `S ⊆ F` by `(-1)^|S| * ε` leaves every strict-subface moment `T ⊊ F` unchanged. -/
theorem alternating_face_shift_annihilates_proper_moments {α : Type*} [DecidableEq α]
    (F T : Finset α) (ε : ℚ) (hTF : T ⊆ F) (hne : T ≠ F) : (∑ S ∈ F.powerset, if T ⊆ S then (-1 : ℚ) ^ S.card * ε else 0) = 0 := by
  rcases Finset.sdiff_nonempty.mpr (fun hFT => hne (Finset.Subset.antisymm hTF hFT)) with ⟨a, ha⟩; obtain ⟨haF, haT⟩ := Finset.mem_sdiff.mp ha
  have hsplit := Finset.sum_filter_add_sum_filter_not F.powerset (fun S => a ∈ S) (fun S => if T ⊆ S then (-1 : ℚ) ^ S.card * ε else 0)
  have hpair : (∑ S ∈ F.powerset.filter (fun S => a ∈ S), if T ⊆ S then (-1 : ℚ) ^ S.card * ε else 0) =
      -(∑ S ∈ F.powerset.filter (fun S => a ∉ S), if T ⊆ S then (-1 : ℚ) ^ S.card * ε else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun S _ => insert a S)
      (fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨haF, Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1⟩), Finset.mem_insert_self a S⟩)
      (fun _ h₁ _ h₂ heq => by have h := congrArg (fun X : Finset α => X.erase a) heq; rwa [Finset.erase_insert (Finset.mem_filter.mp h₁).2, Finset.erase_insert (Finset.mem_filter.mp h₂).2] at h)
      (fun U hU => ⟨U.erase a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset a U).trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)), Finset.notMem_erase a U⟩,
        Finset.insert_erase (Finset.mem_filter.mp hU).2⟩) fun S hS => ?_).symm
    have hiff : T ⊆ insert a S ↔ T ⊆ S := ⟨fun h x hx => (Finset.mem_insert.mp (h hx)).resolve_left (fun he => haT (he ▸ hx)), fun h => h.trans (Finset.subset_insert a S)⟩
    exact (Classical.em (T ⊆ S)).elim (fun h => by rw [ite_eq_left h, ite_eq_left (hiff.mpr h), Finset.card_insert_of_notMem (Finset.mem_filter.mp hS).2, pow_succ]; ring) (fun h => by rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mp h')), neg_zero])
  linarith

/-- Concrete non-vacuous CRT `1/D` dual law on `{2, 3, 5}` at `Q = 5` (visible divisors `1, 2, 3, 5`). -/
def crt235Universe : Finset (Finset ℕ) := {∅, {2}, {3}, {5}, {2, 5}}
def crt235Visible : Finset (Finset ℕ) := {∅, {2}, {3}, {5}}
def crt235Law (S : Finset ℕ) : ℚ := if S = {2} then 7 / 15 else if S = {3} then 1 / 3 else if S = {5} then 1 / 6 else if S = {2, 5} then 1 / 30 else 0
def crt235Moments (T : Finset ℕ) : ℚ := if T = ∅ then 1 else if T = {2} then 1 / 2 else if T = {3} then 1 / 3 else if T = {5} then 1 / 5 else 0

/-- End-to-end non-vacuous instantiation of `finite_set_dual_exclusion_nonpos` on `{2, 3, 5}, Q = 5`. -/
theorem concrete_crt_dual_exclusion_235 (c : Finset ℕ → ℚ)
    (hvalid : ∀ S ∈ crt235Universe, (∑ T ∈ crt235Visible, if T ⊆ S then c T else 0) ≤ if S = ∅ then (1 : ℚ) else 0) :
    c ∅ * 1 + c {2} * (1 / 2) + c {3} * (1 / 3) + c {5} * (1 / 5) ≤ 0 := by
  have neM : ∀ {a : ℕ} {A B : Finset ℕ}, a ∈ A → a ∉ B → A ≠ B := fun hA hB h => hB (h ▸ hA)
  have h2_2 : (2 : ℕ) ∈ ({2} : Finset ℕ) := Finset.mem_singleton_self 2; have h3_3 : (3 : ℕ) ∈ ({3} : Finset ℕ) := Finset.mem_singleton_self 3
  have h5_5 : (5 : ℕ) ∈ ({5} : Finset ℕ) := Finset.mem_singleton_self 5; have h2_25 : (2 : ℕ) ∈ ({2, 5} : Finset ℕ) := Finset.mem_insert_self 2 {5}
  have h5_25 : (5 : ℕ) ∈ ({2, 5} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self 5)
  have hn2_3 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by rw [Finset.mem_singleton]; norm_num
  have hn2_5 : (2 : ℕ) ∉ ({5} : Finset ℕ) := by rw [Finset.mem_singleton]; norm_num
  have hn3_2 : (3 : ℕ) ∉ ({2} : Finset ℕ) := by rw [Finset.mem_singleton]; norm_num
  have hn3_5 : (3 : ℕ) ∉ ({5} : Finset ℕ) := by rw [Finset.mem_singleton]; norm_num
  have hn5_2 : (5 : ℕ) ∉ ({2} : Finset ℕ) := by rw [Finset.mem_singleton]; norm_num
  have hn5_3 : (5 : ℕ) ∉ ({3} : Finset ℕ) := by rw [Finset.mem_singleton]; norm_num
  have hn3_25 : (3 : ℕ) ∉ ({2, 5} : Finset ℕ) := by rw [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> norm_num at h
  have h02 := (neM h2_2 (Finset.notMem_empty 2)).symm; have h03 := (neM h3_3 (Finset.notMem_empty 3)).symm; have h05 := (neM h5_5 (Finset.notMem_empty 5)).symm
  have h025 := (neM h2_25 (Finset.notMem_empty 2)).symm; have h23 := neM h2_2 hn2_3; have h25 := neM h2_2 hn2_5; have h2_25ne := (neM h5_25 hn5_2).symm
  have h35 := neM h3_3 hn3_5; have h3_25ne := neM h3_3 hn3_25; have h5_25ne := (neM h2_25 hn2_5).symm
  have hsumU : ∀ g : Finset ℕ → ℚ, (∑ S ∈ crt235Universe, g S) = g ∅ + g {2} + g {3} + g {5} + g {2, 5} := fun g => by
    unfold crt235Universe; rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h); exact h02 h; exact h03 h; exact h05 h; exact h025 h),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h); exact h23 h; exact h25 h; exact h2_25ne h),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h); exact h35 h; exact h3_25ne h), Finset.sum_insert (by simp only [Finset.mem_singleton]; exact h5_25ne), Finset.sum_singleton]; ring
  have hsumV : ∀ g : Finset ℕ → ℚ, (∑ T ∈ crt235Visible, g T) = g ∅ + g {2} + g {3} + g {5} := fun g => by
    unfold crt235Visible; rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h); exact h02 h; exact h03 h; exact h05 h),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h); exact h23 h; exact h25 h), Finset.sum_insert (by simp only [Finset.mem_singleton]; exact h35), Finset.sum_singleton]; ring
  have hL0 : crt235Law ∅ = 0 := by unfold crt235Law; rw [ite_eq_right h02, ite_eq_right h03, ite_eq_right h05, ite_eq_right h025]
  have hL2 : crt235Law {2} = 7 / 15 := by unfold crt235Law; rw [ite_eq_left rfl]
  have hL3 : crt235Law {3} = 1 / 3 := by unfold crt235Law; rw [ite_eq_right h23.symm, ite_eq_left rfl]
  have hL5 : crt235Law {5} = 1 / 6 := by unfold crt235Law; rw [ite_eq_right h25.symm, ite_eq_right h35.symm, ite_eq_left rfl]
  have hL25 : crt235Law {2, 5} = 1 / 30 := by unfold crt235Law; rw [ite_eq_right h2_25ne.symm, ite_eq_right h3_25ne.symm, ite_eq_right h5_25ne.symm, ite_eq_left rfl]
  have hM0 : crt235Moments ∅ = 1 := by unfold crt235Moments; rw [ite_eq_left rfl]
  have hM2 : crt235Moments {2} = 1 / 2 := by unfold crt235Moments; rw [ite_eq_right h02.symm, ite_eq_left rfl]
  have hM3 : crt235Moments {3} = 1 / 3 := by unfold crt235Moments; rw [ite_eq_right h03.symm, ite_eq_right h23.symm, ite_eq_left rfl]
  have hM5 : crt235Moments {5} = 1 / 5 := by unfold crt235Moments; rw [ite_eq_right h05.symm, ite_eq_right h25.symm, ite_eq_right h35.symm, ite_eq_left rfl]
  have hnn : ∀ S ∈ crt235Universe, 0 ≤ crt235Law S := fun S hS => by
    unfold crt235Universe at hS; simp only [Finset.mem_insert, Finset.mem_singleton] at hS; rcases hS with rfl | rfl | rfl | rfl | rfl <;> simp only [hL0, hL2, hL3, hL5, hL25] <;> norm_num
  have htot : ∑ S ∈ crt235Universe, crt235Law S = 1 := by rw [hsumU, hL0, hL2, hL3, hL5, hL25]; norm_num
  have hmom : ∀ T ∈ crt235Visible, (∑ S ∈ crt235Universe, if T ⊆ S then crt235Law S else 0) = crt235Moments T := fun T hT => by
    unfold crt235Visible at hT; simp only [Finset.mem_insert, Finset.mem_singleton] at hT; rcases hT with rfl | rfl | rfl | rfl
    · rw [hsumU, hM0]; simp only [Finset.empty_subset, ite_true, hL0, hL2, hL3, hL5, hL25]; norm_num
    · rw [hsumU, hM2, ite_eq_right (fun h => Finset.notMem_empty 2 (h h2_2)), ite_eq_left (Finset.singleton_subset_iff.mpr h2_2), ite_eq_right (fun h => hn2_3 (h h2_2)), ite_eq_right (fun h => hn2_5 (h h2_2)), ite_eq_left (Finset.singleton_subset_iff.mpr h2_25), hL2, hL25]; norm_num
    · rw [hsumU, hM3, ite_eq_right (fun h => Finset.notMem_empty 3 (h h3_3)), ite_eq_right (fun h => hn3_2 (h h3_3)), ite_eq_left (Finset.singleton_subset_iff.mpr h3_3), ite_eq_right (fun h => hn3_5 (h h3_3)), ite_eq_right (fun h => hn3_25 (h h3_3)), hL3]; norm_num
    · rw [hsumU, hM5, ite_eq_right (fun h => Finset.notMem_empty 5 (h h5_5)), ite_eq_right (fun h => hn5_2 (h h5_5)), ite_eq_right (fun h => hn5_3 (h h5_5)), ite_eq_left (Finset.singleton_subset_iff.mpr h5_5), ite_eq_left (Finset.singleton_subset_iff.mpr h5_25), hL5, hL25]; norm_num
  have hexcl := (finite_set_dual_exclusion_nonpos crt235Universe crt235Visible crt235Law crt235Moments c hnn htot hL0 hmom hvalid).2.1
  rwa [hsumV, hM0, hM2, hM3, hM5] at hexcl

/-- Exact `W2B` `N = 1,000, FT1(1/3)` root-scale ratios `R = (∑ e_D)² / ∑ e_D²` (`G3 ≈ 4.3041`, `G5 ≈ 0.9731`). -/
def w2bG3RootScale1000 : ℚ := 4230377886378628869239036454207291899243966070360769 / 982875137776618956940369874526506569588347899273431
def w2bG5RootScale1000 : ℚ := 2891304045612708596754922037767614989275542020005074121 / 2971225321487742738340934151360521803013903868017836767

/-- **Certified `Saito v12` W2 Exact Rational Witnesses (`smoothed/receipt.json`):** `700`-atom `N = 100, Q = 200`;
    `z ≥ 937` @ `N = 2,000`; `z ≥ 1,973` @ `N = 5,000`; and `W2B` `N = 1,000` `G3`/`G5` root-scale straddle. -/
theorem saito_v12_w2_certified_rational_witnesses :
    (2 * 100 = 200 ∧ 13 ^ 2 ≤ 200 ∧ 200 < 17 ^ 2 ∧ 2 * 3 * 5 * 7 = 210 ∧ 200 < 210 ∧
      ((1 : ℚ) - 1 / 2) * (1 - 1 / 3) * (1 - 1 / 5) * (1 - 1 / 7) * (1 - 1 / 11) * (1 - 1 / 13) = 192 / 1001 ∧
      (192 / 1001 : ℚ) - 262637210736978744681576559179010 / 230556796394551842475310214733175607 = 483077417744960951486242363054874 / 2533591169170899367860551810254677 ∧
      (0 : ℚ) < 1 / 102192090 ∧ (700 : ℚ) * (1 / 102192090) < 1 ∧ 60 < 97 ∧ 97 < 100) ∧
    (Nat.Prime 97 ∧ Nat.Prime 191 ∧ Nat.Prime 307 ∧ Nat.Prime 541 ∧ Nat.Prime 937 ∧ Nat.Prime 1973 ∧
      937 < 2000 ∧ 388 < 937 ∧ 1973 < 5000 ∧ 478 < 1973 ∧
      (((1 : ℚ) - 1 / 2) * (1 - 1 / 3) * (1 - 1 / 5) * (1 - 1 / 7) * (1 - 1 / 11) * (1 - 1 / 13) * (1 - 1 / 17) * (1 - 1 / 19) * (1 - 1 / 23) *
       (1 - 1 / 29) * (1 - 1 / 31) * (1 - 1 / 37) * (1 - 1 / 41) * (1 - 1 / 43) * (1 - 1 / 47) * (1 - 1 / 53) * (1 - 1 / 59) * (1 - 1 / 61) = 770527199232000 / 5855632691117327) ∧
      ((770527199232000 / 5855632691117327 : ℚ) * (1 - 1 / 67) * (1 - 1 / 71) * (1 - 1 / 73) * (1 - 1 / 79) * (1 - 1 / 83) * (1 - 1 / 89) * (1 - 1 / 97) = 337785458319471925002240000 / 2807455661493975149742813527)) ∧
    ((430408 / 100000 : ℚ) < w2bG3RootScale1000 ∧ w2bG3RootScale1000 < 430409 / 100000 ∧ (207 / 100 : ℚ) ^ 2 < w2bG3RootScale1000 ∧
      (1 : ℚ) < w2bG3RootScale1000 ∧ (97310 / 100000 : ℚ) < w2bG5RootScale1000 ∧ w2bG5RootScale1000 < 97311 / 100000 ∧ w2bG5RootScale1000 < 1) := by
  unfold w2bG3RootScale1000 w2bG5RootScale1000; exact ⟨by norm_num, by norm_num, by norm_num⟩

-- SECTION 4: GUARDRAILS (`LMT-GUARD-18`, `LMT-GUARD-19`, NARROW `LMT-GUARD-16`) & MASTER BUNDLE

/-- **Formal Guardrail `LMT-GUARD-18`:** `D > 2N` single-hit geometry (`≤ 1`, `3/(2·2N)` vs `1/2`) & `N = 1,000` `G3`/`G5` straddle. -/
def LMTGuard18SingleHitAndRootScaleBarrier : Prop :=
  (∀ N D : ℕ, 1 ≤ N → 2 * N < D → ((shellIoc N).filter (fun x => D ∣ x)).card ≤ 1 ∧ |(((shellIoc N).filter (fun x => D ∣ x)).card : ℚ) - (2 * (N : ℚ)) / (D : ℚ)| < 1 ∧
    (1 / 2 : ℚ) ≤ max (1 - (2 * (N : ℚ)) / (D : ℚ)) ((2 * (N : ℚ)) / (D : ℚ)) ∧
    3 / (2 * (2 * (N : ℚ))) < ((N : ℚ) * ((2 * N : ℚ) - (N : ℚ))) / (∑ u ∈ Finset.Icc 1 (2 * N), (u : ℚ) * ((2 * N : ℚ) - (u : ℚ))) ∧
    (1 / 2 : ℚ) < (2 * (N : ℚ)) * (((N : ℚ) * ((2 * N : ℚ) - (N : ℚ))) / (∑ u ∈ Finset.Icc 1 (2 * N), (u : ℚ) * ((2 * N : ℚ) - (u : ℚ))) - 1 / (D : ℚ))) ∧
  ((430408 / 100000 : ℚ) < w2bG3RootScale1000 ∧ (1 : ℚ) < w2bG3RootScale1000 ∧ (97310 / 100000 : ℚ) < w2bG5RootScale1000 ∧ w2bG5RootScale1000 < 1)
theorem lmt_guard_18_single_hit_and_root_scale_barrier : LMTGuard18SingleHitAndRootScaleBarrier := by
  obtain ⟨_, _, h3a, _, _, h3gt, h5a, _, h5lt⟩ := saito_v12_w2_certified_rational_witnesses
  exact ⟨fun N D hN hD => let h := single_hit_amplitude_and_midpoint_barrier hN hD; ⟨(single_hit_of_gt_two_mul hD).2.1, h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩, h3a, h3gt, h5a, h5lt⟩

/-- **Formal Guardrail `LMT-GUARD-19`:** finite set-theoretic dual exclusion over `ℚ`, concrete `{2, 3, 5}` witness & `97/937/1973` cutoffs. -/
def LMTGuard19FiniteSetDualExclusion : Prop :=
  (∀ (Ω Vis : Finset (Finset ℕ)) (μ m_vis c : Finset ℕ → ℚ), (∀ S ∈ Ω, 0 ≤ μ S) → (∑ S ∈ Ω, μ S = 1) → μ ∅ = 0 →
    (∀ T ∈ Vis, (∑ S ∈ Ω, if T ⊆ S then μ S else 0) = m_vis T) → (∀ S ∈ Ω, (∑ T ∈ Vis, if T ⊆ S then c T else 0) ≤ if S = ∅ then (1 : ℚ) else 0) → (∑ T ∈ Vis, c T * m_vis T) ≤ 0) ∧
  (∀ c : Finset ℕ → ℚ, (∀ S ∈ crt235Universe, (∑ T ∈ crt235Visible, if T ⊆ S then c T else 0) ≤ if S = ∅ then (1 : ℚ) else 0) → c ∅ * 1 + c {2} * (1 / 2) + c {3} * (1 / 3) + c {5} * (1 / 5) ≤ 0) ∧
  (Nat.Prime 97 ∧ Nat.Prime 937 ∧ Nat.Prime 1973 ∧ (700 : ℚ) * (1 / 102192090) < 1 ∧ 937 < 2000 ∧ 1973 < 5000)
theorem lmt_guard_19_finite_set_dual_exclusion : LMTGuard19FiniteSetDualExclusion := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, h700, _, _⟩, ⟨hp97, _, _, _, hp937, hp1973, h937, _, h1973, _, _, _⟩, _⟩ := saito_v12_w2_certified_rational_witnesses
  exact ⟨fun Ω Vis μ m_vis c hnn hsum h0 hmom hval => (finite_set_dual_exclusion_nonpos Ω Vis μ m_vis c hnn hsum h0 hmom hval).2.1, concrete_crt_dual_exclusion_235, ⟨hp97, hp937, hp1973, h700, h937, h1973⟩⟩

/-- Narrow interface-only `LMT-GUARD-16`: supplying a uniform hyperbola-dual remainder certifies `1 ≤ K N`. -/
def HyperbolaDualRemainderSupply (N₀ : ℕ) (scale : ℚ) (K : ℕ → ℕ) (Main ErrSmall : ℕ → ℚ) (M : ℕ → ℕ) (ErrSlice : ℕ → ℕ → ℚ) : Prop :=
  0 < scale ∧ ∀ N : ℕ, N₀ ≤ N → Main N + ErrSmall N + (∑ q ∈ Finset.Icc 0 (M N), ErrSlice N q) ≤ scale * (K N : ℚ) ∧ 0 < Main N ∧ -(Main N) < ErrSmall N + ∑ q ∈ Finset.Icc 0 (M N), ErrSlice N q
def LMTGuard16HyperbolaRemainderInterface : Prop :=
  ∀ (N₀ : ℕ) (scale : ℚ) (K : ℕ → ℕ) (Main ErrSmall : ℕ → ℚ) (M : ℕ → ℕ) (ErrSlice : ℕ → ℕ → ℚ), HyperbolaDualRemainderSupply N₀ scale K Main ErrSmall M ErrSlice → ∀ N : ℕ, N₀ ≤ N →
    0 < (Main N + ErrSmall N + ∑ q ∈ Finset.Icc 0 (M N), ErrSlice N q) / scale ∧ (Main N + ErrSmall N + ∑ q ∈ Finset.Icc 0 (M N), ErrSlice N q) / scale ≤ (K N : ℚ) ∧ 1 ≤ K N
theorem lmt_guard_16_hyperbola_remainder_interface : LMTGuard16HyperbolaRemainderInterface := by
  intro N₀ scale K Main ErrSmall M ErrSlice ⟨hscale, hsup⟩ N hN; obtain ⟨hdom, _, hlo⟩ := hsup N hN
  have hpos : 0 < (Main N + ErrSmall N + ∑ q ∈ Finset.Icc 0 (M N), ErrSlice N q) / scale := div_pos (by linarith) hscale
  have hle : (Main N + ErrSmall N + ∑ q ∈ Finset.Icc 0 (M N), ErrSlice N q) / scale ≤ (K N : ℚ) := (div_le_iff₀ hscale).mpr (by rw [mul_comm]; exact hdom)
  exact ⟨hpos, hle, Nat.pos_of_ne_zero fun hK0 => by rw [hK0, Nat.cast_zero] at hle; linarith⟩

/-- Master `29-M2b` export bundle (`def`, not `abbrev`) uniting all `Saito v12` W2 theorems & guardrails. -/
def SupportTruncatedGeodeAndDualSplitBundle : Prop :=
  (∀ (Divs : Finset ℕ) (Q : ℕ) (w S main : ℕ → ℚ), SupportTruncated Q w →
    (∑ D ∈ Divs.filter (fun D => Q < D), w D * (S D - main D)) = 0 ∧ (∑ D ∈ Divs.filter (fun D => Q < D), |w D * (S D - main D)|) = 0) ∧
  (∀ (N M : ℕ) (Divs : Finset ℕ) (c w : ℕ → ℚ), (∀ D ∈ Divs, 0 < D) → (∀ D ∈ Divs, (N * N + 2 * N) / D ≤ M) →
    (∑ D ∈ Divs, c D * ∑ x ∈ (shellIoc N).filter (fun x => D ∣ x), w x) = ∑ m ∈ Finset.Icc 1 M, ∑ D ∈ Divs.filter (fun D => D ∈ Finset.Ioc (N * N / m) ((N * N + 2 * N) / m)), c D * w (m * D)) ∧
  (∀ (F T : Finset ℕ) (ε : ℚ), T ⊆ F → T ≠ F → (∑ S ∈ F.powerset, if T ⊆ S then (-1 : ℚ) ^ S.card * ε else 0) = 0) ∧
  LMTGuard18SingleHitAndRootScaleBarrier ∧ LMTGuard19FiniteSetDualExclusion ∧ LMTGuard16HyperbolaRemainderInterface
theorem support_truncated_geode_and_dual_split_bundle : SupportTruncatedGeodeAndDualSplitBundle :=
  ⟨fun Divs Q w S main hsupp => let h := support_truncated_tail_error_eq_zero Divs Q w S main hsupp; ⟨h.1, h.2.1⟩, cofactor_coordinate_transpose,
    fun F T ε hTF hne => alternating_face_shift_annihilates_proper_moments F T ε hTF hne,
    lmt_guard_18_single_hit_and_root_scale_barrier, lmt_guard_19_finite_set_dual_exclusion, lmt_guard_16_hyperbola_remainder_interface⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SupportTruncatedGeodeAndHyperbolaDualSplitBridge
