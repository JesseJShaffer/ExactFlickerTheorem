module

public import RiemannHypothesis.Research.ChiralInfiniteTailReflectionAndTailBoundBridge
public import Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
public import Topologies.Domains.PvenDomains
public import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.CyclotomicDisjointPvenPairingAndHorizonBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.Research.ChiralInfiniteTailReflectionAndTailBoundBridge
  (taylorRem taylorRem_nonneg_and_le taylorRem_monotone_pair_diff opposite_sign_taylorRem_pair_bound)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KFlexpCrossoversAndKlein4Mod12Bridge
  (chiNeg3Nat chiPos12Nat klein4_div12_reflect klein4_sixMod12_reflect klein4_add6_shift)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OddChannelInvarianceMod12AndSquierConeBridge (chi3Int)
open ExactFlickerTheorem.Topologies.ModularSignatures (chi4Nat)
open ExactFlickerTheorem.Topologies.Domains.PvenDomains
  (firstOwnerLayerFinset extractedCompositeSet c08_c10_ownerLayer_laws)

/-!
# Run 18 `19-M3` — Cyclotomic `ℚ(ζ_12)` Disjoint-Pven `h = 1` Pairing, `μχ_{-3}` Even Lift & Horizon Law
Pure-`ℝ` bridge reusing `18-M1`, `17-M2`, and `PvenDomains`:
1. Exact `h = 1` physical atom `h1Atom k d` and zero-integral telescoping tail bound `k / (3 U³)`.
2. Disjoint opposite-sign matching soundness, Pven layer union, and exact weighted prefix-imbalance Abel optimality.
3. Complete `ℚ(ζ_12)` Klein-4 `h = 1` reflections, `χ_{-3}(2b) = -χ_{-3}(b)`, and `n = 2b` even-lift (`1 / 16` scaling).
4. Exact dyadic critical-scale AM-GM horizon law with attainment at `L = (c₂ / c₁) * √k`.
-/

/-! ## Section 1: Exact `h = 1` Physical Atom & Zero-Integral `k / (3 U³)` Infinite Tail -/

noncomputable def h1Atom (k d : ℕ) : ℝ := (d : ℝ)⁻¹ ^ 2 * taylorRem k 1 ((d : ℝ)⁻¹ ^ 2)
theorem h1Atom_eq_closed_form (k d : ℕ) : h1Atom k d = (d : ℝ)⁻¹ ^ 2 * (1 - (1 - (d : ℝ)⁻¹ ^ 2) ^ k) := by
  unfold h1Atom taylorRem
  simp only [Finset.sum_range_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one]; ring
theorem h1Atom_nonneg_and_le (k : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ h1Atom k d ∧ h1Atom k d ≤ (k : ℝ) / (d : ℝ) ^ 4 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hz : (d : ℝ)⁻¹ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ hd1) 2⟩
  obtain ⟨hlo, hhi⟩ := taylorRem_nonneg_and_le k 1 hz; rw [Nat.choose_one_right, pow_one] at hhi
  exact ⟨mul_nonneg (sq_nonneg _) hlo,
    (mul_le_mul_of_nonneg_left hhi (sq_nonneg _)).trans_eq (by rw [div_eq_mul_inv, inv_pow]; ring)⟩
theorem h1Atom_monotone_pair_diff (k : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    0 ≤ h1Atom k a - h1Atom k b ∧ h1Atom k a - h1Atom k b ≤ (k : ℝ) * (1 / (a : ℝ) ^ 4 - 1 / (b : ℝ) ^ 4) := by
  have h := taylorRem_monotone_pair_diff k (h := 1) le_rfl ha hab
  rw [Nat.choose_one_right] at h; simpa only [h1Atom, one_div, ← inv_pow] using h
theorem opposite_sign_h1Atom_pair_bound (k : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    {s_a s_b : ℝ} (hsa : |s_a| ≤ 1) (hsb : s_b = -s_a) :
    |s_a * h1Atom k a + s_b * h1Atom k b| ≤ (k : ℝ) * (1 / (a : ℝ) ^ 4 - 1 / (b : ℝ) ^ 4) := by
  have h := opposite_sign_taylorRem_pair_bound k (h := 1) le_rfl ha hab hsa hsb
  rw [Nat.choose_one_right] at h; simpa only [h1Atom, mul_assoc, one_div, ← inv_pow] using h
theorem inv_succ_pow_four_le_third_inv_cube_sub {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) / ((n + 1 : ℝ) ^ 4) ≤ 1 / (3 * (n : ℝ) ^ 3) - 1 / (3 * ((n + 1 : ℝ) ^ 3)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos1 : (0 : ℝ) < (n : ℝ) := by linarith
  have hpos2 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hdiff : 1 / (3 * (n : ℝ) ^ 3) - 1 / (3 * ((n + 1 : ℝ) ^ 3)) - 1 / ((n + 1 : ℝ) ^ 4) =
      (6 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 1) / (3 * (n : ℝ) ^ 3 * ((n + 1 : ℝ) ^ 4)) := by field_simp; ring
  linarith [div_nonneg (show (0 : ℝ) ≤ 6 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 1 by nlinarith)
    (show (0 : ℝ) ≤ 3 * (n : ℝ) ^ 3 * ((n + 1 : ℝ) ^ 4) by positivity)]
theorem sum_inv_pow_four_tail_le {U : ℕ} (hU : 1 ≤ U) (N : ℕ) :
    (∑ m ∈ Finset.range N, (1 : ℝ) / ((U + 1 + m : ℝ) ^ 4)) ≤ 1 / (3 * (U : ℝ) ^ 3) := by
  let f : ℕ → ℝ := fun m => 1 / (3 * ((U + m : ℕ) : ℝ) ^ 3)
  have hstep : (∑ m ∈ Finset.range N, (1 : ℝ) / ((U + 1 + m : ℝ) ^ 4)) ≤
      ∑ m ∈ Finset.range N, (f m - f (m + 1)) := Finset.sum_le_sum fun m _ => by
    have hle := inv_succ_pow_four_le_third_inv_cube_sub (n := U + m) (Nat.le_add_right_of_le hU)
    have hc1 : ((U + m : ℕ) : ℝ) + 1 = (U : ℝ) + 1 + (m : ℝ) := by push_cast; ring
    have hc2 : ((U + (m + 1) : ℕ) : ℝ) = ((U + m : ℕ) : ℝ) + 1 := by push_cast; ring
    simpa only [f, hc1, hc2] using hle
  rw [Finset.sum_range_sub' f N] at hstep
  have hf0 : f 0 = 1 / (3 * (U : ℝ) ^ 3) := by simp [f]
  linarith [show 0 ≤ f N by positivity]
theorem summable_inv_pow_four_tail {U : ℕ} (hU : 1 ≤ U) : Summable (fun m : ℕ => (1 : ℝ) / ((U + 1 + m : ℝ) ^ 4)) :=
  summable_of_sum_range_le (fun _ => by positivity) (sum_inv_pow_four_tail_le hU)
theorem tsum_inv_pow_four_tail_le {U : ℕ} (hU : 1 ≤ U) :
    (∑' m : ℕ, (1 : ℝ) / ((U + 1 + m : ℝ) ^ 4)) ≤ 1 / (3 * (U : ℝ) ^ 3) :=
  Real.tsum_le_of_sum_range_le (fun _ => by positivity) (sum_inv_pow_four_tail_le hU)
private theorem sum_range_h1Atom_tail_le (k : ℕ) {U : ℕ} (hU : 1 ≤ U) (N : ℕ) :
    (∑ m ∈ Finset.range N, h1Atom k (U + 1 + m)) ≤ (k : ℝ) / (3 * (U : ℝ) ^ 3) := by
  have hterm : (∑ m ∈ Finset.range N, h1Atom k (U + 1 + m)) ≤
      (k : ℝ) * ∑ m ∈ Finset.range N, (1 : ℝ) / ((U + 1 + m : ℝ) ^ 4) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ => ?_
    have h := (h1Atom_nonneg_and_le k (d := U + 1 + m) (by linarith)).2
    rw [show ((U + 1 + m : ℕ) : ℝ) = (U : ℝ) + 1 + (m : ℝ) by push_cast; ring] at h
    linarith [show (k : ℝ) * (1 / ((U : ℝ) + 1 + (m : ℝ)) ^ 4) = (k : ℝ) / ((U : ℝ) + 1 + (m : ℝ)) ^ 4 by ring]
  exact hterm.trans ((mul_le_mul_of_nonneg_left (sum_inv_pow_four_tail_le hU N) (Nat.cast_nonneg k)).trans_eq (by ring))
private theorem sum_range_norm_signed_h1Atom_tail_le (k : ℕ) {U : ℕ} (hU : 1 ≤ U) {s : ℕ → ℝ}
    (hs : ∀ m : ℕ, |s (U + 1 + m)| ≤ 1) (N : ℕ) :
    (∑ m ∈ Finset.range N, ‖s (U + 1 + m) * h1Atom k (U + 1 + m)‖) ≤ (k : ℝ) / (3 * (U : ℝ) ^ 3) := by
  refine (Finset.sum_le_sum fun m _ => ?_).trans (sum_range_h1Atom_tail_le k hU N)
  have hnn := (h1Atom_nonneg_and_le k (d := U + 1 + m) (by linarith)).1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  exact (mul_le_mul_of_nonneg_right (hs m) hnn).trans_eq (one_mul _)
theorem summable_h1Atom_tail (k : ℕ) {U : ℕ} (hU : 1 ≤ U) : Summable (fun m : ℕ => h1Atom k (U + 1 + m)) :=
  summable_of_sum_range_le (fun m => (h1Atom_nonneg_and_le k (by linarith)).1) (sum_range_h1Atom_tail_le k hU)
theorem tsum_h1Atom_tail_le (k : ℕ) {U : ℕ} (hU : 1 ≤ U) :
    (∑' m : ℕ, h1Atom k (U + 1 + m)) ≤ (k : ℝ) / (3 * (U : ℝ) ^ 3) :=
  Real.tsum_le_of_sum_range_le (fun m => (h1Atom_nonneg_and_le k (by linarith)).1) (sum_range_h1Atom_tail_le k hU)
theorem summable_norm_signed_h1Atom_tail (k : ℕ) {U : ℕ} (hU : 1 ≤ U) {s : ℕ → ℝ}
    (hs : ∀ m : ℕ, |s (U + 1 + m)| ≤ 1) : Summable (fun m : ℕ => ‖s (U + 1 + m) * h1Atom k (U + 1 + m)‖) :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_range_norm_signed_h1Atom_tail_le k hU hs)
theorem abs_tsum_signed_h1Atom_tail_le (k : ℕ) {U : ℕ} (hU : 1 ≤ U) {s : ℕ → ℝ}
    (hs : ∀ m : ℕ, |s (U + 1 + m)| ≤ 1) :
    |∑' m : ℕ, s (U + 1 + m) * h1Atom k (U + 1 + m)| ≤ (k : ℝ) / (3 * (U : ℝ) ^ 3) := by
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (summable_norm_signed_h1Atom_tail k hU hs)).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (sum_range_norm_signed_h1Atom_tail_le k hU hs))

/-! ## Section 2: Disjoint Opposite-Sign Matching, Pven Layer Union & Exact Abel Optimality -/

structure DisjointOppositeMatching (S : Finset ℕ) (s : ℕ → ℝ) where
  pairs : Finset (ℕ × ℕ)
  singles : Finset ℕ
  hpairs_pos : ∀ p ∈ pairs, 1 ≤ p.1
  hpairs_lt : ∀ p ∈ pairs, p.1 < p.2
  hsingles_pos : ∀ x ∈ singles, 1 ≤ x
  hpairs_sign : ∀ p ∈ pairs, |s p.1| ≤ 1 ∧ s p.2 = -s p.1
  hsingles_sign : ∀ x ∈ singles, |s x| ≤ 1
  hpairs_disj : Set.PairwiseDisjoint (pairs : Set (ℕ × ℕ)) (fun p => ({p.1, p.2} : Finset ℕ))
  hdisj_singles : Disjoint singles (pairs.biUnion (fun p => ({p.1, p.2} : Finset ℕ)))
  hcover : S = singles ∪ pairs.biUnion (fun p => ({p.1, p.2} : Finset ℕ))
noncomputable def matchingMajorantCost (k : ℕ) {S : Finset ℕ} {s : ℕ → ℝ} (M : DisjointOppositeMatching S s) : ℝ :=
  (∑ p ∈ M.pairs, (k : ℝ) * (1 / (p.1 : ℝ) ^ 4 - 1 / (p.2 : ℝ) ^ 4)) + ∑ x ∈ M.singles, (k : ℝ) / (x : ℝ) ^ 4
theorem disjointMatching_sum_eq {S : Finset ℕ} {s : ℕ → ℝ} (M : DisjointOppositeMatching S s) (f : ℕ → ℝ) :
    (∑ n ∈ S, f n) = (∑ p ∈ M.pairs, (f p.1 + f p.2)) + ∑ x ∈ M.singles, f x := by
  (conv_lhs => rw [M.hcover]); rw [Finset.sum_union M.hdisj_singles, Finset.sum_biUnion M.hpairs_disj, add_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun p hp => Finset.sum_pair (ne_of_lt (M.hpairs_lt p hp)))
theorem disjointMatching_h1_abs_sum_le (k : ℕ) {S : Finset ℕ} {s : ℕ → ℝ}
    (M : DisjointOppositeMatching S s) : |∑ n ∈ S, s n * h1Atom k n| ≤ matchingMajorantCost k M := by
  rw [disjointMatching_sum_eq M (fun n => s n * h1Atom k n)]; unfold matchingMajorantCost
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun p hp =>
      opposite_sign_h1Atom_pair_bound k (M.hpairs_pos p hp) (M.hpairs_lt p hp) (M.hpairs_sign p hp).1 (M.hpairs_sign p hp).2
  · exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun x hx => by
      obtain ⟨hnn, hle⟩ := h1Atom_nonneg_and_le k (M.hsingles_pos x hx); rw [abs_mul, abs_of_nonneg hnn]
      exact ((mul_le_mul_of_nonneg_right (M.hsingles_sign x hx) hnn).trans_eq (one_mul _)).trans hle
private theorem disjointMatching_pair_subset {S : Finset ℕ} {s : ℕ → ℝ}
    (M : DisjointOppositeMatching S s) {p : ℕ × ℕ} (hp : p ∈ M.pairs) : ({p.1, p.2} : Finset ℕ) ⊆ S :=
  fun _ hx => by rw [M.hcover]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
private theorem disjointMatching_singles_subset {S : Finset ℕ} {s : ℕ → ℝ}
    (M : DisjointOppositeMatching S s) : M.singles ⊆ S :=
  fun _ hx => by rw [M.hcover]; exact Finset.mem_union_left _ hx
def disjointMatching_union {S₁ S₂ : Finset ℕ} {s : ℕ → ℝ} (hdisj : Disjoint S₁ S₂)
    (M₁ : DisjointOppositeMatching S₁ s) (M₂ : DisjointOppositeMatching S₂ s) :
    DisjointOppositeMatching (S₁ ∪ S₂) s where
  pairs := M₁.pairs ∪ M₂.pairs
  singles := M₁.singles ∪ M₂.singles
  hpairs_pos p hp := (Finset.mem_union.mp hp).elim (M₁.hpairs_pos p) (M₂.hpairs_pos p)
  hpairs_lt p hp := (Finset.mem_union.mp hp).elim (M₁.hpairs_lt p) (M₂.hpairs_lt p)
  hsingles_pos x hx := (Finset.mem_union.mp hx).elim (M₁.hsingles_pos x) (M₂.hsingles_pos x)
  hpairs_sign p hp := (Finset.mem_union.mp hp).elim (M₁.hpairs_sign p) (M₂.hpairs_sign p)
  hsingles_sign x hx := (Finset.mem_union.mp hx).elim (M₁.hsingles_sign x) (M₂.hsingles_sign x)
  hpairs_disj p₁ hp₁ p₂ hp₂ hne := by
    rcases Finset.mem_union.mp hp₁ with h1 | h1 <;> rcases Finset.mem_union.mp hp₂ with h2 | h2
    · exact M₁.hpairs_disj h1 h2 hne
    · exact hdisj.mono (disjointMatching_pair_subset M₁ h1) (disjointMatching_pair_subset M₂ h2)
    · exact hdisj.symm.mono (disjointMatching_pair_subset M₂ h1) (disjointMatching_pair_subset M₁ h2)
    · exact M₂.hpairs_disj h1 h2 hne
  hdisj_singles := by
    rw [Finset.union_biUnion, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    have hb1 : M₁.pairs.biUnion (fun p => ({p.1, p.2} : Finset ℕ)) ⊆ S₁ := fun _ hx => by rw [M₁.hcover]; exact Finset.mem_union_right _ hx
    have hb2 : M₂.pairs.biUnion (fun p => ({p.1, p.2} : Finset ℕ)) ⊆ S₂ := fun _ hx => by rw [M₂.hcover]; exact Finset.mem_union_right _ hx
    exact ⟨⟨M₁.hdisj_singles, hdisj.mono (disjointMatching_singles_subset M₁) hb2⟩,
      ⟨hdisj.symm.mono (disjointMatching_singles_subset M₂) hb1, M₂.hdisj_singles⟩⟩
  hcover := by rw [Finset.union_biUnion]; (conv_lhs => rw [M₁.hcover, M₂.hcover]); ext; simp only [Finset.mem_union]; tauto
theorem matchingMajorantCost_union (k : ℕ) {S₁ S₂ : Finset ℕ} {s : ℕ → ℝ} (hdisj : Disjoint S₁ S₂)
    (M₁ : DisjointOppositeMatching S₁ s) (M₂ : DisjointOppositeMatching S₂ s) :
    matchingMajorantCost k (disjointMatching_union hdisj M₁ M₂) = matchingMajorantCost k M₁ + matchingMajorantCost k M₂ := by
  have hp_disj : Disjoint M₁.pairs M₂.pairs := Finset.disjoint_left.mpr fun p h1 h2 =>
    Finset.disjoint_left.mp hdisj (disjointMatching_pair_subset M₁ h1 (Finset.mem_insert_self p.1 _))
      (disjointMatching_pair_subset M₂ h2 (Finset.mem_insert_self p.1 _))
  unfold matchingMajorantCost disjointMatching_union; dsimp only
  rw [Finset.sum_union hp_disj, Finset.sum_union (hdisj.mono (disjointMatching_singles_subset M₁) (disjointMatching_singles_subset M₂))]; ring
theorem disjoint_firstOwnerLayerFinset {n d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    Disjoint (firstOwnerLayerFinset n d₁) (firstOwnerLayerFinset n d₂) := by
  refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
  have h1 := Finset.mem_filter.mp hx1; obtain ⟨hx2_le, hxn⟩ := Finset.mem_Icc.mp h1.1; obtain ⟨hd1_2, hd1_dvd, _⟩ := h1.2
  exact Finset.disjoint_left.mp ((c08_c10_ownerLayer_laws hd1_2 ((Nat.le_of_dvd (by linarith) hd1_dvd).trans hxn) hx2_le).2.1 hne) hx1 hx2
theorem disjointMatching_pvenLayers_abs_sum_le (k n : ℕ) {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) {s : ℕ → ℝ}
    (M₁ : DisjointOppositeMatching (firstOwnerLayerFinset n d₁) s)
    (M₂ : DisjointOppositeMatching (firstOwnerLayerFinset n d₂) s) :
    |∑ m ∈ firstOwnerLayerFinset n d₁ ∪ firstOwnerLayerFinset n d₂, s m * h1Atom k m| ≤
      matchingMajorantCost k M₁ + matchingMajorantCost k M₂ := by
  have hdisj := disjoint_firstOwnerLayerFinset (n := n) hne
  simpa only [matchingMajorantCost_union k hdisj M₁ M₂] using disjointMatching_h1_abs_sum_le k (disjointMatching_union hdisj M₁ M₂)
theorem disjointMatching_pvenLayerFamily_abs_sum_le (k n : ℕ) (D : Finset ℕ) (s : ℕ → ℝ)
    (M : ∀ d : ℕ, DisjointOppositeMatching (firstOwnerLayerFinset n d) s) :
    |∑ m ∈ D.biUnion (firstOwnerLayerFinset n), s m * h1Atom k m| ≤ ∑ d ∈ D, matchingMajorantCost k (M d) := by
  rw [Finset.sum_biUnion fun _ _ _ _ hne => disjoint_firstOwnerLayerFinset hne]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => disjointMatching_h1_abs_sum_le k (M d))
theorem disjointMatching_extractedCompositeSet_abs_sum_le (k n : ℕ) (s : ℕ → ℝ)
    (M : ∀ d : ℕ, DisjointOppositeMatching (firstOwnerLayerFinset n d) s) :
    |∑ m ∈ extractedCompositeSet n, s m * h1Atom k m| ≤
      ∑ d ∈ Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec n), matchingMajorantCost k (M d) :=
  disjointMatching_pvenLayerFamily_abs_sum_le k n _ s M
noncomputable def truncWeight (k n : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℝ := if i < n then (k : ℝ) / (a i : ℝ) ^ 4 else 0
def prefixImbalance (s : ℕ → ℝ) (a : ℕ → ℕ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range (i + 1), s (a j)
theorem abel_summation_eq (c f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, c i * f i) =
      (∑ i ∈ Finset.range n, (f i - f (i + 1)) * (∑ j ∈ Finset.range (i + 1), c j)) + f n * (∑ j ∈ Finset.range n, c j) := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ c n]; ring
theorem abel_weighted_prefix_imbalance_bound (k n : ℕ) (s : ℕ → ℝ) (a : ℕ → ℕ)
    (ha_pos : ∀ i < n, 1 ≤ a i) (ha_mono : StrictMonoOn a (Set.Iio n)) :
    |∑ i ∈ Finset.range n, s (a i) * h1Atom k (a i)| ≤
      ∑ i ∈ Finset.range n, (truncWeight k n a i - truncWeight k n a (i + 1)) * |prefixImbalance s a i| := by
  let f : ℕ → ℝ := fun i => if i < n then h1Atom k (a i) else 0
  have h1 : (∑ i ∈ Finset.range n, s (a i) * h1Atom k (a i)) = ∑ i ∈ Finset.range n, s (a i) * f i :=
    Finset.sum_congr rfl fun i hi => by simp [f, Finset.mem_range.mp hi]
  rw [h1, abel_summation_eq (fun i => s (a i)) f n]; simp only [f, lt_irrefl, ↓reduceIte, zero_mul, add_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hin : i < n := Finset.mem_range.mp hi
  have hdiff : 0 ≤ f i - f (i + 1) ∧ f i - f (i + 1) ≤ truncWeight k n a i - truncWeight k n a (i + 1) := by
    by_cases hi1 : i + 1 < n
    · obtain ⟨hlo, hhi⟩ := h1Atom_monotone_pair_diff k (ha_pos i hin) (ha_mono hin hi1 (Nat.lt_succ_self i))
      simp only [f, truncWeight, hin, hi1, ↓reduceIte]
      exact ⟨hlo, by linarith [show (k : ℝ) * (1 / (a i : ℝ) ^ 4 - 1 / (a (i + 1) : ℝ) ^ 4) = (k : ℝ) / (a i : ℝ) ^ 4 - (k : ℝ) / (a (i + 1) : ℝ) ^ 4 by ring]⟩
    · obtain ⟨hlo, hhi⟩ := h1Atom_nonneg_and_le k (ha_pos i hin); simp only [f, truncWeight, hin, hi1, ↓reduceIte, sub_zero]; exact ⟨hlo, hhi⟩
  change |(f i - f (i + 1)) * prefixImbalance s a i| ≤ _
  rw [abs_mul, abs_of_nonneg hdiff.1]; exact mul_le_mul_of_nonneg_right hdiff.2 (abs_nonneg _)
private theorem sum_Ico_sub_eq (w : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) :
    (∑ i ∈ Finset.Ico u v, (w i - w (i + 1))) = w u - w v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv; clear huv
  induction d with | zero => simp | succ d ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right u d), ih]; ring
private theorem truncWeight_step_nonneg (k n : ℕ) (a : ℕ → ℕ)
    (ha_pos : ∀ i < n, 1 ≤ a i) (ha_mono : StrictMonoOn a (Set.Iio n)) {i : ℕ} (hi : i < n) :
    0 ≤ truncWeight k n a i - truncWeight k n a (i + 1) := by
  by_cases hi1 : i + 1 < n
  · simp only [truncWeight, hi, hi1, ↓reduceIte]; have ha1 : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast ha_pos i hi
    have hpow : (a i : ℝ) ^ 4 ≤ (a (i + 1) : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_of_lt (ha_mono hi hi1 (Nat.lt_succ_self i))) 4
    linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg k) (show (0 : ℝ) < (a i : ℝ) ^ 4 by positivity) hpow]
  · simp only [truncWeight, hi, hi1, ↓reduceIte, sub_zero]; positivity
theorem disjointMatching_cost_ge_weighted_prefix_imbalance (k n : ℕ) (s : ℕ → ℝ) (a : ℕ → ℕ)
    (ha_pos : ∀ i < n, 1 ≤ a i) (ha_mono : StrictMonoOn a (Set.Iio n))
    (M : DisjointOppositeMatching (Finset.image a (Finset.range n)) s) :
    (∑ i ∈ Finset.range n, (truncWeight k n a i - truncWeight k n a (i + 1)) * |prefixImbalance s a i|) ≤
      matchingMajorantCost k M := by
  let S := Finset.image a (Finset.range n); let Δ : ℕ → ℝ := fun i => truncWeight k n a i - truncWeight k n a (i + 1)
  have hcut : ∀ i ∈ Finset.range n, |prefixImbalance s a i| ≤
      (∑ p ∈ M.pairs, if p.1 ≤ a i ∧ a i < p.2 then (1 : ℝ) else 0) + ∑ x ∈ M.singles, if x ≤ a i then (1 : ℝ) else 0 := fun i hi => by
    have hin : i < n := Finset.mem_range.mp hi; let P := Finset.image a (Finset.range (i + 1))
    have hP_iff : ∀ y ∈ S, y ∈ P ↔ y ≤ a i := fun y hy => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy; have hjn : j < n := Finset.mem_range.mp hj
      refine ⟨fun hmem => ?_, fun hle => Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le ((ha_mono.le_iff_le hjn hin).mp hle)), rfl⟩⟩
      obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hmem; have hj'n : j' < n := lt_of_lt_of_le (Finset.mem_range.mp hj') (Nat.succ_le_of_lt hin)
      rw [← ha_mono.injOn hj'n hjn heq]; exact (ha_mono.le_iff_le hj'n hin).mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'))
    have hpre : prefixImbalance s a i = ∑ y ∈ S, if y ∈ P then s y else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_of_lt hin))),
        Finset.sum_image (fun _ hx _ hy hxy => ha_mono.injOn
          (lt_of_lt_of_le (Finset.mem_range.mp hx) (Nat.succ_le_of_lt hin))
          (lt_of_lt_of_le (Finset.mem_range.mp hy) (Nat.succ_le_of_lt hin)) hxy)]; rfl
    rw [hpre, disjointMatching_sum_eq M (fun y => if y ∈ P then s y else 0)]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [if_congr (hP_iff p.1 (disjointMatching_pair_subset M hp (Finset.mem_insert_self _ _))) rfl rfl,
        if_congr (hP_iff p.2 (disjointMatching_pair_subset M hp (by simp))) rfl rfl]
      by_cases h1 : p.1 ≤ a i
      · by_cases h2 : p.2 ≤ a i
        · simp [h1, h2, not_lt.mpr h2, (M.hpairs_sign p hp).2]
        · simp [h1, h2, lt_of_not_ge h2, (M.hpairs_sign p hp).1]
      · simp [h1, show ¬ (p.2 ≤ a i) from fun h2 => h1 (le_of_lt (lt_of_lt_of_le (M.hpairs_lt p hp) h2))]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
      rw [if_congr (hP_iff x (disjointMatching_singles_subset M hx)) rfl rfl]; split_ifs; exact M.hsingles_sign x hx; simp
  have hstep : (∑ i ∈ Finset.range n, Δ i * |prefixImbalance s a i|) ≤
      (∑ i ∈ Finset.range n, ∑ p ∈ M.pairs, if p.1 ≤ a i ∧ a i < p.2 then Δ i else 0) +
        ∑ i ∈ Finset.range n, ∑ x ∈ M.singles, if x ≤ a i then Δ i else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i hi => (mul_le_mul_of_nonneg_left (hcut i hi)
      (truncWeight_step_nonneg k n a ha_pos ha_mono (Finset.mem_range.mp hi))).trans_eq ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]; congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  refine hstep.trans_eq ?_; rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range n) (t := M.singles)]
  unfold matchingMajorantCost; congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨i₁, hi₁, h1⟩ := Finset.mem_image.mp (disjointMatching_pair_subset M hp (Finset.mem_insert_self p.1 _))
    obtain ⟨i₂, hi₂, h2⟩ := Finset.mem_image.mp (disjointMatching_pair_subset M hp (Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)))
    have hi₁n : i₁ < n := Finset.mem_range.mp hi₁; have hi₂n : i₂ < n := Finset.mem_range.mp hi₂
    have hlt12 : i₁ < i₂ := (ha_mono.lt_iff_lt hi₁n hi₂n).mp (h1.symm ▸ h2.symm ▸ M.hpairs_lt p hp)
    have hflt : (Finset.range n).filter (fun i => p.1 ≤ a i ∧ a i < p.2) = Finset.Ico i₁ i₂ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      exact ⟨fun ⟨hin, hle, hlt⟩ => ⟨(ha_mono.le_iff_le hi₁n hin).mp (h1 ▸ hle), (ha_mono.lt_iff_lt hin hi₂n).mp (h2 ▸ hlt)⟩,
        fun ⟨hle, hlt⟩ => ⟨lt_trans hlt hi₂n, h1 ▸ (ha_mono.le_iff_le hi₁n (lt_trans hlt hi₂n)).mpr hle,
          h2 ▸ (ha_mono.lt_iff_lt (lt_trans hlt hi₂n) hi₂n).mpr hlt⟩⟩
    rw [← Finset.sum_filter, hflt, sum_Ico_sub_eq (truncWeight k n a) (le_of_lt hlt12)]
    simp only [truncWeight, hi₁n, hi₂n, ↓reduceIte, h1, h2]; ring
  · refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨i₀, hi₀, h0⟩ := Finset.mem_image.mp (disjointMatching_singles_subset M hx); have hi₀n : i₀ < n := Finset.mem_range.mp hi₀
    have hflt : (Finset.range n).filter (fun i => x ≤ a i) = Finset.Ico i₀ n := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      exact ⟨fun ⟨hin, hle⟩ => ⟨(ha_mono.le_iff_le hi₀n hin).mp (h0 ▸ hle), hin⟩, fun ⟨hle, hin⟩ => ⟨hin, h0 ▸ (ha_mono.le_iff_le hi₀n hin).mpr hle⟩⟩
    rw [← Finset.sum_filter, hflt, sum_Ico_sub_eq (truncWeight k n a) (le_of_lt hi₀n)]
    simp only [truncWeight, hi₀n, lt_irrefl, ↓reduceIte, sub_zero, h0]

/-! ## Section 3: `ℚ(ζ_12)` Reflections, `χ_{-3}(2b) = -χ_{-3}(b)` & Even-Lift Budget (`Run 21 A2`) -/

private theorem abs_chi4Nat_le_one (n : ℕ) : |(chi4Nat n : ℝ)| ≤ 1 := by unfold chi4Nat; split_ifs <;> norm_num
private theorem abs_chiNeg3Nat_le_one (n : ℕ) : |(chiNeg3Nat n : ℝ)| ≤ 1 := by unfold chiNeg3Nat chi3Int; split_ifs <;> norm_num
private theorem abs_chiPos12Nat_le_one (n : ℕ) : |(chiPos12Nat n : ℝ)| ≤ 1 := by
  unfold chiPos12Nat; push_cast; rw [abs_mul]
  exact (mul_le_mul (abs_chi4Nat_le_one n) (abs_chiNeg3Nat_le_one n) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
private theorem mul2_inj {a b : ℕ} (h : 2 * a = 2 * b) : a = b := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h
theorem cyclotomic12_reflection_h1_pair_bounds (k : ℕ) :
    (∀ {A r : ℕ}, 12 ∣ A → 1 ≤ r → 2 * r < A →
      |(chi4Nat r : ℝ) * h1Atom k r + (chi4Nat (A - r) : ℝ) * h1Atom k (A - r)| ≤ (k : ℝ) * (1 / (r : ℝ) ^ 4 - 1 / ((A - r : ℕ) : ℝ) ^ 4) ∧
      |(chiNeg3Nat r : ℝ) * h1Atom k r + (chiNeg3Nat (A - r) : ℝ) * h1Atom k (A - r)| ≤ (k : ℝ) * (1 / (r : ℝ) ^ 4 - 1 / ((A - r : ℕ) : ℝ) ^ 4)) ∧
    (∀ {M r : ℕ}, M % 12 = 6 → 1 ≤ r → 2 * r < M →
      |(chiNeg3Nat r : ℝ) * h1Atom k r + (chiNeg3Nat (M - r) : ℝ) * h1Atom k (M - r)| ≤ (k : ℝ) * (1 / (r : ℝ) ^ 4 - 1 / ((M - r : ℕ) : ℝ) ^ 4) ∧
      |(chiPos12Nat r : ℝ) * h1Atom k r + (chiPos12Nat (M - r) : ℝ) * h1Atom k (M - r)| ≤ (k : ℝ) * (1 / (r : ℝ) ^ 4 - 1 / ((M - r : ℕ) : ℝ) ^ 4)) ∧
    (∀ {r : ℕ}, 1 ≤ r →
      |(chi4Nat r : ℝ) * h1Atom k r + (chi4Nat (r + 6) : ℝ) * h1Atom k (r + 6)| ≤ (k : ℝ) * (1 / (r : ℝ) ^ 4 - 1 / ((r + 6 : ℕ) : ℝ) ^ 4) ∧
      |(chiPos12Nat r : ℝ) * h1Atom k r + (chiPos12Nat (r + 6) : ℝ) * h1Atom k (r + 6)| ≤ (k : ℝ) * (1 / (r : ℝ) ^ 4 - 1 / ((r + 6 : ℕ) : ℝ) ^ 4)) := by
  refine ⟨fun {A r} hA hr1 h2r => ?_, fun {M r} hM hr1 h2r => ?_, fun {r} hr1 => ?_⟩
  · have hlt : r < A - r := Nat.lt_sub_of_add_lt (by linarith); have href := klein4_div12_reflect (r := r) hA (by linarith)
    exact ⟨opposite_sign_h1Atom_pair_bound k hr1 hlt (abs_chi4Nat_le_one r) (by exact_mod_cast href.2.2.1),
      opposite_sign_h1Atom_pair_bound k hr1 hlt (abs_chiNeg3Nat_le_one r) (by exact_mod_cast href.2.2.2.1)⟩
  · have hlt : r < M - r := Nat.lt_sub_of_add_lt (by linarith); have href := klein4_sixMod12_reflect (r := r) hM (by linarith)
    exact ⟨opposite_sign_h1Atom_pair_bound k hr1 hlt (abs_chiNeg3Nat_le_one r) (by exact_mod_cast href.2.2.2.1),
      opposite_sign_h1Atom_pair_bound k hr1 hlt (abs_chiPos12Nat_le_one r) (by exact_mod_cast href.2.2.2.2)⟩
  · have hsh := klein4_add6_shift r
    exact ⟨opposite_sign_h1Atom_pair_bound k hr1 (by linarith) (abs_chi4Nat_le_one r) (by exact_mod_cast hsh.2.2.1),
      opposite_sign_h1Atom_pair_bound k hr1 (by linarith) (abs_chiPos12Nat_le_one r) (by exact_mod_cast hsh.2.2.2.2)⟩
theorem chiNeg3Nat_two_mul (b : ℕ) : chiNeg3Nat (2 * b) = -chiNeg3Nat b := by
  unfold chiNeg3Nat chi3Int
  have h1 : ((2 * b : ℕ) : ℤ) % 3 = (((2 * (b % 3)) % 3 : ℕ) : ℤ) := by exact_mod_cast (by rw [Nat.mul_mod] : (2 * b) % 3 = (2 * (b % 3)) % 3)
  rw [h1, show (b : ℤ) % 3 = ((b % 3 : ℕ) : ℤ) from rfl]
  match hr : b % 3, Nat.mod_lt b (by norm_num : 0 < 3) with | 0, _ | 1, _ | 2, _ => norm_num | _ + 3, hlt => exact False.elim (by linarith)
theorem mobius_mul_chiNeg3_two_mul (m : ℤ) (b : ℕ) :
    (-m) * chiNeg3Nat (2 * b) = m * chiNeg3Nat b ∧ (((-m : ℤ) : ℝ) * (chiNeg3Nat (2 * b) : ℝ) = (m : ℝ) * (chiNeg3Nat b : ℝ)) := by
  rw [chiNeg3Nat_two_mul]; exact ⟨by ring, by push_cast; ring⟩
def evenLiftMatching {B : Finset ℕ} {s_odd s_even : ℕ → ℝ}
    (M : DisjointOppositeMatching B s_odd) (heq : ∀ b ∈ B, s_even (2 * b) = s_odd b) :
    DisjointOppositeMatching (B.image (fun b => 2 * b)) s_even where
  pairs := M.pairs.image (fun p => (2 * p.1, 2 * p.2))
  singles := M.singles.image (fun x => 2 * x)
  hpairs_pos p hp := by obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp; linarith [M.hpairs_pos q hq]
  hpairs_lt p hp := by obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp; linarith [M.hpairs_lt q hq]
  hsingles_pos x hx := by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; linarith [M.hsingles_pos y hy]
  hpairs_sign p hp := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [heq q.1 (disjointMatching_pair_subset M hq (by simp)), heq q.2 (disjointMatching_pair_subset M hq (by simp))]; exact M.hpairs_sign q hq
  hsingles_sign x hx := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx; rw [heq y (disjointMatching_singles_subset M hy)]; exact M.hsingles_sign y hy
  hpairs_disj p₁ hp₁ p₂ hp₂ hne := by
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hp₁; obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hp₂
    have hqne : q₁ ≠ q₂ := fun h => hne (by rw [h])
    refine Finset.disjoint_left.mpr fun _ hz1 hz2 => ?_; simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    have hm : ∀ {x : ℕ}, x ∈ ({q₁.1, q₁.2} : Finset ℕ) → (2 * x = 2 * q₂.1 ∨ 2 * x = 2 * q₂.2) → False :=
      fun hx h2 => Finset.disjoint_left.mp (M.hpairs_disj hq₁ hq₂ hqne) hx (h2.elim (fun h => by rw [mul2_inj h]; simp) (fun h => by rw [mul2_inj h]; simp))
    exact hz1.elim (fun h => hm (by simp) (h ▸ hz2)) (fun h => hm (by simp) (h ▸ hz2))
  hdisj_singles := Finset.disjoint_left.mpr fun _ hzs hzp => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hzs; obtain ⟨_, hp, hzp'⟩ := Finset.mem_biUnion.mp hzp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hzp'
    rcases hzp' with h | h <;> exact Finset.disjoint_left.mp M.hdisj_singles hy (Finset.mem_biUnion.mpr ⟨q, hq, by rw [mul2_inj h]; simp⟩)
  hcover := by
    ext z; simp only [Finset.mem_image, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h => h.elim (fun ⟨y, hy, h⟩ => ⟨y, disjointMatching_singles_subset M hy, h⟩)
      (fun ⟨_, ⟨q, hq, rfl⟩, hz⟩ => hz.elim (fun h => ⟨q.1, disjointMatching_pair_subset M hq (by simp), h.symm⟩)
        (fun h => ⟨q.2, disjointMatching_pair_subset M hq (by simp), h.symm⟩))⟩
    rintro ⟨b, hb, rfl⟩; rw [M.hcover] at hb
    rcases Finset.mem_union.mp hb with hbs | hbp
    · exact Or.inl ⟨b, hbs, rfl⟩
    · obtain ⟨q, hq, hbq⟩ := Finset.mem_biUnion.mp hbp; simp only [Finset.mem_insert, Finset.mem_singleton] at hbq
      exact Or.inr ⟨(2 * q.1, 2 * q.2), ⟨q, hq, rfl⟩, hbq.elim (fun h => Or.inl (by rw [h])) (fun h => Or.inr (by rw [h]))⟩
theorem matchingMajorantCost_evenLift (k : ℕ) {B : Finset ℕ} {s_odd s_even : ℕ → ℝ}
    (M : DisjointOppositeMatching B s_odd) (heq : ∀ b ∈ B, s_even (2 * b) = s_odd b) :
    matchingMajorantCost k (evenLiftMatching M heq) = (1 / 16 : ℝ) * matchingMajorantCost k M := by
  have hinj2 : Set.InjOn (fun p : ℕ × ℕ => (2 * p.1, 2 * p.2)) (M.pairs : Set (ℕ × ℕ)) := fun _ _ _ _ h => by
    injection h with h1 h2; exact Prod.ext (mul2_inj h1) (mul2_inj h2)
  unfold matchingMajorantCost evenLiftMatching; dsimp only
  rw [Finset.sum_image hinj2, Finset.sum_image fun _ _ _ _ h => mul2_inj h, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem cyclotomic_chiNeg3_odd_evenLift_budget_bound (k : ℕ) {U : ℕ} (hU : 1 ≤ U)
    {S_odd B_odd : Finset ℕ} (hodd : ∀ n ∈ S_odd, n % 2 = 1) (mu : ℕ → ℤ) (s : ℕ → ℝ)
    (hs_even : ∀ b ∈ B_odd, s (2 * b) = ((-mu b : ℤ) : ℝ) * (chiNeg3Nat (2 * b) : ℝ))
    (hs_tail : ∀ m : ℕ, |s (U + 1 + m)| ≤ 1) (M_odd : DisjointOppositeMatching S_odd s)
    (M_even : DisjointOppositeMatching (B_odd.image (fun b => 2 * b)) s) :
    |(∑ n ∈ S_odd, s n * h1Atom k n) + (∑ b ∈ B_odd, (mu b : ℝ) * (chiNeg3Nat b : ℝ) * h1Atom k (2 * b)) +
        (∑' m : ℕ, s (U + 1 + m) * h1Atom k (U + 1 + m))| ≤
      matchingMajorantCost k M_odd + matchingMajorantCost k M_even + (k : ℝ) / (3 * (U : ℝ) ^ 3) := by
  have hdisj : Disjoint S_odd (B_odd.image (fun b => 2 * b)) := Finset.disjoint_left.mpr fun _ hxo hxe => by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hxe; have h1 := hodd (2 * b) hxo; rw [Nat.mul_mod_right] at h1; norm_num at h1
  have heven_sum : (∑ b ∈ B_odd, (mu b : ℝ) * (chiNeg3Nat b : ℝ) * h1Atom k (2 * b)) =
      ∑ n ∈ B_odd.image (fun b => 2 * b), s n * h1Atom k n := by
    rw [Finset.sum_image fun _ _ _ _ h => mul2_inj h]
    exact Finset.sum_congr rfl fun b hb => by rw [hs_even b hb, (mobius_mul_chiNeg3_two_mul (mu b) b).2]
  rw [heven_sum, ← Finset.sum_union hdisj]
  refine (abs_add_le _ _).trans (add_le_add ?_ (abs_tsum_signed_h1Atom_tail_le k hU hs_tail))
  simpa only [matchingMajorantCost_union k hdisj M_odd M_even] using disjointMatching_h1_abs_sum_le k (disjointMatching_union hdisj M_odd M_even)
theorem cyclotomic_chiNeg3_odd_evenLift_sixteenth_bound (k : ℕ) {U : ℕ} (hU : 1 ≤ U)
    {S_odd B_odd : Finset ℕ} (hodd : ∀ n ∈ S_odd, n % 2 = 1) (mu : ℕ → ℤ) (s : ℕ → ℝ)
    (hs_even : ∀ b ∈ B_odd, s (2 * b) = ((-mu b : ℤ) : ℝ) * (chiNeg3Nat (2 * b) : ℝ))
    (hs_tail : ∀ m : ℕ, |s (U + 1 + m)| ≤ 1) (M_odd : DisjointOppositeMatching S_odd s)
    (M_B : DisjointOppositeMatching B_odd (fun b => (mu b : ℝ) * (chiNeg3Nat b : ℝ))) :
    |(∑ n ∈ S_odd, s n * h1Atom k n) + (∑ b ∈ B_odd, (mu b : ℝ) * (chiNeg3Nat b : ℝ) * h1Atom k (2 * b)) +
        (∑' m : ℕ, s (U + 1 + m) * h1Atom k (U + 1 + m))| ≤
      matchingMajorantCost k M_odd + (1 / 16 : ℝ) * matchingMajorantCost k M_B + (k : ℝ) / (3 * (U : ℝ) ^ 3) := by
  have heq : ∀ b ∈ B_odd, s (2 * b) = (mu b : ℝ) * (chiNeg3Nat b : ℝ) := fun b hb => by rw [hs_even b hb, (mobius_mul_chiNeg3_two_mul (mu b) b).2]
  simpa only [matchingMajorantCost_evenLift k M_B heq] using
    cyclotomic_chiNeg3_odd_evenLift_budget_bound k hU hodd mu s hs_even hs_tail M_odd (evenLiftMatching M_B heq)

/-! ## Section 4: Exact Dyadic Critical-Scale AM-GM Horizon Law (Pure-`ℝ`, Zero Fractional Powers) -/

theorem dyadic_critical_scale_am_gm {c₁ c₂ L k : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hL : 0 < L) (hk : 0 < k) :
    2 * Real.sqrt (c₁ * c₂) ≤ c₁ * (Real.sqrt L / Real.sqrt (Real.sqrt k)) + c₂ * (Real.sqrt (Real.sqrt k) / Real.sqrt L) := by
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL; have hsk : 0 < Real.sqrt (Real.sqrt k) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hk)
  set A := c₁ * (Real.sqrt L / Real.sqrt (Real.sqrt k)); set B := c₂ * (Real.sqrt (Real.sqrt k) / Real.sqrt L)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hAB : A * B = c₁ * c₂ := by dsimp only [A, B]; field_simp
  have hexp : (Real.sqrt A - Real.sqrt B) ^ 2 = A - 2 * Real.sqrt (c₁ * c₂) + B := by
    rw [sub_sq, Real.sq_sqrt hA, Real.sq_sqrt hB, mul_assoc, ← Real.sqrt_mul hA, hAB]
  linarith [sq_nonneg (Real.sqrt A - Real.sqrt B)]
theorem dyadic_critical_scale_am_gm_eq_at_optimum {c₁ c₂ L k : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hk : 0 < k) (hL : L = (c₂ / c₁) * Real.sqrt k) :
    c₁ * (Real.sqrt L / Real.sqrt (Real.sqrt k)) + c₂ * (Real.sqrt (Real.sqrt k) / Real.sqrt L) = 2 * Real.sqrt (c₁ * c₂) := by
  have hs1 : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁; have hs2 : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
  have hsk : 0 < Real.sqrt (Real.sqrt k) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hk)
  have hsqrtL : Real.sqrt L = (Real.sqrt c₂ / Real.sqrt c₁) * Real.sqrt (Real.sqrt k) := by
    rw [hL, Real.sqrt_mul (by positivity), Real.sqrt_div (le_of_lt hc₂)]
  have h1 : c₁ * (Real.sqrt L / Real.sqrt (Real.sqrt k)) = Real.sqrt (c₁ * c₂) := by
    rw [hsqrtL, Real.sqrt_mul (le_of_lt hc₁)]; field_simp; nlinarith [Real.mul_self_sqrt (le_of_lt hc₁)]
  have h2 : c₂ * (Real.sqrt (Real.sqrt k) / Real.sqrt L) = Real.sqrt (c₁ * c₂) := by
    rw [hsqrtL, Real.sqrt_mul (le_of_lt hc₁)]; field_simp; nlinarith [Real.mul_self_sqrt (le_of_lt hc₂)]
  linarith

end

end ExactFlickerTheorem.RiemannHypothesis.Research.CyclotomicDisjointPvenPairingAndHorizonBridge
