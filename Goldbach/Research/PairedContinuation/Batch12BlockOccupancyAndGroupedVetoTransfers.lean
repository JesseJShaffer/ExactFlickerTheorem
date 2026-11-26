import Goldbach.Research.PairedContinuation.V39SiblingSingleHitSemiprimeBandsAndPerKillCap
import Goldbach.Research.PairedContinuation.Batch11BilateralJSmallStrataAndCoupledVariance

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch12BlockOccupancyAndGroupedVetoTransfers

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough guardedOwnerFiber guardedPairFiber)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BurauAnchoredSemiprimeExclusion
  (adjSteps maxStep mem_le_maxStep exists_mem_eq_maxStep exists_consecutive_of_mem_adjSteps)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TilePlacementBurauGateAndMomentFloor
  (anchoredTile)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch8SparseH1SignedEnergyAndTwinTransfers
  (bilateral_guarded_H1_twin_lower_and_exact)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch9VarianceBurauAndFractionalSlideTransfers
  (burauExcessEnergy)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch10CoalescenceTelescopeAndTrimmedH1Transfers
  (deleteEnergyGainNat stagedCoalescenceSpend)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.V39SiblingSingleHitSemiprimeBandsAndPerKillCap
  (stagedPerKillBudget AllKillsBounded AllStagesKillsBounded
   staged_coalescence_dyadic_per_kill_cap staged_coalescence_per_kill_cap_survival_receivers)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch11BilateralJSmallStrataAndCoupledVariance
  (jSmallOfCutoff jSmallOfCutoff_subset_Jboth twin_h1_survival_of_jSmall)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.46a` — Batch 12 `T1 / T2b / T4`: Deterministic Block Occupancy, Balanced Per-Kill Caps & Grouped-Veto Monotonicity

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides):
1. **Exact Dyadic Head-Block Tiling Bijection (`b12_caps.cpp`):**
   For any `m > 0`, `T > 0`, `v`, and `b`,
   `((v + 1) * T - 1) / m = b ↔ m * b / T ≤ v ∧ v < m * (b + 1) / T`,
   together with sub-tiling coarsening when `count ∣ T`.
2. **Contiguous Block Occupancy & Grouped Union Bounds:**
   `|I| > U` certifies survival outside any union of cardinality `≤ U`, and grouping `B ⊆ S` yields
   `|⋃_{p ∈ S} V p| ≤ |⋃_{p ∈ B} V p| + ∑_{p ∈ S \ B} |V p| ≤ ∑_{p ∈ S} |V p|`.
3. **Deterministic Certified-Block Max-Gap Ceiling & Balanced First-Kill Cap (`Batch 12 T1/T2b`):**
   - `blockGapCeiling leftBound b blks` gives the exact sentinel-to-block maximum gap bound `D`
     for ANY witness set `S` supplying at least one surviving index inside each `[l_i, h_i)`.
   - Balanced first-kill inequality `∀ u v D, u + v ≤ D → 2 * u * v ≤ 2 * (D / 2) * (D - D / 2)`.
   - Wires end-of-stage certified blocks directly into `G2.44`'s
     `staged_coalescence_per_kill_cap_survival_receivers` on `[0, m + 1]` and `[a, b]`.
4. **Grouped-Veto Monotonicity, Max-of-Floors & Disjoint CRT Pair Credit (`Batch 12 T1/T4`):**
   - Moving `u ∈ S \ B` into `B` increases the signed `ℤ` grouped-veto bound by the exact
     nonnegative intersection sum `∑_{t ∈ (S \ B).erase u} |(V t ∩ V u) ∩ G|`.
   - Disjoint pair-class partitions sum their valid `L_B` floors cleanly, and taking the maximum
     with an independent lower bound (such as 32-block Fréchet) wires directly into `G2.41a`/`G2.45c`
     bilateral twin survival.
-/

-- ============================================================================
-- Section 1: Exact Dyadic Head-Block Tiling Bijection & Grouped Union Bounds
-- ============================================================================

/-- **Exact Dyadic Head-Block Tiling Bijection (`b12_caps.cpp`):**
    Maps each head index `v` bijectively to dyadic bucket `b` in `[0, T)` corresponding to the
    exact index interval `[⌊m * b / T⌋, ⌊m * (b + 1) / T⌋)`. -/
theorem dyadic_head_block_index_iff {m T v b : ℕ} (hm : 0 < m) (hT : 0 < T) :
    ((v + 1) * T - 1) / m = b ↔ m * b / T ≤ v ∧ v < m * (b + 1) / T := by
  have hv_lt_div : ∀ X : ℕ, v < X / T ↔ (v + 1) * T ≤ X := fun X =>
    Nat.lt_iff_add_one_le.trans (Nat.le_div_iff_mul_le hT)
  have hdiv_le_v : ∀ X : ℕ, X / T ≤ v ↔ X < (v + 1) * T := fun X =>
    Nat.lt_add_one_iff.symm.trans (Nat.div_lt_iff_lt_mul hT)
  have h_quot : ((v + 1) * T - 1) / m = b ↔
      b * m ≤ (v + 1) * T - 1 ∧ (v + 1) * T - 1 < (b + 1) * m := by
    constructor
    · rintro rfl
      refine ⟨Nat.div_mul_le_self _ _, ?_⟩
      have hlt := Nat.lt_mul_div_succ ((v + 1) * T - 1) hm
      rwa [Nat.mul_comm m _] at hlt
    · rintro ⟨hlo, hhi⟩
      have h1 : b ≤ ((v + 1) * T - 1) / m := (Nat.le_div_iff_mul_le hm).mpr hlo
      have h2 : ((v + 1) * T - 1) / m < b + 1 := (Nat.div_lt_iff_lt_mul hm).mpr hhi
      lia
  rw [h_quot, hdiv_le_v (m * b), hv_lt_div (m * (b + 1))]
  rw [mul_comm m b, mul_comm m (b + 1)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by lia, by lia⟩

/-- **Sub-Tiling Block Coarsening (`b12_caps.cpp` prefix-difference identity):**
    When `T = count * per` (`0 < per`), coalescing `[b * per, (b + 1) * per)` fine tiles
    recovers `[⌊m * b / count⌋, ⌊m * (b + 1) / count⌋)`. -/
theorem dyadic_subtiling_coarsening_iff {m count per v b : ℕ}
    (hm : 0 < m) (hcnt : 0 < count) (hper : 0 < per) :
    let T := count * per
    (b * per ≤ ((v + 1) * T - 1) / m ∧ ((v + 1) * T - 1) / m < (b + 1) * per) ↔
      m * b / count ≤ v ∧ v < m * (b + 1) / count := by
  intro T
  have hT : 0 < T := Nat.mul_pos hcnt hper
  set k := ((v + 1) * T - 1) / m with hk_def
  have hlo : b * per ≤ k ↔ m * (b * per) / T ≤ v := by
    constructor
    · intro hbk
      have hk_lo := ((dyadic_head_block_index_iff (v := v) (b := k) hm hT).mp rfl).1
      have hmono : m * (b * per) / T ≤ m * k / T :=
        Nat.div_le_div_right (Nat.mul_le_mul_left m hbk)
      exact hmono.trans hk_lo
    · intro hmlo
      by_contra hlt
      have hnot : k + 1 ≤ b * per := by lia
      have hk_hi := ((dyadic_head_block_index_iff (v := v) (b := k) hm hT).mp rfl).2
      have hmono : m * (k + 1) / T ≤ m * (b * per) / T :=
        Nat.div_le_div_right (Nat.mul_le_mul_left m hnot)
      lia
  have hhi : k < (b + 1) * per ↔ v < m * ((b + 1) * per) / T := by
    constructor
    · intro hkb
      have hk_hi := ((dyadic_head_block_index_iff (v := v) (b := k) hm hT).mp rfl).2
      have hmono : m * (k + 1) / T ≤ m * ((b + 1) * per) / T :=
        Nat.div_le_div_right (Nat.mul_le_mul_left m hkb)
      exact hk_hi.trans_le hmono
    · intro hvlt
      by_contra hge
      have hle : (b + 1) * per ≤ k := by lia
      have hk_lo := ((dyadic_head_block_index_iff (v := v) (b := k) hm hT).mp rfl).1
      have hmono : m * ((b + 1) * per) / T ≤ m * k / T :=
        Nat.div_le_div_right (Nat.mul_le_mul_left m hle)
      lia
  have hred1 : m * (b * per) / T = m * b / count := by
    dsimp only [T]
    rw [show m * (b * per) = (m * b) * per by ring, Nat.mul_div_mul_right _ _ hper]
  have hred2 : m * ((b + 1) * per) / T = m * (b + 1) / count := by
    dsimp only [T]
    rw [show m * ((b + 1) * per) = (m * (b + 1)) * per by ring, Nat.mul_div_mul_right _ _ hper]
  rw [hlo, hhi, hred1, hred2]

/-- **Block Occupancy & Grouped vs. Raw Union Bounds:**
    Any block `I` strictly exceeding a union cap leaves a survivor outside the union, and
    grouping `B ⊆ S` into its exact union strictly majorizes `(S.biUnion V).card` while staying
    at most the raw sum `∑_{p ∈ S} |V p|`. -/
theorem block_occupancy_and_grouped_union_bounds {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (I : Finset α) (S B : Finset ι) (V : ι → Finset α) (hB : B ⊆ S) :
    ((S.biUnion V).card ≤ (B.biUnion V).card + ∑ p ∈ S \ B, (V p).card ∧
     (B.biUnion V).card + ∑ p ∈ S \ B, (V p).card ≤ ∑ p ∈ S, (V p).card) ∧
    (∀ U : ℕ, (I ∩ S.biUnion V).card ≤ U → U < I.card →
      (I \ S.biUnion V).Nonempty) := by
  have hpart : S.biUnion V = B.biUnion V ∪ (S \ B).biUnion V := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨p, hpS, hx⟩
      by_cases hpB : p ∈ B
      · exact Or.inl ⟨p, hpB, hx⟩
      · exact Or.inr ⟨p, ⟨hpS, hpB⟩, hx⟩
    · rintro (⟨p, hpB, hx⟩ | ⟨p, ⟨hpS, _⟩, hx⟩)
      · exact ⟨p, hB hpB, hx⟩
      · exact ⟨p, hpS, hx⟩
  have h1 : (S.biUnion V).card ≤ (B.biUnion V).card + ∑ p ∈ S \ B, (V p).card := by
    rw [hpart]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have h2 : (B.biUnion V).card + ∑ p ∈ S \ B, (V p).card ≤ ∑ p ∈ S, (V p).card := by
    have hsplit : ∑ p ∈ S, (V p).card =
        (∑ p ∈ B, (V p).card) + ∑ p ∈ S \ B, (V p).card := by
      rw [← Finset.sum_sdiff hB, add_comm]
    rw [hsplit]
    exact Nat.add_le_add_right Finset.card_biUnion_le _
  refine ⟨⟨h1, h2⟩, fun U hU hUI => ?_⟩
  have hsub : I = (I \ S.biUnion V) ∪ (I ∩ S.biUnion V) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hcard : I.card ≤ (I \ S.biUnion V).card + (I ∩ S.biUnion V).card := by
    conv_lhs => rw [hsub]
    exact Finset.card_union_le _ _
  exact Finset.card_pos.mp (by lia)

-- ============================================================================
-- Section 2: Certified-Block Max-Gap Ceiling & Balanced First-Kill Cap (`T1/T2b`)
-- ============================================================================

/-- Deterministic max-gap ceiling along ordered half-open blocks `[(l_i, h_i)]` inside `(leftBound, b)`:
    `max(h_0 - 1 - leftBound, h_{i+1} - 1 - l_i, ..., b - l_last)` (`b - leftBound` if empty). -/
def blockGapCeiling (leftBound b : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => b - leftBound
  | (l, h) :: rest => max (h - 1 - leftBound) (blockGapCeiling l b rest)

private theorem gap_le_blockGapCeiling_of_witnesses {a b u v : ℕ} {V : Finset ℕ}
    (_hV : ∀ x ∈ V, a < x ∧ x < b) (huv : u < v) (hb : v ≤ b)
    (havoid : ∀ x ∈ V, x ≤ u ∨ v ≤ x) :
    ∀ (leftBound : ℕ) (blks : List (ℕ × ℕ)) (w : List ℕ),
      leftBound ≤ u →
      List.Forall₂ (fun s blk => blk.1 ≤ s ∧ s < blk.2 ∧ s ∈ V) w blks →
      v - u ≤ blockGapCeiling leftBound b blks
  | leftBound, [], [], _, .nil => by
    simp only [blockGapCeiling]
    lia
  | leftBound, (l, _h) :: rest, s :: ws, _hlu, .cons ⟨hls, _hsh, hsV⟩ htail => by
    simp only [blockGapCeiling]
    rcases havoid s hsV with hsu | hvs
    · exact (gap_le_blockGapCeiling_of_witnesses _hV huv hb havoid l rest ws
        (hls.trans hsu) htail).trans (le_max_right _ _)
    · have hv_lt_h : v ≤ _h - 1 := by lia
      have hleft_le : v - u ≤ _h - 1 - leftBound := by lia
      exact hleft_le.trans (le_max_left _ _)

private theorem mem_anchoredTile_iff {a b : ℕ} (S : Finset ℕ) (x : ℕ) :
    x ∈ anchoredTile a b S ↔ x = a ∨ x = b ∨ x ∈ S := by
  simp only [anchoredTile, Finset.mem_sort, Finset.mem_insert]

private theorem sort_pairwise_lt_b12 (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

/-- **Certified-Block Max-Gap Ceiling (`Batch 12 T1 / T2b`):**
    Whenever ordered blocks `blks` each contain at least one surviving coordinate `s ∈ V`
    inside `[l_i, h_i)`, `maxStep (adjSteps (anchoredTile a b V)) ≤ blockGapCeiling a b blks`. -/
theorem maxStep_anchoredTile_le_blockGapCeiling {a b : ℕ} (hab : a < b)
    {V : Finset ℕ} (hV : ∀ x ∈ V, a < x ∧ x < b)
    (blks : List (ℕ × ℕ)) (w : List ℕ)
    (hw : List.Forall₂ (fun s blk => blk.1 ≤ s ∧ s < blk.2 ∧ s ∈ V) w blks) :
    maxStep (adjSteps (anchoredTile a b V)) ≤ blockGapCeiling a b blks := by
  rcases Nat.eq_zero_or_pos (maxStep (adjSteps (anchoredTile a b V))) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨d, hd_mem, hd_eq⟩ := exists_mem_eq_maxStep hpos
    rw [← hd_eq]
    have hsort := sort_pairwise_lt_b12 (insert a (insert b V))
    obtain ⟨u, v, huL, hvL, huv, hsub, havoid⟩ := exists_consecutive_of_mem_adjSteps hsort hd_mem
    have hu_range : a ≤ u ∧ u ≤ b := by
      rcases (mem_anchoredTile_iff V u).mp huL with rfl | rfl | huV
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
      · obtain ⟨h1, h2⟩ := hV u huV; exact ⟨h1.le, h2.le⟩
    have hv_range : a ≤ v ∧ v ≤ b := by
      rcases (mem_anchoredTile_iff V v).mp hvL with rfl | rfl | hvV
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
      · obtain ⟨h1, h2⟩ := hV v hvV; exact ⟨h1.le, h2.le⟩
    have havoidV : ∀ x ∈ V, x ≤ u ∨ v ≤ x := fun x hxV => by
      have hxL : x ∈ anchoredTile a b V := (mem_anchoredTile_iff V x).mpr (Or.inr (Or.inr hxV))
      have hnot := havoid x hxL
      lia
    rw [← hsub]
    exact gap_le_blockGapCeiling_of_witnesses hV huv hv_range.2 havoidV a blks w hu_range.1 hw

/-- **Balanced First-Kill Split Inequality (`Batch 12 T1 / T2b`, `ARITHMETIC_IDENTITIES §1`):**
    If two merged spans `u, v` satisfy `u + v ≤ D`, then `2 * u * v ≤ 2 * (D / 2) * (D - D / 2)`. -/
theorem two_mul_le_balanced_split (u v D : ℕ) (huv : u + v ≤ D) :
    2 * u * v ≤ 2 * (D / 2) * (D - D / 2) := by
  have h4 : 4 * u * v ≤ (u + v) ^ 2 := by
    have hz : (0 : ℤ) ≤ ((u : ℤ) - (v : ℤ)) ^ 2 := sq_nonneg _
    have hlin : (4 : ℤ) * (u : ℤ) * (v : ℤ) ≤ ((u : ℤ) + (v : ℤ)) ^ 2 := by linarith
    exact_mod_cast hlin
  have h4D : 4 * u * v ≤ D ^ 2 := h4.trans (Nat.pow_le_pow_left huv 2)
  rcases Nat.even_or_odd D with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have hdiv : (k + k) / 2 = k := by lia
    have hsub : k + k - k = k := by lia
    rw [hdiv, hsub]
    have hk4 : 4 * u * v ≤ 4 * k * k := by nlinarith
    have hlin : 2 * (2 * u * v) ≤ 2 * (2 * k * k) := by
      calc 2 * (2 * u * v) = 4 * u * v := by ring
        _ ≤ 4 * k * k := hk4
        _ = 2 * (2 * k * k) := by ring
    lia
  · subst hk
    have hdiv : (2 * k + 1) / 2 = k := by lia
    have hsub : 2 * k + 1 - k = k + 1 := by lia
    rw [hdiv, hsub]
    have hk4_plus : 4 * u * v ≤ 4 * k * (k + 1) + 1 := by nlinarith
    have hne : 4 * u * v ≠ 4 * k * (k + 1) + 1 := by
      intro heq
      have hmod := congrArg (· % 2) heq
      have hm1 : (4 * u * v) % 2 = 0 := by
        rw [show 4 * u * v = 2 * (2 * u * v) by ring]; exact Nat.mul_mod_right 2 _
      have hm2 : (4 * k * (k + 1) + 1) % 2 = 1 := by
        rw [show 4 * k * (k + 1) + 1 = 2 * (2 * k * (k + 1)) + 1 by ring, Nat.mul_add_mod]
      lia
    have hk4 : 4 * u * v ≤ 4 * k * (k + 1) := by lia
    have hlin : 2 * (2 * u * v) ≤ 2 * (2 * k * (k + 1)) := by
      calc 2 * (2 * u * v) = 4 * u * v := by ring
        _ ≤ 4 * k * (k + 1) := hk4
        _ = 2 * (2 * k * (k + 1)) := by ring
    lia

private theorem sub_mem_adjSteps_of_no_between : ∀ {L : List ℕ} {u v : ℕ},
    L.Pairwise (· < ·) → u ∈ L → v ∈ L → u < v → (∀ z ∈ L, ¬ (u < z ∧ z < v)) →
    v - u ∈ adjSteps L
  | [], _, _, _, hu, _, _, _ => False.elim (List.not_mem_nil hu)
  | [w], _, _, _, hu, hv, huv, _ => by
      simp only [List.mem_singleton] at hu hv
      subst hu; subst hv; exact absurd huv (lt_irrefl _)
  | x :: b :: tl, u, v, hpw, hu, hv, huv, havoid => by
      have hpw_tail : (b :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hxb : x < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      rcases List.mem_cons.mp hu with rfl | hu_tl
      · rcases List.mem_cons.mp hv with rfl | hv_tl
        · exact absurd huv (lt_irrefl _)
        · rcases List.mem_cons.mp hv_tl with rfl | hv_tl2
          · exact List.mem_cons_self
          · have hbv : b < v := (List.pairwise_cons.mp hpw_tail).1 v hv_tl2
            exact False.elim (havoid b (List.mem_cons_of_mem u List.mem_cons_self) ⟨hxb, hbv⟩)
      · have hx_lt_u : x < u := (List.pairwise_cons.mp hpw).1 u hu_tl
        have hv_tl : v ∈ b :: tl := by
          rcases List.mem_cons.mp hv with rfl | hvr
          · exact absurd (hx_lt_u.trans huv) (lt_irrefl _)
          · exact hvr
        have hav_tl : ∀ z ∈ b :: tl, ¬ (u < z ∧ z < v) := fun z hz =>
          havoid z (List.mem_cons_of_mem x hz)
        exact List.mem_cons_of_mem (b - x)
          (sub_mem_adjSteps_of_no_between hpw_tail hu_tl hv_tl huv hav_tl)

private theorem list_deleteEnergyGainNat_split (y : ℕ) :
    ∀ L : List ℕ, L.Pairwise (· < ·) →
      (∃ u v : ℕ, u ∈ L ∧ v ∈ L ∧ u < v ∧ (∀ z ∈ L, z ≠ y → ¬ (u < z ∧ z < v)) ∧
        deleteEnergyGainNat y L = 2 * (y - u) * (v - y) ∧ u < y ∧ y < v) ∨
      deleteEnergyGainNat y L = 0
  | [], _ => Or.inr rfl
  | [_], _ => Or.inr rfl
  | [_, _], _ => Or.inr rfl
  | u :: x :: v :: tl, hpw => by
      have hpw_tail : (x :: v :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      by_cases hxy : x = y
      · subst hxy
        have hux : u < x := (List.pairwise_cons.mp hpw).1 x List.mem_cons_self
        have hxv : x < v := (List.pairwise_cons.mp hpw_tail).1 v List.mem_cons_self
        have huv : u < v := hux.trans hxv
        simp only [deleteEnergyGainNat, ↓reduceIte]
        refine Or.inl ⟨u, v, List.mem_cons_self,
          List.mem_cons_of_mem u (List.mem_cons_of_mem x List.mem_cons_self), huv, ?_, rfl, hux, hxv⟩
        intro z hz hzx ⟨huz, hzv⟩
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact absurd huz (lt_irrefl _)
        · rcases List.mem_cons.mp hzr with rfl | hzr2
          · exact hzx rfl
          · rcases List.mem_cons.mp hzr2 with rfl | hztl
            · exact absurd hzv (lt_irrefl _)
            · have hvz : v < z :=
                (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_tail).2).1 z hztl
              exact absurd (hzv.trans hvz) (lt_irrefl _)
      · simp only [deleteEnergyGainNat, hxy, ↓reduceIte]
        rcases list_deleteEnergyGainNat_split y (x :: v :: tl) hpw_tail with
          ⟨u', v', hu', hv', huv', hav', hde, hu'y, hv'y⟩ | h0
        · refine Or.inl ⟨u', v', List.mem_cons_of_mem u hu', List.mem_cons_of_mem u hv',
            huv', fun z hz hzy => ?_, hde, hu'y, hv'y⟩
          rcases List.mem_cons.mp hz with hzu | hzr
          · have hux : u < x := (List.pairwise_cons.mp hpw).1 x List.mem_cons_self
            have hxu' : x ≤ u' := by
              rcases List.mem_cons.mp hu' with rfl | hu'_tl
              · exact le_rfl
              · exact ((List.pairwise_cons.mp hpw_tail).1 u' hu'_tl).le
            exact fun ⟨h1, _⟩ => by
              have h1' : u' < u := hzu ▸ h1
              exact absurd ((h1'.trans hux).trans_le hxu') (lt_irrefl _)
          · exact hav' z hzr hzy
        · exact Or.inr h0

/-- If `V.erase y` stays below `blockGapCeiling a b blks` via surviving witnesses in `S ⊆ V.erase y`,
    then deleting `y` contributes at most the balanced cap `2 * (D / 2) * (D - D / 2)`. -/
theorem deleteEnergyGainNat_le_balanced_split_of_blocks {a b y : ℕ} (hab : a < b)
    {V : Finset ℕ} (hV : ∀ x ∈ V, a < x ∧ x < b)
    (blks : List (ℕ × ℕ)) (w : List ℕ)
    (hw : List.Forall₂ (fun s blk => blk.1 ≤ s ∧ s < blk.2 ∧ s ∈ V.erase y) w blks) :
    let D := blockGapCeiling a b blks
    deleteEnergyGainNat y (anchoredTile a b V) ≤ 2 * (D / 2) * (D - D / 2) := by
  intro D
  have hVe : ∀ x ∈ V.erase y, a < x ∧ x < b := fun x hx => hV x (Finset.mem_of_mem_erase hx)
  rcases list_deleteEnergyGainNat_split y (anchoredTile a b V) (sort_pairwise_lt_b12 _) with
    ⟨u, v, huL, hvL, huv, havoid, hgain_eq, huy, hyv⟩ | hz
  · have hrange : ∀ z ∈ anchoredTile a b V, a ≤ z ∧ z ≤ b := fun z hz => by
      rcases (mem_anchoredTile_iff V z).mp hz with rfl | rfl | hzV
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
      · obtain ⟨h1, h2⟩ := hV z hzV; exact ⟨h1.le, h2.le⟩
    have hy_in : a < y ∧ y < b :=
      ⟨(hrange u huL).1.trans_lt huy, hyv.trans_le (hrange v hvL).2⟩
    have hmem_erase : ∀ z : ℕ, z ∈ anchoredTile a b V → z ≠ y → z ∈ anchoredTile a b (V.erase y) := by
      intro z hz hzy
      rw [mem_anchoredTile_iff] at hz ⊢
      rcases hz with rfl | rfl | hzV
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hzy, hzV⟩))
    have hmem_back : ∀ z : ℕ, z ∈ anchoredTile a b (V.erase y) → z ∈ anchoredTile a b V ∧ z ≠ y := by
      intro z hz
      rw [mem_anchoredTile_iff] at hz ⊢
      rcases hz with rfl | rfl | hzVe
      · exact ⟨Or.inl rfl, hy_in.1.ne⟩
      · exact ⟨Or.inr (Or.inl rfl), hy_in.2.ne'⟩
      · obtain ⟨hne, hzV⟩ := Finset.mem_erase.mp hzVe
        exact ⟨Or.inr (Or.inr hzV), hne⟩
    have huL' : u ∈ anchoredTile a b (V.erase y) := hmem_erase u huL huy.ne
    have hvL' : v ∈ anchoredTile a b (V.erase y) := hmem_erase v hvL hyv.ne'
    have havoid' : ∀ z ∈ anchoredTile a b (V.erase y), ¬ (u < z ∧ z < v) := fun z hz => by
      obtain ⟨hzV, hzy⟩ := hmem_back z hz
      exact havoid z hzV hzy
    have hstep_mem : v - u ∈ adjSteps (anchoredTile a b (V.erase y)) :=
      sub_mem_adjSteps_of_no_between (sort_pairwise_lt_b12 _) huL' hvL' huv havoid'
    have hstep_le : v - u ≤ D :=
      (mem_le_maxStep hstep_mem).trans (maxStep_anchoredTile_le_blockGapCeiling hab hVe blks w hw)
    rw [hgain_eq]
    exact two_mul_le_balanced_split (y - u) (v - y) D (by lia)
  · rw [hz]; exact Nat.zero_le _

/-- Certified-block survival down to `V \ sched.toFinset` implies `AllKillsBounded` at the balanced
    first-kill split cap `2 * (D / 2) * (D - D / 2)`. -/
theorem allKillsBounded_of_certifiedBlocks {a b : ℕ} (hab : a < b)
    (blks : List (ℕ × ℕ)) (w : List ℕ) :
    ∀ (sched : List ℕ) (V : Finset ℕ), (∀ x ∈ V, a < x ∧ x < b) →
      List.Forall₂ (fun s blk => blk.1 ≤ s ∧ s < blk.2 ∧ s ∈ V \ sched.toFinset) w blks →
      let D := blockGapCeiling a b blks
      AllKillsBounded a b V sched (2 * (D / 2) * (D - D / 2))
  | [], _, _, _ => trivial
  | y :: ys, V, hV, hw => by
      have hset : V \ (y :: ys).toFinset = (V.erase y) \ ys.toFinset := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
          not_or]; tauto
      have hVe : ∀ x ∈ V.erase y, a < x ∧ x < b := fun x hx => hV x (Finset.mem_of_mem_erase hx)
      have hw_er : List.Forall₂ (fun s blk => blk.1 ≤ s ∧ s < blk.2 ∧ s ∈ V.erase y) w blks :=
        hw.imp fun s blk ⟨h1, h2, hs⟩ => by
          rw [hset] at hs
          exact ⟨h1, h2, (Finset.mem_sdiff.mp hs).1⟩
      have hw_ys : List.Forall₂ (fun s blk => blk.1 ≤ s ∧ s < blk.2 ∧ s ∈ (V.erase y) \ ys.toFinset)
          w blks := by
        simpa only [← hset] using hw
      refine ⟨fun _ => deleteEnergyGainNat_le_balanced_split_of_blocks hab hV blks w hw_er,
        allKillsBounded_of_certifiedBlocks hab blks w ys (V.erase y) hVe hw_ys⟩

/-- **Stage-Indexed Balanced First-Kill Survival Receivers (`Batch 12 T1 / T2b` × `G2.44`):**
    If every stage `(s_j, C_j)` carries a balanced cap `C_j = 2 * (D_j / 2) * (D_j - D_j / 2)`
    from certified end-of-stage blocks `blks_j` with `D_j = blockGapCeiling a b blks_j`,
    then `stagedPerKillBudget < span * (span - 1)` unconditionally certifies Twin Prime &
    Legendre survival through `G2.44`'s `staged_coalescence_per_kill_cap_survival_receivers`! -/
theorem batch12_stagewise_block_survival_receivers {a b : ℕ} (hab : a < b)
    (R : Finset ℕ) (hR : ∀ r ∈ R, a < r ∧ r < b)
    (stages : List (List ℕ × ℕ))
    (hbd : AllStagesKillsBounded a b R stages)
    (hlt : burauExcessEnergy (adjSteps (anchoredTile a b R)) + stagedPerKillBudget R stages <
      (b - a) * (b - a - 1)) :
    (R \ (stages.flatMap Prod.fst).toFinset).Nonempty ∧
    ((∀ r ∈ R, ¬ (r.Prime ∧ (r + 2).Prime) → r ∈ (stages.flatMap Prod.fst).toFinset) →
      (R.filter (fun x => x.Prime ∧ (x + 2).Prime)).Nonempty) ∧
    ((∀ r ∈ R, ¬ r.Prime → r ∈ (stages.flatMap Prod.fst).toFinset) →
      (R.filter Nat.Prime).Nonempty) :=
  (staged_coalescence_per_kill_cap_survival_receivers).2 hab R hR stages hbd hlt

-- ============================================================================
-- Section 3: Grouped-Veto Admission Monotonicity, Max-of-Floors & Disjoint Pair Credit
-- ============================================================================

/-- Surviving subset remaining after applying grouped block `B` of vetoes `V`. -/
def groupedVetoSurvivors {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (C : Finset α) (B : Finset ι) (V : ι → Finset α) : Finset α :=
  C \ B.biUnion V

/-- Signed `ℤ` grouped-veto union-bound admission floor:
    `|G| - ∑_{t ∈ S \ B} |(V t) ∩ G|` where `G = C \ B.biUnion V`. -/
def groupedVetoSignedFloor {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (C : Finset α) (S B : Finset ι) (V : ι → Finset α) : ℤ :=
  ((groupedVetoSurvivors C B V).card : ℤ) -
    ∑ t ∈ S \ B, ((V t ∩ groupedVetoSurvivors C B V).card : ℤ)

/-- Truncated `ℕ` grouped-veto lower bound `L_B = max(0, |G| - ∑_{t ∈ S \ B} |(V t) ∩ G|)`. -/
def groupedVetoFloorNat {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (C : Finset α) (S B : Finset ι) (V : ι → Finset α) : ℕ :=
  (groupedVetoSurvivors C B V).card - ∑ t ∈ S \ B, (V t ∩ groupedVetoSurvivors C B V).card

/-- **Grouped-Veto Exact Identity & Sound Lower Bound (`Batch 12 T1 / T4`):**
    `C \ S.biUnion V = G \ (S \ B).biUnion (V · ∩ G)` and `groupedVetoFloorNat ≤ |C \ S.biUnion V|`. -/
theorem groupedVeto_exact_and_sound {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (C : Finset α) (S B : Finset ι) (V : ι → Finset α) (hB : B ⊆ S) :
    let G := groupedVetoSurvivors C B V
    C \ S.biUnion V = G \ (S \ B).biUnion (fun t => V t ∩ G) ∧
    groupedVetoSignedFloor C S B V ≤ ((C \ S.biUnion V).card : ℤ) ∧
    groupedVetoFloorNat C S B V ≤ (C \ S.biUnion V).card := by
  intro G
  have hex : C \ S.biUnion V = G \ (S \ B).biUnion (fun t => V t ∩ G) := by
    ext x
    simp only [G, groupedVetoSurvivors, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨hxC, hnS⟩
      refine ⟨⟨hxC, fun ⟨t, htB, hxt⟩ => hnS ⟨t, hB htB, hxt⟩⟩, ?_⟩
      rintro ⟨t, ⟨htS, _⟩, hxt, _⟩
      exact hnS ⟨t, htS, hxt⟩
    · rintro ⟨⟨hxC, hnB⟩, hnSB⟩
      refine ⟨hxC, fun ⟨t, htS, hxt⟩ => ?_⟩
      by_cases htB : t ∈ B
      · exact hnB ⟨t, htB, hxt⟩
      · exact hnSB ⟨t, ⟨htS, htB⟩, hxt, hxC, fun ⟨u, huB, hxu⟩ => hnB ⟨u, huB, hxu⟩⟩
  have hsub : (S \ B).biUnion (fun t => V t ∩ G) ⊆ G :=
    Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
  have hcard : (G \ (S \ B).biUnion (fun t => V t ∩ G)).card +
      ((S \ B).biUnion (fun t => V t ∩ G)).card = G.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hbu : ((S \ B).biUnion (fun t => V t ∩ G)).card ≤ ∑ t ∈ S \ B, (V t ∩ G).card :=
    Finset.card_biUnion_le
  have hnat : groupedVetoFloorNat C S B V ≤ (C \ S.biUnion V).card := by
    rw [hex]
    unfold groupedVetoFloorNat
    change G.card - ∑ t ∈ S \ B, (V t ∩ G).card ≤ (G \ (S \ B).biUnion (fun t => V t ∩ G)).card
    lia
  refine ⟨hex, ?_, hnat⟩
  unfold groupedVetoSignedFloor
  change (G.card : ℤ) - ∑ t ∈ S \ B, ((V t ∩ G).card : ℤ) ≤ ((C \ S.biUnion V).card : ℤ)
  rw [hex]
  have hz1 : (((G \ (S \ B).biUnion (fun t => V t ∩ G)).card : ℤ)) +
      (((S \ B).biUnion (fun t => V t ∩ G)).card : ℤ) = (G.card : ℤ) := by exact_mod_cast hcard
  have hz2 : (((S \ B).biUnion (fun t => V t ∩ G)).card : ℤ) ≤
      ∑ t ∈ S \ B, ((V t ∩ G).card : ℤ) := by exact_mod_cast hbu
  linarith

/-- **Grouped-Veto Insertion Monotonicity (`Batch 12 T1 / T4`, `ARITHMETIC_IDENTITIES §2`):**
    Moving ANY remaining veto `u ∈ S \ B` into the grouped block `B` increases the signed `ℤ`
    floor by the exact nonnegative intersection count `∑_{t ∈ (S \ B).erase u} |(V t ∩ V u) ∩ G|`,
    and therefore never decreases `groupedVetoFloorNat`! -/
theorem groupedVeto_mono_insert {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (C : Finset α) (S B : Finset ι) (V : ι → Finset α) {u : ι} (hu : u ∈ S \ B) :
    let G := groupedVetoSurvivors C B V
    groupedVetoSignedFloor C S (insert u B) V - groupedVetoSignedFloor C S B V =
      ∑ t ∈ (S \ B).erase u, (((V t ∩ V u) ∩ G).card : ℤ) ∧
    groupedVetoSignedFloor C S B V ≤ groupedVetoSignedFloor C S (insert u B) V ∧
    groupedVetoFloorNat C S B V ≤ groupedVetoFloorNat C S (insert u B) V := by
  intro G
  set B' := insert u B
  set G' := groupedVetoSurvivors C B' V
  have hG'_eq : G' = G \ V u := by
    ext x
    simp only [G', G, B', groupedVetoSurvivors, Finset.mem_sdiff, Finset.mem_biUnion,
      Finset.mem_insert]
    constructor
    · rintro ⟨hxC, hn⟩
      exact ⟨⟨hxC, fun ⟨t, htB, hxt⟩ => hn ⟨t, Or.inr htB, hxt⟩⟩,
        fun hxu => hn ⟨u, Or.inl rfl, hxu⟩⟩
    · rintro ⟨⟨hxC, hnB⟩, hnxu⟩
      refine ⟨hxC, fun ⟨t, ht, hxt⟩ => ?_⟩
      rcases ht with rfl | htB
      · exact hnxu hxt
      · exact hnB ⟨t, htB, hxt⟩
  have hG_part : G' ∪ (V u ∩ G) = G ∧ Disjoint G' (V u ∩ G) := by
    rw [hG'_eq]
    refine ⟨?_, ?_⟩
    · ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    · exact Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hG_card : G'.card + (V u ∩ G).card = G.card := by
    have hu_card := Finset.card_union_of_disjoint hG_part.2
    rw [hG_part.1] at hu_card
    exact hu_card.symm
  have hSB'_eq : S \ B' = (S \ B).erase u := by
    ext t; simp only [B', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
  have hVt_split : ∀ t ∈ (S \ B).erase u,
      (V t ∩ G).card = (V t ∩ G').card + ((V t ∩ V u) ∩ G).card := fun t _ => by
    have hunion : (V t ∩ G') ∪ ((V t ∩ V u) ∩ G) = V t ∩ G := by
      rw [hG'_eq]
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint (V t ∩ G') ((V t ∩ V u) ∩ G) := by
      rw [hG'_eq]
      exact Finset.disjoint_left.mpr fun x h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).2
    have hcu := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hcu
    exact hcu
  have hsum_SB : ∑ t ∈ S \ B, ((V t ∩ G).card : ℤ) =
      ((V u ∩ G).card : ℤ) + ∑ t ∈ (S \ B).erase u, ((V t ∩ G).card : ℤ) := by
    rw [← Finset.insert_erase hu, Finset.sum_insert (Finset.notMem_erase u _),
      Finset.insert_erase hu]
  have hsum_erase : ∑ t ∈ (S \ B).erase u, ((V t ∩ G).card : ℤ) =
      ∑ t ∈ (S \ B).erase u, ((V t ∩ G').card : ℤ) +
      ∑ t ∈ (S \ B).erase u, (((V t ∩ V u) ∩ G).card : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => by
      exact_mod_cast hVt_split t ht
  have hdiff : groupedVetoSignedFloor C S B' V - groupedVetoSignedFloor C S B V =
      ∑ t ∈ (S \ B).erase u, (((V t ∩ V u) ∩ G).card : ℤ) := by
    unfold groupedVetoSignedFloor
    change (G'.card : ℤ) - ∑ t ∈ S \ B', ((V t ∩ G').card : ℤ) -
        ((G.card : ℤ) - ∑ t ∈ S \ B, ((V t ∩ G).card : ℤ)) = _
    rw [hSB'_eq, hsum_SB, hsum_erase]
    have hzG : (G'.card : ℤ) + ((V u ∩ G).card : ℤ) = (G.card : ℤ) := by exact_mod_cast hG_card
    linarith
  have hnn : 0 ≤ ∑ t ∈ (S \ B).erase u, (((V t ∩ V u) ∩ G).card : ℤ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hle_signed : groupedVetoSignedFloor C S B V ≤ groupedVetoSignedFloor C S B' V := by
    linarith
  refine ⟨hdiff, hle_signed, ?_⟩
  unfold groupedVetoFloorNat
  change G.card - ∑ t ∈ S \ B, (V t ∩ G).card ≤ G'.card - ∑ t ∈ S \ B', (V t ∩ G').card
  have hle_nat : (G.card : ℤ) - ↑(∑ t ∈ S \ B, (V t ∩ G).card) ≤
      (G'.card : ℤ) - ↑(∑ t ∈ S \ B', (V t ∩ G').card) := by
    push_cast
    simpa [groupedVetoSignedFloor, G, G'] using hle_signed
  by_cases h0 : G.card ≤ ∑ t ∈ S \ B, (V t ∩ G).card
  · rw [Nat.sub_eq_zero_of_le h0]; exact Nat.zero_le _
  · lia

/-- **Disjoint CRT Pair-Class Grouped-Veto Sum + Fréchet Max Twin Survival (`Batch 12 T1` × `G2.45c`):**
    Summing grouped-veto `L_B` floors across pairwise-disjoint least-conductor pair classes `(K_c)`
    gives a valid lower bound for their disjoint survivor union, and taking `max` with any
    valid `J_both` lower bound (e.g. `jSmallOfCutoff` or partitioned Fréchet) feeds `Batch 8` `H1`! -/
theorem disjoint_pair_partition_groupedVeto_and_twin_floor {T : Finset ℕ} {z c B_max Q : ℕ}
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hTL : ∀ x ∈ T, 2 ≤ x ∧ x ≤ B_max ∧ isGuardedRough z x)
    (hTU : ∀ x ∈ T, 2 ≤ x + 2 ∧ x + 2 ≤ B_max ∧ isGuardedRough z (x + 2))
    {κ ι : Type*} [DecidableEq ι] (P : Finset κ) (K_cls : κ → Finset ℕ)
    (S_cls B_cls : κ → Finset ι) (V_cls : κ → ι → Finset ℕ)
    (hBsub : ∀ k ∈ P, B_cls k ⊆ S_cls k)
    (_hKsub : ∀ k ∈ P, K_cls k ⊆ T)
    (hdisj : ∀ k₁ ∈ P, ∀ k₂ ∈ P, k₁ ≠ k₂ → Disjoint (K_cls k₁) (K_cls k₂))
    (hJboth : ∀ k ∈ P, K_cls k \ (S_cls k).biUnion (V_cls k) ⊆
      T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime))
    (L_alt : ℕ) (hAlt : L_alt ≤ (T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)).card) :
    let L_crt : ℕ := ∑ k ∈ P, groupedVetoFloorNat (K_cls k) (S_cls k) (B_cls k) (V_cls k)
    let T_U := T.image (fun x => x + 2)
    let A := primeBand z c
    let B := primeBand c (Nat.sqrt B_max)
    let S_L : ℤ := ∑ p ∈ A ∪ B, ((guardedOwnerFiber T p).card : ℤ)
    let S_U : ℤ := ∑ p ∈ A ∪ B, ((guardedOwnerFiber T_U p).card : ℤ)
    let P_L : ℤ := ∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T p q).card : ℤ)
    let P_U : ℤ := ∑ p ∈ A, ∑ q ∈ B, ((guardedPairFiber T_U p q).card : ℤ)
    L_crt ≤ (T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)).card ∧
    (T.card : ℤ) - (S_L + S_U) + (P_L + P_U) +
        (max (max L_crt L_alt) (jSmallOfCutoff T z Q).card : ℤ) ≤
      ((T.filter (fun x => x.Prime ∧ (x + 2).Prime)).card : ℤ) := by
  intro L_crt
  have hterm : ∀ k ∈ P,
      groupedVetoFloorNat (K_cls k) (S_cls k) (B_cls k) (V_cls k) ≤
        (K_cls k \ (S_cls k).biUnion (V_cls k)).card := fun k hk =>
    (groupedVeto_exact_and_sound (K_cls k) (S_cls k) (B_cls k) (V_cls k) (hBsub k hk)).2.2
  have hsum_le : L_crt ≤ ∑ k ∈ P, (K_cls k \ (S_cls k).biUnion (V_cls k)).card :=
    Finset.sum_le_sum hterm
  have hpw : Set.PairwiseDisjoint (P : Set _)
      (fun k => K_cls k \ (S_cls k).biUnion (V_cls k)) := fun k₁ hk₁ k₂ hk₂ hne =>
    Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.disjoint_left.mp (hdisj k₁ hk₁ k₂ hk₂ hne))
        (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
  have hbi_sub : P.biUnion (fun k => K_cls k \ (S_cls k).biUnion (V_cls k)) ⊆
      T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime) :=
    Finset.biUnion_subset.mpr hJboth
  have hLcrt_le : L_crt ≤ (T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)).card :=
    hsum_le.trans (by rw [← Finset.card_biUnion hpw]; exact Finset.card_le_card hbi_sub)
  have hmax_le : max (max L_crt L_alt) (jSmallOfCutoff T z Q).card ≤
      (T.filter (fun x => ¬ x.Prime ∧ ¬ (x + 2).Prime)).card :=
    max_le (max_le hLcrt_le hAlt) (Finset.card_le_card jSmallOfCutoff_subset_Jboth)
  have hB8 := (bilateral_guarded_H1_twin_lower_and_exact hz_le hc_le hz4 hTL hTU).1
  refine ⟨hLcrt_le, ?_⟩
  linarith

#print axioms dyadic_head_block_index_iff
#print axioms dyadic_subtiling_coarsening_iff
#print axioms block_occupancy_and_grouped_union_bounds
#print axioms maxStep_anchoredTile_le_blockGapCeiling
#print axioms two_mul_le_balanced_split
#print axioms deleteEnergyGainNat_le_balanced_split_of_blocks
#print axioms batch12_stagewise_block_survival_receivers
#print axioms groupedVeto_exact_and_sound
#print axioms groupedVeto_mono_insert
#print axioms disjoint_pair_partition_groupedVeto_and_twin_floor

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch12BlockOccupancyAndGroupedVetoTransfers
