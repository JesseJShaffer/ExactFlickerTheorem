import Goldbach.Research.PairedContinuation.Batch9VarianceBurauAndFractionalSlideTransfers

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch10CoalescenceTelescopeAndTrimmedH1Transfers

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough guardedOwnerFiber guardedPairFiber)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.BurauAnchoredSemiprimeExclusion
  (adjSteps maxStep quadEnergy)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.TilePlacementBurauGateAndMomentFloor
  (anchoredTile)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch9VarianceBurauAndFractionalSlideTransfers
  (burauExcessEnergy burauExcessEnergy_identities_and_coalesce_jump
   centered_two_colour_cofactor_variance_ineq legendre_h1_variance_cofactor_band_floor)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.43` — Batch 10 Pure-Discrete Transfers: Staged Coalescence Telescope, Origin-Pinned Survival Equivalence
  & Attained Cofactor Ceiling / Zero-Support Trimming `H1` Transfer

Strictly pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports,
zero prohibited tactics or kernel limit overrides):
1. **Staged Ordered-Deletion Coalescence Telescope & Double-Arm `J_both` Redundancy (`Batch 10 T1a`):**
   Removing any interior live point `y` merges adjacent gaps `u, v` with exact gain `+2 u v` in
   both `quadEnergy` and `burauExcessEnergy`, preserves total span `b - a`, and updates `maxStep`
   by `max (maxStep L) (u + v)`; removing an already-dead point or anchor contributes `0`. Summing
   over ANY finite schedule telescopes identically to `X(V \ S) - X(V)`, proving batch
   order-independence and exact redundant-event decomposition `(M⁻ - |T⁻|) + (M⁺ - |T⁺|) + J_both`,
   with immediate single-arm Legendre specialization (`T⁺ = ∅`).
2. **Conditional Origin-Pinned Coalescence Survival Equivalence (`Batch 10 T1a/T2b`):**
   On any anchored tile `[a, b]` (`a < b`), `X(V) ≤ (b - a) * (b - a - 1)` and
   `X(V) < (b - a) * (b - a - 1) ↔ V.Nonempty` (equivalently `ℰ(V) < (b - a)^2 ↔ V.Nonempty`).
   On the head-index chart `[0, m + 1]` with `R₀ = Icc 1 m` (`X(R₀) = 0`), cumulative coalescence
   spend strictly below `m * (m + 1)` is necessary and sufficient for a surviving slot — wired
   directly into Twin Prime (`W_twin.Nonempty`) and Legendre (`W_leg.Nonempty`) receivers!
3. **Exact Attained Cofactor Ceiling & Zero-Support Trimming Boost (`Batch 10 T2a`):**
   Exact integer feasibility equivalence `q^2 ≤ p*q*k ∧ ℓ ≤ p*q*k ≤ h ↔ ⌈ℓ/(p*k)⌉ ≤ q ≤ min (p*k) ⌊h/(p*k)⌋`
   (with dense `≤ ⌊C/p⌋` and sparse `≥ ⌊C/p⌋ + 1` bank intersections), exact preservation of all
   five hit moments `(N, P, Q, L, L_C)` under zero-support trimming `C' ⊆ C`, exact `ℚ` concentration
   rescaling `κ'_all / κ_all = a' / a` and `κ'_comp / κ_comp = (a' - G') / (a - G)`, and direct
   transfer into `G2.42`'s centered two-colour cofactor variance `H1` Legendre receiver.
-/

-- ============================================================================
-- Section 1: Staged Ordered-Deletion Coalescence Telescope & Batch Invariance
-- ============================================================================

/-- Remove the first occurrence of `y` from a list of natural numbers. -/
def removeSortedNat (y : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = y then xs else x :: removeSortedNat y xs

/-- Exact local coalescence energy gain `2 * (y - u) * (v - y)` when deleting interior `y`
    between adjacent neighbors `u < y < v` in a strictly increasing list (`0` if `y` is absent
    or is an endpoint anchor). -/
def deleteEnergyGainNat (y : ℕ) : List ℕ → ℕ
  | u :: x :: v :: rest =>
    if x = y then 2 * (x - u) * (v - x) else deleteEnergyGainNat y (x :: v :: rest)
  | _ => 0

/-- Newly merged gap `v - u` produced when deleting interior `y` (`0` if absent/anchor). -/
def deleteMergedGapNat (y : ℕ) : List ℕ → ℕ
  | u :: x :: v :: rest =>
    if x = y then v - u else deleteMergedGapNat y (x :: v :: rest)
  | _ => 0

/-- Surviving set after sequentially erasing every coordinate in a finite schedule `sched`. -/
def stagedDeleteSet (V : Finset ℕ) : List ℕ → Finset ℕ
  | [] => V
  | y :: ys => stagedDeleteSet (V.erase y) ys

/-- Cumulative staged Burau coalescence energy spend along any ordered schedule `sched`. -/
def stagedCoalescenceSpend (a b : ℕ) (V : Finset ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys =>
    deleteEnergyGainNat y (anchoredTile a b V) + stagedCoalescenceSpend a b (V.erase y) ys

private theorem sort_pairwise_lt' (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

private theorem removeSortedNat_of_not_mem {y : ℕ} :
    ∀ {L : List ℕ}, y ∉ L → removeSortedNat y L = L
  | [], _ => rfl
  | x :: xs, hy => by
    simp only [List.mem_cons, not_or] at hy
    have hne : x ≠ y := fun h => hy.1 h.symm
    simp only [removeSortedNat, hne, ↓reduceIte, removeSortedNat_of_not_mem hy.2]

private theorem deleteEnergyGainNat_of_not_mem {y : ℕ} :
    ∀ {L : List ℕ}, y ∉ L → deleteEnergyGainNat y L = 0
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | u :: x :: v :: rest, hy => by
    simp only [List.mem_cons, not_or] at hy
    have hne : x ≠ y := fun h => hy.2.1 h.symm
    simp only [deleteEnergyGainNat, hne, ↓reduceIte]
    exact deleteEnergyGainNat_of_not_mem (L := x :: v :: rest) (by simp [hy.2.1, hy.2.2.1, hy.2.2.2])

private theorem deleteEnergyGainNat_of_le_head {y : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → (∀ z ∈ L, y ≤ z) → deleteEnergyGainNat y L = 0
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | u :: x :: v :: rest, hpw, hle => by
    obtain ⟨hu_lt, hrest_pw⟩ := List.pairwise_cons.mp hpw
    have hux : u < x := hu_lt x List.mem_cons_self
    have hyu : y ≤ u := hle u List.mem_cons_self
    have hne : x ≠ y := by lia
    simp only [deleteEnergyGainNat, hne, ↓reduceIte]
    exact deleteEnergyGainNat_of_le_head hrest_pw fun z hz => hle z (List.mem_cons_of_mem u hz)

private theorem deleteEnergyGainNat_of_ge_all {y : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → (∀ z ∈ L, z ≤ y) → deleteEnergyGainNat y L = 0
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | [_, _], _, _ => rfl
  | u :: x :: v :: rest, hpw, hge => by
    obtain ⟨_, hrest_pw⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hx_lt, _⟩ := List.pairwise_cons.mp hrest_pw
    have hxv : x < v := hx_lt v List.mem_cons_self
    have hvy : v ≤ y := hge v (List.mem_cons_of_mem u (List.mem_cons_of_mem x List.mem_cons_self))
    have hne : x ≠ y := by lia
    simp only [deleteEnergyGainNat, hne, ↓reduceIte]
    exact deleteEnergyGainNat_of_ge_all hrest_pw fun z hz => hge z (List.mem_cons_of_mem u hz)

private theorem mem_of_mem_removeSortedNat {y z : ℕ} :
    ∀ {L : List ℕ}, z ∈ removeSortedNat y L → z ∈ L
  | [], hz => by simp [removeSortedNat] at hz
  | w :: ws, hz => by
    unfold removeSortedNat at hz; split_ifs at hz
    · exact List.mem_cons_of_mem w hz
    · rcases List.mem_cons.mp hz with rfl | hw
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem w (mem_of_mem_removeSortedNat hw)

private theorem removeSortedNat_pairwise_lt {y : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → (removeSortedNat y L).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, hpw => by
    obtain ⟨hx_lt, hxs⟩ := List.pairwise_cons.mp hpw
    unfold removeSortedNat; split_ifs with hxy
    · exact hxs
    · exact List.pairwise_cons.mpr ⟨fun z hz => hx_lt z (mem_of_mem_removeSortedNat hz),
        removeSortedNat_pairwise_lt hxs⟩

private theorem mem_removeSortedNat_iff {y z : ℕ} :
    ∀ {L : List ℕ}, L.Nodup → (z ∈ removeSortedNat y L ↔ z ∈ L ∧ z ≠ y)
  | [], _ => by simp [removeSortedNat]
  | x :: xs, hnd => by
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    unfold removeSortedNat; split_ifs with hxy
    · subst hxy
      constructor
      · intro hz; exact ⟨List.mem_cons_of_mem x hz, fun h => hx_not (h ▸ hz)⟩
      · rintro ⟨hz, hne⟩
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact absurd rfl hne
        · exact hmem
    · simp only [List.mem_cons, mem_removeSortedNat_iff hxs_nd]
      constructor
      · rintro (rfl | ⟨hz, hne⟩)
        · exact ⟨Or.inl rfl, hxy⟩
        · exact ⟨Or.inr hz, hne⟩
      · rintro ⟨rfl | hz, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hz, hne⟩

private theorem sort_erase_eq_removeSortedNat (S : Finset ℕ) (y : ℕ) :
    (S.erase y).sort (· ≤ ·) = removeSortedNat y (S.sort (· ≤ ·)) := by
  have hndS : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  have hndR : (removeSortedNat y (S.sort (· ≤ ·))).Nodup :=
    (removeSortedNat_pairwise_lt (sort_pairwise_lt' S)).imp ne_of_lt
  have hperm : ((S.erase y).sort (· ≤ ·)).Perm (removeSortedNat y (S.sort (· ≤ ·))) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hndR).mpr fun z => ?_
    rw [Finset.mem_sort, Finset.mem_erase, mem_removeSortedNat_iff hndS, Finset.mem_sort, and_comm]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) ((removeSortedNat_pairwise_lt (sort_pairwise_lt' S)).imp le_of_lt)

/-- Core single-deletion step on a strictly increasing list whose endpoints are strictly below/above `y`. -/
private theorem removeSortedNat_step_identities {y : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) →
      (∀ u, L.head? = some u → u < y) →
      (∀ v, L.getLast? = some v → y < v) →
      (adjSteps (removeSortedNat y L)).sum = (adjSteps L).sum ∧
      quadEnergy (adjSteps (removeSortedNat y L)) = quadEnergy (adjSteps L) + deleteEnergyGainNat y L ∧
      burauExcessEnergy (adjSteps (removeSortedNat y L)) = burauExcessEnergy (adjSteps L) + deleteEnergyGainNat y L ∧
      maxStep (adjSteps (removeSortedNat y L)) = max (maxStep (adjSteps L)) (deleteMergedGapNat y L)
  | [], _, _, _ => by simp [removeSortedNat, adjSteps, quadEnergy, burauExcessEnergy, deleteEnergyGainNat, maxStep, deleteMergedGapNat]
  | [x], _, hhead, hlast => by
    have h1 : x < y := hhead x rfl
    have h2 : y < x := hlast x rfl
    lia
  | [u, v], hpw, hhead, hlast => by
    have huy : u < y := hhead u rfl
    have hyv : y < v := hlast v rfl
    have hnu : u ≠ y := by lia
    have hnv : v ≠ y := by lia
    simp [removeSortedNat, hnu, hnv, adjSteps, quadEnergy, burauExcessEnergy, deleteEnergyGainNat, maxStep, deleteMergedGapNat]
  | u :: x :: v :: rest, hpw, hhead, hlast => by
    have huy : u < y := hhead u rfl
    have hnu : u ≠ y := by lia
    obtain ⟨hu_lt, hrest_pw⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hx_lt, _⟩ := List.pairwise_cons.mp hrest_pw
    have hux : u < x := hu_lt x List.mem_cons_self
    have hxv : x < v := hx_lt v List.mem_cons_self
    simp only [removeSortedNat, hnu, ↓reduceIte, deleteEnergyGainNat, deleteMergedGapNat]
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]
      have hadd : (v - u) = (y - u) + (v - y) := by lia
      have hsum : (adjSteps (u :: v :: rest)).sum = (adjSteps (u :: y :: v :: rest)).sum := by
        simp only [adjSteps, List.sum_cons]; lia
      have hquad : quadEnergy (adjSteps (u :: v :: rest)) =
          quadEnergy (adjSteps (u :: y :: v :: rest)) + 2 * (y - u) * (v - y) := by
        simp only [adjSteps, quadEnergy, List.map_cons, List.sum_cons]
        rw [hadd]; ring
      have hex : burauExcessEnergy (adjSteps (u :: v :: rest)) =
          burauExcessEnergy (adjSteps (u :: y :: v :: rest)) + 2 * (y - u) * (v - y) := by
        have h1 := burauExcessEnergy_identities_and_coalesce_jump.1 (adjSteps (u :: v :: rest))
        have h2 := burauExcessEnergy_identities_and_coalesce_jump.1 (adjSteps (u :: y :: v :: rest))
        lia
      have hmax : maxStep (adjSteps (u :: v :: rest)) =
          max (maxStep (adjSteps (u :: y :: v :: rest))) (v - u) := by
        simp only [adjSteps, maxStep, List.foldr_cons]
        have h1 : y - u ≤ v - u := by lia
        have h2 : v - y ≤ v - u := by lia
        set m := (adjSteps (v :: rest)).foldr max 0
        rcases le_total (v - u) m with hle | hge
        · rw [max_eq_right hle, max_eq_right (le_trans h2 hle), max_eq_right (le_trans h1 hle), max_eq_left hle]
        · rw [max_eq_left hge, max_eq_right (max_le (le_trans h1 le_rfl) (max_le (le_trans h2 le_rfl) hge))]
      exact ⟨hsum, hquad, hex, hmax⟩
    · simp only [hxy, ↓reduceIte]
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have hlast' : ∀ w, (x :: v :: rest).getLast? = some w → y < w := fun w hw => by
          apply hlast w; simpa using hw
        have ih := removeSortedNat_step_identities (y := y) (L := x :: v :: rest) hrest_pw
          (fun w hw => by cases hw; exact hlt) hlast'
        have hrem_x : removeSortedNat y (x :: v :: rest) = x :: removeSortedNat y (v :: rest) := by
          simp [removeSortedNat, hxy]
        rw [hrem_x] at ih
        obtain ⟨ih_sum, ih_quad, ih_ex, ih_max⟩ := ih
        have hsum : (adjSteps (u :: x :: removeSortedNat y (v :: rest))).sum =
            (adjSteps (u :: x :: v :: rest)).sum := by
          simp only [adjSteps, List.sum_cons] at ih_sum ⊢; lia
        have hquad : quadEnergy (adjSteps (u :: x :: removeSortedNat y (v :: rest))) =
            quadEnergy (adjSteps (u :: x :: v :: rest)) + deleteEnergyGainNat y (x :: v :: rest) := by
          simp only [adjSteps, quadEnergy, List.map_cons, List.sum_cons] at ih_quad ⊢; lia
        have hex : burauExcessEnergy (adjSteps (u :: x :: removeSortedNat y (v :: rest))) =
            burauExcessEnergy (adjSteps (u :: x :: v :: rest)) + deleteEnergyGainNat y (x :: v :: rest) := by
          have h1 := burauExcessEnergy_identities_and_coalesce_jump.1 (adjSteps (u :: x :: removeSortedNat y (v :: rest)))
          have h2 := burauExcessEnergy_identities_and_coalesce_jump.1 (adjSteps (u :: x :: v :: rest))
          lia
        have hmax : maxStep (adjSteps (u :: x :: removeSortedNat y (v :: rest))) =
            max (maxStep (adjSteps (u :: x :: v :: rest))) (deleteMergedGapNat y (x :: v :: rest)) := by
          simp only [adjSteps, maxStep, List.foldr_cons] at ih_max ⊢
          rw [ih_max]; simp only [max_assoc]
        exact ⟨hsum, hquad, hex, hmax⟩
      · have hnot : y ∉ v :: rest := fun hm => by
          have hxy' : x < y := hx_lt y hm
          lia
        have hrem : removeSortedNat y (v :: rest) = v :: rest := removeSortedNat_of_not_mem hnot
        have hgain : deleteEnergyGainNat y (x :: v :: rest) = 0 :=
          deleteEnergyGainNat_of_le_head hrest_pw fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hgt.le
            · exact (lt_trans hgt (hx_lt z hz')).le
        have hmg : deleteMergedGapNat y (x :: v :: rest) = 0 := by
          have hzero : ∀ {M : List ℕ}, M.Pairwise (· < ·) → (∀ z ∈ M, y < z) → deleteMergedGapNat y M = 0 := by
            intro M; induction M with
            | nil => intros; rfl
            | cons p ps ihM =>
              cases ps with
              | nil => intros; rfl
              | cons q qs =>
                cases qs with
                | nil => intros; rfl
                | cons r rs =>
                  intro hM hgtM
                  have hqy : y < q := hgtM q (List.mem_cons_of_mem p List.mem_cons_self)
                  have hne : q ≠ y := by lia
                  simp only [deleteMergedGapNat, hne, ↓reduceIte]
                  exact ihM (List.pairwise_cons.mp hM).2 fun z hz => hgtM z (List.mem_cons_of_mem p hz)
          exact hzero hrest_pw fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hgt
            · exact lt_trans hgt (hx_lt z hz')
        have hrem_unfold : (if v = y then rest else v :: removeSortedNat y rest) = v :: rest := hrem
        rw [hrem_unfold, hgain, hmg]; simp

private theorem anchoredTile_endpoints {a b : ℕ} {V : Finset ℕ}
    (hab : a < b) (hV : ∀ v ∈ V, a < v ∧ v < b) :
    (anchoredTile a b V).head? = some a ∧ (anchoredTile a b V).getLast? = some b := by
  have hpw : (anchoredTile a b V).Pairwise (· < ·) := sort_pairwise_lt' (insert a (insert b V))
  have hmem_iff : ∀ z, z ∈ anchoredTile a b V ↔ z = a ∨ z = b ∨ z ∈ V := fun z => by
    unfold anchoredTile; simp [Finset.mem_sort]
  have hbd : ∀ z ∈ anchoredTile a b V, a ≤ z ∧ z ≤ b := fun z hz => by
    rcases (hmem_iff z).mp hz with rfl | rfl | hv
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨(hV z hv).1.le, (hV z hv).2.le⟩
  have ha_mem : a ∈ anchoredTile a b V := (hmem_iff a).mpr (Or.inl rfl)
  have hb_mem : b ∈ anchoredTile a b V := (hmem_iff b).mpr (Or.inr (Or.inl rfl))
  have hne : anchoredTile a b V ≠ [] := fun h => by rw [h] at ha_mem; cases ha_mem
  constructor
  · cases hL : anchoredTile a b V with
    | nil => exact absurd hL hne
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq]
      rw [hL] at hpw hbd ha_mem
      have hax : a ≤ x := (hbd x List.mem_cons_self).1
      rcases List.mem_cons.mp ha_mem with rfl | hxs
      · rfl
      · have hxa : x < a := (List.pairwise_cons.mp hpw).1 a hxs
        lia
  · have hlast_some : ∃ w, (anchoredTile a b V).getLast? = some w := by
      cases hq : (anchoredTile a b V).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hq) hne
      | some w => exact ⟨w, rfl⟩
    obtain ⟨w, hw⟩ := hlast_some
    rw [hw, Option.some.injEq]
    have hw_mem : w ∈ anchoredTile a b V := List.mem_of_getLast? hw
    have hwb : w ≤ b := (hbd w hw_mem).2
    have hbw : b ≤ w := by
      have hle_last : ∀ {M : List ℕ} {w : ℕ}, M.Pairwise (· < ·) → M.getLast? = some w → ∀ z ∈ M, z ≤ w := by
        intro M; induction M with
        | nil => intro _ _ h; cases h
        | cons x xs ihM =>
          cases xs with
          | nil =>
            intro w _ hw z hz
            simp only [List.getLast?_singleton, Option.some.injEq] at hw
            have := List.mem_singleton.mp hz; subst this; subst hw; exact le_rfl
          | cons y ys =>
            intro w hM hw z hz
            have hw' : (y :: ys).getLast? = some w := by simpa using hw
            obtain ⟨hx_lt, hy_pw⟩ := List.pairwise_cons.mp hM
            rcases List.mem_cons.mp hz with rfl | hmem
            · exact le_trans (hx_lt y List.mem_cons_self).le (ihM hy_pw hw' y List.mem_cons_self)
            · exact ihM hy_pw hw' z hmem
      exact hle_last hpw hw b hb_mem
    lia

/-- **Single-Step Deletion Identity on Any Anchored Tile (`Batch 10 T1a`):**
    Erasing ANY coordinate `y : ℕ` from `V ⊆ (a, b)` satisfies:
    1. Span conservation `(adjSteps (anchoredTile a b (V.erase y))).sum = (adjSteps (anchoredTile a b V)).sum`;
    2. Exact `quadEnergy` increment `+ deleteEnergyGainNat y (anchoredTile a b V)`;
    3. Exact `burauExcessEnergy` increment `+ deleteEnergyGainNat y (anchoredTile a b V)`;
    4. Exact `maxStep` update `max (maxStep ...) (deleteMergedGapNat y ...)`;
    5. Zero energy gain whenever `y ∉ V` (repeat strike / already removed / `J_both` arm-2 hit)! -/
theorem anchoredTile_single_delete_step {a b : ℕ} (hab : a < b)
    {V : Finset ℕ} (hV : ∀ v ∈ V, a < v ∧ v < b) (y : ℕ) :
    (adjSteps (anchoredTile a b (V.erase y))).sum = (adjSteps (anchoredTile a b V)).sum ∧
    quadEnergy (adjSteps (anchoredTile a b (V.erase y))) =
      quadEnergy (adjSteps (anchoredTile a b V)) + deleteEnergyGainNat y (anchoredTile a b V) ∧
    burauExcessEnergy (adjSteps (anchoredTile a b (V.erase y))) =
      burauExcessEnergy (adjSteps (anchoredTile a b V)) + deleteEnergyGainNat y (anchoredTile a b V) ∧
    maxStep (adjSteps (anchoredTile a b (V.erase y))) =
      max (maxStep (adjSteps (anchoredTile a b V))) (deleteMergedGapNat y (anchoredTile a b V)) ∧
    (y ∉ V → deleteEnergyGainNat y (anchoredTile a b V) = 0) := by
  have hpw := sort_pairwise_lt' (insert a (insert b V))
  have hmem_iff : ∀ z, z ∈ anchoredTile a b V ↔ z = a ∨ z = b ∨ z ∈ V := fun z => by
    unfold anchoredTile; simp [Finset.mem_sort]
  have hbd : ∀ z ∈ anchoredTile a b V, a ≤ z ∧ z ≤ b := fun z hz => by
    rcases (hmem_iff z).mp hz with rfl | rfl | hv
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨(hV z hv).1.le, (hV z hv).2.le⟩
  by_cases hyV : y ∈ V
  · have hy_bd := hV y hyV
    have hy_ne_a : y ≠ a := by lia
    have hy_ne_b : y ≠ b := by lia
    have herase : insert a (insert b (V.erase y)) = (insert a (insert b V)).erase y := by
      ext z; simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro (rfl | rfl | ⟨hne, hz⟩)
        · exact ⟨hy_ne_a.symm, Or.inl rfl⟩
        · exact ⟨hy_ne_b.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨hne, Or.inr (Or.inr hz)⟩
      · rintro ⟨hne, rfl | rfl | hz⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hne, hz⟩)
    have htile_eq : anchoredTile a b (V.erase y) = removeSortedNat y (anchoredTile a b V) := by
      unfold anchoredTile; rw [herase, sort_erase_eq_removeSortedNat]
    obtain ⟨hhead, hlast⟩ := anchoredTile_endpoints hab hV
    have hstep := removeSortedNat_step_identities (y := y) (L := anchoredTile a b V) hpw
      (fun u hu => by rw [hhead] at hu; cases hu; exact hy_bd.1)
      (fun v hv => by rw [hlast] at hv; cases hv; exact hy_bd.2)
    rw [htile_eq]
    exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2, fun h => absurd hyV h⟩
  · have heraseV : V.erase y = V := Finset.erase_eq_of_notMem hyV
    have hgain0 : deleteEnergyGainNat y (anchoredTile a b V) = 0 := by
      by_cases hya : y = a
      · subst hya; exact deleteEnergyGainNat_of_le_head hpw fun z hz => (hbd z hz).1
      · by_cases hyb : y = b
        · subst hyb; exact deleteEnergyGainNat_of_ge_all hpw fun z hz => (hbd z hz).2
        · apply deleteEnergyGainNat_of_not_mem
          intro hm; rcases (hmem_iff y).mp hm with rfl | rfl | hv
          · exact hya rfl
          · exact hyb rfl
          · exact hyV hv
    have hmg0 : deleteMergedGapNat y (anchoredTile a b V) = 0 := by
      have hzero : ∀ {M : List ℕ}, M.Pairwise (· < ·) →
          (∀ z ∈ M, a ≤ z ∧ z ≤ b) → (y ∈ M → y = a ∨ y = b) → deleteMergedGapNat y M = 0 := by
        intro M; induction M with
        | nil => intros; rfl
        | cons u rest ihM =>
          cases rest with
          | nil => intros; rfl
          | cons x tail =>
            cases tail with
            | nil => intros; rfl
            | cons v rs =>
              intro hM hMbd hMab
              obtain ⟨hu_lt, hx_pw⟩ := List.pairwise_cons.mp hM
              obtain ⟨hx_lt, _⟩ := List.pairwise_cons.mp hx_pw
              have hux : u < x := hu_lt x List.mem_cons_self
              have hxv : x < v := hx_lt v List.mem_cons_self
              have hau : a ≤ u := (hMbd u List.mem_cons_self).1
              have hvb : v ≤ b := (hMbd v (List.mem_cons_of_mem u (List.mem_cons_of_mem x List.mem_cons_self))).2
              have hne : x ≠ y := by
                intro hxy; subst hxy
                rcases hMab (List.mem_cons_of_mem u List.mem_cons_self) with rfl | rfl <;> lia
              simp only [deleteMergedGapNat, hne, ↓reduceIte]
              exact ihM hx_pw (fun z hz => hMbd z (List.mem_cons_of_mem u hz))
                (fun hm => hMab (List.mem_cons_of_mem u hm))
      exact hzero hpw hbd fun hm => by
        rcases (hmem_iff y).mp hm with rfl | rfl | hv
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hv hyV
    rw [heraseV, hgain0, hmg0]
    exact ⟨rfl, by simp, by simp, by simp, fun _ => rfl⟩

/-- **Staged Coalescence Telescope & Batch Order-Independence (`Batch 10 T1a`):**
    For ANY anchored tile `[a, b]` (`a < b`), ANY live subset `V ⊆ (a, b)`, and ANY finite
    ordered deletion schedule `sched : List ℕ`:
    1. `stagedDeleteSet V sched = V \ sched.toFinset`;
    2. `quadEnergy (adjSteps (anchoredTile a b (V \ sched.toFinset))) = quadEnergy (adjSteps (anchoredTile a b V)) + stagedCoalescenceSpend a b V sched`;
    3. `burauExcessEnergy (adjSteps (anchoredTile a b (V \ sched.toFinset))) = burauExcessEnergy (adjSteps (anchoredTile a b V)) + stagedCoalescenceSpend a b V sched`;
    4. **Batch Order-Independence:** Any two schedules `sched₁, sched₂` with `sched₁.toFinset = sched₂.toFinset`
       (in particular any within-batch permutation or duplicate-event ordering) have identical total
       coalescence spend `stagedCoalescenceSpend a b V sched₁ = stagedCoalescenceSpend a b V sched₂`! -/
theorem staged_coalescence_telescope_and_batch_order_invariance {a b : ℕ} (hab : a < b)
    (V : Finset ℕ) (hV : ∀ v ∈ V, a < v ∧ v < b) (sched : List ℕ) :
    stagedDeleteSet V sched = V \ sched.toFinset ∧
    quadEnergy (adjSteps (anchoredTile a b (V \ sched.toFinset))) =
      quadEnergy (adjSteps (anchoredTile a b V)) + stagedCoalescenceSpend a b V sched ∧
    burauExcessEnergy (adjSteps (anchoredTile a b (V \ sched.toFinset))) =
      burauExcessEnergy (adjSteps (anchoredTile a b V)) + stagedCoalescenceSpend a b V sched ∧
    (∀ sched' : List ℕ, sched'.toFinset = sched.toFinset →
      stagedCoalescenceSpend a b V sched' = stagedCoalescenceSpend a b V sched) := by
  have hmain : ∀ (s : List ℕ) (U : Finset ℕ), (∀ u ∈ U, a < u ∧ u < b) →
      stagedDeleteSet U s = U \ s.toFinset ∧
      quadEnergy (adjSteps (anchoredTile a b (U \ s.toFinset))) =
        quadEnergy (adjSteps (anchoredTile a b U)) + stagedCoalescenceSpend a b U s ∧
      burauExcessEnergy (adjSteps (anchoredTile a b (U \ s.toFinset))) =
        burauExcessEnergy (adjSteps (anchoredTile a b U)) + stagedCoalescenceSpend a b U s := by
    intro s; induction s with
    | nil =>
      intro U _; simp [stagedDeleteSet, stagedCoalescenceSpend]
    | cons y ys ih =>
      intro U hU
      have hUe : ∀ u ∈ U.erase y, a < u ∧ u < b := fun u hu => hU u (Finset.mem_of_mem_erase hu)
      have hset : (U.erase y) \ ys.toFinset = U \ (y :: ys).toFinset := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, not_or]
        tauto
      obtain ⟨ih_set, ih_quad, ih_ex⟩ := ih (U.erase y) hUe
      have hstep := anchoredTile_single_delete_step hab hU y
      simp only [stagedDeleteSet, stagedCoalescenceSpend]
      refine ⟨by rw [ih_set, hset], ?_, ?_⟩
      · rw [← hset, ih_quad, hstep.2.1]; ring
      · rw [← hset, ih_ex, hstep.2.2.1]; ring
  obtain ⟨h1, h2, h3⟩ := hmain sched V hV
  refine ⟨h1, h2, h3, fun sched' heq => ?_⟩
  have h3' := (hmain sched' V hV).2.2
  rw [heq] at h3'; lia

/-- **Double-Arm Redundant-Event Decomposition & Single-Arm Legendre Specialization (`Batch 10 T1a`):**
    On a joint carrier `R ⊆ (a, b)` with raw arm-event lists `E_minus, E_plus` contained in `R`,
    set `T_minus = E_minus.toFinset`, `T_plus = E_plus.toFinset`, `J_both = T_minus ∩ T_plus`,
    `S = T_minus ∪ T_plus`, and `V = R \ S`:
    1. Exact inclusion–exclusion: `V.card + T_minus.card + T_plus.card = R.card + J_both.card`;
    2. Exact redundant-event count:
       `(E_minus.length + E_plus.length) - S.card = (E_minus.length - T_minus.card) + (E_plus.length - T_plus.card) + J_both.card`;
    3. Exact combined-schedule spend equals `burauExcessEnergy (adjSteps (anchoredTile a b V)) - burauExcessEnergy (adjSteps (anchoredTile a b R))`;
    4. Single-arm Legendre specialization (`E_plus = []`): `T_plus = ∅`, `J_both = ∅`,
       `E_minus.length - T_minus.card = (E_minus.length + 0) - S.card`. -/
theorem double_arm_redundant_event_and_jboth_decomposition {a b : ℕ} (hab : a < b)
    (R : Finset ℕ) (hR : ∀ r ∈ R, a < r ∧ r < b)
    (E_minus E_plus : List ℕ)
    (hEm : ∀ x ∈ E_minus, x ∈ R) (hEp : ∀ x ∈ E_plus, x ∈ R) :
    let T_minus := E_minus.toFinset
    let T_plus := E_plus.toFinset
    let J_both := T_minus ∩ T_plus
    let S := T_minus ∪ T_plus
    let V := R \ S
    V.card + T_minus.card + T_plus.card = R.card + J_both.card ∧
    T_minus.card ≤ E_minus.length ∧
    T_plus.card ≤ E_plus.length ∧
    S.card ≤ E_minus.length + E_plus.length ∧
    (E_minus.length + E_plus.length) - S.card =
      (E_minus.length - T_minus.card) + (E_plus.length - T_plus.card) + J_both.card ∧
    burauExcessEnergy (adjSteps (anchoredTile a b R)) +
        stagedCoalescenceSpend a b R (E_minus ++ E_plus) =
      burauExcessEnergy (adjSteps (anchoredTile a b V)) := by
  intro T_minus T_plus J_both S V
  have hS_sub : S ⊆ R := by
    intro x hx
    rcases Finset.mem_union.mp hx with hm | hp
    · exact hEm x (List.mem_toFinset.mp hm)
    · exact hEp x (List.mem_toFinset.mp hp)
  have hVS : V.card + S.card = R.card := by
    have h1 := Finset.card_sdiff_add_card_inter R S
    rw [Finset.inter_eq_right.mpr hS_sub] at h1; exact h1
  have hUI : S.card + J_both.card = T_minus.card + T_plus.card :=
    Finset.card_union_add_card_inter T_minus T_plus
  have hTm_le : T_minus.card ≤ E_minus.length := List.toFinset_card_le E_minus
  have hTp_le : T_plus.card ≤ E_plus.length := List.toFinset_card_le E_plus
  have hS_le : S.card ≤ E_minus.length + E_plus.length := by lia
  have hred : (E_minus.length + E_plus.length) - S.card =
      (E_minus.length - T_minus.card) + (E_plus.length - T_plus.card) + J_both.card := by lia
  have htel := (staged_coalescence_telescope_and_batch_order_invariance hab R hR (E_minus ++ E_plus)).2.2.1
  have happ : (E_minus ++ E_plus).toFinset = S := by
    ext x; simp [S, T_minus, T_plus]
  rw [happ] at htel
  exact ⟨by lia, hTm_le, hTp_le, hS_le, hred, htel.symm⟩

-- ============================================================================
-- Section 2: Conditional Origin-Pinned Coalescence Survival Equivalence
-- ============================================================================

private theorem adjSteps_sum_and_pos :
    ∀ {L : List ℕ} {u v : ℕ}, L.Pairwise (· < ·) → L.head? = some u → L.getLast? = some v →
      (adjSteps L).sum = v - u ∧ ∀ d ∈ adjSteps L, 0 < d
  | [], _, _, _, hh, _ => by cases hh
  | [x], u, v, _, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hh; subst hl; simp [adjSteps]
  | x :: y :: rest, u, v, hpw, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    obtain ⟨hx_lt, hy_pw⟩ := List.pairwise_cons.mp hpw
    have hxy : x < y := hx_lt y List.mem_cons_self
    have hl' : (y :: rest).getLast? = some v := by simpa using hl
    obtain ⟨ih_sum, ih_pos⟩ := adjSteps_sum_and_pos hy_pw rfl hl'
    have hyv : y ≤ v := by
      have hv_mem : v ∈ y :: rest := List.mem_of_getLast? hl'
      rcases List.mem_cons.mp hv_mem with rfl | hm
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hy_pw).1 v hm).le
    refine ⟨by simp only [adjSteps, List.sum_cons]; lia, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hm
    · lia
    · exact ih_pos d hm

private theorem quadEnergy_le_sum_sq_and_lt_iff :
    ∀ {ds : List ℕ}, (∀ d ∈ ds, 0 < d) →
      quadEnergy ds ≤ ds.sum ^ 2 ∧ (quadEnergy ds < ds.sum ^ 2 ↔ 2 ≤ ds.length)
  | [], _ => by simp [quadEnergy]
  | [d], _ => by simp [quadEnergy, sq]
  | d₁ :: d₂ :: rest, hpos => by
    have hd1 : 0 < d₁ := hpos d₁ List.mem_cons_self
    have hd2 : 0 < d₂ := hpos d₂ (List.mem_cons_of_mem d₁ List.mem_cons_self)
    have htail := quadEnergy_le_sum_sq_and_lt_iff (ds := d₂ :: rest)
      (fun d hd => hpos d (List.mem_cons_of_mem d₁ hd))
    have hsum_pos : 0 < d₂ + rest.sum := by lia
    have hlt : quadEnergy (d₁ :: d₂ :: rest) < (d₁ :: d₂ :: rest).sum ^ 2 := by
      simp only [quadEnergy, List.map_cons, List.sum_cons] at htail ⊢
      have hsq : (d₁ + (d₂ + rest.sum)) ^ 2 = d₁ * d₁ + (d₂ + rest.sum) ^ 2 + 2 * d₁ * (d₂ + rest.sum) := by ring
      have hcross : 0 < 2 * d₁ * (d₂ + rest.sum) := by nlinarith
      nlinarith [htail.1]
    exact ⟨hlt.le, ⟨fun _ => by simp, fun _ => hlt⟩⟩

/-- **Origin-Pinned Coalescence Survival Equivalence on Any Anchored Tile (`Batch 10 T1a/T2b`):**
    For ANY anchored interval `[a, b]` (`a < b`) and ANY live subset `V ⊆ (a, b)`:
    1. Span is exactly `b - a`;
    2. Complete-collapse ceiling: `quadEnergy ≤ (b - a)^2` and `burauExcessEnergy ≤ (b - a) * (b - a - 1)`;
    3. **`quadEnergy (adjSteps (anchoredTile a b V)) < (b - a)^2 ↔ V.Nonempty`**;
    4. **`burauExcessEnergy (adjSteps (anchoredTile a b V)) < (b - a) * (b - a - 1) ↔ V.Nonempty`**! -/
theorem anchoredTile_coalescence_survival_iff {a b : ℕ} (hab : a < b)
    (V : Finset ℕ) (hV : ∀ v ∈ V, a < v ∧ v < b) :
    (adjSteps (anchoredTile a b V)).sum = b - a ∧
    quadEnergy (adjSteps (anchoredTile a b V)) ≤ (b - a) ^ 2 ∧
    burauExcessEnergy (adjSteps (anchoredTile a b V)) ≤ (b - a) * (b - a - 1) ∧
    (quadEnergy (adjSteps (anchoredTile a b V)) < (b - a) ^ 2 ↔ V.Nonempty) ∧
    (burauExcessEnergy (adjSteps (anchoredTile a b V)) < (b - a) * (b - a - 1) ↔ V.Nonempty) := by
  have hpw : (anchoredTile a b V).Pairwise (· < ·) := sort_pairwise_lt' (insert a (insert b V))
  obtain ⟨hh, hl⟩ := anchoredTile_endpoints hab hV
  obtain ⟨hsum, hpos⟩ := adjSteps_sum_and_pos hpw hh hl
  obtain ⟨hq_le, hq_lt_iff⟩ := quadEnergy_le_sum_sq_and_lt_iff hpos
  rw [hsum] at hq_le hq_lt_iff
  have hex_eq := burauExcessEnergy_identities_and_coalesce_jump.1 (adjSteps (anchoredTile a b V))
  rw [hsum] at hex_eq
  have hceil : (b - a) * (b - a - 1) + (b - a) = (b - a) ^ 2 := by
    have h1 : 1 ≤ b - a := by lia
    set L := b - a
    have : L = (L - 1) + 1 := by lia
    conv_lhs => rhs; rw [this]
    rw [sq]; nlinarith
  have hlen_adj : ∀ L : List ℕ, (adjSteps L).length = L.length - 1 := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys => simp only [adjSteps, List.length_cons, ih]; lia
  have hlen_tile : (anchoredTile a b V).length = V.card + 2 := by
    unfold anchoredTile
    rw [Finset.length_sort]
    have ha_not : a ∉ insert b V := by
      simp only [Finset.mem_insert, not_or]; exact ⟨by lia, fun hv => by have := (hV a hv).1; lia⟩
    have hb_not : b ∉ V := fun hv => by have := (hV b hv).2; lia
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not]
  have h2_iff : 2 ≤ (adjSteps (anchoredTile a b V)).length ↔ V.Nonempty := by
    rw [hlen_adj, hlen_tile, ← Finset.card_pos]; lia
  refine ⟨hsum, hq_le, by lia, hq_lt_iff.trans h2_iff, ?_⟩
  rw [← hq_lt_iff.trans h2_iff]; lia

/-- **Head-Index Chart `[0, m + 1]` Initial Zero-Excess & Staged Survival Gate (`Batch 10 T1a`):**
    On head slots `R₀ = Finset.Icc 1 m` with sentinels `{0, m + 1}` (`m > 0`):
    1. Initial tile `anchoredTile 0 (m + 1) R₀` has every adjacent gap `= 1`, so
       `burauExcessEnergy = 0` and `quadEnergy = m + 1`;
    2. For ANY staged schedule `sched : List ℕ`:
       `stagedCoalescenceSpend 0 (m + 1) R₀ sched < m * (m + 1) ↔ (R₀ \ sched.toFinset).Nonempty`! -/
theorem head_index_chart_zero_init_and_staged_survival_iff (m : ℕ) (sched : List ℕ) :
    let R₀ := Finset.Icc 1 m
    burauExcessEnergy (adjSteps (anchoredTile 0 (m + 1) R₀)) = 0 ∧
    quadEnergy (adjSteps (anchoredTile 0 (m + 1) R₀)) = m + 1 ∧
    (stagedCoalescenceSpend 0 (m + 1) R₀ sched < m * (m + 1) ↔ (R₀ \ sched.toFinset).Nonempty) := by
  intro R₀
  have hR₀_bd : ∀ v ∈ R₀, 0 < v ∧ v < m + 1 := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hv; lia
  have htile_eq : anchoredTile 0 (m + 1) R₀ = List.range (m + 2) := by
    have hnd1 : (anchoredTile 0 (m + 1) R₀).Nodup := Finset.sort_nodup _ _
    have hnd2 : (List.range (m + 2)).Nodup := List.nodup_range
    have hperm : (anchoredTile 0 (m + 1) R₀).Perm (List.range (m + 2)) := by
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun z => ?_
      unfold anchoredTile
      rw [Finset.mem_sort, Finset.mem_insert, Finset.mem_insert, List.mem_range]
      simp only [R₀, Finset.mem_Icc]; lia
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) (List.pairwise_lt_range.imp le_of_lt)
  have hadj_ones : ∀ n : ℕ, ∀ d ∈ adjSteps (List.range (n + 2)), d = 1 := by
    intro n; induction n with
    | zero => intro d hd; simp [List.range_succ, adjSteps] at hd; exact hd
    | succ k ih =>
      have hrange : ∀ t : ℕ, List.range (t + 1) = List.range t ++ [t] := fun t => List.range_succ
      have happ_adj : ∀ (L : List ℕ) (p q : ℕ), adjSteps (L ++ [p, q]) = adjSteps (L ++ [p]) ++ [q - p] := by
        intro L p q; induction L with
        | nil => rfl
        | cons x xs ihL =>
          cases xs with
          | nil => rfl
          | cons y ys =>
            simp only [List.cons_append, adjSteps]
            rw [← List.cons_append, ← List.cons_append, ihL]
            simp only [List.cons_append]
      have hrew : List.range (k + 3) = List.range (k + 1) ++ [k + 1, k + 2] := by
        rw [List.range_succ, List.range_succ, List.append_assoc]; rfl
      rw [hrew, happ_adj, ← List.range_succ]
      intro d hd
      rcases List.mem_append.mp hd with hm | hs
      · exact ih d hm
      · have h1 := List.mem_singleton.mp hs; lia
  have hex0 : burauExcessEnergy (adjSteps (anchoredTile 0 (m + 1) R₀)) = 0 := by
    rw [htile_eq, burauExcessEnergy_identities_and_coalesce_jump.2.1]
    intro d hd; rw [hadj_ones m d hd]
  have hsum := (anchoredTile_coalescence_survival_iff (Nat.succ_pos m) R₀ hR₀_bd).1
  have hq0 : quadEnergy (adjSteps (anchoredTile 0 (m + 1) R₀)) = m + 1 := by
    have h1 := burauExcessEnergy_identities_and_coalesce_jump.1 (adjSteps (anchoredTile 0 (m + 1) R₀))
    lia
  have htel := (staged_coalescence_telescope_and_batch_order_invariance (Nat.succ_pos m) R₀ hR₀_bd sched).2.2.1
  rw [hex0, zero_add] at htel
  have hV_bd : ∀ v ∈ R₀ \ sched.toFinset, 0 < v ∧ v < m + 1 := fun v hv => hR₀_bd v (Finset.mem_sdiff.mp hv).1
  have hsurv := (anchoredTile_coalescence_survival_iff (Nat.succ_pos m) (R₀ \ sched.toFinset) hV_bd).2.2.2.2
  have hceil : (m + 1 - 0) * (m + 1 - 0 - 1) = m * (m + 1) := by
    simp only [Nat.sub_zero, Nat.add_sub_cancel]; ring
  rw [hceil, htel] at hsurv
  exact ⟨hex0, hq0, hsurv⟩

/-- **Direct Twin Prime & Legendre Coalescence-Budget Survival Receivers (`Batch 10 T1a/T2b`):**
    On ANY physical carrier `R ⊆ (a, b)` (`a < b`):
    1. Twin Prime survival: `burauExcessEnergy (adjSteps (anchoredTile a b W_twin)) < (b - a) * (b - a - 1) ↔ W_twin.Nonempty`
       (and equivalently via staged spend from `R` removing `S_twin`);
    2. Legendre single-arm survival: `burauExcessEnergy (adjSteps (anchoredTile a b W_leg)) < (b - a) * (b - a - 1) ↔ W_leg.Nonempty`! -/
theorem twin_and_legendre_origin_pinned_coalescence_survival_receivers {a b : ℕ} (hab : a < b)
    (R : Finset ℕ) (hR : ∀ r ∈ R, a < r ∧ r < b) :
    let W_twin := R.filter (fun x => x.Prime ∧ (x + 2).Prime)
    let W_leg := R.filter Nat.Prime
    (burauExcessEnergy (adjSteps (anchoredTile a b W_twin)) < (b - a) * (b - a - 1) ↔ W_twin.Nonempty) ∧
    (burauExcessEnergy (adjSteps (anchoredTile a b W_leg)) < (b - a) * (b - a - 1) ↔ W_leg.Nonempty) := by
  intro W_twin W_leg
  exact ⟨(anchoredTile_coalescence_survival_iff hab W_twin fun x hx => hR x (Finset.mem_filter.mp hx).1).2.2.2.2,
    (anchoredTile_coalescence_survival_iff hab W_leg fun x hx => hR x (Finset.mem_filter.mp hx).1).2.2.2.2⟩

-- ============================================================================
-- Section 3: Attained Cofactor Ceiling & Zero-Support Trimming `H1` Transfer
-- ============================================================================

/-- **Exact Attained Cofactor Feasibility Interval (`Batch 10 T2a`):**
    For any positive prime `p` and positive cofactor `k`, a prime conductor `q` gives a shell hit
    `x = p * q * k ∈ [ℓ, h]` with square onset `q^2 ≤ x` iff `q` lies in the closed integer interval
    `[(ℓ + p * k - 1) / (p * k), min (p * k) (h / (p * k))]`!
    Dense (`p * q ≤ C`) and sparse (`C < p * q`) bank constraints intersect with `q ≤ C / p`
    and `C / p + 1 ≤ q`, respectively. -/
theorem exact_attained_cofactor_q_interval_iff {p k ℓ h C q : ℕ} (hp : 0 < p) (hk : 0 < k) :
    (q ^ 2 ≤ p * q * k ∧ ℓ ≤ p * q * k ∧ p * q * k ≤ h ↔
      (ℓ + p * k - 1) / (p * k) ≤ q ∧ q ≤ min (p * k) (h / (p * k))) ∧
    (p * q ≤ C ↔ q ≤ C / p) ∧
    (C < p * q ↔ C / p + 1 ≤ q) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hsq_iff : q ^ 2 ≤ p * q * k ↔ q ≤ p * k := by
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact Nat.zero_le _
      · have h1 : q * q ≤ q * (p * k) := by
          calc q * q = q ^ 2 := (sq q).symm
          _ ≤ p * q * k := h
          _ = q * (p * k) := by ring
        exact le_of_mul_le_mul_left h1 hq
    · intro h
      calc q ^ 2 = q * q := sq q
      _ ≤ q * (p * k) := Nat.mul_le_mul_left q h
      _ = p * q * k := by ring
  have hhi_iff : p * q * k ≤ h ↔ q ≤ h / (p * k) := by
    rw [show p * q * k = q * (p * k) by ring, Nat.le_div_iff_mul_le hpk]
  have hlo_iff : ℓ ≤ p * q * k ↔ (ℓ + p * k - 1) / (p * k) ≤ q := by
    rw [show p * q * k = q * (p * k) by ring]
    constructor
    · intro h
      exact (Nat.div_le_iff_le_mul_add_pred hpk).mpr (by lia)
    · intro h
      have h1 := (Nat.div_le_iff_le_mul_add_pred hpk).mp h
      lia
  have hdense : p * q ≤ C ↔ q ≤ C / p := by
    rw [mul_comm, Nat.le_div_iff_mul_le hp]
  have hsparse : C < p * q ↔ C / p + 1 ≤ q := by
    rw [← not_le, hdense, not_le]; exact Nat.succ_le_iff.symm
  refine ⟨?_, hdense, hsparse⟩
  rw [hsq_iff, hlo_iff, hhi_iff, le_min_iff]; tauto

/-- **Zero-Support Trimming Moment Invariance & Exact Concentration Rescaling (`Batch 10 T2a`):**
    If `C' ⊆ C` is obtained by trimming zero-multiplicity cofactor coordinates (`∀ k ∈ C \ C', m k = 0`),
    then ALL five hit moments `(N, P, Q, L, L_C)` are 100% identically preserved, and the two
    concentration indices rescale by the exact population ratios:
    `κ'_all / κ_all = a' / a` and `κ'_comp / κ_comp = (a' - G') / (a - G)` (both `≤ 1`)! -/
theorem zero_support_trimming_moments_and_concentration_rescaling
    (C C' : Finset ℕ) (m : ℕ → ℕ) (hsub : C' ⊆ C) (hzero : ∀ k ∈ C \ C', m k = 0) :
    let a := C.card; let G := (C.filter Nat.Prime).card
    let a' := C'.card; let G' := (C'.filter Nat.Prime).card
    let N := ∑ k ∈ C, m k; let P := ∑ k ∈ C.filter Nat.Prime, m k
    let Q := ∑ k ∈ C.filter (fun k => ¬ k.Prime), m k
    let L := ∑ k ∈ C, (m k) ^ 2; let L_C := ∑ k ∈ C.filter (fun k => ¬ k.Prime), (m k) ^ 2
    let N' := ∑ k ∈ C', m k; let P' := ∑ k ∈ C'.filter Nat.Prime, m k
    let Q' := ∑ k ∈ C'.filter (fun k => ¬ k.Prime), m k
    let L' := ∑ k ∈ C', (m k) ^ 2; let L_C' := ∑ k ∈ C'.filter (fun k => ¬ k.Prime), (m k) ^ 2
    N' = N ∧ P' = P ∧ Q' = Q ∧ L' = L ∧ L_C' = L_C ∧
    a' ≤ a ∧ a' - G' ≤ a - G ∧
    (0 < a → 0 < L → 0 < N →
      (((a' : ℚ) * (L' : ℚ)) / (N' : ℚ) ^ 2) / (((a : ℚ) * (L : ℚ)) / (N : ℚ) ^ 2) = (a' : ℚ) / (a : ℚ)) ∧
    (0 < a - G → 0 < L_C → 0 < Q →
      ((((a' - G' : ℕ) : ℚ) * (L_C' : ℚ)) / (Q' : ℚ) ^ 2) / ((((a - G : ℕ) : ℚ) * (L_C : ℚ)) / (Q : ℚ) ^ 2) =
        ((a' - G' : ℕ) : ℚ) / ((a - G : ℕ) : ℚ)) := by
  intro a G a' G' N P Q L L_C N' P' Q' L' L_C'
  have hsum_eq : ∀ (f : ℕ → ℕ) (p : ℕ → Prop) [DecidablePred p],
      (∀ k ∈ C \ C', f k = 0) → ∑ k ∈ C'.filter p, f k = ∑ k ∈ C.filter p, f k := fun f p _ hf0 => by
    refine Finset.sum_subset (Finset.filter_subset_filter p hsub) fun k hkC hknot => ?_
    have hk_in : k ∈ C := (Finset.mem_filter.mp hkC).1
    have hk_p : p k := (Finset.mem_filter.mp hkC).2
    have hk_not' : k ∉ C' := fun h => hknot (Finset.mem_filter.mpr ⟨h, hk_p⟩)
    exact hf0 k (Finset.mem_sdiff.mpr ⟨hk_in, hk_not'⟩)
  have hN : N' = N := Finset.sum_subset hsub fun k hk hnot => hzero k (Finset.mem_sdiff.mpr ⟨hk, hnot⟩)
  have hP : P' = P := hsum_eq m Nat.Prime hzero
  have hQ : Q' = Q := hsum_eq m (fun k => ¬ k.Prime) hzero
  have hL : L' = L := Finset.sum_subset hsub fun k hk hnot => by
    rw [hzero k (Finset.mem_sdiff.mpr ⟨hk, hnot⟩)]; norm_num
  have hLC : L_C' = L_C := hsum_eq (fun k => (m k) ^ 2) (fun k => ¬ k.Prime) fun k hk => by
    rw [hzero k hk]; norm_num
  have ha_le : a' ≤ a := Finset.card_le_card hsub
  have hcomp_card : ∀ S : Finset ℕ, (S.filter (fun k => ¬ k.Prime)).card = S.card - (S.filter Nat.Prime).card := fun S => by
    have h1 := Finset.sum_filter_add_sum_filter_not S Nat.Prime (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1; lia
  have hcomp_le : a' - G' ≤ a - G := by
    rw [← hcomp_card C', ← hcomp_card C]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  refine ⟨hN, hP, hQ, hL, hLC, ha_le, hcomp_le, fun ha hLpos hNpos => ?_, fun hcomp hLCpos hQpos => ?_⟩
  · rw [hL, hN]
    have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
    have hLq : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hLpos)
    have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
    field_simp [haq, hLq, hNq]
  · rw [hLC, hQ]
    have hcq : ((a - G : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcomp)
    have hLCq : (L_C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hLCpos)
    have hQq : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
    field_simp [hcq, hLCq, hQq]

/-- **Trimmed Cofactor-Band Variance `H1` Legendre Receiver (`Batch 10 T2a` × `G2.42`):**
    Transfers zero-support trimmed cofactor populations `C'_d i ⊆ C_d i` and `C'_s i ⊆ C_s i`
    directly into `G2.42`'s centered two-colour variance `H1` Legendre receiver without re-proving
    the pair-fiber domination bound: positive trimmed variance floor (or bandwise max of full and
    trimmed variance floors!) unconditionally certifies `(T.filter Nat.Prime).Nonempty`! -/
theorem legendre_h1_trimmed_cofactor_variance_transfer {T : Finset ℕ} {z c B_max : ℕ}
    (E_dense : Finset (ℕ × ℕ))
    (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max) (hz4 : B_max < (z + 1) ^ 4)
    (hE_sub : E_dense ⊆ primeBand z c ×ˢ primeBand c (Nat.sqrt B_max))
    (hT : ∀ n ∈ T, 2 ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n)
    {ι : Type*} (I_d I_s : Finset ι)
    (C_d C'_d C_s C'_s : ι → Finset ℕ) (m_d m_s : ι → ℕ → ℕ)
    (hsub_d : ∀ i ∈ I_d, C'_d i ⊆ C_d i ∧ ∀ k ∈ C_d i \ C'_d i, m_d i k = 0)
    (hsub_s : ∀ i ∈ I_s, C'_s i ⊆ C_s i ∧ ∀ k ∈ C_s i \ C'_s i, m_s i k = 0)
    (hPd : (∑ i ∈ I_d, ∑ k ∈ (C_d i).filter Nat.Prime, m_d i k : ℤ) ≤
      ∑ e ∈ E_dense, ((guardedPairFiber T e.1 e.2).card : ℤ))
    (hPs : (∑ i ∈ I_s, ∑ k ∈ (C_s i).filter Nat.Prime, m_s i k : ℤ) ≤
      ∑ e ∈ (primeBand z c ×ˢ primeBand c (Nat.sqrt B_max)) \ E_dense, ((guardedPairFiber T e.1 e.2).card : ℤ)) :
    let varFloor : Finset ℕ → (ℕ → ℕ) → ℕ := fun C m =>
      let a := C.card; let G := (C.filter Nat.Prime).card
      let N := ∑ k ∈ C, m k; let L := ∑ k ∈ C, (m k) ^ 2
      let D := Nat.sqrt (G * (a - G) * (a * L - N ^ 2))
      if 0 < a ∧ D ≤ G * N then (G * N - D + a - 1) / a else 0
    let S_AB : ℤ := ∑ p ∈ primeBand z c ∪ primeBand c (Nat.sqrt B_max), ((guardedOwnerFiber T p).card : ℤ)
    let L_trim : ℤ := (∑ i ∈ I_d, (varFloor (C'_d i) (m_d i) : ℤ)) + ∑ i ∈ I_s, (varFloor (C'_s i) (m_s i) : ℤ)
    (T.card : ℤ) - S_AB + L_trim ≤ ((T.filter Nat.Prime).card : ℤ) ∧
    (0 < (T.card : ℤ) - S_AB + L_trim → (T.filter Nat.Prime).Nonempty) := by
  have hPd' : (∑ i ∈ I_d, ∑ k ∈ (C'_d i).filter Nat.Prime, m_d i k : ℤ) ≤
      ∑ e ∈ E_dense, ((guardedPairFiber T e.1 e.2).card : ℤ) := by
    have heq : (∑ i ∈ I_d, ∑ k ∈ (C'_d i).filter Nat.Prime, (m_d i k : ℤ)) =
        ∑ i ∈ I_d, ∑ k ∈ (C_d i).filter Nat.Prime, (m_d i k : ℤ) :=
      Finset.sum_congr rfl fun i hi => by
        have hnat := (zero_support_trimming_moments_and_concentration_rescaling (C_d i) (C'_d i) (m_d i)
          (hsub_d i hi).1 (hsub_d i hi).2).2.1
        exact_mod_cast hnat
    simpa [Nat.cast_sum, heq] using hPd
  have hPs' : (∑ i ∈ I_s, ∑ k ∈ (C'_s i).filter Nat.Prime, m_s i k : ℤ) ≤
      ∑ e ∈ (primeBand z c ×ˢ primeBand c (Nat.sqrt B_max)) \ E_dense, ((guardedPairFiber T e.1 e.2).card : ℤ) := by
    have heq : (∑ i ∈ I_s, ∑ k ∈ (C'_s i).filter Nat.Prime, (m_s i k : ℤ)) =
        ∑ i ∈ I_s, ∑ k ∈ (C_s i).filter Nat.Prime, (m_s i k : ℤ) :=
      Finset.sum_congr rfl fun i hi => by
        have hnat := (zero_support_trimming_moments_and_concentration_rescaling (C_s i) (C'_s i) (m_s i)
          (hsub_s i hi).1 (hsub_s i hi).2).2.1
        exact_mod_cast hnat
    simpa [Nat.cast_sum, heq] using hPs
  exact legendre_h1_variance_cofactor_band_floor E_dense hz_le hc_le hz4 hE_sub hT I_d I_s C'_d C'_s m_d m_s hPd' hPs'

#print axioms anchoredTile_single_delete_step
#print axioms staged_coalescence_telescope_and_batch_order_invariance
#print axioms double_arm_redundant_event_and_jboth_decomposition
#print axioms anchoredTile_coalescence_survival_iff
#print axioms head_index_chart_zero_init_and_staged_survival_iff
#print axioms twin_and_legendre_origin_pinned_coalescence_survival_receivers
#print axioms exact_attained_cofactor_q_interval_iff
#print axioms zero_support_trimming_moments_and_concentration_rescaling
#print axioms legendre_h1_trimmed_cofactor_variance_transfer

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Batch10CoalescenceTelescopeAndTrimmedH1Transfers
