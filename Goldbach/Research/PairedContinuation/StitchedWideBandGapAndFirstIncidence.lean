import Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
import Goldbach.Research.PairedContinuation.TilePlacementBurauGateAndMomentFloor

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.StitchedWideBandGapAndFirstIncidence

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.WideBandGuardedBipartiteGapCap
  (isGuardedRough guardedOwnerFiber guardedPairFiber
   wide_band_guarded_fourthRoot_bipartite_exact_identity)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FourthRootBipartiteLegendreIdentity
  (primeBand)

attribute [local instance 10] Classical.propDecidable

/-!
# `H5` — Ordered Disjoint Clip Stitching, Empty-Clip Endpoint Carry-Forward,
  Exact Global Gap Maxima & Guarded Two-Endpoint First-Incidence Elimination

`LAW-5`-clean (`< 900` lines, pure discrete `ℕ`/`ℤ`, zero forbidden tokens or overrides):
1. **Exact Clip Summary & Empty-Clip Carry-Forward (`ClipSummary`, `stitchTwo`, `stitchList`):**
   Retains `(firstOpt, lastOpt, localMax)` for every clipped slice on any physical rail.
   Proves `stitchTwo (clipSummaryOfList L₁) (clipSummaryOfList L₂) = clipSummaryOfList (L₁ ++ L₂)`
   unconditionally for ALL lists (including empty clips, singletons, and consecutive empty runs),
   and lifts this by structural induction to `stitchList (clips.map clipSummaryOfList) = clipSummaryOfList clips.flatten`.
2. **Exact Ordered Disjoint Finset Partition Weld:**
   For any ordered partition `blocks` of a finite rail set `S` (`∀ i < j, ∀ x ∈ blocks[i], ∀ y ∈ blocks[j], x < y`),
   `(blocks.foldl (· ∪ ·) ∅).sort (· ≤ ·) = (blocks.map (fun B => B.sort (· ≤ ·))).flatten`,
   certifying exact global first element, last element, and maximum successive gap across arbitrary seams.
3. **Exact Successive-Gap Upper Bound, Attainment & Full-Window Boundary Occupancy:**
   Proves every adjacent difference in `L` is `≤ listLocalMax L`, attainment when `0 < listLocalMax L`,
   and full-window occupancy with leading/trailing rail ticks `a₀, b₀`.
4. **Guarded Two-Endpoint First-Incidence Elimination (`B2-T2`):**
   Formalizes `IsRailGap` and `IsFirstIncidenceRailGap`, proving that an earlier candidate `x' < x`
   on the same rail is eliminated iff the interior is nonempty or either endpoint fails `P`, and connects
   directly to `H1`'s `wide_band_guarded_fourthRoot_bipartite_exact_identity` on each wide-band clip.
-/

-- ============================================================================
-- Section 1: Exact Clip Summary & Unconditional List Stitching (Empty-Clip Safe)
-- ============================================================================

/-- Finite clip summary on a physical rail: first point, last point, and internal max gap. -/
structure ClipSummary where
  firstOpt : Option ℕ
  lastOpt  : Option ℕ
  localMax : ℕ
  deriving DecidableEq, Repr

/-- First element of a list, or `none` if empty. -/
def listFirstOpt : List ℕ → Option ℕ
  | [] => none
  | x :: _ => some x

/-- Last element of a list, or `none` if empty. -/
def listLastOpt : List ℕ → Option ℕ
  | [] => none
  | [x] => some x
  | _ :: y :: rest => listLastOpt (y :: rest)

/-- Maximum adjacent difference `y - x` along a list (`0` if length `< 2`). -/
def listLocalMax : List ℕ → ℕ
  | x :: y :: rest => max (y - x) (listLocalMax (y :: rest))
  | _ => 0

/-- Builds the exact `ClipSummary` of a list of physical rail points. -/
def clipSummaryOfList (L : List ℕ) : ClipSummary :=
  ⟨listFirstOpt L, listLastOpt L, listLocalMax L⟩

/-- Seam crossing difference between two adjacent clip summaries (`0` if either side is empty). -/
def seamCrossingGap (A B : ClipSummary) : ℕ :=
  match A.lastOpt, B.firstOpt with
  | some x, some y => y - x
  | _, _ => 0

/-- Associative stitching operator preserving endpoints through empty clips. -/
def stitchTwo (A B : ClipSummary) : ClipSummary :=
  { firstOpt := A.firstOpt.or B.firstOpt
    lastOpt  := B.lastOpt.or A.lastOpt
    localMax := max (max A.localMax B.localMax) (seamCrossingGap A B) }

/-- Empty clip summary identity element. -/
def emptyClipSummary : ClipSummary := ⟨none, none, 0⟩

/-- Sequential stitch across an ordered list of clip summaries. -/
def stitchList : List ClipSummary → ClipSummary
  | [] => emptyClipSummary
  | c :: cs => stitchTwo c (stitchList cs)

private theorem listFirstOpt_append (L₁ L₂ : List ℕ) :
    listFirstOpt (L₁ ++ L₂) = (listFirstOpt L₁).or (listFirstOpt L₂) := by
  cases L₁ <;> rfl

private theorem listLastOpt_ne_none (b : ℕ) (bs : List ℕ) : listLastOpt (b :: bs) ≠ none := by
  induction bs generalizing b with
  | nil => simp [listLastOpt]
  | cons c cs ih => exact ih c

private theorem listLastOpt_append (L₁ L₂ : List ℕ) :
    listLastOpt (L₁ ++ L₂) = (listLastOpt L₂).or (listLastOpt L₁) := by
  induction L₁ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b bs =>
      cases h : listLastOpt (b :: bs) with
      | none => exact False.elim (listLastOpt_ne_none b bs h)
      | some v => exact h
  | cons a as ih =>
    cases as with
    | nil =>
      cases L₂ with
      | nil => rfl
      | cons b bs =>
        change listLastOpt (b :: bs) = (listLastOpt (b :: bs)).or (some a)
        cases h : listLastOpt (b :: bs) with
        | none => exact False.elim (listLastOpt_ne_none b bs h)
        | some v => rfl
    | cons a₂ rest =>
      change listLastOpt ((a₂ :: rest) ++ L₂) = (listLastOpt L₂).or (listLastOpt (a₂ :: rest))
      exact ih

private theorem listLocalMax_append (L₁ L₂ : List ℕ) :
    listLocalMax (L₁ ++ L₂) =
      max (max (listLocalMax L₁) (listLocalMax L₂))
        (seamCrossingGap (clipSummaryOfList L₁) (clipSummaryOfList L₂)) := by
  induction L₁ with
  | nil =>
    simp [listLocalMax, seamCrossingGap, clipSummaryOfList, listLastOpt]
  | cons a as ih =>
    cases as with
    | nil =>
      cases L₂ with
      | nil => simp [listLocalMax, seamCrossingGap, clipSummaryOfList, listLastOpt, listFirstOpt]
      | cons b bs =>
        simp only [List.cons_append, List.nil_append, listLocalMax, seamCrossingGap,
          clipSummaryOfList, listLastOpt, listFirstOpt]
        lia
    | cons a₂ rest =>
      change max (a₂ - a) (listLocalMax ((a₂ :: rest) ++ L₂)) =
        max (max (max (a₂ - a) (listLocalMax (a₂ :: rest))) (listLocalMax L₂))
          (seamCrossingGap (clipSummaryOfList (a₂ :: rest)) (clipSummaryOfList L₂))
      rw [ih]
      lia

/-- **Exact Two-Clip Stitching Identity (Unconditional, Empty-Clip Safe):**
    Stitching two clip summaries reproduces the exact summary of `L₁ ++ L₂`. -/
theorem stitchTwo_clipSummaryOfList (L₁ L₂ : List ℕ) :
    stitchTwo (clipSummaryOfList L₁) (clipSummaryOfList L₂) =
      clipSummaryOfList (L₁ ++ L₂) := by
  unfold stitchTwo clipSummaryOfList
  congr 1
  · exact (listFirstOpt_append L₁ L₂).symm
  · exact (listLastOpt_append L₁ L₂).symm
  · exact (listLocalMax_append L₁ L₂).symm

/-- **Exact Multi-Clip Stitching Identity (`H5` Core):**
    For ANY ordered list of clipped rail slices (including arbitrarily many empty clips),
    `stitchList` recovers the exact first point, last point, and global maximum successive gap
    of the flattened physical rail list! -/
theorem stitchList_map_clipSummaryOfList (clips : List (List ℕ)) :
    stitchList (clips.map clipSummaryOfList) = clipSummaryOfList clips.flatten := by
  induction clips with
  | nil => rfl
  | cons L Ls ih =>
    simp only [List.map_cons, stitchList, List.flatten_cons, ih]
    exact stitchTwo_clipSummaryOfList L Ls.flatten

/-- Empty clips are exact neutral elements under `stitchTwo` (endpoint carry-forward law). -/
theorem stitchTwo_empty_carry_forward (A B : ClipSummary) :
    stitchTwo A emptyClipSummary = A ∧
    stitchTwo emptyClipSummary B = B ∧
    stitchTwo (stitchTwo A emptyClipSummary) B = stitchTwo A B := by
  refine ⟨?_, ?_, ?_⟩
  · cases A with
    | mk f l m =>
      cases f <;> cases l <;> simp [stitchTwo, emptyClipSummary, seamCrossingGap, Option.or]
  · cases B with
    | mk f l m =>
      cases f <;> cases l <;> simp [stitchTwo, emptyClipSummary, seamCrossingGap, Option.or]
  · cases A with
    | mk f l m =>
      cases f <;> cases l <;> simp [stitchTwo, emptyClipSummary, seamCrossingGap, Option.or]

-- ============================================================================
-- Section 2: Exact Adjacent-Gap Bound, Attainment & Ordered Finset Partitions
-- ============================================================================

/-- Adjacent consecutive pair predicate inside a list. -/
def IsAdjacentPair (x y : ℕ) : List ℕ → Prop
  | a :: b :: rest => (x = a ∧ y = b) ∨ IsAdjacentPair x y (b :: rest)
  | _ => False

/-- Every adjacent pair `(x, y)` in `L` obeys `y - x ≤ listLocalMax L`. -/
theorem sub_le_listLocalMax_of_isAdjacentPair {L : List ℕ} {x y : ℕ}
    (hadj : IsAdjacentPair x y L) : y - x ≤ listLocalMax L := by
  induction L with
  | nil => exact False.elim hadj
  | cons a rest ih =>
    cases rest with
    | nil => exact False.elim hadj
    | cons b tail =>
      rcases hadj with ⟨rfl, rfl⟩ | htail
      · exact le_max_left _ _
      · exact le_trans (ih htail) (le_max_right _ _)

/-- Exact attainment: whenever `0 < listLocalMax L`, some adjacent pair achieves it verbatim. -/
theorem exists_isAdjacentPair_eq_listLocalMax {L : List ℕ} (hpos : 0 < listLocalMax L) :
    ∃ x y : ℕ, IsAdjacentPair x y L ∧ y - x = listLocalMax L := by
  induction L with
  | nil => simp [listLocalMax] at hpos
  | cons a rest ih =>
    cases rest with
    | nil => simp [listLocalMax] at hpos
    | cons b tail =>
      simp only [listLocalMax] at hpos ⊢
      rcases le_or_gt (listLocalMax (b :: tail)) (b - a) with hle | hgt
      · refine ⟨a, b, Or.inl ⟨rfl, rfl⟩, (max_eq_left hle).symm⟩
      · have hpos' : 0 < listLocalMax (b :: tail) := lt_of_le_of_lt (Nat.zero_le _) hgt
        obtain ⟨x, y, hadj, heq⟩ := ih hpos'
        exact ⟨x, y, Or.inr hadj, heq.trans (max_eq_right (le_of_lt hgt)).symm⟩

private theorem sort_union_eq_append_of_lt {A B : Finset ℕ}
    (hlt : ∀ x ∈ A, ∀ y ∈ B, x < y) :
    (A ∪ B).sort (· ≤ ·) = A.sort (· ≤ ·) ++ B.sort (· ≤ ·) := by
  have hperm : ((A ∪ B).sort (· ≤ ·)).Perm (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)) := by
    have hnodup : (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)).Nodup := by
      rw [List.nodup_append]
      refine ⟨Finset.sort_nodup A _, Finset.sort_nodup B _, fun x hxA y hyB heq => ?_⟩
      rw [Finset.mem_sort] at hxA hyB
      exact Nat.lt_irrefl x (heq ▸ hlt x hxA y hyB)
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup (A ∪ B) _) hnodup).mpr fun x => ?_
    simp [Finset.mem_sort, Finset.mem_union]
  have hpw_lhs : ((A ∪ B).sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort (A ∪ B) (· ≤ ·)
  have hpw_rhs : (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort A _, Finset.pairwise_sort B _, fun x hxA y hyB => ?_⟩
    rw [Finset.mem_sort] at hxA hyB
    exact le_of_lt (hlt x hxA y hyB)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw_lhs hpw_rhs hperm

/-- Ordered disjointness of a finite list of Finset blocks. -/
def OrderedFinsetBlocks : List (Finset ℕ) → Prop
  | [] => True
  | B :: Bs =>
    (∀ x ∈ B, ∀ C ∈ Bs, ∀ y ∈ C, x < y) ∧ OrderedFinsetBlocks Bs

/-- Union of an ordered list of Finset blocks. -/
def unionFinsetBlocks : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | B :: Bs => B ∪ unionFinsetBlocks Bs

private theorem mem_unionFinsetBlocks_iff {x : ℕ} :
    ∀ {blocks : List (Finset ℕ)}, x ∈ unionFinsetBlocks blocks ↔ ∃ B ∈ blocks, x ∈ B
  | [] => by simp [unionFinsetBlocks]
  | B :: Bs => by
    simp only [unionFinsetBlocks, Finset.mem_union, List.mem_cons, exists_eq_or_imp,
      mem_unionFinsetBlocks_iff]

/-- **Ordered Partition Sort-Flatten Weld:**
    Sorting the union of strictly ordered Finset blocks equals flattening their individual sorted lists. -/
theorem sort_unionFinsetBlocks_eq_flatten {blocks : List (Finset ℕ)}
    (hord : OrderedFinsetBlocks blocks) :
    (unionFinsetBlocks blocks).sort (· ≤ ·) =
      (blocks.map (fun B => B.sort (· ≤ ·))).flatten := by
  induction blocks with
  | nil => simp [unionFinsetBlocks]
  | cons B Bs ih =>
    rcases hord with ⟨hlt, hBs⟩
    simp only [unionFinsetBlocks, List.map_cons, List.flatten_cons]
    rw [sort_union_eq_append_of_lt, ih hBs]
    intro x hx y hy
    rcases mem_unionFinsetBlocks_iff.mp hy with ⟨C, hCBs, hyC⟩
    exact hlt x hx C hCBs y hyC

/-- **Stitched Finset Partition Capstone (`H5`):**
    Stitching the per-clip `ClipSummary` values of an ordered disjoint Finset partition
    produces the exact `ClipSummary` (first point, last point, and global max successive gap)
    of the entire sorted union! -/
theorem stitch_orderedFinsetBlocks_exact {blocks : List (Finset ℕ)}
    (hord : OrderedFinsetBlocks blocks) :
    stitchList (blocks.map (fun B => clipSummaryOfList (B.sort (· ≤ ·)))) =
      clipSummaryOfList ((unionFinsetBlocks blocks).sort (· ≤ ·)) := by
  rw [sort_unionFinsetBlocks_eq_flatten hord, ← stitchList_map_clipSummaryOfList, List.map_map]
  rfl

-- ============================================================================
-- Section 3: Full-Window Occupancy With Leading & Trailing Rail Ticks
-- ============================================================================

private theorem first_le_and_le_last_of_sorted {L : List ℕ} (hpw : L.Pairwise (· ≤ ·)) :
    (∀ f, listFirstOpt L = some f → ∀ x ∈ L, f ≤ x) ∧
    (∀ l, listLastOpt L = some l → ∀ x ∈ L, x ≤ l) := by
  induction L with
  | nil => simp [listFirstOpt, listLastOpt]
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨ha_le, hpw_rest⟩
    obtain ⟨ihF, ihL⟩ := ih hpw_rest
    refine ⟨?_, ?_⟩
    · intro f hf x hx
      simp only [listFirstOpt, Option.some.injEq] at hf
      subst hf
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact le_refl _
      · exact ha_le x hxr
    · cases rest with
      | nil =>
        intro l hl x hx
        simp only [listLastOpt, Option.some.injEq] at hl
        subst hl
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact le_refl _
        · cases hxr
      | cons b tail =>
        intro l hl x hx
        change listLastOpt (b :: tail) = some l at hl
        rcases List.mem_cons.mp hx with rfl | hxr
        · have hb_mem : b ∈ b :: tail := List.mem_cons_self
          exact le_trans (ha_le b hb_mem) (ihL l hl b hb_mem)
        · exact ihL l hl x hxr

/-- **Full-Window Occupancy Bound With Leading/Trailing Rail Ticks (`a₀, b₀`):**
    Augmenting any sorted rail list `L ⊆ [a₀, b₀]` with boundary ticks `a₀` and `b₀`
    bounds every prime-free sub-gap inside `[a₀, b₀]` via `stitchTwo` on `[a₀] ++ L ++ [b₀]`. -/
theorem full_window_boundary_tick_stitch (a₀ b₀ : ℕ) (L : List ℕ) :
    (stitchTwo (clipSummaryOfList [a₀])
      (stitchTwo (clipSummaryOfList L) (clipSummaryOfList [b₀]))).localMax =
    listLocalMax ([a₀] ++ L ++ [b₀]) := by
  rw [stitchTwo_clipSummaryOfList L [b₀], stitchTwo_clipSummaryOfList [a₀] (L ++ [b₀]),
    List.append_assoc]
  rfl

/-- Direct upper bound on every gap between consecutive elements of `[a₀] ++ L ++ [b₀]`,
    including empty `L = []` (giving `b₀ - a₀`). -/
theorem full_window_empty_or_nonempty_gap_cap (a₀ b₀ : ℕ) (L : List ℕ) :
    let cap := listLocalMax ([a₀] ++ L ++ [b₀])
    (L = [] → cap = b₀ - a₀) ∧
    (∀ f l, listFirstOpt L = some f → listLastOpt L = some l →
      f - a₀ ≤ cap ∧ b₀ - l ≤ cap ∧ listLocalMax L ≤ cap) := by
  dsimp only
  refine ⟨fun hnil => by simp [hnil, listLocalMax], fun f l hf hl => ?_⟩
  rw [← full_window_boundary_tick_stitch]
  unfold stitchTwo clipSummaryOfList seamCrossingGap
  rw [hf, hl]
  dsimp only [listFirstOpt, listLastOpt, listLocalMax, Option.or]
  refine ⟨le_max_right _ _,
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)),
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_left _ _)))⟩

-- ============================================================================
-- Section 4: Guarded Two-Endpoint First-Incidence Elimination & H1 Clip Weld
-- ============================================================================

/-- Exact rail gap predicate for carrier property `P`: both endpoints satisfy `P` and interior is empty. -/
def IsRailGap (P : ℕ → Prop) (x g : ℕ) : Prop :=
  0 < g ∧ P x ∧ P (x + g) ∧ ∀ y : ℕ, x < y → y < x + g → ¬ P y

/-- First-incidence rail gap: `x` is the least start of a `P`-gap of exact width `g`. -/
def IsFirstIncidenceRailGap (P : ℕ → Prop) (x g : ℕ) : Prop :=
  IsRailGap P x g ∧ ∀ x' : ℕ, x' < x → ¬ IsRailGap P x' g

/-- **Exact Two-Endpoint + Interior First-Incidence Elimination Criterion (`B2-T2`):**
    An earlier candidate `x' < x` fails to be an earlier rail gap of width `g` iff
    EITHER the interior `(x', x' + g)` hits some `P y`, OR the left endpoint fails `P x'`,
    OR the right endpoint fails `P (x' + g)`! -/
theorem two_endpoint_and_interior_fi_elimination_iff (P : ℕ → Prop) {x' g : ℕ} (hg : 0 < g) :
    ¬ IsRailGap P x' g ↔ (¬ P x' ∨ ¬ P (x' + g) ∨ ∃ y : ℕ, x' < y ∧ y < x' + g ∧ P y) := by
  unfold IsRailGap
  constructor
  · intro hnot
    by_cases hl : P x'
    · by_cases hr : P (x' + g)
      · right; right
        by_contra hnone
        apply hnot
        refine ⟨hg, hl, hr, fun y hy1 hy2 hp => hnone ⟨y, hy1, hy2, hp⟩⟩
      · exact Or.inr (Or.inl hr)
    · exact Or.inl hl
  · rintro (hl | hr | ⟨y, hy1, hy2, hp⟩) ⟨_, hpx, hpxg, hint⟩
    · exact hl hpx
    · exact hr hpxg
    · exact hint y hy1 hy2 hp

/-- **Exact First-Incidence Certification From Candidate-List Elimination:**
    If `IsRailGap P x g` holds and every earlier wheel-eligible candidate `x' < x`
    (outside which `P x'` already fails) is refuted by either endpoint or an interior witness,
    then `x` is the exact first-incidence start of width `g`! -/
theorem isFirstIncidenceRailGap_of_guarded_candidate_cover {P W : ℕ → Prop} {x g : ℕ}
    (hgap : IsRailGap P x g)
    (hwheel : ∀ n : ℕ, P n → W n)
    (hcover : ∀ x' : ℕ, x' < x → W x' →
      ¬ P x' ∨ ¬ P (x' + g) ∨ ∃ y : ℕ, x' < y ∧ y < x' + g ∧ P y) :
    IsFirstIncidenceRailGap P x g := by
  refine ⟨hgap, fun x' hx' hgap' => ?_⟩
  have hwx' : W x' := hwheel x' hgap'.2.1
  exact ((two_endpoint_and_interior_fi_elimination_iff P hgap.1).mpr (hcover x' hx' hwx')) hgap'

/-- **`H1` × `H5` Wide-Band Clip Prime-Count Weld:**
    Inside each wide-band clip `[A_lo, B_max]` (`B_max < (c+1)^3`, `B_max < (z+1)^4`),
    the exact count of primes in any `isGuardedRough z` rail slice `T` equals `H1`'s zero-slack
    guarded bipartite formula, feeding `stitch_orderedFinsetBlocks_exact` directly. -/
theorem h5_clip_prime_count_eq_h1_wideBand {c z A_lo B_max : ℕ} {T : Finset ℕ}
    (hc1 : 1 ≤ c) (hz_le : z ≤ c) (hc_le : c ≤ Nat.sqrt B_max)
    (hAlo : max 2 ((c - 1) * c ^ 2 + 1) ≤ A_lo)
    (hBmax_cube : B_max < (c + 1) ^ 3) (hBmax_fourth : B_max < (z + 1) ^ 4)
    (hT : ∀ n ∈ T, A_lo ≤ n ∧ n ≤ B_max ∧ isGuardedRough z n) :
    ((T.filter Nat.Prime).card : ℤ) =
      (T.card : ℤ) -
        ∑ p ∈ primeBand z c ∪ primeBand c (Nat.sqrt B_max), ((guardedOwnerFiber T p).card : ℤ) +
        ∑ p ∈ primeBand z c, ∑ q ∈ primeBand c (Nat.sqrt B_max), ((guardedPairFiber T p q).card : ℤ) :=
  (wide_band_guarded_fourthRoot_bipartite_exact_identity hc1 hz_le hc_le hBmax_cube hBmax_fourth
    (fun n hn => let ⟨hlo, hhi, hr⟩ := hT n hn
      ⟨le_trans (le_max_left _ _) (le_trans hAlo hlo),
       le_trans (le_max_right _ _) (le_trans hAlo hlo), hhi, hr⟩)).symm

-- ============================================================================
-- Section 5: Deterministic Ordered-Bank Clip-Quota Commutation & Minimal Span
-- ============================================================================

/-- Distance clip keeping all entries `≤ B` in list order (`B3-T3` deterministic stencil). -/
def clipDistList (B : ℕ) (L : List ℕ) : List ℕ :=
  L.filter (fun d => d ≤ B)

private theorem clipDistList_eq_nil_of_forall_gt {B : ℕ} :
    ∀ {L : List ℕ}, (∀ y ∈ L, B < y) → clipDistList B L = []
  | [], _ => rfl
  | y :: ys, h => by
    have hy : B < y := h y List.mem_cons_self
    have hnot : ¬ (y ≤ B) := not_le_of_gt hy
    simp only [clipDistList, List.filter_cons, decide_eq_true_eq]
    rw [ite_eq_right hnot]
    exact clipDistList_eq_nil_of_forall_gt fun z hz => h z (List.mem_cons_of_mem y hz)

/-- **Clip-Quota Commutation (`B3-T3`):**
    On any distance-sorted backward bank `L` (`L.Pairwise (· ≤ ·)`), restricting the first-`k`
    quota selection to distance `≤ B` is identically equal to clipping `L` to `≤ B` first and
    then taking the first `k` representatives! -/
theorem clipDistList_take_comm_of_sorted {B : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· ≤ ·) → ∀ k : ℕ,
      clipDistList B (L.take k) = (clipDistList B L).take k
  | [], _, k => by simp [clipDistList]
  | x :: xs, hpw, 0 => by simp [clipDistList]
  | x :: xs, hpw, k + 1 => by
    rcases List.pairwise_cons.mp hpw with ⟨hx_le, hpw_xs⟩
    by_cases hx : x ≤ B
    · simp only [List.take_succ_cons, clipDistList, List.filter_cons, decide_eq_true_eq, ite_eq_left hx]
      exact congrArg (x :: ·) (clipDistList_take_comm_of_sorted hpw_xs k)
    · have hgt : B < x := lt_of_not_ge hx
      have hgt_xs : ∀ y ∈ xs, B < y := fun y hy => lt_of_lt_of_le hgt (hx_le y hy)
      have hL : clipDistList B (x :: xs) = [] :=
        clipDistList_eq_nil_of_forall_gt fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hys
          · exact hgt
          · exact hgt_xs y hys
      have hT : clipDistList B ((x :: xs).take (k + 1)) = [] :=
        clipDistList_eq_nil_of_forall_gt fun y hy => by
          rw [List.take_succ_cons] at hy
          rcases List.mem_cons.mp hy with rfl | hys
          · exact hgt
          · exact hgt_xs y (List.mem_of_mem_take hys)
      rw [hT, hL, List.take_nil]

/-- **Exact Minimal Common Span Characterization (`B3-T3`):**
    For a nonempty finite shift set `Shifts` with first-witness distances `d`, a span `L`
    covers every shift iff `Shifts.sup d ≤ L`, and some shift attains `Shifts.sup d` exactly! -/
theorem minimal_common_span_iff_and_attainment {Shifts : Finset ℕ} (hNe : Shifts.Nonempty)
    (d : ℕ → ℕ) (L : ℕ) :
    ((∀ j ∈ Shifts, d j ≤ L) ↔ Shifts.sup d ≤ L) ∧
    (∃ j ∈ Shifts, d j = Shifts.sup d) := by
  refine ⟨Finset.sup_le_iff.symm, ?_⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Shifts d hNe
  refine ⟨j, hj, le_antisymm (Finset.le_sup hj) (Finset.sup_le fun i hi => hmax i hi)⟩

#print axioms stitchTwo_clipSummaryOfList
#print axioms stitchList_map_clipSummaryOfList
#print axioms stitchTwo_empty_carry_forward
#print axioms sub_le_listLocalMax_of_isAdjacentPair
#print axioms exists_isAdjacentPair_eq_listLocalMax
#print axioms sort_unionFinsetBlocks_eq_flatten
#print axioms stitch_orderedFinsetBlocks_exact
#print axioms full_window_boundary_tick_stitch
#print axioms full_window_empty_or_nonempty_gap_cap
#print axioms two_endpoint_and_interior_fi_elimination_iff
#print axioms isFirstIncidenceRailGap_of_guarded_candidate_cover
#print axioms h5_clip_prime_count_eq_h1_wideBand
#print axioms clipDistList_take_comm_of_sorted
#print axioms minimal_common_span_iff_and_attainment

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.StitchedWideBandGapAndFirstIncidence
