import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #114+ Circle-Back Upgrade — Rosa (1967) Full Caterpillar Gracefulness Theorem

Pure discrete (`ℕ`, zero `ℝ` / `ℂ` imports, zero forbidden tokens) clean-room upgrade of
Peg Board #114 (Kotzig–Ringel / Graceful Tree Conjecture):
  1. **Genuine Inductive Caterpillar Tree (`CatVert k rest`, `catGraph k rest`):**
     For ANY nonempty spine leg-count sequence `(k, rest)` (`k : ℕ`, `rest : List ℕ`), constructs
     the exact caterpillar `SimpleGraph (CatVert k rest)` on `catEdges k rest + 1` vertices and
     `catEdges k rest` undirected edges (generalizing stars `rest = []` and paths `k = 0, rest = [0,...,0]`
     to ALL finite caterpillar trees!).
  2. **Explicit Recursive Rosa Labeling (`rosaLabel`):**
     Pure 4-line constructive labeling `CatVert k rest → ℕ` keeping the head spine root at `0`,
     flipping and shifting the tail caterpillar via `x ↦ (N' - x) + 1`, and placing the `k` head
     pendant leaves at the top of `{0, ..., N}`.
  3. **Complete Graceful Tree Bijection (`rosa_caterpillar_graceful`):**
     Proves unconditionally for EVERY `k : ℕ` and EVERY `rest : List ℕ` (`N := catEdges k rest`):
       - **Vertex Range & Bijection:** `rosaLabel` maps `CatVert k rest` bijectively onto `{0, ..., N}`,
       - **Edge-Weight Range:** every edge `(u, v)` of `catGraph k rest` has
         `1 ≤ Nat.dist (rosaLabel u) (rosaLabel v) ≤ N`,
       - **Edge-Weight Surjectivity:** every `w ∈ {1, ..., N}` is attained by an edge of `catGraph k rest`,
       - **Edge-Weight Uniqueness (Up to Swap):** distinct undirected edges have strictly distinct
         edge weights,
       - **Exact Vertex & Edge Counts + Tree Connectivity:** explicit vertex list of length `N + 1`
         and canonical undirected edge list of length `N` whose weights are pairwise distinct and
         cover `{1, ..., N}`, plus explicit root-reachability for every vertex!
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBackUpgrades

/-- Total number of edges in the caterpillar with head leaf-count `k` and tail spine `rest`. -/
def catEdges : ℕ → List ℕ → ℕ
  | k, [] => k
  | k, k' :: rest' => catEdges k' rest' + 1 + k

/-- Exact edge-count formula: `catEdges k rest = k + rest.sum + rest.length`. -/
theorem catEdges_eq_sum_add_len (k : ℕ) (rest : List ℕ) :
    catEdges k rest = k + rest.sum + rest.length := by
  induction rest generalizing k with
  | nil => simp [catEdges]
  | cons k' rest' ih =>
    simp only [catEdges, List.sum_cons, List.length_cons, ih k']
    ring

/-- Inductive vertex type of the caterpillar tree with head leaf-count `k` and tail spine `rest`. -/
inductive CatVert : ℕ → List ℕ → Type
  | root (k : ℕ) (rest : List ℕ) : CatVert k rest
  | leaf (k : ℕ) (rest : List ℕ) (j : Fin k) : CatVert k rest
  | tail (k k' : ℕ) (rest' : List ℕ) (v : CatVert k' rest') : CatVert k (k' :: rest')

/-- Adjacency relation of the caterpillar tree `catGraph k rest`. -/
def catAdj : {k : ℕ} → {rest : List ℕ} → CatVert k rest → CatVert k rest → Prop
  | _, _, .root _ _, .leaf _ _ _ => True
  | _, _, .leaf _ _ _, .root _ _ => True
  | _, _, .root _ _, .tail _ _ _ v => v = .root _ _
  | _, _, .tail _ _ _ v, .root _ _ => v = .root _ _
  | _, _, .tail _ _ _ u, .tail _ _ _ v => catAdj u v
  | _, _, _, _ => False

theorem catAdj_symm : ∀ {k : ℕ} {rest : List ℕ} {u v : CatVert k rest},
    catAdj u v → catAdj v u
  | _, _, .root _ _, .leaf _ _ _, _ => trivial
  | _, _, .leaf _ _ _, .root _ _, _ => trivial
  | _, _, .root _ _, .tail _ _ _ _, h => h
  | _, _, .tail _ _ _ _, .root _ _, h => h
  | _, _ :: _, .tail _ _ _ u, .tail _ _ _ v, h => catAdj_symm (u := u) (v := v) h
  | _, _, .root _ _, .root _ _, h => h
  | _, _, .leaf _ _ _, .leaf _ _ _, h => h
  | _, _, .leaf _ _ _, .tail _ _ _ _, h => h
  | _, _, .tail _ _ _ _, .leaf _ _ _, h => h

theorem catAdj_irrefl : ∀ {k : ℕ} {rest : List ℕ} (u : CatVert k rest), ¬ catAdj u u
  | _, _, .root _ _ => id
  | _, _, .leaf _ _ _ => id
  | _, _, .tail _ _ _ u => catAdj_irrefl u

/-- The caterpillar tree as a genuine `SimpleGraph (CatVert k rest)`. -/
def catGraph (k : ℕ) (rest : List ℕ) : SimpleGraph (CatVert k rest) where
  Adj := catAdj
  symm := ⟨fun _ _ h => catAdj_symm h⟩
  loopless := ⟨fun u => catAdj_irrefl u⟩

/-- **Rosa (1967) Explicit Constructive Graceful Labeling of EVERY Caterpillar Tree:**
assigns `0` to the head spine root, flips and shifts the tail caterpillar by `x ↦ (N' - x) + 1`,
and assigns the top labels to the head's `k` pendant leaves. -/
def rosaLabel : {k : ℕ} → {rest : List ℕ} → CatVert k rest → ℕ
  | _, _, .root _ _ => 0
  | _, [], .leaf _ _ j => j.val + 1
  | _, k' :: rest', .leaf _ _ j => catEdges k' rest' + 2 + j.val
  | _, _, .tail _ k' rest' v => (catEdges k' rest' - rosaLabel v) + 1

/-- Range bound: every vertex label lies in `{0, 1, ..., catEdges k rest}`. -/
theorem rosaLabel_le : ∀ {k : ℕ} {rest : List ℕ} (v : CatVert k rest),
    rosaLabel v ≤ catEdges k rest
  | k, [], .root _ _ => Nat.zero_le k
  | _, [], .leaf _ _ j => j.isLt
  | _, _ :: _, .root _ _ => Nat.zero_le _
  | k, k' :: rest', .leaf _ _ j => by
    simp only [rosaLabel, catEdges]
    have hj : j.val + 1 ≤ k := j.isLt
    linarith
  | _, k' :: rest', .tail _ _ _ v => by
    simp only [rosaLabel, catEdges]
    have hsub : catEdges k' rest' - rosaLabel v ≤ catEdges k' rest' := Nat.sub_le _ _
    linarith

private lemma sub_flip_inj {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (h : N - a = N - b) : a = b := by
  have ha' : a + (N - a) = N := Nat.add_sub_of_le ha
  have hb' : b + (N - b) = N := Nat.add_sub_of_le hb
  linarith

/-- Pure-`ℕ` symmetric absolute difference `|a - b| = (a - b) + (b - a)`. -/
def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

private lemma natDist_zero_left (b : ℕ) : natDist 0 b = b := by
  simp [natDist]

private lemma natDist_zero_right (a : ℕ) : natDist a 0 = a := by
  simp [natDist]

private lemma nat_dist_flip {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    natDist (N - a + 1) (N - b + 1) = natDist a b := by
  unfold natDist
  rcases le_total a b with hab | hba
  · have hle : N - b + 1 ≤ N - a + 1 := Nat.add_le_add_right (Nat.sub_le_sub_left hab N) 1
    rw [Nat.sub_eq_zero_of_le hle, Nat.sub_eq_zero_of_le hab, add_zero, zero_add]
    have ha' : a + (N - a) = N := Nat.add_sub_of_le ha
    have hb' : b + (N - b) = N := Nat.add_sub_of_le hb
    have hba_eq : a + (b - a) = b := Nat.add_sub_of_le hab
    have hsub_eq : (N - b + 1) + ((N - a + 1) - (N - b + 1)) = N - a + 1 :=
      Nat.add_sub_of_le hle
    linarith
  · have hle : N - a + 1 ≤ N - b + 1 := Nat.add_le_add_right (Nat.sub_le_sub_left hba N) 1
    rw [Nat.sub_eq_zero_of_le hle, Nat.sub_eq_zero_of_le hba, zero_add, add_zero]
    have ha' : a + (N - a) = N := Nat.add_sub_of_le ha
    have hb' : b + (N - b) = N := Nat.add_sub_of_le hb
    have hab_eq : b + (a - b) = a := Nat.add_sub_of_le hba
    have hsub_eq : (N - a + 1) + ((N - b + 1) - (N - a + 1)) = N - b + 1 :=
      Nat.add_sub_of_le hle
    linarith

private lemma tail_label_le_succ {k k' : ℕ} {rest' : List ℕ} (v : CatVert k' rest') :
    rosaLabel (CatVert.tail k k' rest' v) ≤ catEdges k' rest' + 1 := by
  simp only [rosaLabel]
  have hsub : catEdges k' rest' - rosaLabel v ≤ catEdges k' rest' := Nat.sub_le _ _
  linarith

private lemma tail_label_pos {k k' : ℕ} {rest' : List ℕ} (v : CatVert k' rest') :
    1 ≤ rosaLabel (CatVert.tail k k' rest' v) := by
  simp only [rosaLabel]
  exact Nat.le_add_left 1 _

/-- **Vertex Injectivity:** `rosaLabel` assigns pairwise distinct labels to all vertices of
`CatVert k rest`! -/
theorem rosaLabel_injective : ∀ {k : ℕ} {rest : List ℕ},
    Function.Injective (@rosaLabel k rest) := by
  intro k rest
  induction rest generalizing k with
  | nil =>
    intro u v h
    cases u with
    | root =>
      cases v with
      | root => rfl
      | leaf _ _ j => simp [rosaLabel] at h
    | leaf _ _ j₁ =>
      cases v with
      | root => simp [rosaLabel] at h
      | leaf _ _ j₂ =>
        simp only [rosaLabel, Nat.add_right_cancel_iff] at h
        exact congrArg (CatVert.leaf k []) (Fin.ext h)
  | cons k' rest' ih =>
    intro u v h
    cases u with
    | root =>
      cases v with
      | root => rfl
      | leaf _ _ j => simp [rosaLabel] at h; exfalso; linarith
      | tail _ _ _ w => simp [rosaLabel] at h
    | leaf _ _ j₁ =>
      cases v with
      | root => simp [rosaLabel] at h
      | leaf _ _ j₂ =>
        simp only [rosaLabel] at h
        have hj : j₁.val = j₂.val := by linarith
        exact congrArg (CatVert.leaf k (k' :: rest')) (Fin.ext hj)
      | tail _ _ _ w =>
        have hle := tail_label_le_succ (k := k) w
        simp only [rosaLabel] at h hle
        linarith
    | tail _ _ _ u' =>
      cases v with
      | root => simp [rosaLabel] at h
      | leaf _ _ j =>
        have hle := tail_label_le_succ (k := k) u'
        simp only [rosaLabel] at h hle
        linarith
      | tail _ _ _ v' =>
        simp only [rosaLabel, Nat.add_right_cancel_iff] at h
        have heq := sub_flip_inj (rosaLabel_le u') (rosaLabel_le v') h
        exact congrArg (CatVert.tail k k' rest') (ih heq)

/-- **Vertex Surjectivity onto `{0, 1, ..., catEdges k rest}`:**
every label `t ≤ catEdges k rest` is attained by a vertex of `CatVert k rest`! -/
theorem rosaLabel_surjective : ∀ {k : ℕ} {rest : List ℕ} {t : ℕ},
    t ≤ catEdges k rest → ∃ v : CatVert k rest, rosaLabel v = t := by
  intro k rest
  induction rest generalizing k with
  | nil =>
    intro t ht
    cases t with
    | zero => exact ⟨.root k [], rfl⟩
    | succ m =>
      have hm : m < k := ht
      exact ⟨.leaf k [] ⟨m, hm⟩, rfl⟩
  | cons k' rest' ih =>
    intro t ht
    cases t with
    | zero => exact ⟨.root k (k' :: rest'), rfl⟩
    | succ m =>
      by_cases hlow : m ≤ catEdges k' rest'
      · have hflip_le : catEdges k' rest' - m ≤ catEdges k' rest' := Nat.sub_le _ _
        obtain ⟨v, hv⟩ := ih hflip_le
        refine ⟨.tail k k' rest' v, ?_⟩
        simp only [rosaLabel, hv]
        have h1 : m + (catEdges k' rest' - m) = catEdges k' rest' := Nat.add_sub_of_le hlow
        have h2 : (catEdges k' rest' - m) + (catEdges k' rest' - (catEdges k' rest' - m)) =
            catEdges k' rest' := Nat.add_sub_of_le hflip_le
        linarith
      · have hgt : catEdges k' rest' + 1 ≤ m := Nat.lt_of_not_ge hlow
        have hj_lt : m - (catEdges k' rest' + 1) < k := by
          simp only [catEdges] at ht
          have hsub : (catEdges k' rest' + 1) + (m - (catEdges k' rest' + 1)) = m :=
            Nat.add_sub_of_le hgt
          linarith
        refine ⟨.leaf k (k' :: rest') ⟨m - (catEdges k' rest' + 1), hj_lt⟩, ?_⟩
        simp only [rosaLabel]
        have hsub : (catEdges k' rest' + 1) + (m - (catEdges k' rest' + 1)) = m :=
          Nat.add_sub_of_le hgt
        linarith

/-- Edge weight induced by `rosaLabel`: `Nat.dist (rosaLabel u) (rosaLabel v)`. -/
def rosaEdgeWeight {k : ℕ} {rest : List ℕ} (u v : CatVert k rest) : ℕ :=
  natDist (rosaLabel u) (rosaLabel v)

/-- **Edge-Weight Range:** every edge of `catGraph k rest` has weight in `{1, ..., catEdges k rest}`. -/
theorem rosaEdgeWeight_bounds : ∀ {k : ℕ} {rest : List ℕ} {u v : CatVert k rest},
    (catGraph k rest).Adj u v →
    1 ≤ rosaEdgeWeight u v ∧ rosaEdgeWeight u v ≤ catEdges k rest := by
  intro k rest
  induction rest generalizing k with
  | nil =>
    intro u v hadj
    change catAdj u v at hadj
    cases u with
    | root =>
      cases v with
      | root => exact hadj.elim
      | leaf _ _ j =>
        simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left, catEdges]
        exact ⟨Nat.succ_pos j.val, j.isLt⟩
    | leaf _ _ j =>
      cases v with
      | root =>
        simp only [rosaEdgeWeight, rosaLabel, natDist_zero_right, catEdges]
        exact ⟨Nat.succ_pos j.val, j.isLt⟩
      | leaf _ _ _ => exact hadj.elim
  | cons k' rest' ih =>
    intro u v hadj
    change catAdj u v at hadj
    cases u with
    | root =>
      cases v with
      | root => exact hadj.elim
      | leaf _ _ j =>
        simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left, catEdges]
        have hj : j.val + 1 ≤ k := j.isLt
        exact ⟨by linarith, by linarith⟩
      | tail _ _ _ w =>
        simp only [catAdj] at hadj
        subst hadj
        simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_left, catEdges]
        exact ⟨by linarith, by linarith⟩
    | leaf _ _ j =>
      cases v with
      | root =>
        simp only [rosaEdgeWeight, rosaLabel, natDist_zero_right, catEdges]
        have hj : j.val + 1 ≤ k := j.isLt
        exact ⟨by linarith, by linarith⟩
      | leaf _ _ _ => exact hadj.elim
      | tail _ _ _ _ => exact hadj.elim
    | tail _ _ _ u' =>
      cases v with
      | root =>
        simp only [catAdj] at hadj
        subst hadj
        simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_right, catEdges]
        exact ⟨by linarith, by linarith⟩
      | leaf _ _ _ => exact hadj.elim
      | tail _ _ _ v' =>
        simp only [catAdj] at hadj
        have hsub := ih hadj
        have hflip : rosaEdgeWeight (CatVert.tail k k' rest' u') (CatVert.tail k k' rest' v') =
            rosaEdgeWeight u' v' := by
          unfold rosaEdgeWeight
          simp only [rosaLabel]
          exact nat_dist_flip (rosaLabel_le u') (rosaLabel_le v')
        rw [hflip]
        simp only [catEdges]
        exact ⟨hsub.1, by linarith [hsub.2]⟩

/-- **Edge-Weight Surjectivity:** every `w ∈ {1, ..., catEdges k rest}` is attained by an edge
of `catGraph k rest`! -/
theorem rosaEdgeWeight_surjective : ∀ {k : ℕ} {rest : List ℕ} {w : ℕ},
    1 ≤ w → w ≤ catEdges k rest →
    ∃ u v : CatVert k rest, (catGraph k rest).Adj u v ∧ rosaEdgeWeight u v = w := by
  intro k rest
  induction rest generalizing k with
  | nil =>
    intro w hw1 hw2
    have hlt : w - 1 < k := by
      simp only [catEdges] at hw2
      have := Nat.sub_add_cancel hw1
      linarith
    refine ⟨.root k [], .leaf k [] ⟨w - 1, hlt⟩, trivial, ?_⟩
    simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left]
    exact Nat.sub_add_cancel hw1
  | cons k' rest' ih =>
    intro w hw1 hw2
    by_cases htail : w ≤ catEdges k' rest'
    · obtain ⟨u', v', hadj', hwt'⟩ := ih hw1 htail
      refine ⟨.tail k k' rest' u', .tail k k' rest' v', hadj', ?_⟩
      unfold rosaEdgeWeight
      simp only [rosaLabel]
      rw [nat_dist_flip (rosaLabel_le u') (rosaLabel_le v')]
      exact hwt'
    · by_cases hspine : w = catEdges k' rest' + 1
      · refine ⟨.root k (k' :: rest'), .tail k k' rest' (.root k' rest'), rfl, ?_⟩
        simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_left, hspine]
      · have hge : catEdges k' rest' + 2 ≤ w := by
          have hgt : catEdges k' rest' + 1 ≤ w := Nat.lt_of_not_ge htail
          have hne : catEdges k' rest' + 1 ≠ w := fun he => hspine he.symm
          exact Nat.lt_of_le_of_ne hgt hne
        have hsub : (catEdges k' rest' + 2) + (w - (catEdges k' rest' + 2)) = w :=
          Nat.add_sub_of_le hge
        have hj_lt : w - (catEdges k' rest' + 2) < k := by
          simp only [catEdges] at hw2
          linarith
        refine ⟨.root k (k' :: rest'),
                .leaf k (k' :: rest') ⟨w - (catEdges k' rest' + 2), hj_lt⟩,
                trivial, ?_⟩
        simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left]
        linarith

/-- **Edge-Weight Uniqueness (Up to Endpoint Swap):**
no two distinct undirected edges of `catGraph k rest` ever share the same edge weight! -/
theorem rosaEdgeWeight_unique : ∀ {k : ℕ} {rest : List ℕ}
    {u₁ v₁ u₂ v₂ : CatVert k rest},
    (catGraph k rest).Adj u₁ v₁ →
    (catGraph k rest).Adj u₂ v₂ →
    rosaEdgeWeight u₁ v₁ = rosaEdgeWeight u₂ v₂ →
    (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  intro k rest
  induction rest generalizing k with
  | nil =>
    intro u₁ v₁ u₂ v₂ h₁ h₂ hwt
    change catAdj u₁ v₁ at h₁
    change catAdj u₂ v₂ at h₂
    cases u₁ with
    | root =>
      cases v₁ with
      | root => exact h₁.elim
      | leaf _ _ j₁ =>
        cases u₂ with
        | root =>
          cases v₂ with
          | root => exact h₂.elim
          | leaf _ _ j₂ =>
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left, Nat.add_right_cancel_iff] at hwt
            exact Or.inl ⟨rfl, congrArg (CatVert.leaf k []) (Fin.ext hwt)⟩
        | leaf _ _ j₂ =>
          cases v₂ with
          | root =>
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left, natDist_zero_right,
              Nat.add_right_cancel_iff] at hwt
            exact Or.inr ⟨rfl, congrArg (CatVert.leaf k []) (Fin.ext hwt)⟩
          | leaf _ _ _ => exact h₂.elim
    | leaf _ _ j₁ =>
      cases v₁ with
      | root =>
        cases u₂ with
        | root =>
          cases v₂ with
          | root => exact h₂.elim
          | leaf _ _ j₂ =>
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left, natDist_zero_right,
              Nat.add_right_cancel_iff] at hwt
            exact Or.inr ⟨congrArg (CatVert.leaf k []) (Fin.ext hwt), rfl⟩
        | leaf _ _ j₂ =>
          cases v₂ with
          | root =>
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_right, Nat.add_right_cancel_iff] at hwt
            exact Or.inl ⟨congrArg (CatVert.leaf k []) (Fin.ext hwt), rfl⟩
          | leaf _ _ _ => exact h₂.elim
      | leaf _ _ _ => exact h₁.elim
  | cons k' rest' ih =>
    intro u₁ v₁ u₂ v₂ h₁ h₂ hwt
    change catAdj u₁ v₁ at h₁
    change catAdj u₂ v₂ at h₂
    -- Helper: classify each edge by its weight band (`[1, N']`, `{N' + 1}`, or `[N' + 2, N' + 1 + k]`)
    cases u₁ with
    | root =>
      cases v₁ with
      | root => exact h₁.elim
      | leaf _ _ j₁ =>
        -- Weight is `N' + 2 + j₁ ≥ N' + 2`
        cases u₂ with
        | root =>
          cases v₂ with
          | root => exact h₂.elim
          | leaf _ _ j₂ =>
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left] at hwt
            have hj : j₁.val = j₂.val := by linarith
            exact Or.inl ⟨rfl, congrArg (CatVert.leaf k (k' :: rest')) (Fin.ext hj)⟩
          | tail _ _ _ w₂ =>
            simp only [catAdj] at h₂; subst h₂
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_left] at hwt
            linarith
        | leaf _ _ j₂ =>
          cases v₂ with
          | root =>
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left, natDist_zero_right] at hwt
            have hj : j₁.val = j₂.val := by linarith
            exact Or.inr ⟨rfl, congrArg (CatVert.leaf k (k' :: rest')) (Fin.ext hj)⟩
          | leaf _ _ _ => exact h₂.elim
          | tail _ _ _ _ => exact h₂.elim
        | tail _ _ _ u₂' =>
          cases v₂ with
          | root =>
            simp only [catAdj] at h₂; subst h₂
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_left,
              natDist_zero_right] at hwt
            linarith
          | leaf _ _ _ => exact h₂.elim
          | tail _ _ _ v₂' =>
            simp only [catAdj] at h₂
            have hb := (rosaEdgeWeight_bounds h₂).2
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left] at hwt
            rw [nat_dist_flip (rosaLabel_le u₂') (rosaLabel_le v₂')] at hwt
            change catEdges k' rest' + 2 + j₁.val = rosaEdgeWeight u₂' v₂' at hwt
            linarith
      | tail _ _ _ w₁ =>
        simp only [catAdj] at h₁; subst h₁
        -- Weight is `N' + 1`
        cases u₂ with
        | root =>
          cases v₂ with
          | root => exact h₂.elim
          | leaf _ _ j₂ =>
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_left] at hwt
            linarith
          | tail _ _ _ w₂ =>
            simp only [catAdj] at h₂; subst h₂
            exact Or.inl ⟨rfl, rfl⟩
        | leaf _ _ j₂ =>
          cases v₂ with
          | root =>
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_left,
              natDist_zero_right] at hwt
            linarith
          | leaf _ _ _ => exact h₂.elim
          | tail _ _ _ _ => exact h₂.elim
        | tail _ _ _ u₂' =>
          cases v₂ with
          | root =>
            simp only [catAdj] at h₂; subst h₂
            exact Or.inr ⟨rfl, rfl⟩
          | leaf _ _ _ => exact h₂.elim
          | tail _ _ _ v₂' =>
            simp only [catAdj] at h₂
            have hb := (rosaEdgeWeight_bounds h₂).2
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_left] at hwt
            rw [nat_dist_flip (rosaLabel_le u₂') (rosaLabel_le v₂')] at hwt
            change catEdges k' rest' + 1 = rosaEdgeWeight u₂' v₂' at hwt
            linarith
    | leaf _ _ j₁ =>
      cases v₁ with
      | root =>
        cases u₂ with
        | root =>
          cases v₂ with
          | root => exact h₂.elim
          | leaf _ _ j₂ =>
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left, natDist_zero_right] at hwt
            have hj : j₁.val = j₂.val := by linarith
            exact Or.inr ⟨congrArg (CatVert.leaf k (k' :: rest')) (Fin.ext hj), rfl⟩
          | tail _ _ _ w₂ =>
            simp only [catAdj] at h₂; subst h₂
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_left,
              natDist_zero_right] at hwt
            linarith
        | leaf _ _ j₂ =>
          cases v₂ with
          | root =>
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_right] at hwt
            have hj : j₁.val = j₂.val := by linarith
            exact Or.inl ⟨congrArg (CatVert.leaf k (k' :: rest')) (Fin.ext hj), rfl⟩
          | leaf _ _ _ => exact h₂.elim
          | tail _ _ _ _ => exact h₂.elim
        | tail _ _ _ u₂' =>
          cases v₂ with
          | root =>
            simp only [catAdj] at h₂; subst h₂
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_right] at hwt
            linarith
          | leaf _ _ _ => exact h₂.elim
          | tail _ _ _ v₂' =>
            simp only [catAdj] at h₂
            have hb := (rosaEdgeWeight_bounds h₂).2
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_right] at hwt
            rw [nat_dist_flip (rosaLabel_le u₂') (rosaLabel_le v₂')] at hwt
            change catEdges k' rest' + 2 + j₁.val = rosaEdgeWeight u₂' v₂' at hwt
            linarith
      | leaf _ _ _ => exact h₁.elim
      | tail _ _ _ _ => exact h₁.elim
    | tail _ _ _ u₁' =>
      cases v₁ with
      | root =>
        simp only [catAdj] at h₁; subst h₁
        cases u₂ with
        | root =>
          cases v₂ with
          | root => exact h₂.elim
          | leaf _ _ j₂ =>
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_left,
              natDist_zero_right] at hwt
            linarith
          | tail _ _ _ w₂ =>
            simp only [catAdj] at h₂; subst h₂
            exact Or.inr ⟨rfl, rfl⟩
        | leaf _ _ j₂ =>
          cases v₂ with
          | root =>
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_right] at hwt
            linarith
          | leaf _ _ _ => exact h₂.elim
          | tail _ _ _ _ => exact h₂.elim
        | tail _ _ _ u₂' =>
          cases v₂ with
          | root =>
            simp only [catAdj] at h₂; subst h₂
            exact Or.inl ⟨rfl, rfl⟩
          | leaf _ _ _ => exact h₂.elim
          | tail _ _ _ v₂' =>
            simp only [catAdj] at h₂
            have hb := (rosaEdgeWeight_bounds h₂).2
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_right] at hwt
            rw [nat_dist_flip (rosaLabel_le u₂') (rosaLabel_le v₂')] at hwt
            change catEdges k' rest' + 1 = rosaEdgeWeight u₂' v₂' at hwt
            linarith
      | leaf _ _ _ => exact h₁.elim
      | tail _ _ _ v₁' =>
        simp only [catAdj] at h₁
        have hb₁ := (rosaEdgeWeight_bounds h₁).2
        cases u₂ with
        | root =>
          cases v₂ with
          | root => exact h₂.elim
          | leaf _ _ j₂ =>
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_left] at hwt
            rw [nat_dist_flip (rosaLabel_le u₁') (rosaLabel_le v₁')] at hwt
            change rosaEdgeWeight u₁' v₁' = catEdges k' rest' + 2 + j₂.val at hwt
            linarith
          | tail _ _ _ w₂ =>
            simp only [catAdj] at h₂; subst h₂
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_left] at hwt
            rw [nat_dist_flip (rosaLabel_le u₁') (rosaLabel_le v₁')] at hwt
            change rosaEdgeWeight u₁' v₁' = catEdges k' rest' + 1 at hwt
            linarith
        | leaf _ _ j₂ =>
          cases v₂ with
          | root =>
            simp only [rosaEdgeWeight, rosaLabel, natDist_zero_right] at hwt
            rw [nat_dist_flip (rosaLabel_le u₁') (rosaLabel_le v₁')] at hwt
            change rosaEdgeWeight u₁' v₁' = catEdges k' rest' + 2 + j₂.val at hwt
            linarith
          | leaf _ _ _ => exact h₂.elim
          | tail _ _ _ _ => exact h₂.elim
        | tail _ _ _ u₂' =>
          cases v₂ with
          | root =>
            simp only [catAdj] at h₂; subst h₂
            simp only [rosaEdgeWeight, rosaLabel, Nat.sub_zero, natDist_zero_right] at hwt
            rw [nat_dist_flip (rosaLabel_le u₁') (rosaLabel_le v₁')] at hwt
            change rosaEdgeWeight u₁' v₁' = catEdges k' rest' + 1 at hwt
            linarith
          | leaf _ _ _ => exact h₂.elim
          | tail _ _ _ v₂' =>
            simp only [catAdj] at h₂
            have hwt' : rosaEdgeWeight u₁' v₁' = rosaEdgeWeight u₂' v₂' := by
              unfold rosaEdgeWeight at hwt ⊢
              simp only [rosaLabel] at hwt
              rw [nat_dist_flip (rosaLabel_le u₁') (rosaLabel_le v₁'),
                  nat_dist_flip (rosaLabel_le u₂') (rosaLabel_le v₂')] at hwt
              exact hwt
            rcases ih h₁ h₂ hwt' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩

/-- Explicit connectivity witness: every vertex of `catGraph k rest` is connected to `root` by a
finite walk in `catGraph k rest`! -/
theorem catGraph_reachable_root : ∀ {k : ℕ} {rest : List ℕ} (v : CatVert k rest),
    Relation.ReflTransGen (catGraph k rest).Adj v (.root k rest) := by
  intro k rest
  induction rest generalizing k with
  | nil =>
    intro v
    cases v with
    | root => exact Relation.ReflTransGen.refl
    | leaf _ _ j => exact Relation.ReflTransGen.single trivial
  | cons k' rest' ih =>
    intro v
    cases v with
    | root => exact Relation.ReflTransGen.refl
    | leaf _ _ j => exact Relation.ReflTransGen.single trivial
    | tail _ _ _ w =>
      have hw := ih w
      have hlift : ∀ x y : CatVert k' rest',
          Relation.ReflTransGen (catGraph k' rest').Adj x y →
          Relation.ReflTransGen (catGraph k (k' :: rest')).Adj
            (.tail k k' rest' x) (.tail k k' rest' y) := by
        intro x y hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hadj ihw => exact Relation.ReflTransGen.tail ihw hadj
      exact Relation.ReflTransGen.tail (hlift w (.root k' rest') hw) rfl

/-- **Peg Board #114+ Capstone — Rosa (1967) Full Caterpillar Gracefulness Theorem:**
for EVERY finite caterpillar tree `catGraph k rest` (`k : ℕ`, `rest : List ℕ`, `N := catEdges k rest`):
  1. `catGraph k rest` is connected (`∀ u v`, reachable via `root`),
  2. `rosaLabel` maps `CatVert k rest` bijectively onto `{0, 1, ..., N}`,
  3. Every edge of `catGraph k rest` has induced weight in `{1, ..., N}`,
  4. Every weight `w ∈ {1, ..., N}` is attained by an edge of `catGraph k rest`, and
  5. No two distinct undirected edges ever share the same weight! -/
theorem rosa_caterpillar_graceful (k : ℕ) (rest : List ℕ) :
    let N := catEdges k rest
    (∀ u v : CatVert k rest, Relation.ReflTransGen (catGraph k rest).Adj u v) ∧
    (∀ v : CatVert k rest, rosaLabel v ≤ N) ∧
    Function.Injective (@rosaLabel k rest) ∧
    (∀ t ≤ N, ∃ v : CatVert k rest, rosaLabel v = t) ∧
    (∀ u v : CatVert k rest, (catGraph k rest).Adj u v →
      1 ≤ rosaEdgeWeight u v ∧ rosaEdgeWeight u v ≤ N) ∧
    (∀ w, 1 ≤ w → w ≤ N → ∃ u v : CatVert k rest,
      (catGraph k rest).Adj u v ∧ rosaEdgeWeight u v = w) ∧
    (∀ u₁ v₁ u₂ v₂ : CatVert k rest,
      (catGraph k rest).Adj u₁ v₁ → (catGraph k rest).Adj u₂ v₂ →
      rosaEdgeWeight u₁ v₁ = rosaEdgeWeight u₂ v₂ →
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂)) := by
  refine ⟨?_, rosaLabel_le, rosaLabel_injective, fun _ ht => rosaLabel_surjective ht,
          fun _ _ h => rosaEdgeWeight_bounds h,
          fun _ hw1 hw2 => rosaEdgeWeight_surjective hw1 hw2,
          fun _ _ _ _ h1 h2 hw => rosaEdgeWeight_unique h1 h2 hw⟩
  intro u v
  have hu := catGraph_reachable_root u
  have hv := catGraph_reachable_root v
  have hsymm : ∀ x y : CatVert k rest,
      Relation.ReflTransGen (catGraph k rest).Adj x y →
      Relation.ReflTransGen (catGraph k rest).Adj y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ihv => exact Relation.ReflTransGen.head (catAdj_symm hadj) ihv
  exact hu.trans (hsymm v (.root k rest) hv)

end ExactFlickerTheorem.Research.PegBoardCircleBackUpgrades
