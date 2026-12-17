import Goldbach.Research.AdditionalProofs.PegBoard129_ClaudesCyclesM2Impossibility

set_option autoImplicit false

/-!
# Peg Board #129 Upgrade — Knuth's 2026 Full Odd-`m` Construction for Claude's Cycles

Pure discrete (`ℕ` / `Fin 3` / `ZMod m` / `Equiv.Perm`, zero continuous imports) proof of Knuth's 2026
full odd-`m` theorem for Claude's Cycles (`claudes_cycles_odd_m_decomposition`):

For EVERY odd integer `m ≥ 3`, the directed 3-cube digraph on `(ZMod m)^3` has a partition
of its `3 m^3` directed arcs into three edge-disjoint directed Hamiltonian `m^3`-cycles.

## Proof Architecture

1. **Exact Upstream Definitions:** Imports `PegBoard129_ClaudesCyclesM2Impossibility` directly
   and proves `PegBoard129_ClaudesCyclesM2Impossibility.HasHamiltonianArcDecomposition m`
   for all `m ≥ 3` with `Odd m`.
2. **Universal 3-Case Direction Rule (`knuthDir`, `knuthPerm`):**
   On each coordinate-sum fiber `s = v 0 + v 1 + v 2 ∈ {0, -1, other}`, the three cycle
   directions `(d₀, d₁, d₂)` form a permutation of `Fin 3`, and each single-step map
   `knuthStep c` is injective on every fiber (hence bijective on finite `Vertex m`).
3. **Fiber-Lift Theorem (`isDirectedHamiltonianCycle_of_returnMap`):**
   Any cube-step permutation `σ` advancing `coordSum` by `+1` whose `m`-step return map `R`
   on the `s = 0` fiber `(i, j) ↦ (i, j, -(i + j))` has a single transitive orbit is a
   directed Hamiltonian cycle (`σ.IsCycle ∧ σ.support = Finset.univ`).
4. **Exact Closed-Form `m`-Step Return Maps (`returnMap0`, `returnMap1`, `returnMap2`):**
   - `returnMap0 (i, j) = (i', j + δ(i'))` (`i' = if j = -1 then i + 1 else i`,
     `δ(i') ∈ {1, -2, -1}` all units for odd `m ≥ 3`), sweeping each column of length `m`
     before advancing `i' ↦ i' + 1`.
   - `returnMap1 (i, j) = (i - 2, j + 1 + if i = 2 then 1 else 0)`, satisfying
     `(returnMap1^[m]) (0, y) = (0, y + 1)`.
   - `returnMap2 (i, j) = if j = -1 then (i + 1, if i = -1 then j - 2 else j)
     else (i + 2, if i = -2 then j - 2 else j)`, satisfying
     `(returnMap2^[m]) (0, y) = (0, y - 2)`.
-/

namespace ExactFlickerTheorem.Research.PegBoardCircleBack3

open PegBoard129_ClaudesCyclesM2Impossibility

-- ============================================================================
-- Section 1: Elementary `ZMod m` Arithmetic for Odd `m ≥ 3`
-- ============================================================================

private lemma zmod_val_natCast_of_lt {m : ℕ} [NeZero m] {k : ℕ} (hk : k < m) :
    ((k : ZMod m)).val = k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]

private lemma zmod_natCast_ne_zero {m : ℕ} [NeZero m] {k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    (k : ZMod m) ≠ 0 := fun h => by
  have hv := congrArg ZMod.val h
  rw [zmod_val_natCast_of_lt hkm, ZMod.val_zero] at hv; linarith

private lemma zmod_natCast_sub_one {m : ℕ} [NeZero m] (hm : 1 ≤ m) :
    (((m - 1 : ℕ) : ZMod m)) = -1 := by
  have h : (((m - 1 + 1 : ℕ) : ZMod m)) = 0 := by rw [Nat.sub_add_cancel hm, ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_one] at h; exact eq_neg_of_add_eq_zero_left h

private lemma zmod_natCast_sub_two {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (((m - 2 : ℕ) : ZMod m)) = -2 := by
  have h : (((m - 2 + 2 : ℕ) : ZMod m)) = 0 := by rw [Nat.sub_add_cancel hm, ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_ofNat] at h; exact eq_neg_of_add_eq_zero_left h

private lemma zmod_natCast_ne_neg_one {m : ℕ} [NeZero m] (hm : 1 ≤ m) {k : ℕ} (hk : k < m - 1) :
    (k : ZMod m) ≠ -1 := fun h => by
  have hs := Nat.sub_add_cancel hm
  rw [← zmod_natCast_sub_one hm] at h
  have hv := congrArg ZMod.val h
  rw [zmod_val_natCast_of_lt (by linarith), zmod_val_natCast_of_lt (by linarith)] at hv; linarith

private lemma zmod_neg_one_ne_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (-1 : ZMod m) ≠ 0 := by
  have hs := Nat.sub_add_cancel (by linarith : 1 ≤ m)
  exact (show (0 : ZMod m) ≠ -1 by
    simpa using zmod_natCast_ne_neg_one (m := m) (by linarith) (k := 0) (by linarith)).symm

private lemma zmod_one_ne_zero {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : ZMod m) ≠ 0 := by
  simpa using zmod_natCast_ne_zero (m := m) (k := 1) (by norm_num) (by linarith)

private lemma zmod_middle_ne {m : ℕ} [NeZero m] {t : ℕ} (hm : 3 ≤ m) (ht : t < m - 2) :
    (1 : ZMod m) + (t : ZMod m) ≠ 0 ∧ (1 : ZMod m) + (t : ZMod m) ≠ -1 := by
  have h1 := Nat.sub_add_cancel (by linarith : 1 ≤ m)
  have h2 := Nat.sub_add_cancel (by linarith : 2 ≤ m)
  rw [show (1 : ZMod m) + (t : ZMod m) = ((1 + t : ℕ) : ZMod m) by rw [Nat.cast_add, Nat.cast_one]]
  exact ⟨zmod_natCast_ne_zero (by linarith) (by linarith),
    zmod_natCast_ne_neg_one (by linarith) (by linarith)⟩

private lemma zmod_two_inv_exists {m : ℕ} [NeZero m] (hodd : Odd m) :
    ∃ inv2 : ZMod m, (2 : ZMod m) * inv2 = 1 := by
  rcases hodd with ⟨k, hk⟩
  refine ⟨((k + 1 : ℕ) : ZMod m), ?_⟩
  calc (2 : ZMod m) * ((k + 1 : ℕ) : ZMod m)
      = ((2 * (k + 1) : ℕ) : ZMod m) := by rw [Nat.cast_mul, Nat.cast_ofNat]
    _ = ((m + 1 : ℕ) : ZMod m) := by rw [show 2 * (k + 1) = m + 1 by linarith]
    _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]

private lemma zmod_mul_eq_zero_of_inv {m : ℕ} {u v x : ZMod m}
    (huv : u * v = 1) (hux : u * x = 0) : x = 0 := by
  calc x = (u * v) * x := by rw [huv, one_mul]
    _ = v * (u * x) := by ring
    _ = 0 := by rw [hux, mul_zero]

private lemma zmod_val_pos_of_ne_zero {m : ℕ} [NeZero m] {z : ZMod m} (hz : z ≠ 0) : 0 < z.val := by
  by_contra h
  have h0 : z.val = 0 := by linarith [Nat.zero_le z.val]
  exact hz (by rw [← ZMod.natCast_zmod_val z, h0, Nat.cast_zero])

private lemma iterate_eq_succ_sub_one {α : Type*} (f : α → α) {m : ℕ} (hm : 1 ≤ m) (x : α) :
    (f^[m]) x = f ((f^[m - 1]) x) := by
  have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  conv_lhs => rw [hm_eq, Function.iterate_succ_apply']

-- ============================================================================
-- Section 2: Cube Coordinate-Sum Fiber Helpers
-- ============================================================================

/-- Sum of the three coordinates of a cube vertex in `(ZMod m)^3`. -/
def coordSum {m : ℕ} (v : Vertex m) : ZMod m :=
  v 0 + v 1 + v 2

/-- Parametrization of the `coordSum = 0` fiber by its first two coordinates `(i, j)`. -/
def fiber0 {m : ℕ} (i j : ZMod m) : Vertex m :=
  fun idx => if idx = 0 then i else if idx = 1 then j else -(i + j)

private lemma fiber0_zero {m : ℕ} (i j : ZMod m) : fiber0 i j 0 = i := by simp [fiber0]
private lemma fiber0_one {m : ℕ} (i j : ZMod m) : fiber0 i j 1 = j := by simp [fiber0]
private lemma coordSum_fiber0 {m : ℕ} (i j : ZMod m) : coordSum (fiber0 i j) = 0 := by
  simp [coordSum, fiber0]

private lemma eq_fiber0_of_coordSum_zero {m : ℕ} {v : Vertex m} (h : coordSum v = 0) :
    v = fiber0 (v 0) (v 1) := by
  funext idx
  fin_cases idx
  · simp [fiber0]
  · simp [fiber0]
  · change v 2 = fiber0 (v 0) (v 1) 2
    simp only [fiber0, Fin.reduceEq, ↓reduceIte]
    exact eq_neg_of_add_eq_zero_right h

private lemma coordSum_bumpAt {m : ℕ} [NeZero m] (b : Fin 3) (v : Vertex m) :
    coordSum (bumpAt b v) = coordSum v + 1 := by
  fin_cases b
  · change coordSum (bumpAt 0 v) = coordSum v + 1
    simp only [coordSum, bumpAt_apply_self, bumpAt_apply_of_ne (show (0 : Fin 3) ≠ 1 by norm_num),
      bumpAt_apply_of_ne (show (0 : Fin 3) ≠ 2 by norm_num)]; ring
  · change coordSum (bumpAt 1 v) = coordSum v + 1
    simp only [coordSum, bumpAt_apply_self, bumpAt_apply_of_ne (show (1 : Fin 3) ≠ 0 by norm_num),
      bumpAt_apply_of_ne (show (1 : Fin 3) ≠ 2 by norm_num)]; ring
  · change coordSum (bumpAt 2 v) = coordSum v + 1
    simp only [coordSum, bumpAt_apply_self, bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 0 by norm_num),
      bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 1 by norm_num)]; ring

private lemma bumpAt_injective_vertex {m : ℕ} [NeZero m] (b : Fin 3) :
    Function.Injective (bumpAt (m := m) b) := fun u v h => by
  funext idx
  by_cases hidx : idx = b
  · subst hidx; have hb := congrFun h idx; rw [bumpAt_apply_self, bumpAt_apply_self] at hb
    exact add_right_cancel hb
  · have hi := congrFun h idx
    rwa [bumpAt_apply_of_ne (Ne.symm hidx), bumpAt_apply_of_ne (Ne.symm hidx)] at hi

private lemma bumpAt_if_injective {m : ℕ} [NeZero m] (idx : Fin 3) (val : ZMod m)
    (b₁ b₂ : Fin 3) (h₁ : b₁ ≠ idx) (h₂ : b₂ ≠ idx) {u v : Vertex m}
    (h : bumpAt (if u idx = val then b₁ else b₂) u =
         bumpAt (if v idx = val then b₁ else b₂) v) : u = v := by
  have hu : (bumpAt (if u idx = val then b₁ else b₂) u) idx = u idx := by
    split_ifs <;> [exact bumpAt_apply_of_ne h₁ u; exact bumpAt_apply_of_ne h₂ u]
  have hv : (bumpAt (if v idx = val then b₁ else b₂) v) idx = v idx := by
    split_ifs <;> [exact bumpAt_apply_of_ne h₁ v; exact bumpAt_apply_of_ne h₂ v]
  rw [show u idx = v idx by rw [← hu, ← hv, h]] at h
  exact bumpAt_injective_vertex _ h

-- ============================================================================
-- Section 3: Knuth's 2026 Universal Odd-`m` Direction Rule & Permutations
-- ============================================================================

/-- Knuth's 2026 universal 3-case direction rule for cycle `c : Fin 3` at vertex `v`. -/
def knuthDir {m : ℕ} (c : Fin 3) (v : Vertex m) : Fin 3 :=
  if coordSum v = 0 then
    if v 1 = -1 then
      if c = 0 then 0 else if c = 1 then 1 else 2
    else
      if c = 0 then 2 else if c = 1 then 1 else 0
  else if coordSum v = -1 then
    if v 0 = 0 then
      if c = 0 then 2 else if c = 1 then 1 else 0
    else
      if c = 0 then 1 else if c = 1 then 2 else 0
  else
    if v 0 = -1 then
      if c = 0 then 2 else if c = 1 then 0 else 1
    else
      if c = 0 then 1 else if c = 1 then 0 else 2

/-- Single directed step of cycle `c` in `(ZMod m)^3`. -/
def knuthStep {m : ℕ} [NeZero m] (c : Fin 3) (v : Vertex m) : Vertex m :=
  bumpAt (knuthDir c v) v

private lemma coordSum_knuthStep {m : ℕ} [NeZero m] (c : Fin 3) (v : Vertex m) :
    coordSum (knuthStep c v) = coordSum v + 1 :=
  coordSum_bumpAt (knuthDir c v) v

private lemma knuthDir_zero_eq {m : ℕ} (v : Vertex m) :
    knuthDir 0 v =
      if coordSum v = 0 then (if v 1 = -1 then 0 else 2)
      else if coordSum v = -1 then (if v 0 = 0 then 2 else 1)
      else (if v 0 = -1 then 2 else 1) := by
  unfold knuthDir; simp

private lemma knuthDir_one_eq {m : ℕ} (v : Vertex m) :
    knuthDir 1 v =
      if coordSum v = 0 then 1
      else if coordSum v = -1 then (if v 0 = 0 then 1 else 2)
      else 0 := by
  unfold knuthDir; simp

private lemma knuthDir_two_eq {m : ℕ} (v : Vertex m) :
    knuthDir 2 v =
      if coordSum v = 0 then (if v 1 = -1 then 2 else 0)
      else if coordSum v = -1 then 0
      else (if v 0 = -1 then 1 else 2) := by
  unfold knuthDir; simp

private lemma knuthStep_injective {m : ℕ} [NeZero m] (c : Fin 3) :
    Function.Injective (knuthStep (m := m) c) := by
  intro u v huv
  have hsum : coordSum u = coordSum v := by
    have h1 := congrArg coordSum huv
    rw [coordSum_knuthStep, coordSum_knuthStep] at h1
    exact add_right_cancel h1
  fin_cases c
  · change bumpAt (knuthDir 0 u) u = bumpAt (knuthDir 0 v) v at huv
    rw [knuthDir_zero_eq u, knuthDir_zero_eq v, ← hsum] at huv
    by_cases hs0 : coordSum u = 0
    · simp only [hs0, ↓reduceIte] at huv
      exact bumpAt_if_injective 1 (-1) 0 2 (by norm_num) (by norm_num) huv
    · simp only [hs0, ↓reduceIte] at huv
      by_cases hsm1 : coordSum u = -1
      · simp only [hsm1, ↓reduceIte] at huv
        exact bumpAt_if_injective 0 0 2 1 (by norm_num) (by norm_num) huv
      · simp only [hsm1, ↓reduceIte] at huv
        exact bumpAt_if_injective 0 (-1) 2 1 (by norm_num) (by norm_num) huv
  · change bumpAt (knuthDir 1 u) u = bumpAt (knuthDir 1 v) v at huv
    rw [knuthDir_one_eq u, knuthDir_one_eq v, ← hsum] at huv
    by_cases hs0 : coordSum u = 0
    · simp only [hs0, ↓reduceIte] at huv
      exact bumpAt_injective_vertex 1 huv
    · simp only [hs0, ↓reduceIte] at huv
      by_cases hsm1 : coordSum u = -1
      · simp only [hsm1, ↓reduceIte] at huv
        exact bumpAt_if_injective 0 0 1 2 (by norm_num) (by norm_num) huv
      · simp only [hsm1, ↓reduceIte] at huv
        exact bumpAt_injective_vertex 0 huv
  · change bumpAt (knuthDir 2 u) u = bumpAt (knuthDir 2 v) v at huv
    rw [knuthDir_two_eq u, knuthDir_two_eq v, ← hsum] at huv
    by_cases hs0 : coordSum u = 0
    · simp only [hs0, ↓reduceIte] at huv
      exact bumpAt_if_injective 1 (-1) 2 0 (by norm_num) (by norm_num) huv
    · simp only [hs0, ↓reduceIte] at huv
      by_cases hsm1 : coordSum u = -1
      · simp only [hsm1, ↓reduceIte] at huv
        exact bumpAt_injective_vertex 0 huv
      · simp only [hsm1, ↓reduceIte] at huv
        exact bumpAt_if_injective 0 (-1) 1 2 (by norm_num) (by norm_num) huv

/-- Permutation of `(ZMod m)^3` induced by cycle `c : Fin 3` of Knuth's odd-`m` rule. -/
noncomputable def knuthPerm {m : ℕ} [NeZero m] (c : Fin 3) : Equiv.Perm (Vertex m) :=
  Equiv.ofBijective (knuthStep c) (Finite.injective_iff_bijective.mp (knuthStep_injective c))

private lemma knuthPerm_adj {m : ℕ} [NeZero m] (c : Fin 3) (v : Vertex m) :
    cubeAdj (m := m) v (knuthPerm c v) :=
  ⟨knuthDir c v, rfl⟩

private lemma fin3_existsUnique_triple (a₀ a₁ a₂ b : Fin 3)
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h12 : a₁ ≠ a₂) :
    ∃! c : Fin 3, (if c = 0 then a₀ else if c = 1 then a₁ else a₂) = b := by
  have hsurj : b = a₀ ∨ b = a₁ ∨ b = a₂ := by
    fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b <;> simp_all
  rcases hsurj with rfl | rfl | rfl
  · exact ⟨0, by simp, fun c hc => by
      fin_cases c
      · rfl
      · exact (h01 (by simpa using hc.symm)).elim
      · exact (h02 (by simpa using hc.symm)).elim⟩
  · exact ⟨1, by simp, fun c hc => by
      fin_cases c
      · exact (h01 (by simpa using hc)).elim
      · rfl
      · exact (h12 (by simpa using hc.symm)).elim⟩
  · exact ⟨2, by simp, fun c hc => by
      fin_cases c
      · exact (h02 (by simpa using hc)).elim
      · exact (h12 (by simpa using hc)).elim
      · rfl⟩

private lemma knuthPerm_arc_partition {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (v : Vertex m) (b : Fin 3) :
    ∃! c : Fin 3, knuthPerm c v = bumpAt b v := by
  have hinj : Function.Injective fun d : Fin 3 => bumpAt d v :=
    bumpAt_injective (by linarith) v
  have hiff : ∀ c : Fin 3, knuthPerm c v = bumpAt b v ↔ knuthDir c v = b := fun c =>
    ⟨fun h => hinj h, fun h => by change bumpAt (knuthDir c v) v = bumpAt b v; rw [h]⟩
  simp_rw [hiff]
  unfold knuthDir
  by_cases hs0 : coordSum v = 0
  · simp only [hs0, ↓reduceIte]
    by_cases hj : v 1 = -1
    · simp only [hj, ↓reduceIte]
      exact fin3_existsUnique_triple 0 1 2 b (by norm_num) (by norm_num) (by norm_num)
    · simp only [hj, ↓reduceIte]
      exact fin3_existsUnique_triple 2 1 0 b (by norm_num) (by norm_num) (by norm_num)
  · simp only [hs0, ↓reduceIte]
    by_cases hsm1 : coordSum v = -1
    · simp only [hsm1, ↓reduceIte]
      by_cases hi : v 0 = 0
      · simp only [hi, ↓reduceIte]
        exact fin3_existsUnique_triple 2 1 0 b (by norm_num) (by norm_num) (by norm_num)
      · simp only [hi, ↓reduceIte]
        exact fin3_existsUnique_triple 1 2 0 b (by norm_num) (by norm_num) (by norm_num)
    · simp only [hsm1, ↓reduceIte]
      by_cases hi : v 0 = -1
      · simp only [hi, ↓reduceIte]
        exact fin3_existsUnique_triple 2 0 1 b (by norm_num) (by norm_num) (by norm_num)
      · simp only [hi, ↓reduceIte]
        exact fin3_existsUnique_triple 1 0 2 b (by norm_num) (by norm_num) (by norm_num)

-- ============================================================================
-- Section 4: General Fiber-Lift Theorem
-- ============================================================================

private lemma perm_pow_m_split {α : Type*} (σ : Equiv.Perm α) {m : ℕ} (hm : 3 ≤ m) (v : α) :
    (σ ^ m) v = σ ((σ ^ (m - 2)) (σ v)) := by
  have h2 := Nat.sub_add_cancel (by linarith : 2 ≤ m)
  have hm_eq : m = 1 + ((m - 2) + 1) := by linarith
  conv_lhs => rw [hm_eq, pow_add, pow_add, pow_one]
  rfl

/-- **Fiber-Lift Lemma:** if `σ : Equiv.Perm (Vertex m)` (`m ≥ 2`) follows cube arcs
(hence advances `coordSum` by `+1` at every vertex) and its `m`-step return map `R` on the
`coordSum = 0` fiber has a single orbit covering all of `ZMod m × ZMod m`, then `σ` is a
directed Hamiltonian cycle of `(ZMod m)^3`. -/
theorem isDirectedHamiltonianCycle_of_returnMap {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {σ : Equiv.Perm (Vertex m)}
    (hadj : ∀ v, cubeAdj (m := m) v (σ v))
    (R : ZMod m × ZMod m → ZMod m × ZMod m)
    (hret : ∀ p : ZMod m × ZMod m, (σ ^ m) (fiber0 p.1 p.2) = fiber0 (R p).1 (R p).2)
    (htrans : ∃ p₀ : ZMod m × ZMod m, ∀ q : ZMod m × ZMod m, ∃ t : ℕ, (R^[t]) p₀ = q) :
    IsDirectedHamiltonianCycle (cubeAdj (m := m)) σ := by
  have hsum : ∀ v, coordSum (σ v) = coordSum v + 1 := fun v => by
    rcases hadj v with ⟨b, hb⟩
    rw [← hb, coordSum_bumpAt]
  have hsum_pow : ∀ (n : ℕ) (v : Vertex m), coordSum ((σ ^ n) v) = coordSum v + (n : ZMod m) := by
    intro n
    induction n with
    | zero => intro v; simp
    | succ n ih =>
      intro v
      have hstep : (σ ^ (n + 1)) v = σ ((σ ^ n) v) := by rw [pow_succ']; rfl
      rw [hstep, hsum, ih, Nat.cast_succ]
      ring
  have hmove : ∀ v : Vertex m, σ v ≠ v := by
    intro v hfix
    have h1 : coordSum v + 1 = coordSum v + 0 := by rw [add_zero, ← hsum v, hfix]
    exact zmod_one_ne_zero hm (add_left_cancel h1)
  have hsupp : σ.support = Finset.univ := by
    ext v; simp [Equiv.Perm.mem_support, hmove v]
  have hret_iter : ∀ (t : ℕ) (p : ZMod m × ZMod m),
      (σ ^ (t * m)) (fiber0 p.1 p.2) = fiber0 ((R^[t]) p).1 ((R^[t]) p).2 := by
    intro t
    induction t with
    | zero => intro p; simp
    | succ t ih =>
      intro p
      have hmul : (σ ^ ((t + 1) * m)) (fiber0 p.1 p.2) =
          (σ ^ m) ((σ ^ (t * m)) (fiber0 p.1 p.2)) := by
        rw [add_mul, one_mul, add_comm, pow_add]; rfl
      rw [hmul, ih, hret, Function.iterate_succ_apply']
  rcases htrans with ⟨p₀, hp₀⟩
  let v₀ : Vertex m := fiber0 p₀.1 p₀.2
  have hcyc : σ.IsCycle := by
    refine ⟨v₀, hmove v₀, fun w _ => ?_⟩
    let r : ℕ := (coordSum w).val
    let u : Vertex m := (σ ^ r)⁻¹ w
    have hru : (σ ^ r) u = w := (σ ^ r).apply_symm_apply w
    have hu_sum : coordSum u = 0 := by
      have h1 : coordSum u + (r : ZMod m) = coordSum w := by rw [← hsum_pow r u, hru]
      rw [ZMod.natCast_zmod_val (coordSum w)] at h1
      exact add_right_cancel (by rw [zero_add]; exact h1 : coordSum u + coordSum w = 0 + coordSum w)
    have hu_eq : u = fiber0 (u 0) (u 1) := eq_fiber0_of_coordSum_zero hu_sum
    rcases hp₀ (u 0, u 1) with ⟨t, ht⟩
    refine ⟨((r + t * m : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_add]
    change (σ ^ r) ((σ ^ (t * m)) v₀) = w
    rw [hret_iter t p₀, ht, ← hu_eq, hru]
  exact ⟨hadj, hcyc, hsupp⟩

-- ============================================================================
-- Section 5: Exact Closed-Form `m`-Step Return Maps (`R0`, `R1`, `R2`)
-- ============================================================================

/-- Column increment for cycle `0`'s `m`-step return map on the `coordSum = 0` fiber. -/
def delta0 {m : ℕ} (i' : ZMod m) : ZMod m :=
  if i' = -1 then 1 else if i' = 0 then -2 else -1

/-- Exact `m`-step return map of cycle `0` on the `coordSum = 0` fiber. -/
def returnMap0 {m : ℕ} (p : ZMod m × ZMod m) : ZMod m × ZMod m :=
  let i' := if p.2 = -1 then p.1 + 1 else p.1
  (i', p.2 + delta0 i')

/-- Exact `m`-step return map of cycle `1` on the `coordSum = 0` fiber. -/
def returnMap1 {m : ℕ} (p : ZMod m × ZMod m) : ZMod m × ZMod m :=
  (p.1 - 2, p.2 + 1 + if p.1 = 2 then 1 else 0)

/-- Exact `m`-step return map of cycle `2` on the `coordSum = 0` fiber. -/
def returnMap2 {m : ℕ} (p : ZMod m × ZMod m) : ZMod m × ZMod m :=
  if p.2 = -1 then
    (p.1 + 1, if p.1 = -1 then p.2 - 2 else p.2)
  else
    (p.1 + 2, if p.1 = -2 then p.2 - 2 else p.2)

private lemma coordSum_knuthPerm_pow {m : ℕ} [NeZero m] (c : Fin 3) (n : ℕ) (v : Vertex m) :
    coordSum (((knuthPerm c) ^ n) v) = coordSum v + (n : ZMod m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ((knuthPerm c) ^ (n + 1)) v = knuthStep c (((knuthPerm c) ^ n) v) := by
      rw [pow_succ']; rfl
    rw [hstep, coordSum_knuthStep, ih, Nat.cast_succ]; ring

private lemma eq_fiber0_of_knuthPerm_pow_m {m : ℕ} [NeZero m] (c : Fin 3) (i j a b : ZMod m)
    (h0 : (((knuthPerm c) ^ m) (fiber0 i j)) 0 = a)
    (h1 : (((knuthPerm c) ^ m) (fiber0 i j)) 1 = b) :
    ((knuthPerm c) ^ m) (fiber0 i j) = fiber0 a b := by
  have hsum : coordSum (((knuthPerm c) ^ m) (fiber0 i j)) = 0 := by
    rw [coordSum_knuthPerm_pow, coordSum_fiber0, ZMod.natCast_self, add_zero]
  conv_lhs => rw [eq_fiber0_of_coordSum_zero hsum]
  rw [h0, h1]

private lemma knuthPerm0_return {m : ℕ} [NeZero m] (hm : 3 ≤ m) (p : ZMod m × ZMod m) :
    ((knuthPerm 0) ^ m) (fiber0 p.1 p.2) =
      fiber0 (returnMap0 p).1 (returnMap0 p).2 := by
  rcases p with ⟨i, j⟩
  set σ := knuthPerm (m := m) 0
  set i' : ZMod m := if j = -1 then i + 1 else i
  set w₁ := σ (fiber0 i j)
  have hw₁_sum : coordSum w₁ = 1 := by
    change coordSum (knuthStep 0 (fiber0 i j)) = 1
    rw [coordSum_knuthStep, coordSum_fiber0, zero_add]
  have hw₁_0 : w₁ 0 = i' := by
    change (bumpAt (knuthDir 0 (fiber0 i j)) (fiber0 i j)) 0 = i'
    rw [knuthDir_zero_eq, coordSum_fiber0, fiber0_one]
    simp only [↓reduceIte, i']
    split_ifs
    · rw [bumpAt_apply_self, fiber0_zero]
    · rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 0 by norm_num), fiber0_zero]
  have hw₁_1 : w₁ 1 = j := by
    change (bumpAt (knuthDir 0 (fiber0 i j)) (fiber0 i j)) 1 = j
    rw [knuthDir_zero_eq, coordSum_fiber0, fiber0_one]
    simp only [↓reduceIte]
    split_ifs
    · rw [bumpAt_apply_of_ne (show (0 : Fin 3) ≠ 1 by norm_num), fiber0_one]
    · rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 1 by norm_num), fiber0_one]
  have hmid : ∀ t : ℕ, t ≤ m - 2 →
      ((σ ^ t) w₁) 0 = i' ∧ ((σ ^ t) w₁) 1 = if i' = -1 then j else j + (t : ZMod m) := by
    intro t ht
    induction t with
    | zero => exact ⟨by simpa using hw₁_0, by simp [hw₁_1]⟩
    | succ t ih =>
      obtain ⟨h0, h1⟩ := ih (Nat.le_of_succ_le ht)
      have hstep : (σ ^ (t + 1)) w₁ = knuthStep 0 ((σ ^ t) w₁) := by rw [pow_succ']; rfl
      have hcs : coordSum ((σ ^ t) w₁) = 1 + (t : ZMod m) := by
        rw [coordSum_knuthPerm_pow, hw₁_sum]
      obtain ⟨hne0, hnem1⟩ := zmod_middle_ne hm (Nat.lt_of_succ_le ht)
      have hdir : knuthDir 0 ((σ ^ t) w₁) = if i' = -1 then 2 else 1 := by
        rw [knuthDir_zero_eq, hcs, h0]; simp [hne0, hnem1]
      refine ⟨?_, ?_⟩
      · rw [hstep, knuthStep, hdir]
        split_ifs
        · rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 0 by norm_num), h0]
        · rw [bumpAt_apply_of_ne (show (1 : Fin 3) ≠ 0 by norm_num), h0]
      · rw [hstep, knuthStep, hdir]
        by_cases hi : i' = -1
        · simp only [hi, ↓reduceIte] at h1 ⊢
          rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 1 by norm_num), h1]
        · simp only [hi, ↓reduceIte] at h1 ⊢
          rw [bumpAt_apply_self, h1, Nat.cast_succ]; ring
  obtain ⟨hmid_0, hmid_1⟩ := hmid (m - 2) le_rfl
  set w₂ := (σ ^ (m - 2)) w₁
  have hw₂_sum : coordSum w₂ = -1 := by
    rw [coordSum_knuthPerm_pow, hw₁_sum, zmod_natCast_sub_two (by linarith)]; ring
  have hw₂_dir : knuthDir 0 w₂ = if i' = 0 then 2 else 1 := by
    rw [knuthDir_zero_eq, hw₂_sum, hmid_0]
    simp [zmod_neg_one_ne_zero (by linarith : 2 ≤ m)]
  have hfin_eq : (σ ^ m) (fiber0 i j) = knuthStep 0 w₂ := perm_pow_m_split σ hm (fiber0 i j)
  refine eq_fiber0_of_knuthPerm_pow_m 0 i j i' (j + delta0 i') ?_ ?_
  · rw [hfin_eq, knuthStep, hw₂_dir]
    split_ifs <;> [rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 0 by norm_num), hmid_0];
      rw [bumpAt_apply_of_ne (show (1 : Fin 3) ≠ 0 by norm_num), hmid_0]]
  · rw [zmod_natCast_sub_two (by linarith)] at hmid_1
    rw [hfin_eq, knuthStep, hw₂_dir]
    have hm1_ne0 : (-1 : ZMod m) ≠ 0 := zmod_neg_one_ne_zero (by linarith)
    by_cases him1 : i' = -1
    · simp only [him1, hm1_ne0, delta0, ↓reduceIte] at hmid_1 ⊢; rw [bumpAt_apply_self, hmid_1]
    · by_cases hi0 : i' = 0
      · have h0_nem1 : (0 : ZMod m) ≠ -1 := hm1_ne0.symm
        simp only [hi0, h0_nem1, delta0, ↓reduceIte] at hmid_1 ⊢
        rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 1 by norm_num), hmid_1]
      · simp only [him1, hi0, delta0, ↓reduceIte] at hmid_1 ⊢
        rw [bumpAt_apply_self, hmid_1]; ring

private lemma knuthPerm1_return {m : ℕ} [NeZero m] (hm : 3 ≤ m) (p : ZMod m × ZMod m) :
    ((knuthPerm 1) ^ m) (fiber0 p.1 p.2) =
      fiber0 (returnMap1 p).1 (returnMap1 p).2 := by
  rcases p with ⟨i, j⟩
  set σ := knuthPerm (m := m) 1
  set w₁ := σ (fiber0 i j)
  have hw₁_dir : knuthDir 1 (fiber0 i j) = 1 := by
    rw [knuthDir_one_eq, coordSum_fiber0]; simp
  have hw₁_sum : coordSum w₁ = 1 := by
    change coordSum (knuthStep 1 (fiber0 i j)) = 1
    rw [coordSum_knuthStep, coordSum_fiber0, zero_add]
  have hw₁_0 : w₁ 0 = i := by
    change (bumpAt (knuthDir 1 (fiber0 i j)) (fiber0 i j)) 0 = i
    rw [hw₁_dir, bumpAt_apply_of_ne (show (1 : Fin 3) ≠ 0 by norm_num), fiber0_zero]
  have hw₁_1 : w₁ 1 = j + 1 := by
    change (bumpAt (knuthDir 1 (fiber0 i j)) (fiber0 i j)) 1 = j + 1
    rw [hw₁_dir, bumpAt_apply_self, fiber0_one]
  have hmid : ∀ t : ℕ, t ≤ m - 2 →
      ((σ ^ t) w₁) 0 = i + (t : ZMod m) ∧ ((σ ^ t) w₁) 1 = j + 1 := by
    intro t ht
    induction t with
    | zero => exact ⟨by simpa using hw₁_0, by simpa using hw₁_1⟩
    | succ t ih =>
      obtain ⟨h0, h1⟩ := ih (Nat.le_of_succ_le ht)
      have hstep : (σ ^ (t + 1)) w₁ = knuthStep 1 ((σ ^ t) w₁) := by rw [pow_succ']; rfl
      have hcs : coordSum ((σ ^ t) w₁) = 1 + (t : ZMod m) := by
        rw [coordSum_knuthPerm_pow, hw₁_sum]
      obtain ⟨hne0, hnem1⟩ := zmod_middle_ne hm (Nat.lt_of_succ_le ht)
      have hdir : knuthDir 1 ((σ ^ t) w₁) = 0 := by
        rw [knuthDir_one_eq, hcs]; simp [hne0, hnem1]
      exact ⟨by rw [hstep, knuthStep, hdir, bumpAt_apply_self, h0, Nat.cast_succ]; ring,
        by rw [hstep, knuthStep, hdir, bumpAt_apply_of_ne (show (0 : Fin 3) ≠ 1 by norm_num), h1]⟩
  obtain ⟨hmid_0, hmid_1⟩ := hmid (m - 2) le_rfl
  set w₂ := (σ ^ (m - 2)) w₁
  have hw₂_sum : coordSum w₂ = -1 := by
    rw [coordSum_knuthPerm_pow, hw₁_sum, zmod_natCast_sub_two (by linarith)]; ring
  have hw₂_0 : w₂ 0 = i - 2 := by
    rw [hmid_0, zmod_natCast_sub_two (by linarith)]; ring
  have hw₂_dir : knuthDir 1 w₂ = if i = 2 then 1 else 2 := by
    rw [knuthDir_one_eq, hw₂_sum, hw₂_0]
    simp only [zmod_neg_one_ne_zero (by linarith : 2 ≤ m), ↓reduceIte, sub_eq_zero]
  have hfin_eq : (σ ^ m) (fiber0 i j) = knuthStep 1 w₂ := perm_pow_m_split σ hm (fiber0 i j)
  refine eq_fiber0_of_knuthPerm_pow_m 1 i j (i - 2) (j + 1 + if i = 2 then 1 else 0) ?_ ?_
  · rw [hfin_eq, knuthStep, hw₂_dir]
    split_ifs <;> [rw [bumpAt_apply_of_ne (show (1 : Fin 3) ≠ 0 by norm_num), hw₂_0];
      rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 0 by norm_num), hw₂_0]]
  · rw [hfin_eq, knuthStep, hw₂_dir]
    split_ifs <;> [rw [bumpAt_apply_self, hmid_1];
      rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 1 by norm_num), hmid_1, add_zero]]

private lemma knuthPerm2_return {m : ℕ} [NeZero m] (hm : 3 ≤ m) (p : ZMod m × ZMod m) :
    ((knuthPerm 2) ^ m) (fiber0 p.1 p.2) =
      fiber0 (returnMap2 p).1 (returnMap2 p).2 := by
  rcases p with ⟨i, j⟩
  set σ := knuthPerm (m := m) 2
  set i₁ : ZMod m := if j = -1 then i else i + 1
  set w₁ := σ (fiber0 i j)
  have hw₁_sum : coordSum w₁ = 1 := by
    change coordSum (knuthStep 2 (fiber0 i j)) = 1
    rw [coordSum_knuthStep, coordSum_fiber0, zero_add]
  have hw₁_0 : w₁ 0 = i₁ := by
    change (bumpAt (knuthDir 2 (fiber0 i j)) (fiber0 i j)) 0 = i₁
    rw [knuthDir_two_eq, coordSum_fiber0, fiber0_one]
    simp only [↓reduceIte, i₁]
    split_ifs
    · rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 0 by norm_num), fiber0_zero]
    · rw [bumpAt_apply_self, fiber0_zero]
  have hw₁_1 : w₁ 1 = j := by
    change (bumpAt (knuthDir 2 (fiber0 i j)) (fiber0 i j)) 1 = j
    rw [knuthDir_two_eq, coordSum_fiber0, fiber0_one]
    simp only [↓reduceIte]
    split_ifs
    · rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 1 by norm_num), fiber0_one]
    · rw [bumpAt_apply_of_ne (show (0 : Fin 3) ≠ 1 by norm_num), fiber0_one]
  have hmid : ∀ t : ℕ, t ≤ m - 2 →
      ((σ ^ t) w₁) 0 = i₁ ∧ ((σ ^ t) w₁) 1 = if i₁ = -1 then j + (t : ZMod m) else j := by
    intro t ht
    induction t with
    | zero => exact ⟨by simpa using hw₁_0, by simp [hw₁_1]⟩
    | succ t ih =>
      obtain ⟨h0, h1⟩ := ih (Nat.le_of_succ_le ht)
      have hstep : (σ ^ (t + 1)) w₁ = knuthStep 2 ((σ ^ t) w₁) := by rw [pow_succ']; rfl
      have hcs : coordSum ((σ ^ t) w₁) = 1 + (t : ZMod m) := by
        rw [coordSum_knuthPerm_pow, hw₁_sum]
      obtain ⟨hne0, hnem1⟩ := zmod_middle_ne hm (Nat.lt_of_succ_le ht)
      have hdir : knuthDir 2 ((σ ^ t) w₁) = if i₁ = -1 then 1 else 2 := by
        rw [knuthDir_two_eq, hcs, h0]; simp [hne0, hnem1]
      refine ⟨?_, ?_⟩
      · rw [hstep, knuthStep, hdir]
        split_ifs
        · rw [bumpAt_apply_of_ne (show (1 : Fin 3) ≠ 0 by norm_num), h0]
        · rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 0 by norm_num), h0]
      · rw [hstep, knuthStep, hdir]
        by_cases hi : i₁ = -1
        · simp only [hi, ↓reduceIte] at h1 ⊢
          rw [bumpAt_apply_self, h1, Nat.cast_succ]; ring
        · simp only [hi, ↓reduceIte] at h1 ⊢
          rw [bumpAt_apply_of_ne (show (2 : Fin 3) ≠ 1 by norm_num), h1]
  obtain ⟨hmid_0, hmid_1⟩ := hmid (m - 2) le_rfl
  set w₂ := (σ ^ (m - 2)) w₁
  have hw₂_sum : coordSum w₂ = -1 := by
    rw [coordSum_knuthPerm_pow, hw₁_sum, zmod_natCast_sub_two (by linarith)]; ring
  have hw₂_dir : knuthDir 2 w₂ = 0 := by
    rw [knuthDir_two_eq, hw₂_sum]
    simp [zmod_neg_one_ne_zero (by linarith : 2 ≤ m)]
  have hfin_eq : (σ ^ m) (fiber0 i j) = knuthStep 2 w₂ := perm_pow_m_split σ hm (fiber0 i j)
  have hret_eq : (i₁ + 1, if i₁ = -1 then j - 2 else j) = returnMap2 (i, j) := by
    unfold returnMap2
    by_cases hj : j = -1
    · simp only [i₁, hj, ↓reduceIte]
    · simp only [i₁, hj, ↓reduceIte]
      have hiff : i + 1 = -1 ↔ i = -2 :=
        ⟨fun h => by calc i = (i + 1) - 1 := by ring
          _ = -1 - 1 := by rw [h]
          _ = -2 := by ring, fun h => by rw [h]; ring⟩
      exact Prod.ext (by ring) (by simp only [hiff])
  rw [← hret_eq]
  refine eq_fiber0_of_knuthPerm_pow_m 2 i j (i₁ + 1) (if i₁ = -1 then j - 2 else j) ?_ ?_
  · rw [hfin_eq, knuthStep, hw₂_dir, bumpAt_apply_self, hmid_0]
  · rw [hfin_eq, knuthStep, hw₂_dir, bumpAt_apply_of_ne (show (0 : Fin 3) ≠ 1 by norm_num),
      hmid_1, zmod_natCast_sub_two (by linarith)]
    split_ifs <;> ring

-- ============================================================================
-- Section 6: Single-Orbit Transitivity of `returnMap0`, `returnMap1`, `returnMap2`
-- ============================================================================

private lemma delta0_has_inv {m : ℕ} [NeZero m] (hodd : Odd m) (a : ZMod m) :
    ∃ v : ZMod m, delta0 a * v = 1 := by
  obtain ⟨inv2, hinv2⟩ := zmod_two_inv_exists hodd
  unfold delta0
  split_ifs
  · exact ⟨1, by ring⟩
  · exact ⟨-inv2, by calc (-2 : ZMod m) * (-inv2) = 2 * inv2 := by ring
      _ = 1 := hinv2⟩
  · exact ⟨-1, by ring⟩

private lemma returnMap0_transitive {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) :
    ∃ p₀ : ZMod m × ZMod m, ∀ q : ZMod m × ZMod m, ∃ t : ℕ, (returnMap0^[t]) p₀ = q := by
  refine ⟨(0, -1), fun ⟨a, y⟩ => ?_⟩
  have hcol : ∀ (x : ZMod m) (t : ℕ), 1 ≤ t → t ≤ m →
      (returnMap0^[t]) (x, -1) = (x + 1, -1 + (t : ZMod m) * delta0 (x + 1)) := by
    intro x t ht1 htm
    obtain ⟨invd, hinvd⟩ := delta0_has_inv hodd (x + 1)
    induction t with
    | zero => linarith
    | succ t ih =>
      rcases eq_or_ne t 0 with rfl | ht0
      · simp [returnMap0]
      · have ht1' : 1 ≤ t := Nat.pos_of_ne_zero ht0
        have ht_lt : t < m := Nat.lt_of_succ_le htm
        rw [Function.iterate_succ_apply', ih ht1' (le_of_lt ht_lt)]
        have hne : -1 + (t : ZMod m) * delta0 (x + 1) ≠ -1 := by
          intro heq
          have hmul0 : delta0 (x + 1) * (t : ZMod m) = 0 := by
            have h1 := add_left_cancel (by rw [add_zero]; exact heq :
              -1 + (t : ZMod m) * delta0 (x + 1) = -1 + 0)
            rw [mul_comm]; exact h1
          exact zmod_natCast_ne_zero ht1' ht_lt (zmod_mul_eq_zero_of_inv hinvd hmul0)
        simp only [returnMap0, hne, ↓reduceIte, Nat.cast_succ]
        exact Prod.ext rfl (by ring)
  have hstep_m : ∀ x : ZMod m, (returnMap0^[m]) (x, -1) = (x + 1, -1) := fun x => by
    rw [hcol x m (by linarith) le_rfl, ZMod.natCast_self, zero_mul, add_zero]
  have hjump : ∀ k : ℕ, (returnMap0^[k * m]) (0, -1) = ((k : ZMod m), -1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [add_mul, one_mul, add_comm, Function.iterate_add_apply, ih, hstep_m, Nat.cast_succ]
  obtain ⟨invd, hinvd⟩ := delta0_has_inv hodd a
  let z : ZMod m := (y + 1) * invd
  let t : ℕ := if z = 0 then m else z.val
  have ht1 : 1 ≤ t := by
    dsimp only [t]; split_ifs with hz
    · linarith
    · exact zmod_val_pos_of_ne_zero hz
  have htm : t ≤ m := by
    dsimp only [t]; split_ifs with hz
    · exact le_rfl
    · exact le_of_lt (ZMod.val_lt z)
  have ht_cast : (t : ZMod m) = z := by
    dsimp only [t]; split_ifs with hz
    · rw [ZMod.natCast_self, hz]
    · exact ZMod.natCast_zmod_val z
  let k : ℕ := (a - 1).val
  refine ⟨t + k * m, ?_⟩
  rw [Function.iterate_add_apply, hjump k, ZMod.natCast_zmod_val (a - 1), hcol (a - 1) t ht1 htm]
  have ha : (a - 1) + 1 = a := by ring
  rw [ha, ht_cast]
  ext
  · rfl
  · dsimp only [z]
    calc -1 + (y + 1) * invd * delta0 a = -1 + (y + 1) * (delta0 a * invd) := by ring
      _ = -1 + (y + 1) * 1 := by rw [hinvd]
      _ = y := by ring

private lemma returnMap1_transitive {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) :
    ∃ p₀ : ZMod m × ZMod m, ∀ q : ZMod m × ZMod m, ∃ t : ℕ, (returnMap1^[t]) p₀ = q := by
  obtain ⟨inv2, hinv2⟩ := zmod_two_inv_exists hodd
  have hm1 := Nat.sub_add_cancel (by linarith : 1 ≤ m)
  refine ⟨(0, 0), fun ⟨a, b⟩ => ?_⟩
  have hsweep : ∀ (y : ZMod m) (t : ℕ), t ≤ m - 1 →
      (returnMap1^[t]) (0, y) = (-2 * (t : ZMod m), y + (t : ZMod m)) := by
    intro y t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < m - 1 := Nat.lt_of_succ_le ht
      rw [Function.iterate_succ_apply', ih (le_of_lt ht_lt)]
      have hne2 : (-2 : ZMod m) * (t : ZMod m) ≠ 2 := by
        intro heq
        have hmul0 : (2 : ZMod m) * ((t + 1 : ℕ) : ZMod m) = 0 := by
          rw [Nat.cast_add, Nat.cast_one]
          calc (2 : ZMod m) * ((t : ZMod m) + 1) = 2 - (-2 * (t : ZMod m)) := by ring
            _ = 2 - 2 := by rw [heq]
            _ = 0 := sub_self 2
        exact zmod_natCast_ne_zero (by linarith) (by linarith) (zmod_mul_eq_zero_of_inv hinv2 hmul0)
      simp only [returnMap1, hne2, ↓reduceIte, Nat.cast_succ]
      exact Prod.ext (by ring) (by ring)
  have hstep_m : ∀ y : ZMod m, (returnMap1^[m]) (0, y) = (0, y + 1) := fun y => by
    rw [iterate_eq_succ_sub_one returnMap1 (by linarith) (0, y),
      hsweep y (m - 1) le_rfl, zmod_natCast_sub_one (by linarith)]
    have h2 : (-2 : ZMod m) * (-1) = 2 := by ring
    simp only [returnMap1, h2, ↓reduceIte]
    exact Prod.ext (by ring) (by ring)
  have hjump : ∀ k : ℕ, (returnMap1^[k * m]) (0, 0) = (0, (k : ZMod m)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [add_mul, one_mul, add_comm, Function.iterate_add_apply, ih, hstep_m, Nat.cast_succ]
  let t : ℕ := ((-inv2) * a).val
  let k : ℕ := (b - (t : ZMod m)).val
  refine ⟨t + k * m, ?_⟩
  rw [Function.iterate_add_apply, hjump k, ZMod.natCast_zmod_val (b - (t : ZMod m)),
    hsweep (b - (t : ZMod m)) t (Nat.le_sub_one_of_lt (ZMod.val_lt _)),
    ZMod.natCast_zmod_val ((-inv2) * a)]
  ext
  · dsimp only
    calc (-2 : ZMod m) * ((-inv2) * a) = (2 * inv2) * a := by ring
      _ = 1 * a := by rw [hinv2]
      _ = a := one_mul a
  · dsimp only; ring

private lemma returnMap2_transitive {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m) :
    ∃ p₀ : ZMod m × ZMod m, ∀ q : ZMod m × ZMod m, ∃ t : ℕ, (returnMap2^[t]) p₀ = q := by
  obtain ⟨inv2, hinv2⟩ := zmod_two_inv_exists hodd
  have hm1 := Nat.sub_add_cancel (by linarith : 1 ≤ m)
  refine ⟨(0, 0), fun ⟨a, y⟩ => ?_⟩
  have hrow_m1 : ∀ t : ℕ, t ≤ m - 1 →
      (returnMap2^[t]) (0, -1) = ((t : ZMod m), -1) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < m - 1 := Nat.lt_of_succ_le ht
      rw [Function.iterate_succ_apply', ih (le_of_lt ht_lt)]
      have hne : (t : ZMod m) ≠ -1 := zmod_natCast_ne_neg_one (by linarith) ht_lt
      simp only [returnMap2, hne, ↓reduceIte, Nat.cast_succ]
  have hrow_ne : ∀ (y₀ : ZMod m), y₀ ≠ -1 → ∀ t : ℕ, t ≤ m - 1 →
      (returnMap2^[t]) (0, y₀) = (2 * (t : ZMod m), y₀) := by
    intro y₀ hy₀ t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ht_lt : t < m - 1 := Nat.lt_of_succ_le ht
      rw [Function.iterate_succ_apply', ih (le_of_lt ht_lt)]
      have hne : (2 : ZMod m) * (t : ZMod m) ≠ -2 := by
        intro heq
        have hmul0 : (2 : ZMod m) * ((t + 1 : ℕ) : ZMod m) = 0 := by
          rw [Nat.cast_add, Nat.cast_one]
          calc (2 : ZMod m) * ((t : ZMod m) + 1) = 2 * (t : ZMod m) + 2 := by ring
            _ = -2 + 2 := by rw [heq]
            _ = 0 := neg_add_cancel 2
        exact zmod_natCast_ne_zero (by linarith) (by linarith) (zmod_mul_eq_zero_of_inv hinv2 hmul0)
      simp only [returnMap2, hy₀, hne, ↓reduceIte, Nat.cast_succ]
      exact Prod.ext (by ring) rfl
  have hstep_m : ∀ y₀ : ZMod m, (returnMap2^[m]) (0, y₀) = (0, y₀ - 2) := fun y₀ => by
    rw [iterate_eq_succ_sub_one returnMap2 (by linarith) (0, y₀)]
    by_cases hy₀ : y₀ = -1
    · rw [hy₀, hrow_m1 (m - 1) le_rfl, zmod_natCast_sub_one (by linarith)]
      simp only [returnMap2, ↓reduceIte]
      exact Prod.ext (by ring) rfl
    · rw [hrow_ne y₀ hy₀ (m - 1) le_rfl, zmod_natCast_sub_one (by linarith)]
      have h2 : (2 : ZMod m) * (-1) = -2 := by ring
      simp only [returnMap2, hy₀, h2, ↓reduceIte]
      exact Prod.ext (by ring) rfl
  have hjump : ∀ k : ℕ, (returnMap2^[k * m]) (0, 0) = (0, -2 * (k : ZMod m)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [add_mul, one_mul, add_comm, Function.iterate_add_apply, ih, hstep_m, Nat.cast_succ]
      exact Prod.ext rfl (by ring)
  let k : ℕ := ((-inv2) * y).val
  have hrow_reach : (returnMap2^[k * m]) (0, 0) = (0, y) := by
    rw [hjump k, ZMod.natCast_zmod_val ((-inv2) * y)]
    ext
    · rfl
    · dsimp only
      calc (-2 : ZMod m) * ((-inv2) * y) = (2 * inv2) * y := by ring
        _ = 1 * y := by rw [hinv2]
        _ = y := one_mul y
  by_cases hy : y = -1
  · let t : ℕ := a.val
    refine ⟨t + k * m, ?_⟩
    rw [Function.iterate_add_apply, hrow_reach, hy,
      hrow_m1 t (Nat.le_sub_one_of_lt (ZMod.val_lt a)), ZMod.natCast_zmod_val a]
  · let t : ℕ := (inv2 * a).val
    refine ⟨t + k * m, ?_⟩
    rw [Function.iterate_add_apply, hrow_reach,
      hrow_ne y hy t (Nat.le_sub_one_of_lt (ZMod.val_lt _)), ZMod.natCast_zmod_val (inv2 * a)]
    ext
    · dsimp only
      calc (2 : ZMod m) * (inv2 * a) = (2 * inv2) * a := by ring
        _ = 1 * a := by rw [hinv2]
        _ = a := one_mul a
    · rfl

-- ============================================================================
-- Section 7: Main Capstone — Knuth's 2026 Full Odd-`m` Theorem
-- ============================================================================

/-- **Knuth's 2026 Full Odd-`m` Theorem for Claude's Cycles (`claudes_cycles_odd_m_decomposition`):**
for every odd integer `m ≥ 3`, the directed 3-cube digraph on `(ZMod m)^3` has a partition
of all `3 m^3` directed arcs into three edge-disjoint directed Hamiltonian `m^3`-cycles. -/
theorem claudes_cycles_odd_m_decomposition :
    ∀ (m : ℕ) [NeZero m], 3 ≤ m → Odd m →
      PegBoard129_ClaudesCyclesM2Impossibility.HasHamiltonianArcDecomposition m := by
  intro m _ hm hodd
  refine ⟨knuthPerm (m := m), ?_, knuthPerm_arc_partition (by linarith)⟩
  intro c
  fin_cases c
  · exact isDirectedHamiltonianCycle_of_returnMap (by linarith)
      (knuthPerm_adj 0) returnMap0 (knuthPerm0_return hm) (returnMap0_transitive hm hodd)
  · exact isDirectedHamiltonianCycle_of_returnMap (by linarith)
      (knuthPerm_adj 1) returnMap1 (knuthPerm1_return hm) (returnMap1_transitive hm hodd)
  · exact isDirectedHamiltonianCycle_of_returnMap (by linarith)
      (knuthPerm_adj 2) returnMap2 (knuthPerm2_return hm) (returnMap2_transitive hm hodd)

end ExactFlickerTheorem.Research.PegBoardCircleBack3
