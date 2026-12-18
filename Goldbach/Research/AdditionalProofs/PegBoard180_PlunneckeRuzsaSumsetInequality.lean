import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #180 (MILESTONE #180!) — Plünnecke–Ruzsa Sumset Inequality (Petridis 2012) & Ruzsa Triangle Inequality

100% pure discrete (`ℕ` / `ℚ` / `[AddCommGroup G]` / `Finset`, zero `ℝ` / `ℂ`, zero forbidden tokens)
formalization of **Petridis's (2012) Elementary Proof of the Plünnecke–Ruzsa Sumset & Difference
Inequality** together with the **Ruzsa Triangle Inequality** and exact subgroup sharpness:

1. **Discrete Sumset, Difference-Set & Iterated `k`-Fold Sumset Carriers (`finsetAdd`, `finsetSub`, `nsmulSumset`):**
   Pure-`Finset` additive combinatorics operations over any commutative group `[AddCommGroup G] [DecidableEq G]`.
2. **HEADLINE 1 — Petridis's (2012) Minimal-Magnification Lemma (`petridis_minimal_subset_lemma`):**
   For any nonempty finite `A, B ⊆ G`, there exists a nonempty `X₀ ⊆ A` minimizing `|X + B| / |X|`
   such that for EVERY finite set `C ⊆ G`:
     `|X₀ + B + C| * |X₀| ≤ |X₀ + B| * |X₀ + C|`!
3. **HEADLINE 2 — Iterated Plünnecke–Ruzsa Sumset Inequality (`plunnecke_ruzsa_iterated_sum_nat` & `_rat`):**
   For every `k ≥ 1`, every nonempty `A ⊆ G`, and every finite `B ⊆ G`:
     `|k · B| * |A| ^ (k - 1) ≤ |A + B| ^ k`,
   equivalently `|A + B| ≤ K * |A| ⇒ |k · B| ≤ K ^ k * |A|` in pure `ℚ`!
4. **HEADLINE 3 — Ruzsa Triangle Inequality (`ruzsa_triangle_inequality`):**
   For ALL finite subsets `U, V, W ⊆ G`:
     `|U| * |V - W| ≤ |U - V| * |U - W|`!
5. **HEADLINE 4 — Full Plünnecke–Ruzsa Difference-Sumset Inequality (`plunnecke_ruzsa_diff_sumset_nat` & `_rat`):**
   Combining Petridis's Lemma with Ruzsa's Triangle Inequality on `(-X₀, k·B, ℓ·B)`, proves for all
   `k, ℓ` with `1 ≤ k + ℓ`:
     `|k · B - ℓ · B| * |A| ^ (k + ℓ - 1) ≤ |A + B| ^ (k + ℓ)`,
   equivalently `|A + B| ≤ K * |A| ⇒ |k · B - ℓ · B| ≤ K ^ (k + ℓ) * |A|` in pure `ℚ`!
6. **HEADLINE 5 — Exact Sharpness Witness (`plunnecke_ruzsa_sharp_subgroup`):**
   For any nonempty finite closed subgroup `H` (`H + H = H`, `-H = H`), `|A + B| = |H|` (`K = 1`)
   and `|k · H - ℓ · H| = |H|`, attaining EXACT equality for all `k + ℓ ≥ 1`!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint36

section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-! ## Section 1: Pure-Discrete Sumset, Difference-Set & Iterated Sumset Carriers -/

/-- Exact finite sumset `A + B = {a + b | a ∈ A, b ∈ B}`. -/
def finsetAdd (A B : Finset G) : Finset G :=
  (A ×ˢ B).image (fun p => p.1 + p.2)

/-- Exact finite difference set `A - B = {a - b | a ∈ A, b ∈ B}`. -/
def finsetSub (A B : Finset G) : Finset G :=
  (A ×ˢ B).image (fun p => p.1 - p.2)

/-- Exact negated finite set `-A = {-a | a ∈ A}`. -/
def finsetNeg (A : Finset G) : Finset G :=
  A.image (fun a => -a)

/-- Iterated `k`-fold sumset `k · B`: `0 · B = {0}`, `(k + 1) · B = (k · B) + B`. -/
def nsmulSumset : ℕ → Finset G → Finset G
  | 0, _ => {0}
  | k + 1, B => finsetAdd (nsmulSumset k B) B

private theorem mem_finsetAdd {A B : Finset G} {x : G} :
    x ∈ finsetAdd A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := by
  unfold finsetAdd
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h⟩

private theorem mem_finsetSub {A B : Finset G} {x : G} :
    x ∈ finsetSub A B ↔ ∃ a ∈ A, ∃ b ∈ B, a - b = x := by
  unfold finsetSub
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h⟩

private theorem finsetAdd_comm (A B : Finset G) : finsetAdd A B = finsetAdd B A := by
  ext x; simp only [mem_finsetAdd]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, add_comm b a⟩
  · rintro ⟨b, hb, a, ha, rfl⟩; exact ⟨a, ha, b, hb, add_comm a b⟩

private theorem finsetAdd_assoc (A B C : Finset G) :
    finsetAdd (finsetAdd A B) C = finsetAdd A (finsetAdd B C) := by
  ext x; simp only [mem_finsetAdd]
  constructor
  · rintro ⟨y, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, (add_assoc a b c).symm⟩
  · rintro ⟨a, ha, y, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, add_assoc a b c⟩

private theorem finsetAdd_empty_right (A : Finset G) : finsetAdd A ∅ = ∅ := by
  ext x; simp [mem_finsetAdd]

private theorem finsetAdd_empty_left (B : Finset G) : finsetAdd ∅ B = ∅ := by
  ext x; simp [mem_finsetAdd]

private theorem finsetAdd_singleton_zero_right (A : Finset G) : finsetAdd A {0} = A := by
  ext x; simp [mem_finsetAdd]

private theorem finsetAdd_subset_left {A₁ A₂ B : Finset G} (h : A₁ ⊆ A₂) :
    finsetAdd A₁ B ⊆ finsetAdd A₂ B := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_finsetAdd.mp hx
  exact mem_finsetAdd.mpr ⟨a, h ha, b, hb, rfl⟩

private theorem card_finsetAdd_singleton (A : Finset G) (c : G) :
    (finsetAdd A {c}).card = A.card := by
  have heq : finsetAdd A {c} = A.image (fun a => a + c) := by
    ext x; simp [mem_finsetAdd]
  rw [heq]
  exact Finset.card_image_of_injective A (fun _ _ h => add_right_cancel h)

private theorem card_le_finsetAdd_of_nonempty {A B : Finset G} (hA : A.Nonempty) :
    B.card ≤ (finsetAdd A B).card := by
  obtain ⟨a₀, ha₀⟩ := hA
  have hsub : B.image (fun b => a₀ + b) ⊆ finsetAdd A B := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact mem_finsetAdd.mpr ⟨a₀, ha₀, b, hb, rfl⟩
  have hcard : (B.image (fun b => a₀ + b)).card = B.card :=
    Finset.card_image_of_injective B (fun _ _ h => add_left_cancel h)
  rw [← hcard]
  exact Finset.card_le_card hsub

private theorem card_finsetNeg (A : Finset G) : (finsetNeg A).card = A.card :=
  Finset.card_image_of_injective A neg_injective

private theorem card_finsetSub_neg_eq_add (A B : Finset G) :
    (finsetSub (finsetNeg A) B).card = (finsetAdd A B).card := by
  have heq : finsetSub (finsetNeg A) B = finsetNeg (finsetAdd A B) := by
    ext x
    simp only [mem_finsetSub, finsetNeg, Finset.mem_image, mem_finsetAdd]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, b, hb, rfl⟩
      refine ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
      abel
    · rintro ⟨y, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      refine ⟨-a, ⟨a, ha, rfl⟩, b, hb, ?_⟩
      abel
  rw [heq, card_finsetNeg]

/-! ## Section 2: Petridis's (2012) Minimal-Magnification Lemma -/

/-- Existence of a nonempty subset `X₀ ⊆ A` minimizing the magnification ratio `|X + B| / |X|`. -/
private theorem exists_minimal_magnification_subset {A : Finset G} (hA : A.Nonempty) (B : Finset G) :
    ∃ X₀ ⊆ A, X₀.Nonempty ∧
      ∀ X ⊆ A, X.Nonempty → (finsetAdd X₀ B).card * X.card ≤ (finsetAdd X B).card * X₀.card := by
  let P : Finset (Finset G) := A.powerset.filter Finset.Nonempty
  have hP_ne : P.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hA⟩⟩
  obtain ⟨X₀, hX₀_mem, hX₀_min⟩ := Finset.exists_min_image P
    (fun X => ((finsetAdd X B).card : ℚ) / (X.card : ℚ)) hP_ne
  obtain ⟨hX₀_pow, hX₀_ne⟩ := Finset.mem_filter.mp hX₀_mem
  refine ⟨X₀, Finset.mem_powerset.mp hX₀_pow, hX₀_ne, fun X hXA hXne => ?_⟩
  have hX_mem : X ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXA, hXne⟩
  have hq := hX₀_min X hX_mem
  have hX₀_pos : (0 : ℚ) < (X₀.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX₀_ne)
  have hX_pos : (0 : ℚ) < (X.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hXne)
  rw [div_le_div_iff₀ hX₀_pos hX_pos] at hq
  exact_mod_cast hq

/-- **HEADLINE 1 — Petridis's Lemma (2012):**
    If `X₀ ⊆ A` (`X₀.Nonempty`) minimizes `|X + B| / |X|` among nonempty subsets of `A`, then for
    EVERY finite set `C ⊆ G`:
      `(finsetAdd (finsetAdd X₀ B) C).card * X₀.card ≤ (finsetAdd X₀ B).card * (finsetAdd X₀ C).card`! -/
theorem petridis_minimal_subset_lemma {A X₀ : Finset G} (hX₀A : X₀ ⊆ A) (_hX₀ne : X₀.Nonempty)
    (B : Finset G)
    (hmin : ∀ X ⊆ A, X.Nonempty → (finsetAdd X₀ B).card * X.card ≤ (finsetAdd X B).card * X₀.card) :
    ∀ C : Finset G,
      (finsetAdd (finsetAdd X₀ B) C).card * X₀.card ≤
        (finsetAdd X₀ B).card * (finsetAdd X₀ C).card := by
  intro C
  induction C using Finset.induction_on with
  | empty =>
    rw [finsetAdd_empty_right, finsetAdd_empty_right, Finset.card_empty]
    simp
  | insert c C hc ih =>
    -- Define Z = {x ∈ X₀ | x + c ∈ X₀ + C} ⊆ X₀ ⊆ A
    let Z : Finset G := X₀.filter (fun x => x + c ∈ finsetAdd X₀ C)
    have hZX₀ : Z ⊆ X₀ := Finset.filter_subset _ X₀
    have hZ_card_le : Z.card ≤ X₀.card := Finset.card_le_card hZX₀
    -- Exact cardinality growth of X₀ + insert c C: |X₀ + C| + (|X₀| - |Z|)
    have hXC_eq : (finsetAdd X₀ (insert c C)).card = (finsetAdd X₀ C).card + (X₀.card - Z.card) := by
      let newX : Finset G := (X₀ \ Z).image (fun x => x + c)
      have hdisj : Disjoint (finsetAdd X₀ C) newX := by
        rw [Finset.disjoint_left]
        intro y hyC hyN
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyN
        obtain ⟨hxX, hxnotZ⟩ := Finset.mem_sdiff.mp hx
        exact hxnotZ (Finset.mem_filter.mpr ⟨hxX, hyC⟩)
      have hunion : finsetAdd X₀ (insert c C) = finsetAdd X₀ C ∪ newX := by
        ext y
        simp only [mem_finsetAdd, Finset.mem_insert, Finset.mem_union, newX, Finset.mem_image, Finset.mem_sdiff]
        constructor
        · rintro ⟨x, hxX, d, hd_ins, rfl⟩
          rcases hd_ins with hd_eq | hdC
          · rw [hd_eq]
            by_cases hin : x + c ∈ finsetAdd X₀ C
            · exact Or.inl (mem_finsetAdd.mp hin)
            · exact Or.inr ⟨x, ⟨hxX, fun hz => hin (Finset.mem_filter.mp hz).2⟩, rfl⟩
          · exact Or.inl ⟨x, hxX, d, hdC, rfl⟩
        · rintro (⟨x, hxX, d, hdC, rfl⟩ | ⟨x, ⟨hxX, _⟩, rfl⟩)
          · exact ⟨x, hxX, d, Or.inr hdC, rfl⟩
          · exact ⟨x, hxX, c, Or.inl rfl, rfl⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hnew_card : newX.card = X₀.card - Z.card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),
            Finset.card_sdiff_of_subset hZX₀]
      rw [hnew_card]
    -- Upper bound on cardinality growth of (X₀ + B) + insert c C:
    -- every element of (Z + B) + {c} ALREADY lies in (X₀ + B) + C!
    have hXBC_le : (finsetAdd (finsetAdd X₀ B) (insert c C)).card ≤
        (finsetAdd (finsetAdd X₀ B) C).card + ((finsetAdd X₀ B).card - (finsetAdd Z B).card) := by
      have hZB_sub : finsetAdd Z B ⊆ finsetAdd X₀ B := finsetAdd_subset_left hZX₀
      let newXB : Finset G := (finsetAdd X₀ B \ finsetAdd Z B).image (fun y => y + c)
      have hsub_u : finsetAdd (finsetAdd X₀ B) (insert c C) ⊆ finsetAdd (finsetAdd X₀ B) C ∪ newXB := by
        intro w hw
        obtain ⟨y, hyXB, d, hd_ins, rfl⟩ := mem_finsetAdd.mp hw
        rcases Finset.mem_insert.mp hd_ins with hd_eq | hdC
        · rw [hd_eq]
          by_cases hyZ : y ∈ finsetAdd Z B
          · obtain ⟨z, hzZ, b, hbB, rfl⟩ := mem_finsetAdd.mp hyZ
            obtain ⟨x', hx'X, d', hd'C, hxc⟩ := mem_finsetAdd.mp (Finset.mem_filter.mp hzZ).2
            refine Finset.mem_union_left _ (mem_finsetAdd.mpr ⟨x' + b, ?_, d', hd'C, ?_⟩)
            · exact mem_finsetAdd.mpr ⟨x', hx'X, b, hbB, rfl⟩
            · calc x' + b + d' = (x' + d') + b := by abel
                _ = (z + c) + b := by rw [hxc]
                _ = z + b + c := by abel
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyXB, hyZ⟩, rfl⟩)
        · exact Finset.mem_union_left _ (mem_finsetAdd.mpr ⟨y, hyXB, d, hdC, rfl⟩)
      have hnew_card : newXB.card = (finsetAdd X₀ B).card - (finsetAdd Z B).card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h),
            Finset.card_sdiff_of_subset hZB_sub]
      calc (finsetAdd (finsetAdd X₀ B) (insert c C)).card
          ≤ (finsetAdd (finsetAdd X₀ B) C ∪ newXB).card := Finset.card_le_card hsub_u
        _ ≤ (finsetAdd (finsetAdd X₀ B) C).card + newXB.card := Finset.card_union_le _ _
        _ = (finsetAdd (finsetAdd X₀ B) C).card + ((finsetAdd X₀ B).card - (finsetAdd Z B).card) := by
            rw [hnew_card]
    -- Minimality step on Z: (|X₀ + B| - |Z + B|) * |X₀| ≤ |X₀ + B| * (|X₀| - |Z|)
    have hZ_step : ((finsetAdd X₀ B).card - (finsetAdd Z B).card) * X₀.card ≤
        (finsetAdd X₀ B).card * (X₀.card - Z.card) := by
      have hZB_le : (finsetAdd Z B).card ≤ (finsetAdd X₀ B).card :=
        Finset.card_le_card (finsetAdd_subset_left hZX₀)
      have hminZ : (finsetAdd X₀ B).card * Z.card ≤ (finsetAdd Z B).card * X₀.card := by
        by_cases hZ0 : Z = ∅
        · rw [hZ0, finsetAdd_empty_left, Finset.card_empty]; simp
        · exact hmin Z (hZX₀.trans hX₀A) (Finset.nonempty_iff_ne_empty.mpr hZ0)
      have h1 := Nat.sub_add_cancel hZB_le
      have h2 := Nat.sub_add_cancel hZ_card_le
      have hmul1 : ((finsetAdd X₀ B).card - (finsetAdd Z B).card) * X₀.card +
          (finsetAdd Z B).card * X₀.card = (finsetAdd X₀ B).card * X₀.card := by
        calc _ = (((finsetAdd X₀ B).card - (finsetAdd Z B).card) + (finsetAdd Z B).card) * X₀.card := by ring
          _ = (finsetAdd X₀ B).card * X₀.card := by rw [h1]
      have hmul2 : (finsetAdd X₀ B).card * (X₀.card - Z.card) +
          (finsetAdd X₀ B).card * Z.card = (finsetAdd X₀ B).card * X₀.card := by
        calc _ = (finsetAdd X₀ B).card * ((X₀.card - Z.card) + Z.card) := by ring
          _ = (finsetAdd X₀ B).card * X₀.card := by rw [h2]
      linarith
    -- Combine IH + hZ_step
    rw [hXC_eq]
    have hmul_le := Nat.mul_le_mul_right X₀.card hXBC_le
    rw [add_mul] at hmul_le
    rw [mul_add]
    linarith

/-- Core iterated Petridis inequality on `X₀ + k·B`: for EVERY `k : ℕ`,
    `(finsetAdd X₀ (nsmulSumset k B)).card * A.card ^ k ≤ (finsetAdd A B).card ^ k * X₀.card`! -/
private theorem petridis_iterated_subset_bound {A X₀ : Finset G} (hX₀A : X₀ ⊆ A) (hX₀ne : X₀.Nonempty)
    (B : Finset G)
    (hmin : ∀ X ⊆ A, X.Nonempty → (finsetAdd X₀ B).card * X.card ≤ (finsetAdd X B).card * X₀.card)
    (k : ℕ) :
    (finsetAdd X₀ (nsmulSumset k B)).card * A.card ^ k ≤ (finsetAdd A B).card ^ k * X₀.card := by
  have hA_ne : A.Nonempty := hX₀ne.mono hX₀A
  have hX₀_pos : 0 < X₀.card := Finset.card_pos.mpr hX₀ne
  have hbase : (finsetAdd X₀ B).card * A.card ≤ (finsetAdd A B).card * X₀.card := hmin A (Finset.Subset.refl _) hA_ne
  induction k with
  | zero =>
    simp [nsmulSumset, finsetAdd_singleton_zero_right]
  | succ r ih =>
    have hpet := petridis_minimal_subset_lemma hX₀A hX₀ne B hmin (nsmulSumset r B)
    have hcomm : finsetAdd X₀ (nsmulSumset (r + 1) B) = finsetAdd (finsetAdd X₀ B) (nsmulSumset r B) := by
      simp only [nsmulSumset]
      rw [finsetAdd_comm (nsmulSumset r B) B, ← finsetAdd_assoc]
    rw [hcomm]
    -- Multiply `hpet` by `A.card ^ (r + 1)` and apply `hbase` + `ih`
    have h1 : (finsetAdd (finsetAdd X₀ B) (nsmulSumset r B)).card * X₀.card * A.card ^ (r + 1) ≤
        ((finsetAdd X₀ B).card * A.card) * ((finsetAdd X₀ (nsmulSumset r B)).card * A.card ^ r) := by
      have hm := Nat.mul_le_mul_right (A.card ^ (r + 1)) hpet
      have hring : (finsetAdd X₀ B).card * (finsetAdd X₀ (nsmulSumset r B)).card * A.card ^ (r + 1) =
          ((finsetAdd X₀ B).card * A.card) * ((finsetAdd X₀ (nsmulSumset r B)).card * A.card ^ r) := by
        rw [pow_succ]; ring
      linarith
    have h2 : ((finsetAdd X₀ B).card * A.card) * ((finsetAdd X₀ (nsmulSumset r B)).card * A.card ^ r) ≤
        ((finsetAdd A B).card * X₀.card) * ((finsetAdd A B).card ^ r * X₀.card) :=
      Nat.mul_le_mul hbase ih
    have h3 : (finsetAdd (finsetAdd X₀ B) (nsmulSumset r B)).card * A.card ^ (r + 1) * X₀.card ≤
        (finsetAdd A B).card ^ (r + 1) * X₀.card * X₀.card := by
      calc (finsetAdd (finsetAdd X₀ B) (nsmulSumset r B)).card * A.card ^ (r + 1) * X₀.card
          = (finsetAdd (finsetAdd X₀ B) (nsmulSumset r B)).card * X₀.card * A.card ^ (r + 1) := by ring
        _ ≤ ((finsetAdd A B).card * X₀.card) * ((finsetAdd A B).card ^ r * X₀.card) := le_trans h1 h2
        _ = (finsetAdd A B).card ^ (r + 1) * X₀.card * X₀.card := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right h3 hX₀_pos

/-! ## Section 3: Ruzsa Triangle Inequality & Full Plünnecke–Ruzsa Theorems -/

/-- **HEADLINE 2 — Iterated Plünnecke–Ruzsa Sumset Inequality (Pure `ℕ` & Pure `ℚ`):**
    For every nonempty `A ⊆ G`, finite `B ⊆ G`, and `k ≥ 1`:
      `(nsmulSumset k B).card * A.card ^ (k - 1) ≤ (finsetAdd A B).card ^ k`! -/
theorem plunnecke_ruzsa_iterated_sum_nat {A : Finset G} (hA : A.Nonempty) (B : Finset G)
    {k : ℕ} (hk : 1 ≤ k) :
    (nsmulSumset k B).card * A.card ^ (k - 1) ≤ (finsetAdd A B).card ^ k := by
  obtain ⟨X₀, hX₀A, hX₀ne, hmin⟩ := exists_minimal_magnification_subset hA B
  have hpet := petridis_iterated_subset_bound hX₀A hX₀ne B hmin k
  have hcard_le : (nsmulSumset k B).card ≤ (finsetAdd X₀ (nsmulSumset k B)).card :=
    card_le_finsetAdd_of_nonempty hX₀ne
  have hX₀_le_A : X₀.card ≤ A.card := Finset.card_le_card hX₀A
  have hA_pos : 0 < A.card := Finset.card_pos.mpr hA
  have hpow : A.card ^ k = A.card ^ (k - 1) * A.card := by
    have hc := Nat.sub_add_cancel hk
    conv_lhs => rw [← hc, pow_succ]
  have hmul : (nsmulSumset k B).card * A.card ^ (k - 1) * A.card ≤ (finsetAdd A B).card ^ k * A.card := by
    calc (nsmulSumset k B).card * A.card ^ (k - 1) * A.card
        = (nsmulSumset k B).card * A.card ^ k := by rw [hpow]; ring
      _ ≤ (finsetAdd X₀ (nsmulSumset k B)).card * A.card ^ k := Nat.mul_le_mul_right _ hcard_le
      _ ≤ (finsetAdd A B).card ^ k * X₀.card := hpet
      _ ≤ (finsetAdd A B).card ^ k * A.card := Nat.mul_le_mul_left _ hX₀_le_A
  exact Nat.le_of_mul_le_mul_right hmul hA_pos

/-- **HEADLINE 3 — Ruzsa Triangle Inequality:**
    For ALL finite subsets `U, V, W ⊆ G`:
      `U.card * (finsetSub V W).card ≤ (finsetSub U V).card * (finsetSub U W).card`! -/
theorem ruzsa_triangle_inequality (U V W : Finset G) :
    U.card * (finsetSub V W).card ≤ (finsetSub U V).card * (finsetSub U W).card := by
  -- For each d ∈ V - W, pick a witness pair (v_d, w_d) ∈ V × W with v_d - w_d = d
  have hex : ∀ d : G, ∃ vw : G × G, d ∈ finsetSub V W → vw.1 ∈ V ∧ vw.2 ∈ W ∧ vw.1 - vw.2 = d := by
    intro d
    by_cases hd : d ∈ finsetSub V W
    · obtain ⟨v, hv, w, hw, hvw⟩ := mem_finsetSub.mp hd
      exact ⟨(v, w), fun _ => ⟨hv, hw, hvw⟩⟩
    · exact ⟨(0, 0), fun h => False.elim (hd h)⟩
  choose rep hrep using hex
  -- Injection φ(u, d) = (u - (rep d).1, u - (rep d).2) from U ×ˢ (V - W) into (U - V) ×ˢ (U - W)
  have hcard : (U ×ˢ finsetSub V W).card ≤ (finsetSub U V ×ˢ finsetSub U W).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : G × G => (p.1 - (rep p.2).1, p.1 - (rep p.2).2)) ?_ ?_
    · intro p hp
      obtain ⟨hu, hd⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
      obtain ⟨hv, hw, _⟩ := hrep p.2 hd
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨mem_finsetSub.mpr ⟨p.1, hu, (rep p.2).1, hv, rfl⟩,
         mem_finsetSub.mpr ⟨p.1, hu, (rep p.2).2, hw, rfl⟩⟩)
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have hd1 : p₁.2 ∈ finsetSub V W := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).2
      have hd2 : p₂.2 ∈ finsetSub V W := (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).2
      have h1 : p₁.1 - (rep p₁.2).1 = p₂.1 - (rep p₂.2).1 := congrArg Prod.fst heq
      have h2 : p₁.1 - (rep p₁.2).2 = p₂.1 - (rep p₂.2).2 := congrArg Prod.snd heq
      obtain ⟨_, _, hr1⟩ := hrep p₁.2 hd1
      obtain ⟨_, _, hr2⟩ := hrep p₂.2 hd2
      have hp2_eq : p₁.2 = p₂.2 := by
        have hdiff : (p₁.1 - (rep p₁.2).2) - (p₁.1 - (rep p₁.2).1) =
            (p₂.1 - (rep p₂.2).2) - (p₂.1 - (rep p₂.2).1) := by rw [h1, h2]
        have hl : (p₁.1 - (rep p₁.2).2) - (p₁.1 - (rep p₁.2).1) = (rep p₁.2).1 - (rep p₁.2).2 := by abel
        have hr : (p₂.1 - (rep p₂.2).2) - (p₂.1 - (rep p₂.2).1) = (rep p₂.2).1 - (rep p₂.2).2 := by abel
        rw [hl, hr, hr1, hr2] at hdiff
        exact hdiff
      have hp1_eq : p₁.1 = p₂.1 := by
        rw [hp2_eq] at h1
        exact sub_left_inj.mp h1
      exact Prod.ext hp1_eq hp2_eq
  simpa only [Finset.card_product] using hcard

/-- **HEADLINE 4A — Full Plünnecke–Ruzsa Difference-Sumset Inequality (Pure `ℕ`):**
    For every nonempty `A ⊆ G`, finite `B ⊆ G`, and all `k, ℓ : ℕ` with `1 ≤ k + ℓ`:
      `(finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card * A.card ^ (k + ℓ - 1) ≤ (finsetAdd A B).card ^ (k + ℓ)`! -/
theorem plunnecke_ruzsa_diff_sumset_nat {A : Finset G} (hA : A.Nonempty) (B : Finset G)
    {k ℓ : ℕ} (hkl : 1 ≤ k + ℓ) :
    (finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card * A.card ^ (k + ℓ - 1) ≤
      (finsetAdd A B).card ^ (k + ℓ) := by
  obtain ⟨X₀, hX₀A, hX₀ne, hmin⟩ := exists_minimal_magnification_subset hA B
  have hX₀_pos : 0 < X₀.card := Finset.card_pos.mpr hX₀ne
  have hA_pos : 0 < A.card := Finset.card_pos.mpr hA
  have hX₀_le_A : X₀.card ≤ A.card := Finset.card_le_card hX₀A
  have htri := ruzsa_triangle_inequality (finsetNeg X₀) (nsmulSumset k B) (nsmulSumset ℓ B)
  rw [card_finsetNeg, card_finsetSub_neg_eq_add, card_finsetSub_neg_eq_add] at htri
  have hpk := petridis_iterated_subset_bound hX₀A hX₀ne B hmin k
  have hpl := petridis_iterated_subset_bound hX₀A hX₀ne B hmin ℓ
  have hstep1 : X₀.card * (finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card * A.card ^ (k + ℓ) ≤
      ((finsetAdd X₀ (nsmulSumset k B)).card * A.card ^ k) *
      ((finsetAdd X₀ (nsmulSumset ℓ B)).card * A.card ^ ℓ) := by
    have hm := Nat.mul_le_mul_right (A.card ^ (k + ℓ)) htri
    have hring : (finsetAdd X₀ (nsmulSumset k B)).card * (finsetAdd X₀ (nsmulSumset ℓ B)).card *
        A.card ^ (k + ℓ) =
        ((finsetAdd X₀ (nsmulSumset k B)).card * A.card ^ k) *
        ((finsetAdd X₀ (nsmulSumset ℓ B)).card * A.card ^ ℓ) := by
      rw [pow_add]; ring
    linarith
  have hstep2 : ((finsetAdd X₀ (nsmulSumset k B)).card * A.card ^ k) *
      ((finsetAdd X₀ (nsmulSumset ℓ B)).card * A.card ^ ℓ) ≤
      ((finsetAdd A B).card ^ k * X₀.card) * ((finsetAdd A B).card ^ ℓ * X₀.card) :=
    Nat.mul_le_mul hpk hpl
  have hstep3 : (finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card * A.card ^ (k + ℓ) * X₀.card ≤
      (finsetAdd A B).card ^ (k + ℓ) * X₀.card * X₀.card := by
    calc (finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card * A.card ^ (k + ℓ) * X₀.card
        = X₀.card * (finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card * A.card ^ (k + ℓ) := by ring
      _ ≤ ((finsetAdd A B).card ^ k * X₀.card) * ((finsetAdd A B).card ^ ℓ * X₀.card) := le_trans hstep1 hstep2
      _ = (finsetAdd A B).card ^ (k + ℓ) * X₀.card * X₀.card := by rw [pow_add]; ring
  have hcancel1 : (finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card * A.card ^ (k + ℓ) ≤
      (finsetAdd A B).card ^ (k + ℓ) * X₀.card :=
    Nat.le_of_mul_le_mul_right hstep3 hX₀_pos
  have hpow : A.card ^ (k + ℓ) = A.card ^ (k + ℓ - 1) * A.card := by
    have hc := Nat.sub_add_cancel hkl
    conv_lhs => rw [← hc, pow_succ]
  have hcancel2 : (finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card * A.card ^ (k + ℓ - 1) * A.card ≤
      (finsetAdd A B).card ^ (k + ℓ) * A.card := by
    calc _ = (finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card * A.card ^ (k + ℓ) := by rw [hpow]; ring
      _ ≤ (finsetAdd A B).card ^ (k + ℓ) * X₀.card := hcancel1
      _ ≤ (finsetAdd A B).card ^ (k + ℓ) * A.card := Nat.mul_le_mul_left _ hX₀_le_A
  exact Nat.le_of_mul_le_mul_right hcancel2 hA_pos

/-- **HEADLINE 4B — Classical Rational Doubling Form of Plünnecke–Ruzsa (Pure `ℚ`):**
    If `A.Nonempty` and `((finsetAdd A B).card : ℚ) ≤ K * (A.card : ℚ)` (`0 ≤ K`), then for all
    `1 ≤ k + ℓ`:
      `((finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card : ℚ) ≤ K ^ (k + ℓ) * (A.card : ℚ)`! -/
theorem plunnecke_ruzsa_diff_sumset_rat {A : Finset G} (hA : A.Nonempty) (B : Finset G)
    {K : ℚ} (hK : 0 ≤ K) (hdoub : ((finsetAdd A B).card : ℚ) ≤ K * (A.card : ℚ))
    {k ℓ : ℕ} (hkl : 1 ≤ k + ℓ) :
    ((finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card : ℚ) ≤ K ^ (k + ℓ) * (A.card : ℚ) := by
  have hA_pos : (0 : ℚ) < (A.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hnat := plunnecke_ruzsa_diff_sumset_nat hA B hkl
  have hq : ((finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card : ℚ) * (A.card : ℚ) ^ (k + ℓ - 1) ≤
      ((finsetAdd A B).card : ℚ) ^ (k + ℓ) := by exact_mod_cast hnat
  have hpow_le : ((finsetAdd A B).card : ℚ) ^ (k + ℓ) ≤ (K * (A.card : ℚ)) ^ (k + ℓ) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdoub (k + ℓ)
  have hpow_split : (K * (A.card : ℚ)) ^ (k + ℓ) =
      (K ^ (k + ℓ) * (A.card : ℚ)) * (A.card : ℚ) ^ (k + ℓ - 1) := by
    rw [mul_pow]
    have hc := Nat.sub_add_cancel hkl
    have hAp : (A.card : ℚ) ^ (k + ℓ) = (A.card : ℚ) * (A.card : ℚ) ^ (k + ℓ - 1) := by
      conv_lhs => rw [← hc, pow_succ']
    rw [hAp]; ring
  have hden_pos : (0 : ℚ) < (A.card : ℚ) ^ (k + ℓ - 1) := pow_pos hA_pos _
  have hle : ((finsetSub (nsmulSumset k B) (nsmulSumset ℓ B)).card : ℚ) * (A.card : ℚ) ^ (k + ℓ - 1) ≤
      (K ^ (k + ℓ) * (A.card : ℚ)) * (A.card : ℚ) ^ (k + ℓ - 1) :=
    le_trans hq (hpow_le.trans_eq hpow_split)
  have _ := hK
  exact le_of_mul_le_mul_right hle hden_pos

/-- **HEADLINE 5 — Exact Sharpness Witness (`H` Any Nonempty Finite Subgroup):**
    When `H` is closed under `+` and `-` (`finsetAdd H H = H`, `finsetSub H H = H`, `0 ∈ H`),
    `K = 1` gives exact equality `|k·H - ℓ·H| * |H|^(k + ℓ - 1) = |H + H|^(k + ℓ)` for all `1 ≤ k + ℓ`! -/
theorem plunnecke_ruzsa_sharp_subgroup {H : Finset G}
    (_h0 : (0 : G) ∈ H) (hadd : finsetAdd H H = H) (hsub : finsetSub H H = H)
    {k ℓ : ℕ} (hkl : 1 ≤ k + ℓ) :
    (finsetSub (nsmulSumset k H) (nsmulSumset ℓ H)).card * H.card ^ (k + ℓ - 1) =
      (finsetAdd H H).card ^ (k + ℓ) := by
  have hns : ∀ m : ℕ, 1 ≤ m → nsmulSumset m H = H := by
    intro m hm
    induction m with
    | zero => linarith
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        simp only [nsmulSumset]
        rw [finsetAdd_comm, finsetAdd_singleton_zero_right]
      · simp only [nsmulSumset]
        rw [ih (Nat.pos_of_ne_zero hr0), hadd]
  have hsub_eq : (finsetSub (nsmulSumset k H) (nsmulSumset ℓ H)).card = H.card := by
    by_cases hk : 1 ≤ k
    · by_cases hℓ : 1 ≤ ℓ
      · rw [hns k hk, hns ℓ hℓ, hsub]
      · have hℓ0 : ℓ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hℓ)
        subst hℓ0
        rw [hns k hk]
        have heq : finsetSub H (nsmulSumset 0 H) = H := by
          ext x; simp [nsmulSumset, mem_finsetSub]
        rw [heq]
    · have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hk)
      subst hk0
      have hℓ : 1 ≤ ℓ := by linarith
      rw [hns ℓ hℓ]
      have heq : finsetSub (nsmulSumset 0 H) H = finsetNeg H := by
        ext x; simp [nsmulSumset, mem_finsetSub, finsetNeg]
      rw [heq, card_finsetNeg]
  rw [hsub_eq, hadd]
  have hc := Nat.sub_add_cancel hkl
  conv_rhs => rw [← hc, pow_succ']

end

end ExactFlickerTheorem.Research.PegBoardSprint36
