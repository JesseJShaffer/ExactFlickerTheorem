import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Peg Board Point #32 — Erdős Problem 23 (Balanced `C_5` Blow-Up Tightness for `n = 5`)

Unconditional pure-discrete Lean 4.36 proof of `Erdos23.erdos_23.variants.n5_tight`
from `FormalConjectures/ErdosProblems/23.lean`:

  `theorem erdos_23.variants.n5_tight :`
  `    ∃ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)),`
  `        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card`

Proof (balanced `C_5` blow-up + multilinear extremalization over `[-5, 5]^5`):
1. Partition `Fin 25` into 5 parts of size 5 via `part25 v = v.val / 5` and connect parts `i` and
   `next5 i` completely. Because `next5` has no fixed points, no 2-cycles, and no 3-cycles, the
   resulting graph `G` is triangle-free (`G.CliqueFree 3`).
2. Given any bipartite subgraph `H ≤ G`, pick a proper 2-coloring `col : H.Coloring (Fin 2)`.
   Let `a_i` be the number of color-0 vertices in part `i` and `b_i = 5 - a_i` the color-1 count.
   The monochromatic `G`-edges between part `i` and part `next5 i` form 5 pairwise disjoint
   subsets of `G.edgeFinset \ H.edgeFinset` of total cardinality `∑ i, (a_i * a_{i+1} + b_i * b_{i+1})`.
3. Setting `x_i = 2 * a_i - 5 ∈ [-5, 5]`, we have
   `2 * (a_i * a_j + (5 - a_i) * (5 - a_j)) = 25 + x_i * x_j`.
   Since the cyclic sum `∑ x_i * x_{i+1}` is multilinear, pushing each variable sequentially to
   `±5` cannot increase it; on `{±5}^5`, the product of all five edge-products is a square `≥ 0`
   so they cannot all equal `-25`, forcing `∑ x_i * x_{i+1} ≥ 25 - 4 * 25 = -75`.
   Hence `2 * deleted ≥ 125 - 75 = 50`, i.e., `25 ≤ deleted`.
-/

open SimpleGraph BigOperators

namespace Erdos23

section BlowupHelpers

/-- Cyclic successor on `Fin 5`. -/
private def next5 (i : Fin 5) : Fin 5 :=
  match i with
  | ⟨0, _⟩ => ⟨1, Nat.succ_lt_succ (Nat.succ_pos 3)⟩
  | ⟨1, _⟩ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 2))⟩
  | ⟨2, _⟩ => ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1)))⟩
  | ⟨3, _⟩ => ⟨4, Nat.lt_succ_self 4⟩
  | ⟨4, _⟩ => ⟨0, Nat.succ_pos 4⟩

private lemma fin5_cases (P : Fin 5 → Prop)
    (h0 : P ⟨0, Nat.succ_pos 4⟩)
    (h1 : P ⟨1, Nat.succ_lt_succ (Nat.succ_pos 3)⟩)
    (h2 : P ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 2))⟩)
    (h3 : P ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1)))⟩)
    (h4 : P ⟨4, Nat.lt_succ_self 4⟩) : ∀ i : Fin 5, P i := by
  rintro ⟨k, hk⟩
  rcases k with _ | _ | _ | _ | _ | k
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 5 k))

private lemma next5_ne (i : Fin 5) : next5 i ≠ i := by
  refine fin5_cases (fun x ↦ next5 x ≠ x) ?_ ?_ ?_ ?_ ?_ i
  · intro h; exact Nat.noConfusion (congrArg Fin.val h)
  · intro h; exact Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
  · intro h; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (congrArg Fin.val h)))
  · intro h; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (congrArg Fin.val h))))
  · intro h; exact Nat.noConfusion (congrArg Fin.val h)

private lemma next5_next5_ne (i : Fin 5) : next5 (next5 i) ≠ i := by
  refine fin5_cases (fun x ↦ next5 (next5 x) ≠ x) ?_ ?_ ?_ ?_ ?_ i
  · intro h; exact Nat.noConfusion (congrArg Fin.val h)
  · intro h; exact Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
  · intro h; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (congrArg Fin.val h)))
  · intro h; exact Nat.noConfusion (congrArg Fin.val h)
  · intro h; exact Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))

private lemma next5_three_ne (i : Fin 5) : next5 (next5 (next5 i)) ≠ i := by
  refine fin5_cases (fun x ↦ next5 (next5 (next5 x)) ≠ x) ?_ ?_ ?_ ?_ ?_ i
  · intro h; exact Nat.noConfusion (congrArg Fin.val h)
  · intro h; exact Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
  · intro h; exact Nat.noConfusion (congrArg Fin.val h)
  · intro h; exact Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
  · intro h; exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (congrArg Fin.val h)))

private lemma next5_inj : Function.Injective next5 := by
  intro i j hij
  have hfive : ∀ x : Fin 5, next5 (next5 (next5 (next5 (next5 x)))) = x :=
    fin5_cases _ rfl rfl rfl rfl rfl
  have h4 := congrArg (fun x ↦ next5 (next5 (next5 (next5 x)))) hij
  simpa only [hfive] using h4

private lemma c5_no_triangle {a b c : Fin 5}
    (hab : next5 a = b ∨ next5 b = a)
    (hbc : next5 b = c ∨ next5 c = b)
    (hac : next5 a = c ∨ next5 c = a) : False := by
  rcases hab with rfl | rfl
  · rcases hbc with rfl | hcb
    · rcases hac with h1 | h2
      · exact next5_ne a (next5_inj h1).symm
      · exact next5_three_ne a h2
    · have hac_eq : a = c := next5_inj hcb.symm
      subst hac_eq
      rcases hac with h1 | h2
      · exact next5_ne a h1
      · exact next5_ne a h2
  · rcases hbc with rfl | hcb
    · rcases hac with h1 | h2
      · exact next5_ne b (next5_inj h1)
      · exact next5_ne (next5 b) h2
    · rcases hac with h1 | h2
      · exact next5_three_ne c (by rwa [hcb])
      · exact next5_ne b (hcb.symm.trans h2).symm

/-- Part index `v / 5 ∈ Fin 5` of a vertex `v : Fin 25`. -/
private def part25 (v : Fin 25) : Fin 5 :=
  ⟨v.val / 5, Nat.div_lt_of_lt_mul v.isLt⟩

/-- Balanced blow-up of `C_5` on `Fin 25` with five parts of size 5. -/
private def blowup25 : SimpleGraph (Fin 25) where
  Adj u v := next5 (part25 u) = part25 v ∨ next5 (part25 v) = part25 u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h <;> exact next5_ne (part25 u) h⟩

private lemma blowup25_cliqueFree_three : blowup25.CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have hcl := ht.isClique
  have hab : blowup25.Adj u v := hcl (by simp) (by simp) huv
  have hbc : blowup25.Adj v w := hcl (by simp) (by simp) hvw
  have hac : blowup25.Adj u w := hcl (by simp) (by simp) huw
  exact c5_no_triangle hab hbc hac

private def partFinset (i : Fin 5) : Finset (Fin 25) :=
  Finset.univ.filter (fun v : Fin 25 ↦ part25 v = i)

private lemma card_partFinset (i : Fin 5) : (partFinset i).card = 5 := by
  have hbij : (partFinset i).card = (Finset.univ : Finset (Fin 5)).card := by
    refine Finset.card_bij (fun v _ ↦ ⟨v.val % 5, Nat.mod_lt v.val (Nat.succ_pos 4)⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u hu v hv hmod
      have hpu : u.val / 5 = i.val := congrArg Fin.val (Finset.mem_filter.mp hu).2
      have hpv : v.val / 5 = i.val := congrArg Fin.val (Finset.mem_filter.mp hv).2
      have hmv : u.val % 5 = v.val % 5 := congrArg Fin.val hmod
      apply Fin.ext
      rw [← Nat.div_add_mod u.val 5, ← Nat.div_add_mod v.val 5, hpu, hpv, hmv]
    · intro k _
      have hlt : 5 * i.val + k.val < 25 := by
        have hi : i.val + 1 ≤ 5 := i.isLt
        have h1 : 5 * i.val + k.val < 5 * i.val + 5 := Nat.add_lt_add_left k.isLt (5 * i.val)
        have h2 : 5 * i.val + 5 = 5 * (i.val + 1) := (Nat.mul_succ 5 i.val).symm
        have h3 : 5 * (i.val + 1) ≤ 5 * 5 := Nat.mul_le_mul_left 5 hi
        exact lt_of_lt_of_le (h2 ▸ h1) h3
      refine ⟨⟨5 * i.val + k.val, hlt⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
        change (5 * i.val + k.val) / 5 = i.val
        rw [Nat.mul_add_div (Nat.succ_pos 4), Nat.div_eq_of_lt k.isLt, Nat.add_zero]
      · refine Fin.ext ?_
        change (5 * i.val + k.val) % 5 = k.val
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma linear_min_at_pm5 (c x : ℤ) (hx1 : -5 ≤ x) (hx2 : x ≤ 5) :
    ∃ y : ℤ, (y = 5 ∨ y = -5) ∧ c * y ≤ c * x := by
  rcases le_or_gt 0 c with hc | hc
  · exact ⟨-5, Or.inr rfl, Int.mul_le_mul_of_nonneg_left hx1 hc⟩
  · exact ⟨5, Or.inl rfl, Int.mul_le_mul_of_nonpos_left (le_of_lt hc) hx2⟩

private lemma five_sum_ge_m75 {p0 p1 p2 p3 p4 : ℤ}
    (h0 : -25 ≤ p0) (h1 : -25 ≤ p1) (h2 : -25 ≤ p2) (h3 : -25 ≤ p3) (h4 : -25 ≤ p4)
    (hone : p0 = 25 ∨ p1 = 25 ∨ p2 = 25 ∨ p3 = 25 ∨ p4 = 25) :
    -75 ≤ p0 + p1 + p2 + p3 + p4 := by
  have hadd5 : ∀ {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℤ},
      a0 ≤ b0 → a1 ≤ b1 → a2 ≤ b2 → a3 ≤ b3 → a4 ≤ b4 →
      a0 + a1 + a2 + a3 + a4 ≤ b0 + b1 + b2 + b3 + b4 :=
    fun s0 s1 s2 s3 s4 ↦ add_le_add (add_le_add (add_le_add (add_le_add s0 s1) s2) s3) s4
  rcases hone with rfl | rfl | rfl | rfl | rfl
  · exact le_trans (le_of_eq rfl) (hadd5 le_rfl h1 h2 h3 h4)
  · exact le_trans (le_of_eq rfl) (hadd5 h0 le_rfl h2 h3 h4)
  · exact le_trans (le_of_eq rfl) (hadd5 h0 h1 le_rfl h3 h4)
  · exact le_trans (le_of_eq rfl) (hadd5 h0 h1 h2 le_rfl h4)
  · exact le_trans (le_of_eq rfl) (hadd5 h0 h1 h2 h3 le_rfl)

private lemma five_cycle_pm5_ge {y0 y1 y2 y3 y4 : ℤ}
    (h0 : y0 = 5 ∨ y0 = -5) (h1 : y1 = 5 ∨ y1 = -5)
    (h2 : y2 = 5 ∨ y2 = -5) (h3 : y3 = 5 ∨ y3 = -5) (h4 : y4 = 5 ∨ y4 = -5) :
    -75 ≤ y0 * y1 + y1 * y2 + y2 * y3 + y3 * y4 + y4 * y0 := by
  have hprod_pm : ∀ a b : ℤ, (a = 5 ∨ a = -5) → (b = 5 ∨ b = -5) →
      a * b = 25 ∨ a * b = -25 := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hp0 := hprod_pm y0 y1 h0 h1
  have hp1 := hprod_pm y1 y2 h1 h2
  have hp2 := hprod_pm y2 y3 h2 h3
  have hp3 := hprod_pm y3 y4 h3 h4
  have hp4 := hprod_pm y4 y0 h4 h0
  have hge : ∀ p : ℤ, p = 25 ∨ p = -25 → -25 ≤ p := by
    intro p hp
    rcases hp with rfl | rfl
    · exact le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg 25)) (Int.natCast_nonneg 25)
    · exact le_rfl
  have hone : y0 * y1 = 25 ∨ y1 * y2 = 25 ∨ y2 * y3 = 25 ∨ y3 * y4 = 25 ∨ y4 * y0 = 25 := by
    rcases hp0 with e0 | e0
    · exact Or.inl e0
    · rcases hp1 with e1 | e1
      · exact Or.inr (Or.inl e1)
      · rcases hp2 with e2 | e2
        · exact Or.inr (Or.inr (Or.inl e2))
        · rcases hp3 with e3 | e3
          · exact Or.inr (Or.inr (Or.inr (Or.inl e3)))
          · rcases hp4 with e4 | e4
            · exact Or.inr (Or.inr (Or.inr (Or.inr e4)))
            · exfalso
              have hsq : (y0 * y1) * (y1 * y2) * (y2 * y3) * (y3 * y4) * (y4 * y0) =
                  (y0 * y1 * y2 * y3 * y4) * (y0 * y1 * y2 * y3 * y4) := by ac_rfl
              have hnonneg : 0 ≤ (y0 * y1 * y2 * y3 * y4) * (y0 * y1 * y2 * y3 * y4) :=
                mul_self_nonneg (y0 * y1 * y2 * y3 * y4)
              rw [← hsq, e0, e1, e2, e3, e4] at hnonneg
              exact not_lt_of_ge hnonneg (Int.negSucc_lt_zero _)
  exact five_sum_ge_m75 (hge _ hp0) (hge _ hp1) (hge _ hp2) (hge _ hp3) (hge _ hp4) hone

private lemma five_cycle_box_ge {x0 x1 x2 x3 x4 : ℤ}
    (h0 : -5 ≤ x0 ∧ x0 ≤ 5) (h1 : -5 ≤ x1 ∧ x1 ≤ 5)
    (h2 : -5 ≤ x2 ∧ x2 ≤ 5) (h3 : -5 ≤ x3 ∧ x3 ≤ 5) (h4 : -5 ≤ x4 ∧ x4 ≤ 5) :
    -75 ≤ x0 * x1 + x1 * x2 + x2 * x3 + x3 * x4 + x4 * x0 := by
  let S : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ := fun a b c d e ↦ a * b + b * c + c * d + d * e + e * a
  obtain ⟨y0, hy0, hle0⟩ := linear_min_at_pm5 (x1 + x4) x0 h0.1 h0.2
  obtain ⟨y1, hy1, hle1⟩ := linear_min_at_pm5 (y0 + x2) x1 h1.1 h1.2
  obtain ⟨y2, hy2, hle2⟩ := linear_min_at_pm5 (y1 + x3) x2 h2.1 h2.2
  obtain ⟨y3, hy3, hle3⟩ := linear_min_at_pm5 (y2 + x4) x3 h3.1 h3.2
  obtain ⟨y4, hy4, hle4⟩ := linear_min_at_pm5 (y3 + y0) x4 h4.1 h4.2
  have hs0 : S y0 x1 x2 x3 x4 ≤ S x0 x1 x2 x3 x4 := by
    have hL : S y0 x1 x2 x3 x4 = (x1 + x4) * y0 + (x1 * x2 + x2 * x3 + x3 * x4) := by
      dsimp only [S]
      rw [Int.add_mul, Int.mul_comm x1 y0, Int.mul_comm x4 y0]
      ac_rfl
    have hR : S x0 x1 x2 x3 x4 = (x1 + x4) * x0 + (x1 * x2 + x2 * x3 + x3 * x4) := by
      dsimp only [S]
      rw [Int.add_mul, Int.mul_comm x1 x0, Int.mul_comm x4 x0]
      ac_rfl
    rw [hL, hR]
    exact Int.add_le_add_right hle0 _
  have hs1 : S y0 y1 x2 x3 x4 ≤ S y0 x1 x2 x3 x4 := by
    have hL : S y0 y1 x2 x3 x4 = (y0 + x2) * y1 + (x2 * x3 + x3 * x4 + x4 * y0) := by
      dsimp only [S]
      rw [Int.add_mul, Int.mul_comm x2 y1]
      ac_rfl
    have hR : S y0 x1 x2 x3 x4 = (y0 + x2) * x1 + (x2 * x3 + x3 * x4 + x4 * y0) := by
      dsimp only [S]
      rw [Int.add_mul, Int.mul_comm x2 x1]
      ac_rfl
    rw [hL, hR]
    exact Int.add_le_add_right hle1 _
  have hs2 : S y0 y1 y2 x3 x4 ≤ S y0 y1 x2 x3 x4 := by
    have hL : S y0 y1 y2 x3 x4 = (y1 + x3) * y2 + (y0 * y1 + x3 * x4 + x4 * y0) := by
      dsimp only [S]
      rw [Int.add_mul, Int.mul_comm x3 y2]
      ac_rfl
    have hR : S y0 y1 x2 x3 x4 = (y1 + x3) * x2 + (y0 * y1 + x3 * x4 + x4 * y0) := by
      dsimp only [S]
      rw [Int.add_mul, Int.mul_comm x3 x2]
      ac_rfl
    rw [hL, hR]
    exact Int.add_le_add_right hle2 _
  have hs3 : S y0 y1 y2 y3 x4 ≤ S y0 y1 y2 x3 x4 := by
    have hL : S y0 y1 y2 y3 x4 = (y2 + x4) * y3 + (y0 * y1 + y1 * y2 + x4 * y0) := by
      dsimp only [S]
      rw [Int.add_mul, Int.mul_comm x4 y3]
      ac_rfl
    have hR : S y0 y1 y2 x3 x4 = (y2 + x4) * x3 + (y0 * y1 + y1 * y2 + x4 * y0) := by
      dsimp only [S]
      rw [Int.add_mul, Int.mul_comm x4 x3]
      ac_rfl
    rw [hL, hR]
    exact Int.add_le_add_right hle3 _
  have hs4 : S y0 y1 y2 y3 y4 ≤ S y0 y1 y2 y3 x4 := by
    have hL : S y0 y1 y2 y3 y4 = (y3 + y0) * y4 + (y0 * y1 + y1 * y2 + y2 * y3) := by
      dsimp only [S]
      rw [Int.add_mul, Int.mul_comm y0 y4]
      ac_rfl
    have hR : S y0 y1 y2 y3 x4 = (y3 + y0) * x4 + (y0 * y1 + y1 * y2 + y2 * y3) := by
      dsimp only [S]
      rw [Int.add_mul, Int.mul_comm y0 x4]
      ac_rfl
    rw [hL, hR]
    exact Int.add_le_add_right hle4 _
  exact le_trans (five_cycle_pm5_ge hy0 hy1 hy2 hy3 hy4)
    (le_trans hs4 (le_trans hs3 (le_trans hs2 (le_trans hs1 hs0))))

private lemma pair_quad_identity (a b : ℤ) :
    2 * (a * b + (5 - a) * (5 - b)) = 25 + (2 * a - 5) * (2 * b - 5) := by
  have h1 : (5 - a) * (5 - b) = 25 - 5 * b - 5 * a + a * b := by
    have h55 : (5 : ℤ) * 5 = 25 := rfl
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h55, Int.mul_comm a 5,
      Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    ac_rfl
  have h2 : (2 * a - 5) * (2 * b - 5) = 4 * (a * b) - 10 * a - 10 * b + 25 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h4 : (2 * a) * (2 * b) = 4 * (a * b) := by
      have : (2 : ℤ) * 2 = 4 := rfl
      rw [← this]; ac_rfl
    have h10a : (2 * a) * 5 = 10 * a := by
      have : (2 : ℤ) * 5 = 10 := rfl
      rw [← this]; ac_rfl
    have h10b : 5 * (2 * b) = 10 * b := by
      have : (5 : ℤ) * 2 = 10 := rfl
      rw [← this]; ac_rfl
    have h55 : (5 : ℤ) * 5 = 25 := rfl
    rw [h4, h10a, h10b, h55, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    ac_rfl
  rw [h1, h2]
  have hL : 2 * (a * b + (25 - 5 * b - 5 * a + a * b)) =
      4 * (a * b) + 50 + -(10 * b) + -(10 * a) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.mul_add, Int.mul_add, Int.mul_add,
      Int.mul_add, Int.mul_neg, Int.mul_neg]
    have h250 : (2 : ℤ) * 25 = 50 := rfl
    have h25 : (2 : ℤ) * 5 = 10 := rfl
    have h22 : 2 * (a * b) + 2 * (a * b) = 4 * (a * b) := by
      rw [← Int.add_mul]; rfl
    rw [h250, ← Int.mul_assoc 2 5 b, ← Int.mul_assoc 2 5 a, h25]
    rw [← h22]
    ac_rfl
  have hR : 25 + (4 * (a * b) - 10 * a - 10 * b + 25) =
      4 * (a * b) + 50 + -(10 * b) + -(10 * a) := by
    have h2525 : (25 : ℤ) + 25 = 50 := rfl
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ← h2525]
    ac_rfl
  rw [hL, hR]

end BlowupHelpers

section TargetTheorem

attribute [local instance low] Classical.propDecidable

/--
There exists a triangle-free graph on $25$ vertices such that at least $25$ edges must be
removed to make it bipartite.  The balanced blow-up of $C_5$ with five parts of size $5$
witnesses this.
-/
theorem erdos_23.variants.n5_tight :
    ∃ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)),
        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card := by
  refine ⟨blowup25, blowup25_cliqueFree_three, fun H _hHG hBip ↦ ?_⟩
  obtain ⟨col⟩ := hBip
  let A : Fin 5 → Finset (Fin 25) := fun i ↦ (partFinset i).filter (fun v ↦ col v = 0)
  let B : Fin 5 → Finset (Fin 25) := fun i ↦ (partFinset i).filter (fun v ↦ col v = 1)
  have hAB_sum : ∀ i : Fin 5, (A i).card + (B i).card = 5 := by
    intro i
    have hdisj : Disjoint (A i) (B i) := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      have h0 : col v = 0 := (Finset.mem_filter.mp hvA).2
      have h1 : col v = 1 := (Finset.mem_filter.mp hvB).2
      exact Fin.zero_ne_one (h0.symm.trans h1)
    have hunion : A i ∪ B i = partFinset i := by
      ext v
      simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        rcases col v with ⟨k, hk⟩
        rcases k with _ | _ | k
        · exact Or.inl ⟨hv, rfl⟩
        · exact Or.inr ⟨hv, rfl⟩
        · exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 2 k))
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_partFinset i]
  let M : Fin 5 → Finset (Fin 25 × Fin 25) :=
    fun i ↦ (A i ×ˢ A (next5 i)) ∪ (B i ×ˢ B (next5 i))
  have hM_card : ∀ i : Fin 5,
      (M i).card = (A i).card * (A (next5 i)).card + (B i).card * (B (next5 i)).card := by
    intro i
    have hdisj : Disjoint (A i ×ˢ A (next5 i)) (B i ×ˢ B (next5 i)) := by
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      have huA : u ∈ A i := (Finset.mem_product.mp h1).1
      have huB : u ∈ B i := (Finset.mem_product.mp h2).1
      have h0 : col u = 0 := (Finset.mem_filter.mp huA).2
      have h1' : col u = 1 := (Finset.mem_filter.mp huB).2
      exact Fin.zero_ne_one (h0.symm.trans h1')
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  have hM_parts : ∀ i : Fin 5, ∀ p ∈ M i,
      part25 p.1 = i ∧ part25 p.2 = next5 i ∧ col p.1 = col p.2 := by
    intro i p hp
    rcases Finset.mem_union.mp hp with hA | hB
    · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hA
      have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hp2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      exact ⟨hp1, hp2, hc1.trans hc2.symm⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hB
      have hp1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have hp2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      exact ⟨hp1, hp2, hc1.trans hc2.symm⟩
  let E : Fin 5 → Finset (Sym2 (Fin 25)) :=
    fun i ↦ (M i).image (fun p ↦ s(p.1, p.2))
  have hE_card : ∀ i : Fin 5, (E i).card = (M i).card := by
    intro i
    refine Finset.card_image_of_injOn fun p hp q hq heq ↦ ?_
    obtain ⟨hp1, _, _⟩ := hM_parts i p hp
    obtain ⟨_, hq2, _⟩ := hM_parts i q hq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (hp1.symm.trans ((congrArg part25 h1).trans hq2)).symm (next5_ne i)
  have hE_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin 5)) E := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hei
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hej
    obtain ⟨hp1, hp2, _⟩ := hM_parts i p hp
    obtain ⟨hq1, hq2, _⟩ := hM_parts j q hq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hij (hp1.symm.trans ((congrArg part25 h1).symm.trans hq1))
    · have hi : next5 j = i := hq2.symm.trans ((congrArg part25 h2).trans hp1)
      have hj : next5 i = j := hp2.symm.trans ((congrArg part25 h1).symm.trans hq1)
      exact next5_next5_ne j (by rw [hi, hj])
  have hsub : Finset.univ.biUnion E ⊆ blowup25.edgeFinset \ H.edgeFinset := by
    intro e he
    obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hei
    obtain ⟨hp1, hp2, hcol⟩ := hM_parts i p hp
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      exact Or.inl (hp1.symm ▸ hp2.symm)
    · rw [SimpleGraph.mem_edgeFinset]
      intro hadj
      exact col.valid hadj hcol
  have hcard_le : ∑ i : Fin 5, (M i).card ≤ (blowup25.edgeFinset \ H.edgeFinset).card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hE_disj (Set.mem_univ i) (Set.mem_univ j) hij)] at h1
    simpa only [hE_card] using h1
  let i0 : Fin 5 := ⟨0, Nat.succ_pos 4⟩
  let i1 : Fin 5 := ⟨1, Nat.succ_lt_succ (Nat.succ_pos 3)⟩
  let i2 : Fin 5 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 2))⟩
  let i3 : Fin 5 := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1)))⟩
  let i4 : Fin 5 := ⟨4, Nat.lt_succ_self 4⟩
  have hsum_expand : ∑ i : Fin 5, (M i).card =
      (M i0).card + (M i1).card + (M i2).card + (M i3).card + (M i4).card := by
    have huniv : (Finset.univ : Finset (Fin 5)) = {i0, i1, i2, i3, i4} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      refine fin5_cases (fun y ↦ y = i0 ∨ y = i1 ∨ y = i2 ∨ y = i3 ∨ y = i4)
        (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) x
    rw [huniv]
    have h01 : i0 ≠ i1 := fun h ↦ Nat.noConfusion (congrArg Fin.val h)
    have h02 : i0 ≠ i2 := fun h ↦ Nat.noConfusion (congrArg Fin.val h)
    have h03 : i0 ≠ i3 := fun h ↦ Nat.noConfusion (congrArg Fin.val h)
    have h04 : i0 ≠ i4 := fun h ↦ Nat.noConfusion (congrArg Fin.val h)
    have h12 : i1 ≠ i2 := fun h ↦ Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
    have h13 : i1 ≠ i3 := fun h ↦ Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
    have h14 : i1 ≠ i4 := fun h ↦ Nat.noConfusion (Nat.succ.inj (congrArg Fin.val h))
    have h23 : i2 ≠ i3 := fun h ↦ Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (congrArg Fin.val h)))
    have h24 : i2 ≠ i4 := fun h ↦ Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (congrArg Fin.val h)))
    have h34 : i3 ≠ i4 := fun h ↦
      Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (congrArg Fin.val h))))
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, or_self, not_false_eq_true]
    ac_rfl
  let a : Fin 5 → ℤ := fun i ↦ ((A i).card : ℤ)
  have hb_eq : ∀ i : Fin 5, ((B i).card : ℤ) = 5 - a i := by
    intro i
    have hnat : a i + ((B i).card : ℤ) = 5 := by
      dsimp only [a]
      rw [← Nat.cast_add, hAB_sum i]
      rfl
    exact eq_sub_of_add_eq' hnat
  have ha_bounds : ∀ i : Fin 5, -5 ≤ 2 * a i - 5 ∧ 2 * a i - 5 ≤ 5 := by
    intro i
    have hle5 : (A i).card ≤ 5 := Nat.le.intro (hAB_sum i)
    have hle5z : a i ≤ 5 := Int.ofNat_le.mpr hle5
    have h0z : 0 ≤ a i := Int.natCast_nonneg (A i).card
    constructor
    · have h2a : 0 ≤ 2 * a i := Int.mul_nonneg (Int.natCast_nonneg 2) h0z
      have hsub := Int.sub_le_sub_right h2a 5
      simpa only [Int.zero_sub] using hsub
    · have h2a : 2 * a i ≤ 2 * 5 := Int.mul_le_mul_of_nonneg_left hle5z (Int.natCast_nonneg 2)
      have hsub := Int.sub_le_sub_right h2a 5
      exact hsub
  have hM_int : ∀ i : Fin 5,
      2 * ((M i).card : ℤ) = 25 + (2 * a i - 5) * (2 * a (next5 i) - 5) := by
    intro i
    have hm : ((M i).card : ℤ) = a i * a (next5 i) + ((B i).card : ℤ) * ((B (next5 i)).card : ℤ) := by
      dsimp only [a]
      rw [hM_card i, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    rw [hm, hb_eq i, hb_eq (next5 i)]
    exact pair_quad_identity (a i) (a (next5 i))
  have hquad := five_cycle_box_ge (ha_bounds i0) (ha_bounds i1) (ha_bounds i2)
    (ha_bounds i3) (ha_bounds i4)
  have htwo_sum : (50 : ℤ) ≤ 2 * ((∑ i : Fin 5, (M i).card : ℕ) : ℤ) := by
    rw [hsum_expand]
    push_cast
    have hm0 : 2 * ((M i0).card : ℤ) = 25 + (2 * a i0 - 5) * (2 * a i1 - 5) := hM_int i0
    have hm1 : 2 * ((M i1).card : ℤ) = 25 + (2 * a i1 - 5) * (2 * a i2 - 5) := hM_int i1
    have hm2 : 2 * ((M i2).card : ℤ) = 25 + (2 * a i2 - 5) * (2 * a i3 - 5) := hM_int i2
    have hm3 : 2 * ((M i3).card : ℤ) = 25 + (2 * a i3 - 5) * (2 * a i4 - 5) := hM_int i3
    have hm4 : 2 * ((M i4).card : ℤ) = 25 + (2 * a i4 - 5) * (2 * a i0 - 5) := hM_int i4
    have hmul_sum : 2 * (((M i0).card : ℤ) + (M i1).card + (M i2).card + (M i3).card + (M i4).card) =
        2 * (M i0).card + 2 * (M i1).card + 2 * (M i2).card + 2 * (M i3).card + 2 * (M i4).card := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    rw [hmul_sum, hm0, hm1, hm2, hm3, hm4]
    have hrearr :
        25 + (2 * a i0 - 5) * (2 * a i1 - 5) +
          (25 + (2 * a i1 - 5) * (2 * a i2 - 5)) +
          (25 + (2 * a i2 - 5) * (2 * a i3 - 5)) +
          (25 + (2 * a i3 - 5) * (2 * a i4 - 5)) +
          (25 + (2 * a i4 - 5) * (2 * a i0 - 5)) =
        125 + ((2 * a i0 - 5) * (2 * a i1 - 5) +
          (2 * a i1 - 5) * (2 * a i2 - 5) +
          (2 * a i2 - 5) * (2 * a i3 - 5) +
          (2 * a i3 - 5) * (2 * a i4 - 5) +
          (2 * a i4 - 5) * (2 * a i0 - 5)) := by
      have h125 : (25 : ℤ) + 25 + 25 + 25 + 25 = 125 := rfl
      rw [← h125]
      ac_rfl
    rw [hrearr]
    exact le_trans (le_of_eq rfl) (Int.add_le_add_left hquad 125)
  have h25_le_sum : 25 ≤ ∑ i : Fin 5, (M i).card := by
    have h50nat : 2 * 25 ≤ 2 * ∑ i : Fin 5, (M i).card := by
      have hcast : ((2 * 25 : ℕ) : ℤ) ≤ ((2 * ∑ i : Fin 5, (M i).card : ℕ) : ℤ) := by
        have h50 : ((2 * 25 : ℕ) : ℤ) = 50 := rfl
        rw [h50, Nat.cast_mul]
        exact htwo_sum
      exact Int.ofNat_le.mp hcast
    exact Nat.le_of_mul_le_mul_left h50nat (Nat.succ_pos 1)
  exact le_trans h25_le_sum hcard_le

end TargetTheorem

end Erdos23
