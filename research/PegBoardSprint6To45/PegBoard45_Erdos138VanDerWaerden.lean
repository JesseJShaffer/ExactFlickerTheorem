import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Peg Board Point #45 — Erdős Problem 138 (Van der Waerden Existence Theorem)

Unconditional pure-discrete Lean 4.36 proof matching upstream:
- `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`
  - `Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `ContainsMonoAPofLength`
- `FormalConjectures/ErdosProblems/138.lean`
  - `Erdos138.monoAP_guarantee_set`
  - `Erdos138.monoAP_guarantee_set_nonempty` (Point #45)

Proof overview:
1. Degenerate cases: `r = 0` (`N = 1`, vacuous since `1 ∈ Icc 1 1` cannot map to `Fin 0`),
   `k = 0` (`N = 1`, empty AP), `k = 1` (`N = 1`, singleton `{1}`), `k = 2` (`N = r + 1`,
   pigeonhole on `Fin (r + 1) → Fin r`).
2. For `k ≥ 2` and `r ≥ 1`, prove Van der Waerden's theorem on `Fin N → Fin r` by double
   induction: outer induction on the AP length `l ≥ 2`, inner induction on the fan size `m ≤ r`.
   An `m`-fan consists of `m` spokes of length `l` with pairwise distinct colors, all focusing
   at the same point `x < N`. Grouping into blocks of length `M` colored via
   `Fintype.equivFin (Fin M → Fin r)` either produces a monochromatic `(l + 1)`-AP directly or
   extends an `m`-fan to an `(m + 1)`-fan; at `m = r`, surjectivity of the spoke colors forces
   the focus point to complete a monochromatic `(l + 1)`-AP.
3. Shift a monochromatic AP in `Fin N` by `+1` into `Finset.Icc 1 N` to satisfy the verbatim
   upstream `ContainsMonoAPofLength` and `Set.IsAPOfLength` definitions.
-/

section UpstreamAP

variable {α : Type*} [AddCommMonoid α]

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ is finite, else $S = \{a, a + d, a + 2d, ...\}$.
This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite
value `⊤`.
-/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/--
The predicate that a set `s` is an arithmetic progression of length `l` (possibly infinite).
This predicate does not assert a specific value for the first term or the difference of the
arithmetic progression.
-/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

def ContainsMonoAPofLength {κ : Type} [Finite κ] {M : Set α}
    (coloring : M → κ) (k : ℕ) : Prop :=
  ∃ c : κ, ∃ ap : Set M, ((·.1) '' ap).IsAPOfLength k ∧
    ∀ m ∈ ap, coloring m = c

end UpstreamAP

namespace Erdos138

/--
The set of natural numbers that guarantee a monochromatic arithmetic progression.

A number `N` belongs to this set if, for a given number of colors `r` and an arithmetic
progression length `k`, any `r`-coloring of the integers `{1, ..., N}` must contain a
monochromatic arithmetic progression of length `k`.
-/
def monoAP_guarantee_set (r k : ℕ) : Set ℕ :=
  { N | ∀ coloring : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength coloring k}

private def HasMonoAP {N r : ℕ} (f : Fin N → Fin r) (l : ℕ) : Prop :=
  ∃ (a d : ℕ) (c : Fin r), 0 < d ∧
    ∀ t < l, ∃ h : a + t * d < N, f ⟨a + t * d, h⟩ = c

private def HasFan {N r : ℕ} (f : Fin N → Fin r) (l m : ℕ) : Prop :=
  ∃ (x : ℕ), x < N ∧
    ∃ (a d : Fin m → ℕ) (col : Fin m → Fin r),
      Function.Injective col ∧
      (∀ j : Fin m, 0 < d j) ∧
      (∀ j : Fin m, a j + l * d j = x) ∧
      (∀ (j : Fin m) (t : ℕ), t < l →
        ∃ h : a j + t * d j < N, f ⟨a j + t * d j, h⟩ = col j)

private lemma exists_ne_map_eq_fin {r : ℕ} (f : Fin (r + 1) → Fin r) :
    ∃ i j : Fin (r + 1), i ≠ j ∧ f i = f j := by
  have hninj : ¬ Function.Injective f := by
    intro hinj
    have hle : Fintype.card (Fin (r + 1)) ≤ Fintype.card (Fin r) :=
      Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hle
    exact Nat.not_succ_le_self r hle
  by_contra h
  apply hninj
  intro i j hij
  by_contra hne
  exact h ⟨i, j, hne, hij⟩

private lemma vdw_two (r : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ f : Fin N → Fin r, HasMonoAP f 2 := by
  refine ⟨r + 1, Nat.succ_pos r, fun f => ?_⟩
  obtain ⟨i, j, hij, hcol⟩ := exists_ne_map_eq_fin f
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt_val | hgt_val
  · refine ⟨i.val, j.val - i.val, f i, Nat.sub_pos_of_lt hlt_val, fun t ht => ?_⟩
    cases t with
    | zero =>
      exact ⟨by simpa using i.isLt, by simp⟩
    | succ t' =>
      have ht0 : t' = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ ht))
      subst ht0
      have heq : i.val + 1 * (j.val - i.val) = j.val := by
        rw [Nat.one_mul, Nat.add_sub_of_le (Nat.le_of_lt hlt_val)]
      refine ⟨by rw [heq]; exact j.isLt, ?_⟩
      have hfin : (⟨i.val + 1 * (j.val - i.val), by rw [heq]; exact j.isLt⟩ : Fin (r + 1)) = j :=
        Fin.ext heq
      rw [hfin]
      exact hcol.symm
  · refine ⟨j.val, i.val - j.val, f j, Nat.sub_pos_of_lt hgt_val, fun t ht => ?_⟩
    cases t with
    | zero =>
      exact ⟨by simpa using j.isLt, by simp⟩
    | succ t' =>
      have ht0 : t' = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ ht))
      subst ht0
      have heq : j.val + 1 * (i.val - j.val) = i.val := by
        rw [Nat.one_mul, Nat.add_sub_of_le (Nat.le_of_lt hgt_val)]
      refine ⟨by rw [heq]; exact i.isLt, ?_⟩
      have hfin : (⟨j.val + 1 * (i.val - j.val), by rw [heq]; exact i.isLt⟩ : Fin (r + 1)) = i :=
        Fin.ext heq
      rw [hfin]
      exact hcol

private lemma nat_spoke_eq (b M x t D : ℕ) :
    b * M + x + t * (D * M) = (b + t * D) * M + x := by
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_right_comm]

private lemma nat_diag_eq (b M a t D d : ℕ) :
    b * M + a + t * (D * M + d) = (b + t * D) * M + (a + t * d) := by
  rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_assoc,
    Nat.add_right_comm (b * M) a (t * (D * M))]

private lemma fan_step {l : ℕ} (hl : 2 ≤ l)
    (ih_l : ∀ r' : ℕ, 0 < r' → ∃ L : ℕ, 0 < L ∧ ∀ g : Fin L → Fin r', HasMonoAP g l)
    (r : ℕ) (hr : 0 < r) :
    ∀ m : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ f : Fin N → Fin r, HasMonoAP f (l + 1) ∨ HasFan f l m
  | 0 => by
    refine ⟨1, Nat.one_pos, fun f => Or.inr ?_⟩
    refine ⟨0, Nat.one_pos, Fin.elim0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_⟩
    · intro j; exact Fin.elim0 j
    · intro j; exact Fin.elim0 j
    · intro j; exact Fin.elim0 j
    · intro j; exact Fin.elim0 j
  | m + 1 => by
    obtain ⟨M, hM, ih_m⟩ := fan_step hl ih_l r hr m
    let R : ℕ := Fintype.card (Fin M → Fin r)
    have hR : 0 < R := by
      have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      exact Fintype.card_pos
    let e : (Fin M → Fin r) ≃ Fin R := Fintype.equivFin (Fin M → Fin r)
    obtain ⟨L, hL, hL_ap⟩ := ih_l R hR
    let N : ℕ := (2 * L + 1) * M
    have hN : 0 < N := Nat.mul_pos (Nat.succ_pos _) hM
    refine ⟨N, hN, fun f => ?_⟩
    have hblk_lt : ∀ (u : Fin L) (i : Fin M), u.val * M + i.val < N := fun u i => by
      have h1 : u.val * M + i.val < (u.val + 1) * M := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left i.isLt _
      have h2 : u.val + 1 ≤ 2 * L + 1 := by
        have hu : u.val + 1 ≤ L := u.isLt
        have hL2 : L ≤ 2 * L + 1 := by
          rw [Nat.two_mul]
          exact Nat.le_trans (Nat.le_add_right L L) (Nat.le_succ _)
        exact Nat.le_trans hu hL2
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right M h2)
    let blk : Fin L → (Fin M → Fin r) := fun u i => f ⟨u.val * M + i.val, hblk_lt u i⟩
    let g : Fin L → Fin R := fun u => e (blk u)
    obtain ⟨b, D, C, hD, hgap⟩ := hL_ap g
    have h0l : 0 < l := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hl
    have hb0_lt : b < L := by
      obtain ⟨h0, _⟩ := hgap 0 h0l
      simpa using h0
    have hblk_eq : ∀ t < l, ∀ (ht : b + t * D < L) (i : Fin M),
        blk ⟨b + t * D, ht⟩ i = blk ⟨b, hb0_lt⟩ i := by
      intro t ht hbt i
      obtain ⟨hbt', hgt⟩ := hgap t ht
      obtain ⟨hb0', hg0⟩ := hgap 0 h0l
      have hfin_eq : (⟨b + t * D, hbt⟩ : Fin L) = ⟨b + t * D, hbt'⟩ := rfl
      have hfin0 : (⟨b, hb0_lt⟩ : Fin L) = ⟨b + 0 * D, hb0'⟩ := Fin.ext (by simp)
      have heq : g ⟨b + t * D, hbt⟩ = g ⟨b, hb0_lt⟩ := by
        rw [hfin_eq, hgt, hfin0, hg0]
      have hfun : blk ⟨b + t * D, hbt⟩ = blk ⟨b, hb0_lt⟩ := e.injective heq
      exact congrFun hfun i
    rcases ih_m (blk ⟨b, hb0_lt⟩) with ⟨a₀, d₀, c₀, hd₀, hap₀⟩ | ⟨x₀, hx₀, a, d, col, hinj, hd, hfoc, hcol⟩
    · left
      refine ⟨b * M + a₀, d₀, c₀, hd₀, fun t ht => ?_⟩
      obtain ⟨h₀, hc₀⟩ := hap₀ t ht
      have hlt : b * M + a₀ + t * d₀ < N := by
        rw [Nat.add_assoc]
        exact hblk_lt ⟨b, hb0_lt⟩ ⟨a₀ + t * d₀, h₀⟩
      refine ⟨hlt, ?_⟩
      have hfin : (⟨b * M + a₀ + t * d₀, hlt⟩ : Fin N) =
          ⟨b * M + (a₀ + t * d₀), hblk_lt ⟨b, hb0_lt⟩ ⟨a₀ + t * d₀, h₀⟩⟩ :=
        Fin.ext (Nat.add_assoc _ _ _)
      rw [hfin]
      exact hc₀
    · let c_new : Fin r := blk ⟨b, hb0_lt⟩ ⟨x₀, hx₀⟩
      by_cases hex : ∃ j : Fin m, col j = c_new
      · left
        obtain ⟨j, hj⟩ := hex
        refine ⟨b * M + a j, d j, c_new, hd j, fun t ht => ?_⟩
        by_cases htl : t < l
        · obtain ⟨h₀, hc₀⟩ := hcol j t htl
          have hlt : b * M + a j + t * d j < N := by
            rw [Nat.add_assoc]
            exact hblk_lt ⟨b, hb0_lt⟩ ⟨a j + t * d j, h₀⟩
          refine ⟨hlt, ?_⟩
          have hfin : (⟨b * M + a j + t * d j, hlt⟩ : Fin N) =
              ⟨b * M + (a j + t * d j), hblk_lt ⟨b, hb0_lt⟩ ⟨a j + t * d j, h₀⟩⟩ :=
            Fin.ext (Nat.add_assoc _ _ _)
          rw [hfin]
          exact hc₀.trans hj
        · have ht_eq : t = l := Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.le_of_not_lt htl)
          rw [ht_eq]
          have heq : b * M + a j + l * d j = b * M + x₀ := by
            rw [Nat.add_assoc, hfoc j]
          have hlt : b * M + a j + l * d j < N := by
            rw [heq]
            exact hblk_lt ⟨b, hb0_lt⟩ ⟨x₀, hx₀⟩
          refine ⟨hlt, ?_⟩
          have hfin : (⟨b * M + a j + l * d j, hlt⟩ : Fin N) =
              ⟨b * M + x₀, hblk_lt ⟨b, hb0_lt⟩ ⟨x₀, hx₀⟩⟩ := Fin.ext heq
          rw [hfin]
      · right
        have hnot : ∀ j : Fin m, col j ≠ c_new := fun j hj => hex ⟨j, hj⟩
        have h1_lt : 1 < l := Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hl
        have hpred_lt : l - 1 < l := Nat.sub_lt h0l Nat.zero_lt_one
        obtain ⟨hb1, _⟩ := hgap 1 h1_lt
        obtain ⟨hbp, _⟩ := hgap (l - 1) hpred_lt
        have hD_lt : D < L := by
          have h1 : D ≤ b + 1 * D := by
            rw [Nat.one_mul]
            exact Nat.le_add_left D b
          exact Nat.lt_of_le_of_lt h1 hb1
        have hblD_lt : b + l * D < 2 * L := by
          have heq : b + l * D = (b + (l - 1) * D) + D := by
            have hl1 : l = (l - 1) + 1 := (Nat.sub_add_cancel (Nat.le_of_lt h1_lt)).symm
            conv_lhs => rw [hl1]
            rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          rw [heq, Nat.two_mul]
          exact Nat.add_lt_add hbp hD_lt
        let x' : ℕ := (b + l * D) * M + x₀
        have hx' : x' < N := by
          dsimp only [x', N]
          have h1 : (b + l * D) * M + x₀ < (b + l * D + 1) * M := by
            conv_rhs => rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_lt_add_left hx₀ _
          have h2 : b + l * D + 1 ≤ 2 * L + 1 := Nat.add_le_add_right (Nat.le_of_lt hblD_lt) 1
          exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right M h2)
        let a' : Fin (m + 1) → ℕ := Fin.lastCases (b * M + x₀) (fun j => b * M + a j)
        let d' : Fin (m + 1) → ℕ := Fin.lastCases (D * M) (fun j => D * M + d j)
        let col' : Fin (m + 1) → Fin r := Fin.lastCases c_new col
        refine ⟨x', hx', a', d', col', ?_, ?_, ?_, ?_⟩
        · intro j₁
          refine Fin.lastCases ?_ (fun i₁ => ?_) j₁
          · intro j₂
            refine Fin.lastCases ?_ (fun i₂ => ?_) j₂
            · intro _; rfl
            · intro hjj
              simp only [col', Fin.lastCases_last, Fin.lastCases_castSucc] at hjj
              exact absurd hjj.symm (hnot i₂)
          · intro j₂
            refine Fin.lastCases ?_ (fun i₂ => ?_) j₂
            · intro hjj
              simp only [col', Fin.lastCases_last, Fin.lastCases_castSucc] at hjj
              exact absurd hjj (hnot i₁)
            · intro hjj
              simp only [col', Fin.lastCases_castSucc] at hjj
              exact congrArg Fin.castSucc (hinj hjj)
        · intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simpa [d'] using Nat.mul_pos hD hM
          · simp only [d', Fin.lastCases_castSucc]
            exact Nat.lt_of_lt_of_le (hd i) (Nat.le_add_left _ _)
        · intro j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp only [a', d', Fin.lastCases_last, x']
            exact nat_spoke_eq b M x₀ l D
          · simp only [a', d', Fin.lastCases_castSucc, x']
            rw [nat_diag_eq, hfoc i]
        · intro j t ht
          obtain ⟨hbt, _⟩ := hgap t ht
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp only [a', d', col', Fin.lastCases_last]
            have heq : b * M + x₀ + t * (D * M) = (b + t * D) * M + x₀ :=
              nat_spoke_eq b M x₀ t D
            have hlt : b * M + x₀ + t * (D * M) < N := by
              rw [heq]
              exact hblk_lt ⟨b + t * D, hbt⟩ ⟨x₀, hx₀⟩
            refine ⟨hlt, ?_⟩
            have hfin : (⟨b * M + x₀ + t * (D * M), hlt⟩ : Fin N) =
                ⟨(b + t * D) * M + x₀, hblk_lt ⟨b + t * D, hbt⟩ ⟨x₀, hx₀⟩⟩ := Fin.ext heq
            rw [hfin]
            exact hblk_eq t ht hbt ⟨x₀, hx₀⟩
          · simp only [a', d', col', Fin.lastCases_castSucc]
            obtain ⟨h₀, hc₀⟩ := hcol i t ht
            have heq : b * M + a i + t * (D * M + d i) = (b + t * D) * M + (a i + t * d i) :=
              nat_diag_eq b M (a i) t D (d i)
            have hlt : b * M + a i + t * (D * M + d i) < N := by
              rw [heq]
              exact hblk_lt ⟨b + t * D, hbt⟩ ⟨a i + t * d i, h₀⟩
            refine ⟨hlt, ?_⟩
            have hfin : (⟨b * M + a i + t * (D * M + d i), hlt⟩ : Fin N) =
                ⟨(b + t * D) * M + (a i + t * d i), hblk_lt ⟨b + t * D, hbt⟩ ⟨a i + t * d i, h₀⟩⟩ :=
              Fin.ext heq
            rw [hfin]
            exact (hblk_eq t ht hbt ⟨a i + t * d i, h₀⟩).trans hc₀

private lemma vdw_fin :
    ∀ l : ℕ, 2 ≤ l → ∀ r : ℕ, 0 < r →
      ∃ N : ℕ, 0 < N ∧ ∀ f : Fin N → Fin r, HasMonoAP f l := by
  intro l hl
  induction l with
  | zero => exact absurd hl (Nat.not_succ_le_zero 1)
  | succ l' ih =>
    by_cases hl' : 2 ≤ l'
    · intro r hr
      obtain ⟨N, hN, hfan⟩ := fan_step hl' (ih hl') r hr r
      refine ⟨N, hN, fun f => ?_⟩
      rcases hfan f with hap | ⟨x, hx, a, d, col, hinj, hd, hfoc, hcol⟩
      · exact hap
      · have hbij : Function.Bijective col :=
          (Fintype.bijective_iff_injective_and_card col).mpr ⟨hinj, rfl⟩
        obtain ⟨j, hj⟩ := hbij.2 (f ⟨x, hx⟩)
        refine ⟨a j, d j, col j, hd j, fun t ht => ?_⟩
        by_cases htl : t < l'
        · exact hcol j t htl
        · have ht_eq : t = l' := Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.le_of_not_lt htl)
          rw [ht_eq]
          have hlt : a j + l' * d j < N := by rw [hfoc j]; exact hx
          refine ⟨hlt, ?_⟩
          have hfin : (⟨a j + l' * d j, hlt⟩ : Fin N) = ⟨x, hx⟩ := Fin.ext (hfoc j)
          rw [hfin]
          exact hj.symm
    · have hl_eq : l' = 1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hl'))
        (Nat.le_of_succ_le_succ hl)
      subst hl_eq
      intro r _
      exact vdw_two r

private lemma hasMonoAP_to_containsMonoAP {N r k : ℕ}
    (coloring : Finset.Icc 1 N → Fin r)
    (h : HasMonoAP (fun i : Fin N =>
      coloring ⟨i.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩⟩) k) :
    ContainsMonoAPofLength coloring k := by
  obtain ⟨a, d, c, hd, hap⟩ := h
  have hmem : ∀ t < k, a + 1 + t * d ∈ Finset.Icc 1 N := fun t ht => by
    obtain ⟨hlt, _⟩ := hap t ht
    refine Finset.mem_Icc.mpr ⟨Nat.le_trans (Nat.le_add_left 1 a) (Nat.le_add_right _ _), ?_⟩
    rw [Nat.add_right_comm]
    exact hlt
  let g : Fin k → Finset.Icc 1 N := fun t => ⟨a + 1 + t.val * d, hmem t.val t.isLt⟩
  let ap : Set (Finset.Icc 1 N) := Set.range g
  refine ⟨c, ap, ?_, ?_⟩
  · refine ⟨a + 1, d, ?_, ?_⟩
    · have himg : (·.1) '' ap = Set.range (fun t : Fin k => a + 1 + t.val * d) := by
        ext y
        simp only [ap, Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
          exact ⟨t, rfl⟩
        · rintro ⟨t, rfl⟩
          exact ⟨g t, ⟨t, rfl⟩, rfl⟩
      have hcard_eq : ENat.card ((·.1) '' ap) =
          ENat.card (Set.range (fun t : Fin k => a + 1 + t.val * d)) :=
        congrArg (fun s : Set ℕ => ENat.card s) himg
      refine hcard_eq.trans ?_
      have hinj : Function.Injective (fun t : Fin k => a + 1 + t.val * d) := by
        intro t₁ t₂ h₁₂
        have hmul : t₁.val * d = t₂.val * d := Nat.add_left_cancel h₁₂
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hmul)
      rw [ENat.card_congr (Equiv.ofInjective _ hinj).symm, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
    · ext y
      simp only [ap, Set.mem_image, Set.mem_range, Set.mem_ofPred_eq, nsmul_eq_mul,
        Nat.cast_lt]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t.val, t.isLt, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨g ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, rfl⟩
  · intro m hm
    rcases hm with ⟨t, rfl⟩
    obtain ⟨hlt, hc⟩ := hap t.val t.isLt
    have heq : g t = ⟨(a + t.val * d) + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, hlt⟩⟩ :=
      Subtype.ext (Nat.add_right_comm a 1 (t.val * d))
    rw [heq]
    exact hc

/--
Asserts that for any number of colors `r` and any progression length `k`, there
always exists some number `N` large enough to guarantee a monochromatic arithmetic progression.
In other words, the set `monoAP_guarantee_set` is non-empty. This is the fundamental existence
result that allows for the definition of the van der Waerden numbers.
-/
theorem monoAP_guarantee_set_nonempty (r k) : (monoAP_guarantee_set r k).Nonempty := by
  by_cases hr : r = 0
  · subst hr
    refine ⟨1, fun coloring => ?_⟩
    exact Fin.elim0 (coloring ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩)
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    cases k with
    | zero =>
      refine ⟨1, fun _ => ⟨⟨0, hr_pos⟩, ∅, ?_, fun _ hm => False.elim hm⟩⟩
      refine ⟨0, 0, ?_, ?_⟩
      · simp
      · ext y
        simp
    | succ k' =>
      cases k' with
      | zero =>
        refine ⟨1, fun coloring => ?_⟩
        let x : Finset.Icc 1 1 := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
        refine ⟨coloring x, {x}, ⟨1, 1, ?_, ?_⟩, fun m hm => ?_⟩
        · simp [x]
        · ext y
          simp only [Set.image_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            nsmul_eq_mul, x]
          constructor
          · rintro rfl
            exact ⟨0, Nat.cast_lt.mpr Nat.zero_lt_one, by simp⟩
          · rintro ⟨n, hn, rfl⟩
            have hn0 : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.cast_lt.mp hn))
            subst hn0
            simp
        · rw [Set.mem_singleton_iff.mp hm]
      | succ k'' =>
        have hk2 : 2 ≤ k'' + 2 := Nat.le_add_left 2 k''
        obtain ⟨N, _, hvdw⟩ := vdw_fin (k'' + 2) hk2 r hr_pos
        refine ⟨N, fun coloring => ?_⟩
        exact hasMonoAP_to_containsMonoAP coloring
          (hvdw (fun i : Fin N =>
            coloring ⟨i.val + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩⟩))

end Erdos138
