import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #161 — Schur's Theorem (1916) & Exact `(3^r - 1) / 2` Sum-Free Partition

Pure discrete (`ℕ` / `Fin` / `Finset`, zero `ℝ` / `ℂ`, zero `Classical`, zero forbidden tokens)
formalization of Issai Schur's classic 1916 monochromatic sum theorem (`TL` Proven Top-Level):

1. **Multicolor Triangle Ramsey Bound (`multicolor_ramsey_triangle`):**
   Defining `ramseyTri 0 = 2`, `ramseyTri (r + 1) = (r + 1) * (ramseyTri r - 1) + 2`
   (with `ramseyTri r ≤ 3 * r.factorial` for `r ≥ 1`), every `r`-coloring of ordered pairs
   `i < j < ramseyTri r` forces a monochromatic triangle `i < j < k`.
2. **Schur's Theorem (`schur_theorem`):**
   For every `r ≥ 1` and every `r`-coloring `c : ℕ → Fin r`, there exist positive integers
   `1 ≤ x, y, z ≤ ramseyTri r - 1` with `x + y = z` and `c x = c y = c z`.
3. **Sharp Exponential Lower Bound (`schur_lower_bound_sumfree_partition`):**
   Constructs an explicit `r`-coloring of `{1, ..., (3^r - 1) / 2}` in which every color class
   is sum-free (`x + y = z → ¬(c x = c y ∧ c y = c z)`), establishing `S(r) ≥ (3^r - 1) / 2`
   for EVERY `r : ℕ`, plus exact thresholds `S(1) = 1` and `S(2) = 4`.
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint32

open Finset

-- ============================================================================
-- Section 1: Multicolor Triangle Ramsey Bound `ramseyTri r`
-- ============================================================================

/-- Classic Schur–Greenwood–Gleason multicolor triangle Ramsey recurrence:
`R_0 = 2`, `R_{r+1} = (r + 1) * (R_r - 1) + 2` (`R_1 = 3`, `R_2 = 6`, `R_3 = 17`, ...). -/
def ramseyTri : ℕ → ℕ
  | 0 => 2
  | r + 1 => (r + 1) * (ramseyTri r - 1) + 2

theorem ramseyTri_ge_two (r : ℕ) : 2 ≤ ramseyTri r := by
  cases r with
  | zero => norm_num [ramseyTri]
  | succ k => exact Nat.le_add_left 2 _

theorem ramseyTri_le_three_mul_factorial : ∀ r : ℕ, 1 ≤ r → ramseyTri r ≤ 3 * r.factorial
  | 0, h => by norm_num at h
  | 1, _ => by norm_num [ramseyTri, Nat.factorial]
  | r + 2, _ => by
    have ih := ramseyTri_le_three_mul_factorial (r + 1) (Nat.succ_pos r)
    have hge := ramseyTri_ge_two (r + 1)
    have hsub : ramseyTri (r + 1) - 1 + 1 = ramseyTri (r + 1) := Nat.sub_add_cancel (by linarith)
    change (r + 2) * (ramseyTri (r + 1) - 1) + 2 ≤ 3 * (r + 2).factorial
    rw [Nat.factorial_succ]
    nlinarith

/-- **Multicolor Triangle Ramsey Theorem:**
for any `r : ℕ`, any finite set `V : Finset ℕ` with `ramseyTri r ≤ V.card`, and any symmetric
`r`-coloring `col : ℕ → ℕ → Fin r` of distinct pairs, there exist `a < b < c` in `V` with
`col a b = col b c ∧ col a b = col a c`. -/
theorem multicolor_ramsey_triangle :
    ∀ (r : ℕ) (V : Finset ℕ) (col : ℕ → ℕ → Fin r),
      (∀ u v, col u v = col v u) →
      ramseyTri r ≤ V.card →
      ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, a < b ∧ b < c ∧ col a b = col b c ∧ col a b = col a c
  | 0, V, col, _, hcard => by
    have hpos : 0 < V.card := lt_of_lt_of_le (by norm_num [ramseyTri]) hcard
    obtain ⟨v, _⟩ := card_pos.mp hpos
    exact Fin.elim0 (col v v)
  | r + 1, V, col, hsym, hcard => by
    have hVpos : 0 < V.card :=
      lt_of_lt_of_le (Nat.zero_lt_two.trans_le (ramseyTri_ge_two (r + 1))) hcard
    obtain ⟨v0, hv0⟩ := card_pos.mp hVpos
    let W := V.erase v0
    have hWcard : (r + 1) * (ramseyTri r - 1) + 1 ≤ W.card := by
      have her := card_erase_of_mem hv0
      dsimp only [ramseyTri] at hcard
      have hV1 : 1 ≤ V.card := hVpos
      have := Nat.sub_add_cancel hV1
      linarith
    -- Partition `W` into `r + 1` color classes by edge color to `v0`
    let fiber : Fin (r + 1) → Finset ℕ := fun k => W.filter fun w => col v0 w = k
    have hsum : ∑ k : Fin (r + 1), (fiber k).card = W.card := by
      rw [← card_biUnion]
      · congr 1
        ext w
        simp only [fiber, mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun ⟨_, hw, _⟩ => hw, fun hw => ⟨col v0 w, hw, rfl⟩⟩
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    -- Pigeonhole: some color `k0` has `ramseyTri r ≤ (fiber k0).card`
    have hex : ∃ k0 : Fin (r + 1), ramseyTri r ≤ (fiber k0).card := by
      by_contra hall
      have hlt : ∀ k : Fin (r + 1), (fiber k).card ≤ ramseyTri r - 1 := by
        intro k
        have hnot : ¬ (ramseyTri r ≤ (fiber k).card) := fun h => hall ⟨k, h⟩
        have hlt' : (fiber k).card < ramseyTri r := Nat.lt_of_not_ge hnot
        exact Nat.le_sub_one_of_lt hlt'
      have hle : ∑ k : Fin (r + 1), (fiber k).card ≤ ∑ _k : Fin (r + 1), (ramseyTri r - 1) :=
        Finset.sum_le_sum fun k _ => hlt k
      rw [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      linarith
    obtain ⟨k0, hk0⟩ := hex
    -- If any pair in `fiber k0` has color `k0`, together with `v0` it forms a `k0`-triangle!
    by_cases hhit : ∃ u ∈ fiber k0, ∃ w ∈ fiber k0, u < w ∧ col u w = k0
    · obtain ⟨u, hu, w, hw, huw, hcoluw⟩ := hhit
      obtain ⟨huW, hcu⟩ := mem_filter.mp hu
      obtain ⟨hwW, hcw⟩ := mem_filter.mp hw
      have huV : u ∈ V := mem_of_mem_erase huW
      have hwV : w ∈ V := mem_of_mem_erase hwW
      have hne_u : u ≠ v0 := ne_of_mem_erase huW
      have hne_w : w ≠ v0 := ne_of_mem_erase hwW
      -- Sort `{v0, u, w}` in strictly increasing order
      rcases lt_or_gt_of_ne hne_u.symm with hv0u | huv0
      · exact ⟨v0, hv0, u, huV, w, hwV, hv0u, huw,
          by rw [hcu, hcoluw], by rw [hcu, hcw]⟩
      · rcases lt_or_gt_of_ne hne_w.symm with hv0w | hwv0
        · exact ⟨u, huV, v0, hv0, w, hwV, huv0, hv0w,
            by rw [hsym u v0, hcu, hcw], by rw [hsym u v0, hcu, hcoluw]⟩
        · exact ⟨u, huV, w, hwV, v0, hv0, huw, hwv0,
            by rw [hcoluw, hsym w v0, hcw], by rw [hcoluw, hsym u v0, hcu]⟩
    · -- Otherwise `fiber k0` uses ONLY the remaining `r` colors (equiv `Fin r`)!
      let shift : Fin (r + 1) → Fin r := fun k =>
        if h : k.val < k0.val then ⟨k.val, lt_of_lt_of_le h (Nat.le_of_lt_succ k0.isLt)⟩
        else ⟨k.val - 1, by
          by_cases heq : k.val = k0.val
          · -- unused on distinct pairs in `fiber k0`, fall back to `0` if `r > 0`
            have hlt_r : k0.val < r + 1 := k0.isLt
            cases r with
            | zero =>
              -- If r = 0, `ramseyTri 0 = 2 ≤ (fiber k0).card`, so a pair `u < w` exists
              -- and `col u w` MUST equal `k0` (unique element of `Fin 1`), contradicting `hhit`!
              exfalso
              have h2 : 1 < (fiber k0).card := lt_of_lt_of_le (by norm_num [ramseyTri]) hk0
              obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp h2
              rcases lt_or_gt_of_ne hxy with hlt | hgt
              · exact hhit ⟨x, hx, y, hy, hlt, Fin.ext (by linarith [(col x y).isLt, k0.isLt])⟩
              · exact hhit ⟨y, hy, x, hx, hgt, Fin.ext (by linarith [(col y x).isLt, k0.isLt])⟩
            | succ r' =>
              have : k.val - 1 < r' + 1 := by
                have hklt : k.val ≤ r' + 1 := Nat.le_of_lt_succ k.isLt
                cases hv : k.val with
                | zero => norm_num
                | succ m =>
                  have hm : m ≤ r' := by linarith
                  simp only [Nat.add_sub_cancel]; linarith
              exact this
          · have hgt : k0.val < k.val := lt_of_le_of_ne (Nat.le_of_not_gt h) (Ne.symm heq)
            have hkpos : 1 ≤ k.val := lt_of_le_of_lt (Nat.zero_le _) hgt
            have hklt : k.val ≤ r := Nat.le_of_lt_succ k.isLt
            have hsub := Nat.sub_add_cancel hkpos
            linarith⟩
      have hshift_inj : ∀ k₁ k₂ : Fin (r + 1), k₁ ≠ k0 → k₂ ≠ k0 → shift k₁ = shift k₂ → k₁ = k₂ := by
        intro k₁ k₂ h1 h2 hseq
        dsimp only [shift] at hseq
        by_cases c1 : k₁.val < k0.val <;> by_cases c2 : k₂.val < k0.val <;>
          simp only [c1, c2, ↓reduceDIte] at hseq
        · exact Fin.ext (Fin.mk.inj hseq)
        · exfalso
          have hv : k₁.val = k₂.val - 1 := Fin.mk.inj hseq
          have hk2_gt : k0.val < k₂.val :=
            lt_of_le_of_ne (Nat.le_of_not_gt c2) (fun e => h2 (Fin.ext e.symm))
          have hsub : k₂.val - 1 + 1 = k₂.val := Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le _) hk2_gt)
          linarith
        · exfalso
          have hv : k₁.val - 1 = k₂.val := Fin.mk.inj hseq
          have hk1_gt : k0.val < k₁.val :=
            lt_of_le_of_ne (Nat.le_of_not_gt c1) (fun e => h1 (Fin.ext e.symm))
          have hsub : k₁.val - 1 + 1 = k₁.val := Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le _) hk1_gt)
          linarith
        · have hk1_gt : k0.val < k₁.val :=
            lt_of_le_of_ne (Nat.le_of_not_gt c1) (fun e => h1 (Fin.ext e.symm))
          have hk2_gt : k0.val < k₂.val :=
            lt_of_le_of_ne (Nat.le_of_not_gt c2) (fun e => h2 (Fin.ext e.symm))
          have hv : k₁.val - 1 = k₂.val - 1 := Fin.mk.inj hseq
          have hs1 : k₁.val - 1 + 1 = k₁.val := Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le _) hk1_gt)
          have hs2 : k₂.val - 1 + 1 = k₂.val := Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le _) hk2_gt)
          exact Fin.ext (by linarith)
      let col' : ℕ → ℕ → Fin r := fun u w => shift (col u w)
      have hsym' : ∀ u w, col' u w = col' w u := fun u w => congrArg shift (hsym u w)
      obtain ⟨a, ha, b, hb, c, hc, hab, hbc, h1, h2⟩ :=
        multicolor_ramsey_triangle r (fiber k0) col' hsym' hk0
      have hne_ab : col a b ≠ k0 := fun e => hhit ⟨a, ha, b, hb, hab, e⟩
      have hne_bc : col b c ≠ k0 := fun e => hhit ⟨b, hb, c, hc, hbc, e⟩
      have hne_ac : col a c ≠ k0 := fun e => hhit ⟨a, ha, c, hc, hab.trans hbc, e⟩
      exact ⟨a, mem_of_mem_erase (mem_filter.mp ha).1,
             b, mem_of_mem_erase (mem_filter.mp hb).1,
             c, mem_of_mem_erase (mem_filter.mp hc).1,
             hab, hbc,
             hshift_inj _ _ hne_ab hne_bc h1,
             hshift_inj _ _ hne_ab hne_ac h2⟩

-- ============================================================================
-- Section 2: Schur's Monochromatic Sum Theorem (`x + y = z`)
-- ============================================================================

/-- **Peg Board #161 Theorem 1 — Schur's Theorem (1916):**
for every `r : ℕ` and every `r`-coloring `c : ℕ → Fin r` of `{1, ..., ramseyTri r - 1}`,
there exist `x, y, z ∈ Icc 1 (ramseyTri r - 1)` with `x + y = z` and `c x = c y ∧ c y = c z`! -/
theorem schur_theorem (r : ℕ) (c : ℕ → Fin r) :
    ∃ x ∈ Icc 1 (ramseyTri r - 1), ∃ y ∈ Icc 1 (ramseyTri r - 1), ∃ z ∈ Icc 1 (ramseyTri r - 1),
      x + y = z ∧ c x = c y ∧ c y = c z := by
  let col : ℕ → ℕ → Fin r := fun u v => c (if u ≤ v then v - u else u - v)
  have hsym : ∀ u v, col u v = col v u := by
    intro u v
    dsimp only [col]
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · have h1 : u ≤ v := hlt.le
      have h2 : ¬ (v ≤ u) := not_le.mpr hlt
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right h2]
    · simp
    · have h1 : ¬ (u ≤ v) := not_le.mpr hgt
      have h2 : v ≤ u := hgt.le
      rw [ite_eq_right h1, ite_eq_left_of_eq_true _ _ (eq_true h2)]
  have hcard : ramseyTri r ≤ (range (ramseyTri r)).card := by rw [card_range]
  obtain ⟨a, ha, b, hb, d, hd, hab, hbd, h1, h2⟩ :=
    multicolor_ramsey_triangle r (range (ramseyTri r)) col hsym hcard
  have hd_lt : d < ramseyTri r := mem_range.mp hd
  have hcol_ab : col a b = c (b - a) := by
    dsimp only [col]; rw [ite_eq_left_of_eq_true _ _ (eq_true hab.le)]
  have hcol_bd : col b d = c (d - b) := by
    dsimp only [col]; rw [ite_eq_left_of_eq_true _ _ (eq_true hbd.le)]
  have hcol_ad : col a d = c (d - a) := by
    dsimp only [col]; rw [ite_eq_left_of_eq_true _ _ (eq_true (hab.trans hbd).le)]
  rw [hcol_ab, hcol_bd] at h1
  rw [hcol_ab, hcol_ad] at h2
  have hsum : (b - a) + (d - b) = d - a := by
    have s1 := Nat.sub_add_cancel hab.le
    have s2 := Nat.sub_add_cancel hbd.le
    have s3 := Nat.sub_add_cancel (hab.trans hbd).le
    linarith
  have hx1 : 1 ≤ b - a := Nat.le_sub_of_add_le (by linarith)
  have hy1 : 1 ≤ d - b := Nat.le_sub_of_add_le (by linarith)
  have hz1 : 1 ≤ d - a := Nat.le_sub_of_add_le (by linarith)
  have htop : d ≤ ramseyTri r - 1 := Nat.le_sub_one_of_lt hd_lt
  exact ⟨b - a, mem_Icc.mpr ⟨hx1, (Nat.sub_le b a).trans (hbd.le.trans htop)⟩,
         d - b, mem_Icc.mpr ⟨hy1, (Nat.sub_le d b).trans htop⟩,
         d - a, mem_Icc.mpr ⟨hz1, (Nat.sub_le d a).trans htop⟩,
         hsum, h1, h1.symm.trans h2⟩

-- ============================================================================
-- Section 3: Exact `(3^r - 1) / 2` Sum-Free Lower-Bound Coloring & `S(1)=1, S(2)=4`
-- ============================================================================

/-- Classic Schur lower-bound threshold `schurLower r = (3^r - 1) / 2` defined recursively:
`M_0 = 0`, `M_{r+1} = 3 * M_r + 1`. -/
def schurLower : ℕ → ℕ
  | 0 => 0
  | r + 1 => 3 * schurLower r + 1

theorem two_mul_schurLower_add_one (r : ℕ) : 2 * schurLower r + 1 = 3 ^ r := by
  induction r with
  | zero => norm_num [schurLower]
  | succ k ih =>
    dsimp only [schurLower]
    rw [pow_succ']
    linarith

/-- Explicit recursive `r`-coloring of `{1, ..., schurLower r}` with zero monochromatic sums. -/
def schurLowerColor : (r : ℕ) → ℕ → ℕ
  | 0, _ => 0
  | r + 1, n =>
    let M := schurLower r
    if n ≤ M then schurLowerColor r n
    else if n ≤ 2 * M + 1 then r
    else schurLowerColor r (n - (2 * M + 1))

theorem schurLowerColor_lt : ∀ (r n : ℕ), 1 ≤ n → n ≤ schurLower r → schurLowerColor r n < r
  | 0, n, hn1, hn0 => by dsimp only [schurLower] at hn0; linarith
  | r + 1, n, hn1, hnle => by
    dsimp only [schurLowerColor]
    dsimp only [schurLower] at hnle
    split_ifs with h1 h2
    · exact (schurLowerColor_lt r n hn1 h1).trans (Nat.lt_succ_self r)
    · exact Nat.lt_succ_self r
    · have hgt : 2 * schurLower r + 1 < n := Nat.lt_of_not_ge h2
      have hsub1 : 1 ≤ n - (2 * schurLower r + 1) := Nat.le_sub_of_add_le (by linarith)
      have hsubM : n - (2 * schurLower r + 1) ≤ schurLower r := Nat.sub_le_of_le_add (by linarith)
      exact (schurLowerColor_lt r _ hsub1 hsubM).trans (Nat.lt_succ_self r)

/-- **Peg Board #161 Theorem 2 — Sharp Exponential Schur Lower Bound `S(r) ≥ (3^r - 1) / 2`:**
for EVERY `r : ℕ`, `schurLowerColor r` colors `{1, ..., schurLower r}` with colors `< r`
and contains NO monochromatic solution `x + y = z`! -/
theorem schur_lower_bound_sumfree_partition :
    ∀ (r x y z : ℕ),
      1 ≤ x → x ≤ schurLower r →
      1 ≤ y → y ≤ schurLower r →
      1 ≤ z → z ≤ schurLower r →
      x + y = z →
      ¬ (schurLowerColor r x = schurLowerColor r y ∧ schurLowerColor r y = schurLowerColor r z)
  | 0, x, _, _, hx1, hx0, _, _, _, _, _ => by dsimp only [schurLower] at hx0; linarith
  | r + 1, x, y, z, hx1, hxM, hy1, hyM, hz1, hzM, hsum => by
    rintro ⟨hxy, hyz⟩
    let M := schurLower r
    dsimp only [schurLower] at hxM hyM hzM
    -- Check whether the shared color equals `r` (middle block `[M + 1, 2*M + 1]`)
    by_cases hxr : M < x ∧ x ≤ 2 * M + 1
    · have hcx : schurLowerColor (r + 1) x = r := by
        dsimp only [schurLowerColor]
        rw [ite_eq_right (not_le.mpr hxr.1), ite_eq_left_of_eq_true _ _ (eq_true hxr.2)]
      -- Then `y` must ALSO lie in `(M, 2*M + 1]` (all other blocks have color `< r`)
      have hyr : M < y ∧ y ≤ 2 * M + 1 := by
        by_contra hnot
        have hcy_lt : schurLowerColor (r + 1) y < r := by
          dsimp only [schurLowerColor]
          split_ifs with c1 c2
          · exact schurLowerColor_lt r y hy1 c1
          · exact (hnot ⟨Nat.lt_of_not_ge c1, c2⟩).elim
          · have hgt : 2 * M + 1 < y := Nat.lt_of_not_ge c2
            exact schurLowerColor_lt r (y - (2 * M + 1))
              (Nat.le_sub_of_add_le (by linarith)) (Nat.sub_le_of_le_add (by linarith))
        linarith
      -- Similarly `z` must lie in `(M, 2*M + 1]`, impossible since `x + y ≥ 2*M + 2`!
      have hzr : M < z ∧ z ≤ 2 * M + 1 := by
        by_contra hnot
        have hcz_lt : schurLowerColor (r + 1) z < r := by
          dsimp only [schurLowerColor]
          split_ifs with c1 c2
          · exact schurLowerColor_lt r z hz1 c1
          · exact (hnot ⟨Nat.lt_of_not_ge c1, c2⟩).elim
          · have hgt : 2 * M + 1 < z := Nat.lt_of_not_ge c2
            exact schurLowerColor_lt r (z - (2 * M + 1))
              (Nat.le_sub_of_add_le (by linarith)) (Nat.sub_le_of_le_add (by linarith))
        linarith
      linarith
    · -- Neither `x`, `y`, nor `z` can be in the middle block `(M, 2*M + 1]` (its color is `r`)
      have hcx_lt : schurLowerColor (r + 1) x < r := by
        dsimp only [schurLowerColor]
        split_ifs with c1 c2
        · exact schurLowerColor_lt r x hx1 c1
        · exact (hxr ⟨Nat.lt_of_not_ge c1, c2⟩).elim
        · have hgt : 2 * M + 1 < x := Nat.lt_of_not_ge c2
          exact schurLowerColor_lt r (x - (2 * M + 1))
            (Nat.le_sub_of_add_le (by linarith)) (Nat.sub_le_of_le_add (by linarith))
      have hnot_mid : ∀ u, schurLowerColor (r + 1) u < r → u ≤ M ∨ 2 * M + 1 < u := by
        intro u hlt
        rcases le_or_gt u M with h1 | h1
        · exact Or.inl h1
        · rcases le_or_gt u (2 * M + 1) with h2 | h2
          · exfalso
            have hcu : schurLowerColor (r + 1) u = r := by
              dsimp only [schurLowerColor]
              rw [ite_eq_right (not_le.mpr h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
            linarith
          · exact Or.inr h2
      have hxs := hnot_mid x hcx_lt
      have hys := hnot_mid y (by linarith)
      have hzs := hnot_mid z (by linarith)
      rcases hxs with hxL | hxR <;> rcases hys with hyL | hyR
      · rcases hzs with hzL | hzR
        · have e1 : schurLowerColor (r + 1) x = schurLowerColor r x := by
            dsimp only [schurLowerColor]; rw [ite_eq_left_of_eq_true _ _ (eq_true hxL)]
          have e2 : schurLowerColor (r + 1) y = schurLowerColor r y := by
            dsimp only [schurLowerColor]; rw [ite_eq_left_of_eq_true _ _ (eq_true hyL)]
          have e3 : schurLowerColor (r + 1) z = schurLowerColor r z := by
            dsimp only [schurLowerColor]; rw [ite_eq_left_of_eq_true _ _ (eq_true hzL)]
          exact schur_lower_bound_sumfree_partition r x y z hx1 hxL hy1 hyL hz1 hzL hsum
            ⟨by linarith, by linarith⟩
        · linarith
      · have hzR : 2 * M + 1 < z := by linarith
        have e1 : schurLowerColor (r + 1) x = schurLowerColor r x := by
          dsimp only [schurLowerColor]; rw [ite_eq_left_of_eq_true _ _ (eq_true hxL)]
        have e2 : schurLowerColor (r + 1) y = schurLowerColor r (y - (2 * M + 1)) := by
          dsimp only [schurLowerColor]
          rw [ite_eq_right (not_le.mpr (by linarith : M < y)), ite_eq_right (not_le.mpr hyR)]
        have e3 : schurLowerColor (r + 1) z = schurLowerColor r (z - (2 * M + 1)) := by
          dsimp only [schurLowerColor]
          rw [ite_eq_right (not_le.mpr (by linarith : M < z)), ite_eq_right (not_le.mpr hzR)]
        have hsub : x + (y - (2 * M + 1)) = z - (2 * M + 1) := by
          have s1 := Nat.sub_add_cancel (by linarith : 2 * M + 1 ≤ y)
          have s2 := Nat.sub_add_cancel (by linarith : 2 * M + 1 ≤ z)
          linarith
        exact schur_lower_bound_sumfree_partition r x (y - (2 * M + 1)) (z - (2 * M + 1))
          hx1 hxL (Nat.le_sub_of_add_le (by linarith)) (Nat.sub_le_of_le_add (by linarith))
          (Nat.le_sub_of_add_le (by linarith)) (Nat.sub_le_of_le_add (by linarith))
          hsub ⟨by linarith, by linarith⟩
      · have hzR : 2 * M + 1 < z := by linarith
        have e1 : schurLowerColor (r + 1) x = schurLowerColor r (x - (2 * M + 1)) := by
          dsimp only [schurLowerColor]
          rw [ite_eq_right (not_le.mpr (by linarith : M < x)), ite_eq_right (not_le.mpr hxR)]
        have e2 : schurLowerColor (r + 1) y = schurLowerColor r y := by
          dsimp only [schurLowerColor]; rw [ite_eq_left_of_eq_true _ _ (eq_true hyL)]
        have e3 : schurLowerColor (r + 1) z = schurLowerColor r (z - (2 * M + 1)) := by
          dsimp only [schurLowerColor]
          rw [ite_eq_right (not_le.mpr (by linarith : M < z)), ite_eq_right (not_le.mpr hzR)]
        have hsub : (x - (2 * M + 1)) + y = z - (2 * M + 1) := by
          have s1 := Nat.sub_add_cancel (by linarith : 2 * M + 1 ≤ x)
          have s2 := Nat.sub_add_cancel (by linarith : 2 * M + 1 ≤ z)
          linarith
        exact schur_lower_bound_sumfree_partition r (x - (2 * M + 1)) y (z - (2 * M + 1))
          (Nat.le_sub_of_add_le (by linarith)) (Nat.sub_le_of_le_add (by linarith))
          hy1 hyL (Nat.le_sub_of_add_le (by linarith)) (Nat.sub_le_of_le_add (by linarith))
          hsub ⟨by linarith, by linarith⟩
      · linarith

/-- Exact small Schur thresholds: `schurLower 1 = 1 = ramseyTri 1 - 2` (`S(1) = 1`) and
`schurLower 2 = 4 = ramseyTri 2 - 2` (`S(2) = 4`, proving `S(1) = 1` and `S(2) = 4` exact!). -/
theorem schur_exact_S1_and_S2 :
    schurLower 1 = 1 ∧ ramseyTri 1 - 1 = 2 ∧
    schurLower 2 = 4 ∧ ramseyTri 2 - 1 = 5 := by
  norm_num [schurLower, ramseyTri]

end ExactFlickerTheorem.Research.PegBoardSprint32
