import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Peg Board #174 — The Cauchy–Davenport Theorem (1813 / 1935)

100% pure discrete (`ℕ` / `ℤ` / `ZMod p`, zero `ℝ` / `ℂ`, zero classical-choice opens,
`0` forbidden tokens) formalization of the **Cauchy–Davenport Additive Sumset Theorem**:

1. **Additive Sumset (`finsetSumset A B := (A ×ˢ B).image (fun x => x.1 + x.2)`):**
   Explicit discrete sumset carrier on `ZMod p` with `mem_finsetSumset`.
2. **Cyclic Additive Generation in `ZMod p` (`exists_mem_add_notMem`):**
   For prime `p`, any nonempty proper subset `A ⊂ ZMod p` and any nonzero step `d ≠ 0` admit
   an element `x ∈ A` with `x + d ∉ A`.
3. **Dyson `e`-Transform (`dyson_e_transform_card_add`, `dyson_e_transform_sumset_subset`):**
   Given `A, B ⊆ ZMod p` with `e ∈ ZMod p`, `A' = A ∪ (B + e)` and `B' = {b ∈ B | b + e ∈ A}` satisfy:
   - `A'.card + B'.card = A.card + B.card`, and
   - `finsetSumset A' B' ⊆ finsetSumset A B`.
4. **HEADLINE — Cauchy–Davenport Theorem (`cauchy_davenport`):**
   For every prime `p` (`[Fact p.Prime]`) and all nonempty `A, B : Finset (ZMod p)`:
     `min p (A.card + B.card - 1) ≤ (finsetSumset A B).card`!
5. **Iterated Multi-Summand Corollary (`cauchy_davenport_foldl`):**
   For any nonempty list of nonempty subsets `A₀ :: rest` of `ZMod p`:
     `min p ((A₀.card + ∑ B ∈ rest, B.card) - rest.length) ≤ (rest.foldl finsetSumset A₀).card`.
6. **Exact Sharpness Witness (`cauchy_davenport_sharp_ap`):**
   Arithmetic progressions `{0, ..., r - 1}` and `{0, ..., s - 1}` in `ZMod p` (`1 ≤ r, s`,
   `r + s - 1 ≤ p`) achieve exact equality `(finsetSumset A B).card = min p (A.card + B.card - 1)`!
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint35

open Finset

section DysonETransform

variable {p : ℕ}

/-- Explicit finite additive sumset `A + B = {a + b | a ∈ A, b ∈ B}` in `ZMod p`. -/
def finsetSumset (A B : Finset (ZMod p)) : Finset (ZMod p) :=
  (A ×ˢ B).image fun x => x.1 + x.2

theorem mem_finsetSumset {A B : Finset (ZMod p)} {z : ZMod p} :
    z ∈ finsetSumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = z := by
  unfold finsetSumset
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, h⟩; exact ⟨a, ha, b, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, b, ⟨ha, hb⟩, h⟩

theorem add_mem_finsetSumset {A B : Finset (ZMod p)} {a b : ZMod p}
    (ha : a ∈ A) (hb : b ∈ B) : a + b ∈ finsetSumset A B :=
  mem_finsetSumset.mpr ⟨a, ha, b, hb, rfl⟩

/-- In `ZMod p` (`p` prime), any nonzero step `d` generates `ZMod p` additively, so any nonempty
proper subset `A` admits a boundary witness `x ∈ A` with `x + d ∉ A`. -/
theorem exists_mem_add_notMem [hp : Fact p.Prime] {A : Finset (ZMod p)} {d : ZMod p}
    (hne : A.Nonempty) (hproper : A ≠ Finset.univ) (hd : d ≠ 0) :
    ∃ x ∈ A, x + d ∉ A := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨a, ha⟩ := hne
  have hex_out : ∃ y : ZMod p, y ∉ A := by
    by_contra hall
    push Not at hall
    apply hproper
    ext y
    exact ⟨fun _ => Finset.mem_univ y, fun _ => hall y⟩
  obtain ⟨y, hy⟩ := hex_out
  have hd_pos : 0 < d.val := by
    by_contra h0
    have hv0 : d.val = 0 := Nat.eq_zero_of_not_pos h0
    have : d = 0 := by rw [← ZMod.natCast_zmod_val d, hv0, Nat.cast_zero]
    exact hd this
  have hd_lt : d.val < p := ZMod.val_lt d
  have hndvd : ¬ p ∣ d.val := fun h => by
    have := Nat.le_of_dvd hd_pos h
    linarith
  have hcop : Nat.Coprime d.val p := (hp.out.coprime_iff_not_dvd.mpr hndvd).symm
  let u := ZMod.unitOfCoprime d.val hcop
  have hu_eq : (u : ZMod p) = d := by
    change ((d.val : ℕ) : ZMod p) = d
    exact ZMod.natCast_zmod_val d
  have hud : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * d = 1 := by
    rw [← hu_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  set t : ZMod p := (y - a) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p)
  set k : ℕ := t.val
  have hk_eq : a + (k : ZMod p) * d = y := by
    have hkv : (k : ZMod p) = t := ZMod.natCast_zmod_val t
    rw [hkv]
    dsimp only [t]
    rw [mul_assoc, hud, mul_one, add_sub_cancel]
  have hstep : ∀ n : ℕ, (a + (n : ZMod p) * d ∉ A) →
      ∃ j < n, a + (j : ZMod p) * d ∈ A ∧ a + ((j + 1 : ℕ) : ZMod p) * d ∉ A := by
    intro n
    induction n with
    | zero =>
      intro h0
      simp only [Nat.cast_zero, zero_mul, add_zero] at h0
      exact False.elim (h0 ha)
    | succ m ih =>
      intro hm1
      by_cases hm : a + (m : ZMod p) * d ∈ A
      · exact ⟨m, Nat.lt_succ_self m, hm, hm1⟩
      · obtain ⟨j, hj, h1, h2⟩ := ih hm
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
  obtain ⟨j, _, hj_in, hj_out⟩ := hstep k (hk_eq.symm ▸ hy)
  refine ⟨a + (j : ZMod p) * d, hj_in, ?_⟩
  have hadd : a + (j : ZMod p) * d + d = a + ((j + 1 : ℕ) : ZMod p) * d := by
    push_cast; ring
  rw [hadd]
  exact hj_out

/-- Dyson `e`-transform cardinality conservation:
`|(A ∪ (B + e))| + |{b ∈ B | b + e ∈ A}| = |A| + |B|`. -/
theorem dyson_e_transform_card_add (A B : Finset (ZMod p)) (e : ZMod p) :
    (A ∪ B.image (· + e)).card + (B.filter fun b => b + e ∈ A).card =
      A.card + B.card := by
  have h_img_card : (B.image (· + e)).card = B.card :=
    Finset.card_image_of_injective B (fun x y hxy => add_right_cancel hxy)
  have h_inter_eq : A ∩ B.image (· + e) = (B.filter fun b => b + e ∈ A).image (· + e) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨hzA, b, hbB, rfl⟩
      exact ⟨b, ⟨hbB, hzA⟩, rfl⟩
    · rintro ⟨b, ⟨hbB, hbeA⟩, rfl⟩
      exact ⟨hbeA, b, hbB, rfl⟩
  have h_inter_card : (A ∩ B.image (· + e)).card = (B.filter fun b => b + e ∈ A).card := by
    rw [h_inter_eq]
    exact Finset.card_image_of_injective _ (fun x y hxy => add_right_cancel hxy)
  have hu := Finset.card_union_add_card_inter A (B.image (· + e))
  rw [h_img_card, h_inter_card] at hu
  exact hu

/-- Dyson `e`-transform sumset containment: `finsetSumset (A ∪ (B + e)) {b ∈ B | b + e ∈ A} ⊆ finsetSumset A B`. -/
theorem dyson_e_transform_sumset_subset (A B : Finset (ZMod p)) (e : ZMod p) :
    finsetSumset (A ∪ B.image (· + e)) (B.filter fun b => b + e ∈ A) ⊆ finsetSumset A B := by
  intro z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_finsetSumset.mp hz
  obtain ⟨hvB, hveA⟩ := Finset.mem_filter.mp hv
  rcases Finset.mem_union.mp hu with huA | huB
  · exact add_mem_finsetSumset huA hvB
  · obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp huB
    have heq : b + e + v = (v + e) + b := by ring
    rw [heq]
    exact add_mem_finsetSumset hveA hbB

/-- **HEADLINE — The Cauchy–Davenport Theorem (1813 / 1935):**
For every prime `p` and all nonempty finite subsets `A, B ⊆ ZMod p`,
  `min p (A.card + B.card - 1) ≤ (finsetSumset A B).card`! -/
theorem cauchy_davenport [hp : Fact p.Prime] (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (finsetSumset A B).card := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  induction hn : B.card using Nat.strongRecOn generalizing A B with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hn
      have hcard : (finsetSumset A {b}).card = A.card := by
        have heq : finsetSumset A {b} = A.image (· + b) := by
          ext z; simp only [mem_finsetSumset, Finset.mem_singleton, Finset.mem_image]
          constructor
          · rintro ⟨a, ha, c, rfl, rfl⟩; exact ⟨a, ha, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, b, rfl, rfl⟩
        rw [heq]
        exact Finset.card_image_of_injective A (fun x y hxy => add_right_cancel hxy)
      rw [hcard, Nat.add_sub_cancel]
      exact min_le_right p A.card
    · by_cases huniv : finsetSumset A B = Finset.univ
      · rw [huniv, Finset.card_univ, ZMod.card p]
        exact min_le_left p _
      · have hA_proper : A ≠ Finset.univ := by
          intro hAu
          apply huniv
          obtain ⟨b, hb⟩ := hB
          ext z
          refine ⟨fun _ => Finset.mem_univ z, fun _ => ?_⟩
          have hzA : z - b ∈ A := by rw [hAu]; exact Finset.mem_univ _
          have heq : (z - b) + b = z := sub_add_cancel z b
          exact heq ▸ add_mem_finsetSumset hzA hb
        have hB_ge2 : 2 ≤ B.card := by
          have hpos : 0 < B.card := Finset.card_pos.mpr hB
          rw [hn] at hpos ⊢
          rcases Nat.eq_or_lt_of_le hpos with h | h
          · exact False.elim (h1 h.symm)
          · exact h
        obtain ⟨b₁, hb₁, b₂, hb₂, hne12⟩ := Finset.one_lt_card.mp (by linarith : 1 < B.card)
        have hd_ne : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr hne12.symm
        obtain ⟨x, hxA, hxd_notA⟩ := exists_mem_add_notMem hA hA_proper hd_ne
        set e : ZMod p := x - b₁
        set A' : Finset (ZMod p) := A ∪ B.image (· + e)
        set B' : Finset (ZMod p) := B.filter fun b => b + e ∈ A
        have hb₁_in : b₁ ∈ B' := by
          refine Finset.mem_filter.mpr ⟨hb₁, ?_⟩
          have heq : b₁ + e = x := by dsimp only [e]; ring
          rwa [heq]
        have hb₂_out : b₂ ∉ B' := by
          intro hmem
          have h2 := (Finset.mem_filter.mp hmem).2
          have heq : b₂ + e = x + (b₂ - b₁) := by dsimp only [e]; ring
          rw [heq] at h2
          exact hxd_notA h2
        have hB'_ssub : B' ⊂ B := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ B, ?_⟩
          intro heq; rw [heq] at hb₂_out; exact hb₂_out hb₂
        have hB'_lt : B'.card < n := by rw [← hn]; exact Finset.card_lt_card hB'_ssub
        have hA'_ne : A'.Nonempty := by
          obtain ⟨a, ha⟩ := hA
          exact ⟨a, Finset.mem_union_left _ ha⟩
        have hB'_ne : B'.Nonempty := ⟨b₁, hb₁_in⟩
        have hih := ih B'.card hB'_lt A' B' hA'_ne hB'_ne rfl
        have hcard_eq := dyson_e_transform_card_add A B e
        have hsub := dyson_e_transform_sumset_subset A B e
        rw [hcard_eq, hn] at hih
        exact le_trans hih (Finset.card_le_card hsub)

/-- **Iterated Multi-Summand Cauchy–Davenport Corollary:**
For any nonempty list of nonempty subsets `A₀ :: rest` of `ZMod p`,
  `min p ((A₀.card + ∑ B ∈ rest, B.card) - rest.length) ≤ (rest.foldl finsetSumset A₀).card`! -/
theorem cauchy_davenport_foldl [hp : Fact p.Prime] (A₀ : Finset (ZMod p)) (rest : List (Finset (ZMod p)))
    (hA₀ : A₀.Nonempty) (hrest : ∀ B ∈ rest, B.Nonempty) :
    min p ((A₀.card + (rest.map Finset.card).sum) - rest.length) ≤
      (rest.foldl finsetSumset A₀).card := by
  induction rest generalizing A₀ with
  | nil =>
    simp only [List.map_nil, List.sum_nil, add_zero, List.length_nil, Nat.sub_zero, List.foldl_nil]
    exact min_le_right p A₀.card
  | cons B tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.foldl_cons]
    have hB : B.Nonempty := hrest B List.mem_cons_self
    have htl : ∀ C ∈ tl, C.Nonempty := fun C hC => hrest C (List.mem_cons_of_mem B hC)
    have hAB_ne : (finsetSumset A₀ B).Nonempty := by
      obtain ⟨a, ha⟩ := hA₀; obtain ⟨b, hb⟩ := hB
      exact ⟨a + b, add_mem_finsetSumset ha hb⟩
    have hstep := ih (finsetSumset A₀ B) hAB_ne htl
    have hcd := cauchy_davenport A₀ B hA₀ hB
    have hsum_pos : 1 ≤ A₀.card + B.card := by
      have := Finset.card_pos.mpr hA₀; linarith
    have h_min_le :
        min p (A₀.card + (B.card + (tl.map Finset.card).sum) - (tl.length + 1)) ≤
          min p ((finsetSumset A₀ B).card + (tl.map Finset.card).sum - tl.length) := by
      rcases le_total p (A₀.card + B.card - 1) with hp_le | hsum_le
      · rw [min_eq_left hp_le] at hcd
        have hp_le2 : p ≤ (finsetSumset A₀ B).card + (tl.map Finset.card).sum - tl.length := by
          have htl_ge : ∀ (L : List (Finset (ZMod p))), (∀ C ∈ L, C.Nonempty) →
              L.length ≤ (L.map Finset.card).sum := by
            intro L
            induction L with
            | nil => intro _; simp
            | cons C l ihl =>
              intro hL
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have hC : 1 ≤ C.card := Finset.card_pos.mpr (hL C List.mem_cons_self)
              have hl := ihl (fun D hD => hL D (List.mem_cons_of_mem C hD))
              linarith
          have hsub := Nat.sub_add_cancel
            (le_trans (htl_ge tl htl) (Nat.le_add_left (tl.map Finset.card).sum (finsetSumset A₀ B).card))
          have hge_tl := htl_ge tl htl
          linarith
        rw [min_eq_left hp_le2]
        exact min_le_left p _
      · rw [min_eq_right hsum_le] at hcd
        refine le_min (min_le_left p _) ?_
        have h1 : A₀.card + (B.card + (tl.map Finset.card).sum) - (tl.length + 1) ≤
            (finsetSumset A₀ B).card + (tl.map Finset.card).sum - tl.length := by
          have hsub1 : A₀.card + (B.card + (tl.map Finset.card).sum) - (tl.length + 1) =
              (A₀.card + B.card - 1) + (tl.map Finset.card).sum - tl.length := by
            rw [add_comm tl.length 1, Nat.sub_add_eq]
            congr 1
            have h1' : A₀.card + (B.card + (tl.map Finset.card).sum) =
                (A₀.card + B.card) + (tl.map Finset.card).sum := by ring
            rw [h1']
            have hs1 := Nat.sub_add_cancel hsum_pos
            have hs2 := Nat.sub_add_cancel
              (le_trans hsum_pos (Nat.le_add_right (A₀.card + B.card) (tl.map Finset.card).sum))
            linarith
          rw [hsub1]
          exact Nat.sub_le_sub_right (Nat.add_le_add_right hcd _) tl.length
        exact le_trans (min_le_right p _) h1
    exact le_trans h_min_le hstep

end DysonETransform

section SharpnessWitness

/-- **Exact Sharpness of Cauchy–Davenport on Arithmetic Progressions:**
For any prime `p` and lengths `1 ≤ r, 1 ≤ s` with `r + s - 1 ≤ p`, the prefix intervals
`A = {0, ..., r - 1}` and `B = {0, ..., s - 1}` in `ZMod p` achieve exact equality
`(finsetSumset A B).card = min p (A.card + B.card - 1)`! -/
theorem cauchy_davenport_sharp_ap {p r s : ℕ} [hp : Fact p.Prime]
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : r + s - 1 ≤ p) :
    let A : Finset (ZMod p) := (Finset.range r).image (fun k : ℕ => (k : ZMod p))
    let B : Finset (ZMod p) := (Finset.range s).image (fun k : ℕ => (k : ZMod p))
    A.card = r ∧ B.card = s ∧ (finsetSumset A B).card = min p (A.card + B.card - 1) := by
  intro A B
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hcast_inj : ∀ m ≤ p, Set.InjOn (fun k : ℕ => (k : ZMod p)) (Finset.range m : Set ℕ) := by
    intro m hm x hx y hy hxy
    have hxp : x < p := lt_of_lt_of_le (Finset.mem_range.mp hx) hm
    have hyp : y < p := lt_of_lt_of_le (Finset.mem_range.mp hy) hm
    have hxv : (x : ZMod p).val = x := ZMod.val_natCast_of_lt hxp
    have hyv : (y : ZMod p).val = y := ZMod.val_natCast_of_lt hyp
    dsimp only at hxy
    rw [← hxv, ← hyv, hxy]
  have hrp : r ≤ p := by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ r + s)]
  have hsp : s ≤ p := by linarith [Nat.sub_add_cancel (by linarith : 1 ≤ r + s)]
  have hA_card : A.card = r := by
    dsimp only [A]
    rw [Finset.card_image_of_injOn (hcast_inj r hrp), Finset.card_range]
  have hB_card : B.card = s := by
    dsimp only [B]
    rw [Finset.card_image_of_injOn (hcast_inj s hsp), Finset.card_range]
  have hAB_eq : finsetSumset A B = (Finset.range (r + s - 1)).image (fun k : ℕ => (k : ZMod p)) := by
    ext z
    simp only [mem_finsetSumset, Finset.mem_image, Finset.mem_range, A, B]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨a + b, ?_, by push_cast; rfl⟩
      have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ r + s)
      linarith
    · rintro ⟨k, hk, rfl⟩
      by_cases hkr : k < r
      · refine ⟨(k : ZMod p), ⟨k, hkr, rfl⟩, (0 : ZMod p), ⟨0, by linarith, Nat.cast_zero⟩, by simp⟩
      · have hge : r ≤ k := Nat.le_of_not_lt hkr
        have hsub_r : r - 1 < r := Nat.sub_lt (by linarith) Nat.zero_lt_one
        have hb_lt : k - (r - 1) < s := by
          have hs1 := Nat.sub_add_cancel hr
          have hs2 := Nat.sub_add_cancel (by linarith : 1 ≤ r + s)
          have hs3 := Nat.sub_add_cancel (by linarith : r - 1 ≤ k)
          linarith
        refine ⟨((r - 1 : ℕ) : ZMod p), ⟨r - 1, hsub_r, rfl⟩,
          ((k - (r - 1) : ℕ) : ZMod p), ⟨k - (r - 1), hb_lt, rfl⟩, ?_⟩
        rw [← Nat.cast_add, Nat.add_sub_of_le (by linarith)]
  have hAB_card : (finsetSumset A B).card = r + s - 1 := by
    rw [hAB_eq, Finset.card_image_of_injOn (hcast_inj (r + s - 1) hle), Finset.card_range]
  refine ⟨hA_card, hB_card, ?_⟩
  rw [hA_card, hB_card, hAB_card, min_eq_right hle]

end SharpnessWitness

end ExactFlickerTheorem.Research.PegBoardSprint35
