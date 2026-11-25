import Goldbach.Research.PairedContinuation.CofactorWindow

/-! Bisection takes place on the target coordinate. Every child keeps the
whole reflected upper interval for lower donors from 3 through K.
Renamed from duplicate `PairedContinuation.PrimorialBisection` per
`Astra_Deferred_Goldbach_Patch_v1_13_1.md` and cleaned of executable decision gates. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

/-- Union envelope for integer targets l ≤ E < h and donors 3 ≤ a ≤ K. -/
def productEnvelope (P : Finset ℕ) (K l h : ℕ) : Finset ℕ :=
  P.filter fun n => l - K ≤ n ∧ n ≤ h - 4

theorem productEnvelope_mono (P : Finset ℕ) (K : ℕ) {l h L H : ℕ}
    (hL : L ≤ l) (hH : h ≤ H) : productEnvelope P K l h ⊆ productEnvelope P K L H := by
  intro x hx
  obtain ⟨hP, h₁, h₂⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr
    ⟨hP, (Nat.sub_le_sub_right hL K).trans h₁, h₂.trans (Nat.sub_le_sub_right hH 4)⟩

/-- Try the supplied primorial grids in order, using the integer midpoint
when the interval contains none of their proposed interior cuts. -/
def gridCut (l h : ℕ) : List ℕ → ℕ
  | [] => (l + h) / 2
  | d :: ds =>
    let m := (l + h) / (2 * d) * d
    if l < m ∧ m < h then m else gridCut l h ds

theorem gridCut_inside {l h : ℕ} (hw : l + 1 < h) (grids : List ℕ) :
    l < gridCut l h grids ∧ gridCut l h grids < h := by
  induction grids with
  | nil =>
    dsimp [gridCut]
    have h2 : 0 < 2 := Nat.succ_pos 1
    have hlo : l < (l + h) / 2 := by
      have hmul : 2 * (l + 1) ≤ l + h := by linarith
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self l) ((Nat.le_div_iff_mul_le h2).mpr (by linarith))
    have hhi : (l + h) / 2 < h := (Nat.div_lt_iff_lt_mul h2).mpr (by linarith)
    exact ⟨hlo, hhi⟩
  | cons d ds ih =>
    simp only [gridCut]
    split
    · assumption
    · exact ih

/-- Check a capacity on the enclosing interval first, then on both children
if needed. Uses pure `Nat.ble` with zero decision tactics. -/
def bisectProductCap (P : Finset ℕ) (K k : ℕ) (grids : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, h => Nat.ble (productEnvelope P K l h).card k
  | fuel + 1, l, h =>
    if Nat.ble (productEnvelope P K l h).card k then true else
      let m := gridCut l h grids
      bisectProductCap P K k grids fuel l m && bisectProductCap P K k grids fuel m h

/-- The reported cap applies at every original target, including either
side of a primorial cut and every donor whose reflection crosses that cut. -/
theorem bisectProductCap_sound {P : Finset ℕ} {K k l h E : ℕ} {grids : List ℕ} {fuel : ℕ}
    (hl : l ≤ E) (hh : E < h) (ok : bisectProductCap P K k grids fuel l h = true) :
    (productEnvelope P K E (E + 1)).card ≤ k := by
  have mono := Finset.card_le_card (productEnvelope_mono P K hl (Nat.succ_le_of_lt hh))
  induction fuel generalizing l h with
  | zero => exact mono.trans (Nat.le_of_ble_eq_true ok)
  | succ f ih =>
    rw [bisectProductCap] at ok
    cases hle : Nat.ble (productEnvelope P K l h).card k with
    | true => exact mono.trans (Nat.le_of_ble_eq_true hle)
    | false =>
      rw [hle] at ok
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ok
      obtain ⟨left, right⟩ := ok
      by_cases old : E < gridCut l h grids
      · exact ih hl old left (Finset.card_le_card (productEnvelope_mono P K hl old))
      · exact ih (le_of_not_gt old) hh right
          (Finset.card_le_card (productEnvelope_mono P K (le_of_not_gt old) hh))

/-- Finite convergence. If every point meets the exact cap, subdivision
finishes by depth h - l. A violating point persists by soundness. -/
theorem bisectProductCap_complete {P : Finset ℕ} {K k : ℕ} (grids : List ℕ)
    {fuel l h : ℕ} (hn : l < h) (hf : h - l ≤ fuel)
    (points : ∀ E, l ≤ E → E < h → (productEnvelope P K E (E + 1)).card ≤ k) :
    bisectProductCap P K k grids fuel l h = true := by
  induction fuel generalizing l h with
  | zero =>
    have hsub : 0 < h - l := Nat.sub_pos_of_lt hn
    exact False.elim (Nat.not_lt_of_ge hf hsub)
  | succ f ih =>
    rw [bisectProductCap]
    cases hle : Nat.ble (productEnvelope P K l h).card k with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      have hgt : k < (productEnvelope P K l h).card := by
        cases Nat.lt_or_ge k (productEnvelope P K l h).card with
        | inl hlt => exact hlt
        | inr hge =>
          have ht : Nat.ble (productEnvelope P K l h).card k = true := Nat.ble_eq.mpr hge
          rw [ht] at hle
          exact Bool.noConfusion hle
      have width : l + 1 < h := by
        cases Nat.lt_or_ge (l + 1) h with
        | inl hlt => exact hlt
        | inr hge =>
          have eqn : h = l + 1 := Nat.le_antisymm hge hn
          have hpt := points l le_rfl hn
          rw [← eqn] at hpt
          exact False.elim (Nat.not_lt_of_ge hpt hgt)
      obtain ⟨hlc, hhc⟩ := gridCut_inside width grids
      have hf1 : gridCut l h grids - l ≤ f := by
        have hlt : gridCut l h grids - l < h - l :=
          Nat.sub_lt_sub_right (le_of_lt hlc) hhc
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hf)
      have hf2 : h - gridCut l h grids ≤ f := by
        have hlt : h - gridCut l h grids < h - l :=
          Nat.sub_lt_sub_left hn hlc
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hf)
      exact ⟨ih hlc hf1 (fun E h₁ h₂ => points E h₁ (h₂.trans hhc)),
        ih hhc hf2 (fun E h₁ h₂ => points E (hlc.le.trans h₁) h₂)⟩

/-- A prescribed lower bank has at least its size minus the certified
leaf capacity in paired FTDM winners. All input reads on its upper side
stop strictly before z. -/
theorem bisected_frame_budget {A E z L H K k l h fuel : ℕ} {grids : List ℕ} (C : Finset ℕ)
    (hA : 0 < A) (hz : 0 < z) (floor : H / z < z ^ 2) (hl : l ≤ E) (hh : E < h)
    (tree : bisectProductCap (upperProducts z L H) K k grids fuel l h = true)
    (bank : ∀ a ∈ C, a.Prime ∧ 3 ≤ a ∧ a ≤ K ∧ a ≤ E / 2 ∧ L ≤ E - a ∧
      E - a ≤ H ∧ earlierOwnersClear A z (E - a)) :
    C.card ≤ ((FlickerFTDMTransmission.frameWinners A E).filter fun a => a ≤ K).card + k := by
  have b := frame_product_budget (l := E - K) (u := E + 1 - 4) C hA hz floor (fun a ha => by
    obtain ⟨hp, h₃, hK, hm, hL, hH, clear⟩ := bank a ha
    have hE6 : 6 ≤ E := by
      have h1 := Nat.mul_le_mul_left 2 (h₃.trans hm)
      exact h1.trans (Nat.mul_div_le E 2)
    have hle_lo : E - K ≤ E - a := Nat.sub_le_sub_left hK E
    have hle_hi : E - a ≤ E + 1 - 4 := by
      have heq : E + 1 - 4 = E - 3 := by
        rw [Nat.sub_eq_of_eq_add]
        have := Nat.sub_add_cancel (Nat.le_trans (by norm_num : 3 ≤ 6) hE6)
        linarith
      rw [heq]
      exact Nat.sub_le_sub_left h₃ E
    exact ⟨hp, hm, hL, hH, hle_lo, hle_hi, clear⟩)
  have cap := bisectProductCap_sound hl hh tree
  rw [productEnvelope] at cap
  have sub : (C.filter fun a => a ∈ FlickerFTDMTransmission.frameWinners A E) ⊆
      (FlickerFTDMTransmission.frameWinners A E).filter fun a => a ≤ K := by
    intro a ha
    obtain ⟨hC, hit⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hit, (bank a hC).2.2.1⟩
  exact b.trans (Nat.add_le_add (Finset.card_le_card sub) cap)

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
