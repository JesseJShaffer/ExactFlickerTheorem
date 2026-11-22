import Goldbach.Research.PairedContinuation.CofactorWindow

/-! Bisection takes place on the target coordinate. Every child keeps the
whole reflected upper interval for lower donors from 3 through K. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

/-- Union envelope for integer targets l ≤ E < h and donors 3 ≤ a ≤ K. -/
def productEnvelope (P : Finset ℕ) (K l h : ℕ) : Finset ℕ :=
  P.filter fun n => l-K ≤ n ∧ n ≤ h-4

theorem productEnvelope_mono (P : Finset ℕ) (K : ℕ) {l h L H : ℕ}
    (hL : L ≤ l) (hH : h ≤ H) : productEnvelope P K l h ⊆ productEnvelope P K L H := by
  intro x hx
  obtain ⟨hP, h₁, h₂⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hP, by omega, by omega⟩

/-- Try the supplied primorial grids in order, using the integer midpoint
when the interval contains none of their proposed interior cuts. -/
def gridCut (l h : ℕ) : List ℕ → ℕ
  | [] => (l+h)/2
  | d::ds =>
    let m := (l+h)/(2*d)*d
    if l < m ∧ m < h then m else gridCut l h ds

theorem gridCut_inside {l h : ℕ} (hw : l+1 < h) (grids : List ℕ) :
    l < gridCut l h grids ∧ gridCut l h grids < h := by
  induction grids with
  | nil => dsimp [gridCut]; omega
  | cons d ds ih =>
    simp only [gridCut]
    split
    · assumption
    · exact ih

/-- Check a capacity on the enclosing interval first, then on both children
if needed. The depth limit makes the computation directly executable. -/
def bisectProductCap (P : Finset ℕ) (K k : ℕ) (grids : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, l, h => decide ((productEnvelope P K l h).card ≤ k)
  | fuel+1, l, h =>
    if (productEnvelope P K l h).card ≤ k then true else
      let m := gridCut l h grids
      bisectProductCap P K k grids fuel l m && bisectProductCap P K k grids fuel m h

/-- The reported cap applies at every original target, including either
side of a primorial cut and every donor whose reflection crosses that cut. -/
theorem bisectProductCap_sound {P : Finset ℕ} {K k l h E : ℕ} {grids : List ℕ} {fuel : ℕ}
    (hl : l ≤ E) (hh : E < h) (ok : bisectProductCap P K k grids fuel l h = true) :
    (productEnvelope P K E (E+1)).card ≤ k := by
  have mono := Finset.card_le_card (productEnvelope_mono P K hl (Nat.succ_le_of_lt hh))
  induction fuel generalizing l h with
  | zero => exact mono.trans (of_decide_eq_true ok)
  | succ f ih =>
    rw [bisectProductCap] at ok
    split at ok
    · exact mono.trans (by assumption)
    · rw [Bool.and_eq_true] at ok
      obtain ⟨left, right⟩ := ok
      by_cases old : E < gridCut l h grids
      · exact ih hl old left (Finset.card_le_card (productEnvelope_mono P K hl old))
      · exact ih (le_of_not_gt old) hh right
          (Finset.card_le_card (productEnvelope_mono P K (le_of_not_gt old) hh))

/-- Finite convergence. If every point meets the exact cap, subdivision
finishes by depth h-l. A violating point persists by soundness. -/
theorem bisectProductCap_complete {P : Finset ℕ} {K k : ℕ} (grids : List ℕ)
    {fuel l h : ℕ} (hn : l < h) (hf : h-l ≤ fuel)
    (points : ∀ E, l ≤ E → E < h → (productEnvelope P K E (E+1)).card ≤ k) :
    bisectProductCap P K k grids fuel l h = true := by
  induction fuel generalizing l h with
  | zero => omega
  | succ f ih =>
    rw [bisectProductCap]
    split
    · rfl
    · rename_i large
      have width : l+1 < h := by
        by_contra! small
        have eqn : h = l+1 := by omega
        exact large (eqn ▸ points l le_rfl hn)
      obtain ⟨hl, hh⟩ := gridCut_inside width grids
      rw [Bool.and_eq_true]
      exact ⟨ih hl (by omega) (fun E h₁ h₂ => points E h₁ (h₂.trans hh)),
        ih hh (by omega) (fun E h₁ h₂ => points E (hl.le.trans h₁) h₂)⟩

/-- A prescribed lower bank has at least its size minus the certified
leaf capacity in paired FTDM winners. All input reads on its upper side
stop strictly before z. -/
theorem bisected_frame_budget {A E z L H K k l h fuel : ℕ} {grids : List ℕ} (C : Finset ℕ)
    (hA : 0 < A) (hz : 0 < z) (floor : H/z < z^2) (hl : l ≤ E) (hh : E < h)
    (tree : bisectProductCap (upperProducts z L H) K k grids fuel l h = true)
    (bank : ∀ a ∈ C, a.Prime ∧ 3 ≤ a ∧ a ≤ K ∧ a ≤ E/2 ∧ L ≤ E-a ∧
      E-a ≤ H ∧ earlierOwnersClear A z (E-a)) :
    C.card ≤ ((FlickerFTDMTransmission.frameWinners A E).filter fun a => a ≤ K).card + k := by
  have b := frame_product_budget (l := E-K) (u := E+1-4) C hA hz floor (fun a ha => by
    obtain ⟨hp, h₃, hK, hm, hL, hH, clear⟩ := bank a ha
    exact ⟨hp, hm, hL, hH, by omega, by omega, clear⟩)
  have cap := bisectProductCap_sound hl hh tree
  rw [productEnvelope] at cap
  have sub : (C.filter fun a => a ∈ FlickerFTDMTransmission.frameWinners A E) ⊆
      (FlickerFTDMTransmission.frameWinners A E).filter fun a => a ≤ K := by
    intro a ha
    obtain ⟨hC, hit⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hit, (bank a hC).2.2.1⟩
  exact b.trans (Nat.add_le_add (Finset.card_le_card sub) cap)

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
