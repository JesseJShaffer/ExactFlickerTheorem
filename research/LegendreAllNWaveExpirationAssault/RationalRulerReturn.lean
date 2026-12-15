import Mathlib.Data.Rat.Floor
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

/-- Partition the fractional turns into L half-open bins. -/
theorem short_turn (s : ℚ) {L : ℕ} (hl : 0 < L) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ L ∧ ∃ h : ℤ, L*|(b:ℚ)*s-h| < 1 := by
  let f := fun i : ℕ => ⌊(L:ℚ) * Int.fract ((i:ℚ)*s)⌋₊
  have hm : Set.MapsTo f ↑(range (L+1)) ↑(range L) := by
    intro i _
    exact mem_range.mpr ((Nat.floor_lt' hl.ne').mpr (mul_lt_of_lt_one_right
      (by positivity : 0 < (L:ℚ)) (Int.fract_lt_one _)))
  obtain ⟨x,hx,y,hy,hd,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hm
  wlog hi : x < y generalizing x y
  · exact this y hy x hx hd.symm he.symm (lt_of_le_of_ne (le_of_not_gt hi) hd.symm)
  have uy := mem_range.mp hy
  refine ⟨y-x,by linarith [Nat.sub_add_cancel hi.le],
    (Nat.sub_le _ _).trans (Nat.le_of_lt_succ uy),⌊y*s⌋-⌊x*s⌋,?_⟩
  rw [Nat.cast_sub hi.le,Int.cast_sub,←abs_of_nonneg (Nat.cast_nonneg L : 0 ≤ (L:ℚ)),
    ←abs_mul,abs_lt]
  have hb (a : ℕ) :=
    Nat.floor_le (show 0 ≤ (L:ℚ)*Int.fract ((a:ℚ)*s) from
      mul_nonneg (by positivity) (Int.fract_nonneg _))
  have ht (a : ℕ) := Nat.lt_floor_add_one ((L:ℚ)*Int.fract ((a:ℚ)*s))
  have hv := congrArg (fun z : ℕ => (z:ℚ)) he
  unfold f at hv
  have he1 := congrArg (fun u => (L:ℚ)*u) (Int.floor_add_fract ((x:ℚ)*s))
  have he2 := congrArg (fun u => (L:ℚ)*u) (Int.floor_add_fract ((y:ℚ)*s))
  constructor <;> linarith only [he1,he2,hv,hb x,hb y,ht x,ht y]

theorem partial_rotation {e a : ℚ} {R : ℕ} (hr : 1 ≤ (R:ℚ)*e)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    ∃ m : ℕ, m ≤ R ∧ 0 ≤ a-m*e ∧ a-m*e < e := by
  have he : 0 < e := lt_of_not_ge fun h =>
    (show (R:ℚ)*e < 1 from lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) h) (by norm_num)).not_ge hr
  have hp := div_nonneg ha he.le
  have hh := (le_div_iff₀ he).mp (Nat.floor_le hp)
  refine ⟨⌊a/e⌋₊,?_,sub_nonneg.mpr hh,?_⟩
  · exact_mod_cast (show (⌊a/e⌋₊:ℚ) ≤ R from (Nat.floor_le hp).trans
      ((div_le_iff₀ he).mpr (hb.trans hr)))
  linarith only [(div_lt_iff₀ he).mp (Nat.lt_floor_add_one (a/e))]

theorem affine_turn {e : ℚ} {R : ℕ} (hr : 1 ≤ (R:ℚ)*|e|) (s : ℚ) :
    ∃ m : ℕ, m ≤ R ∧ ∃ h : ℤ, |s+m*e-h| ≤ |e| := by
  rcases le_total e 0 with hn|hp
  · rw [abs_of_nonpos hn] at hr ⊢
    obtain ⟨m,hm,ha,hb⟩ := partial_rotation hr (Int.fract_nonneg s) (Int.fract_lt_one s).le
    exact ⟨m,hm,⌊s⌋,abs_le.mpr (by constructor <;> linarith [Int.floor_add_fract s])⟩
  rw [abs_of_nonneg hp] at hr ⊢
  obtain ⟨m,hm,ha,hb⟩ := partial_rotation hr (sub_nonneg.mpr (Int.fract_lt_one s).le)
    (sub_le_self _ (Int.fract_nonneg s))
  refine ⟨m,hm,⌊s⌋+1,abs_le.mpr ?_⟩
  push_cast
  constructor <;> linarith [Int.floor_add_fract s]

/-- Either the slope is close to a short rational ray, or a positive
translation advances the ruler one slot with small phase error. -/
theorem ruler_return (s : ℚ) (W R : ℕ) {L : ℕ} (hl : 0 < L) :
    (∃ b : ℕ, 1 ≤ b ∧ b ≤ L ∧ ∃ h : ℤ, (R:ℚ)*|(b:ℚ)*(W*s)-h| < 1) ∨
    (∃ m : ℕ, m ≤ R*L ∧ ∃ d : ℤ, (L:ℚ)*|((W:ℚ)*m+1)*s-d| < 1) := by
  obtain ⟨b,hb,hu,h,hh⟩ := short_turn (W*s) hl
  rcases lt_or_ge ((R:ℚ)*|(b:ℚ)*(W*s)-h|) 1 with he|he
  · exact Or.inl ⟨b,hb,hu,h,he⟩
  obtain ⟨m,hm,d,hd⟩ := affine_turn he s
  refine Or.inr ⟨m*b,Nat.mul_le_mul hm hu,d+(m:ℤ)*h,?_⟩
  push_cast
  rw [show ((W:ℚ)*(m*b)+1)*s-(d+m*h) = s+m*((b:ℚ)*(W*s)-h)-d by ring]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg L)) hh
open Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge

theorem return_slot {G : Type*} {W : ℕ} {c : ℕ → G}
    (hc : ∀ i, c (i+W) = c i) (j m : ℕ) : c (j+(W*m+1)) = c (j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show j+(W*(m+1)+1) = j+(W*m+1)+W by ring,hc,ih]

theorem return_thirty (j m : ℕ) : crest30 (j+(30*m+1)) = crest30 (j+1) :=
  return_slot crest_period j m


end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
