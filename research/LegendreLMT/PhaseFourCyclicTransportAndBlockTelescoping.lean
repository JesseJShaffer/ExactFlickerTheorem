module

public import PhaseThreeRankTwoSpecies

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

set_option autoImplicit false
@[expose] public section

/-- The integer quadratic form of the six-phase cyclic receiver. -/
def cyclicQ3 (x y : ℤ) : ℤ := 4 * (x*x - x*y + y*y)

theorem cyclicQ3_nonneg (x y : ℤ) : 0 ≤ cyclicQ3 x y := by
  unfold cyclicQ3
  nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]

theorem cyclicQ3_first_coordinate (x y : ℤ) :
    3*x*x ≤ cyclicQ3 x y := by
  unfold cyclicQ3
  nlinarith [sq_nonneg (x-2*y)]

theorem cyclicQ3_second_coordinate (x y : ℤ) :
    3*y*y ≤ cyclicQ3 x y := by
  unfold cyclicQ3
  nlinarith [sq_nonneg (2*x-y)]

theorem cyclicQ3_rotation (x y : ℤ) :
    cyclicQ3 y (y-x) = cyclicQ3 x y := by
  unfold cyclicQ3
  ring

/-- The cyclic norm is stable under each of the six common phase shifts. -/
theorem cyclicQ3_six_translate (x y : ℤ) :
    cyclicQ3 x y = cyclicQ3 y (y-x) ∧
    cyclicQ3 x y = cyclicQ3 (y-x) (-x) ∧
    cyclicQ3 x y = cyclicQ3 (-x) (-y) ∧
    cyclicQ3 x y = cyclicQ3 (-y) (x-y) ∧
    cyclicQ3 x y = cyclicQ3 (x-y) x := by
  unfold cyclicQ3
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

/-- Deleting the target source leaves the unnormalized difference unchanged. -/
theorem cyclic_leave_one_out {α : Type*} [DecidableEq α]
    (A : Finset α) (n : α) (t : α → ℤ) (hn : n ∈ A) :
    (((A.card - 1 : ℕ) : ℤ) * t n - ∑ a ∈ A.erase n, t a) =
      (A.card : ℤ) * t n - ∑ a ∈ A, t a := by
  have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨n, hn⟩
  have hc : (A.card - 1 : ℕ) + 1 = A.card := Nat.sub_add_cancel hpos
  have hc' : ((A.card - 1 : ℕ) : ℤ) + 1 = (A.card : ℤ) := by exact_mod_cast hc
  have hs := Finset.sum_erase_add A t hn
  rw [← hs, ← hc']
  ring

/-- Share one is whole; two is either pronic or chiral half; four is an
intersection of both partitions. -/
def kuramaLaneShare (i : Fin 9) : ℕ :=
  if i.1 = 0 then 1 else if i.1 ≤ 4 then 2 else 4

theorem kuramaLaneShare_cases (i : Fin 9) :
    kuramaLaneShare i = 1 ∨ kuramaLaneShare i = 2 ∨
      kuramaLaneShare i = 4 := by
  unfold kuramaLaneShare
  split_ifs <;> simp

/-- The nine-lane receiver uses the same full-source upper tick in every
projected lane. No independence between the two pronic halves is used. -/
theorem kurama_nine_lane_share_imbalance
    (C S wholeUpper : ℚ) (laneLower laneActual : Fin 9 → ℚ)
    (hwhole : C*S ≤ wholeUpper)
    (hlane : ∀ i, laneLower i ≤ laneActual i) :
    ∀ i : Fin 9,
      C*S + ((kuramaLaneShare i : ℚ) * laneLower i - wholeUpper)
        ≤ (kuramaLaneShare i : ℚ) * laneActual i := by
  intro i
  have hs : 0 ≤ (kuramaLaneShare i : ℚ) := Nat.cast_nonneg _
  nlinarith [mul_nonneg hs (sub_nonneg.mpr (hlane i))]

/-- A consecutive block of prefix differences telescopes exactly. The
prefix may be the head-prime price at any one of the five quotient windows. -/
theorem consecutive_head_prefix_telescope
    (f : ℕ → ℤ) (A B : ℕ) (hAB : A ≤ B) :
    (∑ a ∈ Finset.Ico A B, (f (a+1) - f a)) = f B - f A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
      rw [Finset.sum_Ico_succ_top hAB, ih]
      ring

/-- The five signed head windows have coefficients 1,2,1,-1,-2. -/
theorem five_window_head_telescope
    (F : Fin 5 → ℕ → ℤ) (A B : ℕ) (hAB : A ≤ B) :
    (∑ a ∈ Finset.Ico A B,
      ((F 0 (a+1)-F 0 a) + 2*(F 1 (a+1)-F 1 a) +
       (F 2 (a+1)-F 2 a) - (F 3 (a+1)-F 3 a) -
       2*(F 4 (a+1)-F 4 a))) =
    (F 0 B-F 0 A) + 2*(F 1 B-F 1 A) +
    (F 2 B-F 2 A) - (F 3 B-F 3 A) -
    2*(F 4 B-F 4 A) := by
  have h0 := consecutive_head_prefix_telescope (F 0) A B hAB
  have h1 := consecutive_head_prefix_telescope (F 1) A B hAB
  have h2 := consecutive_head_prefix_telescope (F 2) A B hAB
  have h3 := consecutive_head_prefix_telescope (F 3) A B hAB
  have h4 := consecutive_head_prefix_telescope (F 4) A B hAB
  calc
    _ = (∑ a ∈ Finset.Ico A B, (F 0 (a+1)-F 0 a)) +
        2*(∑ a ∈ Finset.Ico A B, (F 1 (a+1)-F 1 a)) +
        (∑ a ∈ Finset.Ico A B, (F 2 (a+1)-F 2 a)) -
        (∑ a ∈ Finset.Ico A B, (F 3 (a+1)-F 3 a)) -
        2*(∑ a ∈ Finset.Ico A B, (F 4 (a+1)-F 4 a)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
    _ = _ := by rw [h0, h1, h2, h3, h4]

/-- Exact rational source threshold at the stated factorial-bank parameters. -/
theorem full_block_source_threshold :
    (7 : ℚ)/30 - (59 : ℚ)/20 * 2 *
      (6573568213 / 31250000000000 : ℚ) *
      (((10054 / 10000 : ℚ)^2 + 1) /
       ((10054 / 10000 : ℚ)^2 - 1)) > 2879 / 1000000 := by
  norm_num

/-- A certified product-price lower bound plus the dyadic tick comparison
gives the exact multiplicative integer certificate at every shell index.
The product-price lower bound is an explicit input: ticks alone cannot
constrain four arbitrary prime-product values. -/
theorem dyadic_tick_product_bridge
    (m n k scale value S log2hi P₁ P₂ P₃ P₆ : ℕ)
    (hbit : m*log2hi ≤ scale*value*S)
    (hlog : 1 ≤ log2hi)
    (hprice : 2^((scale*value*S)*n) * (P₁ * P₆^2)^k ≤
      (P₂ * P₃^2)^k) :
    2^(m*n) * (P₁ * P₆^2)^k ≤
      (P₂ * P₃^2)^k := by
  have hm : m*n ≤ (m*log2hi)*n := by
    calc
      m*n = (m*n)*1 := by simp
      _ ≤ (m*n)*log2hi := Nat.mul_le_mul_left _ hlog
      _ = (m*log2hi)*n := by ring
  have hmn : m*n ≤ (scale*value*S)*n :=
    hm.trans (Nat.mul_le_mul_right n hbit)
  exact (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by norm_num) hmn)).trans hprice

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
