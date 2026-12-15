import TurnGram
import TurnCompensation
import TurnDepth
import TurnHeadOnly
import TurnResidual
import TurnLag

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N W b x y : ℕ} {S : Finset ℕ}

def contactWeight (S : Finset ℕ) (x y : ℕ) : ℤ :=
  ∑ q ∈ struckLabels S x ∩ struckLabels S y, (q:ℤ)

theorem column_square_contacts (A S : Finset ℕ) (f : ℕ → ℤ) :
    columnSquare S (strikeMass f A) =
      ∑ x ∈ A, ∑ y ∈ A, contactWeight S x y * f x * f y := by
  simp only [columnSquare,strikeMass,strikeOn,sum_filter,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have he : struckLabels S x ∩ struckLabels S y =
      S.filter (fun q => q ∣ x ∧ q ∣ y) := by
    ext q
    simp [struckLabels,and_left_comm,and_assoc]
  rw [contactWeight,he,sum_filter,sum_mul,sum_mul]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : q ∣ x <;> by_cases h' : q ∣ y <;> simp [h,h',mul_assoc,mul_comm,mul_left_comm]

/-- A pair of distinct physical addresses has at most two common
    early labels. If both occur, the half-gap consists of their product
    times a multiplier no larger than the head, and both signs are local. -/
theorem two_contact_shape (hW : 2 ∣ W) (hb : N < (b+1)^3)
    (h1 : 1 ≤ b) (hc : b ≤ N.sqrt) (hs : S ⊆ gapPrimes b N.sqrt)
    (hx : x ∈ pulse1Survivors W N b) (hy : y ∈ pulse1Survivors W N b) (hl : x < y) :
    let T := struckLabels S x ∩ struckLabels S y
    let d := ∏ q ∈ T, q
    T.card ≤ 2 ∧ (1 < T.card →
      icbrtNat (N*N+2*N) < d ∧ (∃ k ∈ Icc 1 b, y = x+2*(d*k)) ∧
      lowerSign N x = lateValue N x ∧ lowerSign N y = lateValue N y) := by
  intro T d
  have hu := (mem_filter.mp hx).1
  obtain ⟨h,hh,he⟩ := lag_witness hW hu (mem_filter.mp hy).1 hl
  have ht : T ⊆ struckLabels S h := by
    unfold T
    rw [lag_labels ((mem_filter.mp hu).2.of_dvd_right hW) he]
    exact inter_subset_right
  obtain ⟨ha,hb'⟩ := lag_rank hs hb hh
  refine ⟨(card_le_card ht).trans ha,fun hm => ?_⟩
  have hm' : (struckLabels S h).card = 2 := le_antisymm ha
    (le_trans (show 2 ≤ T.card from hm) (card_le_card ht))
  have ht' : T = struckLabels S h := eq_of_subset_of_card_le ht (ha.trans hm)
  obtain ⟨hbig,k,hk,hprod⟩ := hb' hm'
  have hd : d = ∏ q ∈ struckLabels S h, q := by rw [←ht']
  refine ⟨hd.symm ▸ hbig, ⟨k,hk,by rw [hd,←hprod,he]⟩,?_,?_⟩
  · exact shared_lower_read hx hs hb h1 hc (hm.trans_le (card_le_card inter_subset_left))
  · exact shared_lower_read hy hs hb h1 hc (hm.trans_le (card_le_card inter_subset_right))

/-- The double contact channel is computed on the lower bank alone.
    Diagonal and single contacts retain both late bands. -/
def contactRead (S : Finset ℕ) (N x y : ℕ) : ℤ :=
  let T := struckLabels S x ∩ struckLabels S y
  if T.card = 0 then 0
  else if x = y ∨ T.card = 1 then contactWeight S x y * lateValue N x * lateValue N y
  else contactWeight S x y * lowerSign N x * lowerSign N y

theorem contact_read_exact (hW : 2 ∣ W) (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hc : b ≤ N.sqrt)
    (hs : S ⊆ gapPrimes b N.sqrt)
    (hx : x ∈ pulse1Survivors W N b) (hy : y ∈ pulse1Survivors W N b) :
    contactRead S N x y = contactWeight S x y * lateValue N x * lateValue N y := by
  dsimp only [contactRead]
  split
  · rename_i he
    simp [contactWeight,card_eq_zero.mp he]
  rename_i hn
  split
  · rfl
  rename_i hh
  obtain ⟨hne,hn1⟩ := not_or.mp hh
  have hm := lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hn) (Ne.symm hn1)
  rcases lt_or_gt_of_ne hne with hl|hl
  · obtain ⟨_,_,ha,he⟩ := (two_contact_shape hW hb h1 hc hs hx hy hl).2 hm
    rw [ha,he]
  rw [inter_comm] at hm
  obtain ⟨_,_,ha,he⟩ := (two_contact_shape hW hb h1 hc hs hy hx hl).2 hm
  rw [ha,he]

theorem turn_energy_contacts (hW : 2 ∣ W) (hb : N < (b+1)^3) (h1 : 1 ≤ b)
    (hc : b ≤ N.sqrt) :
    turnEnergy N W b = ∑ x ∈ pulse1Survivors W N b, ∑ y ∈ pulse1Survivors W N b,
      contactRead (gapPrimes b N.sqrt) N x y := by
  rw [turnEnergy,column_square_contacts]
  exact sum_congr rfl fun _ hx => sum_congr rfl fun _ hy =>
    (contact_read_exact hW hb h1 hc (Subset.refl _) hx hy).symm

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
