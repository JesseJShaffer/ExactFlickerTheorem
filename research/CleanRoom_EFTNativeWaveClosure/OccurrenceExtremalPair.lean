module

public import OccurrenceRungBudget

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section



/-- A section of the open square shell. Both ends of the product test
use only the two source values and the shell endpoints. -/
def extremalPair (N U A a b : ℕ) : Prop :=
  N < a*b ∧ a*b ≤ A ∧ a*b*min a b ≤ N*N ∧ U < a*b*max a b

instance extremalPairTest (N U A a b : ℕ) : Decidable (extremalPair N U A a b) := by
  unfold extremalPair
  infer_instance

theorem extremal_swap {N U A a b : ℕ} :
    extremalPair N U A a b ↔ extremalPair N U A b a := by
  unfold extremalPair
  rw [mul_comm a b,min_comm a b,max_comm a b]

theorem extremal_product_bounds {N U A a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (h : extremalPair N U A a b) :
    U*min a b < (a*b)^2 ∧ (a*b)^2 ≤ N^3 := by
  have hmin : 0 < min a b := by
    have he := Nat.zero_lt_of_lt h.1
    exact lt_min (Nat.pos_of_mul_pos_right he) (Nat.pos_of_mul_pos_left he)
  have eq : a*b*min a b*max a b = (a*b)^2 := by
    rw [mul_assoc, min_mul_max, pow_two]
  constructor
  · have hh := Nat.mul_lt_mul_of_pos_right h.2.2.2 hmin
    rw [mul_right_comm (a*b),eq] at hh
    exact hh
  · rw [← eq, pow_succ, pow_two]
    exact Nat.mul_le_mul h.2.2.1 (max_le ha hb)

theorem extremal_between {N U A a b c : ℕ} (hl : N*N < a*b*c)
    (hu : a*b*c ≤ U) (h : extremalPair N U A a b) :
    min a b < c ∧ c < max a b :=
  ⟨lt_of_not_ge fun hh => hl.not_ge ((Nat.mul_le_mul_left _ hh).trans h.2.2.1),
   lt_of_not_ge fun hh => h.2.2.2.not_ge ((Nat.mul_le_mul_left _ hh).trans hu)⟩

theorem extremal_conflict {N U A a b c : ℕ} (hl : N*N < a*b*c)
    (hu : a*b*c ≤ U) (h : extremalPair N U A a b) :
    ¬ extremalPair N U A a c := by
  intro h'
  have ht := extremal_between hl hu h
  rw [mul_right_comm] at hl hu
  have hs := extremal_between hl hu h'
  rcases le_total a b with hab|hab
  · rw [min_eq_left hab,max_eq_right hab] at ht
    exact hs.2.not_ge (max_le hab ht.2.le)
  · rw [min_eq_right hab,max_eq_left hab] at ht
    exact hs.1.not_ge (le_min hab ht.1.le)

def extremalRefund (N U Q B C A a b : ℕ) : ℤ :=
  if extremalPair N U A a b then
    if U < a*b*Q^2 then 2 * rungUnit B C
    else min (2 * rungUnit B C) (rungFee U B C (U / (a*b)))
  else 0

theorem extremal_cap {N U Q B C A a b : ℕ} (hm : 0 ≤ rungUnit B C) :
    extremalRefund N U Q B C A a b ≤ 2 * rungUnit B C := by
  unfold extremalRefund
  split
  · split
    · exact le_rfl
    · exact min_le_left _ _
  · linarith only [hm]

theorem extremal_zero {N U Q B C A a b : ℕ} (h : ¬ extremalPair N U A a b) :
    extremalRefund N U Q B C A a b = 0 := by
  unfold extremalRefund
  exact ite_eq_right h

theorem extremal_three {N U Q B C A a b c : ℕ}
    (hm : 0 ≤ rungUnit B C) (hl : N*N < a*b*c) (hu : a*b*c ≤ U) :
    occurrencePairSum (extremalRefund N U Q B C A) [a,b,c] ≤ 2 * rungUnit B C := by
  simp only [occurrencePairSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  by_cases h : extremalPair N U A a b
  · have h' := extremal_swap.mp h
    have hc := extremal_conflict hl hu h
    rw [mul_comm a b] at hl hu
    rw [extremal_zero hc,extremal_zero (extremal_conflict hl hu h'),add_zero,add_zero]
    exact extremal_cap hm
  rw [extremal_zero h,zero_add]
  by_cases g : extremalPair N U A a c
  · have hh : c*a*b = a*b*c := by ac_rfl
    rw [← hh] at hl hu
    have hf := extremal_conflict hl hu (extremal_swap.mp g)
    rw [extremal_zero (mt extremal_swap.mp hf),add_zero]
    exact extremal_cap hm
  rw [extremal_zero g,zero_add]
  exact extremal_cap hm



/-- On four occurrences every refund is paid from its own complementary pair. -/
theorem extremal_four_charge {N U Q B C A a b c d : ℕ}
    (ha : Q ≤ a) (hb : Q ≤ b) (hc : Q ≤ c) (hd : Q ≤ d)
    (hN : a ≤ N) (hN' : b ≤ N) (hu : a*b*(c*d) ≤ U) :
    extremalRefund N U Q B C A a b ≤ shortCharge N U Q B C c d := by
  by_cases hp : extremalPair N U A a b
  · have hcd : Q^2 ≤ c*d := by rw [pow_two]; exact Nat.mul_le_mul hc hd
    have hs : c*d < max a b := lt_of_not_ge fun h =>
      hp.2.2.2.not_ge ((Nat.mul_le_mul_left _ h).trans hu)
    have ht : c*d ≤ N := hs.le.trans (max_le hN hN')
    have h3 : Q^3 ≤ a*b := by
      rw [pow_succ',← min_mul_max a b]
      exact Nat.mul_le_mul (le_min ha hb) (hcd.trans hs.le)
    have hz : c*d*Q^3 ≤ U := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_right _ h3).trans hu
    have hg := (Nat.mul_le_mul_left (a*b) hcd).trans hu
    unfold shortCharge extremalRefund
    rw [ite_eq_left hp, ite_eq_right (not_lt.mpr hg), ite_eq_left ⟨ht,hz⟩]
    apply (min_le_right _ _).trans
    apply rungFee_antitone
    exact (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt hp.1)).mpr (by rw [mul_comm]; exact hu)
  rw [extremal_zero hp]
  exact shortCharge_nonneg _ _ _ _ _ _ _

theorem extremal_four {N U Q B C A a b c d : ℕ}
    (ha : Q ≤ a ∧ a ≤ N) (hb : Q ≤ b ∧ b ≤ N)
    (hc : Q ≤ c ∧ c ≤ N) (hd : Q ≤ d ∧ d ≤ N)
    (hu : a*b*c*d ≤ U) :
    occurrencePairSum (extremalRefund N U Q B C A) [a,b,c,d] ≤
      occurrencePairSum (shortCharge N U Q B C) [a,b,c,d] := by
  have hab := extremal_four_charge (A := A) (B := B) (C := C)
    ha.1 hb.1 hc.1 hd.1 ha.2 hb.2 (show a*b*(c*d) ≤ U by convert hu using 1; ac_rfl)
  have hac := extremal_four_charge (A := A) (B := B) (C := C)
    ha.1 hc.1 hb.1 hd.1 ha.2 hc.2 (show a*c*(b*d) ≤ U by convert hu using 1; ac_rfl)
  have had := extremal_four_charge (A := A) (B := B) (C := C)
    ha.1 hd.1 hb.1 hc.1 ha.2 hd.2 (show a*d*(b*c) ≤ U by convert hu using 1; ac_rfl)
  have hbc := extremal_four_charge (A := A) (B := B) (C := C)
    hb.1 hc.1 ha.1 hd.1 hb.2 hc.2 (show b*c*(a*d) ≤ U by convert hu using 1; ac_rfl)
  have hbd := extremal_four_charge (A := A) (B := B) (C := C)
    hb.1 hd.1 ha.1 hc.1 hb.2 hd.2 (show b*d*(a*c) ≤ U by convert hu using 1; ac_rfl)
  have hcd := extremal_four_charge (A := A) (B := B) (C := C)
    hc.1 hd.1 ha.1 hb.1 hc.2 hd.2 (show c*d*(a*b) ≤ U by convert hu using 1; ac_rfl)
  simp only [occurrencePairSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  linarith only [hab,hac,had,hbc,hbd,hcd]


end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
