module

public import Goldbach.Research.JhObstruction.JhHeadPromotion
public import Goldbach.Research.JhObstruction.JhM6Split
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.FirstWave

@[expose] public section

/-- Promotion at fixed physical endpoints preserves signed spill exactly
    once the discarded source range is wholly in the early bank. -/
theorem vertical_source_sum {q Q z U : ℕ} (ha : q ≤ Q) (hb : Q ≤ z+1)
    (f : ℕ → ℕ) :
    (∑ p ∈ sourceBank Q U, if p ≤ z then 0 else f p) =
    ∑ p ∈ sourceBank q U, if p ≤ z then 0 else f p := by
  apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc ha le_rfl))
  intro p hp ho
  obtain ⟨hi,hp'⟩ := Finset.mem_filter.mp hp
  have h : p < Q := lt_of_not_ge fun hq =>
    ho (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq,(Finset.mem_Icc.mp hi).2⟩,hp'⟩)
  exact ite_eq_left (by linarith)

theorem vertical_equal_cuts {W q Q z t : ℕ} (hw : 2 ≤ W) (hq : 2 ≤ q) (ht : 1 ≤ t)
    (ha : q ≤ Q) (hb : Q ≤ z+1) (h y : ℕ) :
    blockPure (q*W) t h = blockPure W (t*q) (h*q) ∧
    headSpill (q*W) t h Q z y = headSpill W (t*q) (h*q) q z y ∧
    wideSpill (q*W) t h Q z y = wideSpill W (t*q) (h*q) q z y := by
  refine ⟨promoted_prime_slots hw hq ht h,?_⟩
  unfold headSpill wideSpill wideLeaks stepBank pairBank cofactorBand
  rw [(promoted_marks W q t h).1,(promoted_marks W q t h).2]
  exact ⟨vertical_source_sum ha hb _,vertical_source_sum ha hb _⟩

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

/-- A parent and all its children have identical signed margins at
    equal cuts. Level counts therefore cannot be added as new supply. -/
theorem generated_vertical_read {n t z : ℕ} (ht : 1 ≤ t)
    (hz : genPrimeAt (n+2) ≤ z+1) (h y : ℕ) :
    let W := genPrimorial n
    let p := genPrimeAt (n+1)
    let q := genPrimeAt (n+2)
    let V := genPrimorial (n+1)
    blockPure V t h = blockPure W (t*p) (h*p) ∧
    headSpill V t h q z y = headSpill W (t*p) (h*p) p z y ∧
    wideSpill V t h q z y = wideSpill W (t*p) (h*p) p z y := by
  dsimp only
  rw [genPrimorial_succ]
  exact vertical_equal_cuts (genPrimorial_two_le n) (genPrimeAt_prime (n+1)).two_le ht
    (genPrimeAt_step_lt (n+1)).le hz h y

/-- Disjoint partition of the old marks at both ends of a containing shell. -/
theorem vertical_overhang {W q a b A B : ℕ} (hq : 0 < q)
    (ha : a = A/W+1) (hb : b = B/W) (hfit : A/(q*W)+1 ≤ B/(q*W)) :
    let l := (A/(q*W)+1)*q
    let r := B/(q*W)*q
    a ≤ l ∧ l ≤ r ∧ r ≤ b ∧
    (l-a) + (r-l) + (b-r) = b-a ∧ l-a < q ∧ b-r < q := by
  have he : ∀ x : ℕ, x/(q*W) = x/W/q := fun x => by rw [Nat.div_div_eq_div_mul,mul_comm W]
  dsimp only
  have hl := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (A/W/q))
  have hr := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (B/W/q))
  rw [he A,he B] at hfit ⊢
  have hm := Nat.mul_le_mul_right q hfit
  have h1 := Nat.div_mul_le_self (A/W) q
  have h2 := Nat.div_mul_le_self (B/W) q
  have h3 : a ≤ (A/W/q+1)*q := by linarith
  have h4 : B/W/q*q ≤ b := hb.symm ▸ h2
  refine ⟨h3,hm,h4,?_,?_,?_⟩ <;>
    linarith [Nat.sub_add_cancel h3,Nat.sub_add_cancel hm,Nat.sub_add_cancel h4,
      Nat.sub_add_cancel (h3.trans (hm.trans h4))]

end

end ExactFlickerTheorem.Research.FirstWave
