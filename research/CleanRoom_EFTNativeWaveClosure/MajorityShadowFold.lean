module

public import MarkedCofactorPulse
public import SharpFullFrontier
public import Mathlib.Data.Nat.Choose.Sum
public import LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
  (bonfPoly bonfPoly_eq_signed_choose_pred)

/-- Replace the square cut by the minority of a specified odd set of labels. -/
def minorityRead (S B : Finset ℕ) (k : ℕ) : ℚ :=
  ∑ t ∈ S.powerset, (-1 : ℚ)^t.card * (if (B ∩ t).card ≤ k then 1 else 0)

/-- One unused distinct label cancels every face and preserves the minority gate. -/
theorem minority_extra_cancel {S B : Finset ℕ} {p : ℕ} (hp : p ∈ S) (hb : p ∉ B) (k : ℕ) :
    minorityRead S B k = 0 := by
  let A := S.erase p
  have ha : p ∉ A := Finset.notMem_erase p S
  have he : S = insert p A := (Finset.insert_erase hp).symm
  unfold minorityRead
  rw [he, Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t ht
  have hn : p ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
  have hi : B ∩ insert p t = B ∩ t := by
    ext i
    by_cases h : i = p
    · simp [h, hb]
    · simp [h]
  rw [hi, Finset.card_insert_of_notMem hn, pow_succ]
  ring

/-- When the specified labels exhaust the row, the centre is exactly
the signed central binomial coefficient from the compiled all-degree fold. -/
theorem minority_central {B : Finset ℕ} {k : ℕ} (hB : B.card = 2*k+1) :
    minorityRead B B k = (-1 : ℚ)^k * (Nat.choose (2*k) k : ℚ) := by
  let f : ℕ → ℚ := fun j => (-1 : ℚ)^j * (if j ≤ k then 1 else 0)
  have hs : minorityRead B B k = ∑ t ∈ B.powerset, f t.card := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.inter_eq_right.mpr (Finset.mem_powerset.mp ht)]
  rw [hs, Finset.sum_powerset_apply_card]
  calc
    _ = ∑ j ∈ Finset.range (k+1), B.card.choose j • f j := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by linarith)) ?_
      intro j _ hj
      have h : ¬ j ≤ k := fun he => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
      simp [f, h]
    _ = (bonfPoly k B.card : ℚ) := by
      unfold bonfPoly
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [f, Nat.le_of_lt_succ (Finset.mem_range.mp hj), nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [bonfPoly_eq_signed_choose_pred k _ (by linarith), hB]
      simp

theorem minority_read {S B : Finset ℕ} {k : ℕ} (hsub : B ⊆ S) (hB : B.card = 2*k+1) :
    minorityRead S B k =
      if B = S then (-1 : ℚ)^k * (Nat.choose (2*k) k : ℚ) else 0 := by
  by_cases h : B = S
  · subst S
    rw [ite_eq_left rfl, minority_central hB]
  · rw [ite_eq_right h]
    have hn : ¬ S ⊆ B := fun hs => h (Finset.Subset.antisymm hsub hs)
    obtain ⟨p, hp, hb⟩ := Finset.not_subset.mp hn
    exact minority_extra_cancel hp hb k

/-- Any majority of B beyond the square cutoff forces all minority
products to fit, even with arbitrary further labels in S. -/
theorem majority_square_gate {S B t : Finset ℕ} {k N : ℕ}
    (hsub : B ⊆ S) (hB : B.card = 2*k+1) (ht : t ⊆ S)
    (hu : (∏ p ∈ S, p) < (N+1)*(N+1))
    (hh : ∀ v ⊆ S, k < (B ∩ v).card → N < ∏ p ∈ v, p) :
    (∏ p ∈ t, p) ≤ N ↔ (B ∩ t).card ≤ k := by
  constructor
  · exact fun h => le_of_not_gt fun he => (hh t ht he).not_ge h
  · intro hl
    have hi : B ∩ (S \ t) = B \ t := by
      ext p
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hsub h.1,h.2⟩⟩
    have hbig := hh (S \ t) Finset.sdiff_subset (by
      rw [hi]
      linarith [Finset.card_sdiff_add_card_inter B t])
    by_contra! h
    exact hu.not_ge (by simpa only [Finset.prod_sdiff ht] using
      (Nat.mul_le_mul (Nat.succ_le_of_lt hbig) (Nat.succ_le_of_lt h)))

/-- The upper endpoint alone suffices. Extra valuation depth is allowed
when the source set has product dividing the physical address. -/
theorem dominant_majority_shadow {S B : Finset ℕ} {k N : ℕ}
    (hsub : B ⊆ S) (hB : B.card = 2*k+1) (hu : (∏ p ∈ S, p) < (N+1)*(N+1))
    (hh : ∀ v ⊆ S, k < (B ∩ v).card → N < ∏ p ∈ v, p) :
    fullShadowLow S N = if B = S then (-1 : ℚ)^k * (Nat.choose (2*k) k : ℚ) else 0 := by
  rw [← minority_read hsub hB]
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [majority_square_gate hsub hB (Finset.mem_powerset.mp ht) hu hh]

/-- Short products with a strict majority of the core labels are the
only corrections left on an odd row. Keep their signs at every depth. -/
def majorityExcess (S B : Finset ℕ) (k N : ℕ) : ℚ :=
  ∑ t ∈ S.powerset, (-1 : ℚ)^t.card *
    (if k < (B ∩ t).card ∧ (∏ p ∈ t, p) ≤ N then 1 else 0)

theorem odd_majority_defect {S B : Finset ℕ} {k N : ℕ}
    (hsub : B ⊆ S) (hB : B.card = 2*k+1) (ho : Odd S.card)
    (hl : N*N < ∏ p ∈ S, p) (hu : (∏ p ∈ S, p) < (N+1)*(N+1)) :
    fullShadowLow S N = minorityRead S B k + 2 * majorityExcess S B k N := by
  let f (t : Finset ℕ) : ℚ := (-1 : ℚ)^t.card *
    (if k < (B ∩ t).card ∧ (∏ p ∈ t, p) ≤ N then 1 else 0)
  have hflip : ∑ t ∈ S.powerset, f (S \ t) = ∑ t ∈ S.powerset, f t := by
    refine Finset.sum_bij (fun t _ => S \ t) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro t ht v hv he
      simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht),
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hv)] using
          congrArg (fun w => S \ w) he
    · exact fun t ht => ⟨S \ t, Finset.mem_powerset.mpr Finset.sdiff_subset,
        Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht)⟩
  have hc : 2 * majorityExcess S B k N =
      (∑ t ∈ S.powerset, f t) + ∑ t ∈ S.powerset, f (S \ t) := by
    rw [hflip, two_mul]
    rfl
  rw [hc, fullShadowLow,shadowDivisorWeight,minorityRead,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hs := Finset.mem_powerset.mp ht
  have hp : (∏ p ∈ S \ t, p) ≤ N ↔ N < ∏ p ∈ t, p := by
    have hh : (∏ p ∈ t, p) * (∏ p ∈ S \ t, p) = ∏ p ∈ S, p := by
      rw [mul_comm,Finset.prod_sdiff hs]
    exact square_shell_cofactor_gate (hh ▸ hl) (hh ▸ hu)
  have hi : B ∩ (S \ t) = B \ t := by
    ext p
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hsub h.1,h.2⟩⟩
  have hb : k < (B ∩ (S \ t)).card ↔ (B ∩ t).card ≤ k := by
    rw [hi]
    constructor <;> intro <;> linarith [Finset.card_sdiff_add_card_inter B t]
  have hsign : (-1 : ℚ)^(S \ t).card = -((-1 : ℚ)^t.card) := by
    have he : (-1 : ℚ)^S.card = -1 := ho.neg_one_pow
    have sq : (-1 : ℚ)^t.card * (-1 : ℚ)^t.card = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      _ = (-1 : ℚ)^((S \ t).card+t.card) * (-1 : ℚ)^t.card := by
        rw [pow_add,mul_assoc,sq,mul_one]
      _ = _ := by rw [Finset.card_sdiff_add_card_eq_card hs,he,neg_one_mul]
  dsimp only [f]
  simp only [hp,hb,hsign]
  by_cases h : (∏ p ∈ t, p) ≤ N <;> by_cases g : (B ∩ t).card ≤ k <;>
    simp [h,g,← not_le]

end

end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
