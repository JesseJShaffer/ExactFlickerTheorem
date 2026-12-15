import Goldbach.Research.LegendreReciprocalTurnover.TurnDepth
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {A S : Finset ℕ} {b N p q : ℕ}

/-- First and second moments use the very same addresses and signed weights.
    On the diagonal the second strike reads the original label once. -/
def strikeLinear (f : ℕ → ℤ) (A S : Finset ℕ) :=
  ∑ p ∈ S, strikeMass f A p

def strikeJoint (f : ℕ → ℤ) (A S : Finset ℕ) :=
  ∑ p ∈ S, strikeLinear f (strikeOn A p) S

theorem strike_linear_read (f : ℕ → ℤ) (A S : Finset ℕ) :
    strikeLinear f A S = ∑ x ∈ A, ((struckLabels S x).card : ℤ)*f x := by
  simp only [strikeLinear,strikeMass,strikeOn,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [struckLabels,←sum_filter,sum_const,nsmul_eq_mul]

theorem strike_joint_read (f : ℕ → ℤ) (A S : Finset ℕ) :
    strikeJoint f A S = ∑ x ∈ A, ((struckLabels S x).card : ℤ)^2*f x := by
  simp only [strikeJoint,strike_linear_read]
  rw [show (∑ p ∈ S, ∑ x ∈ strikeOn A p, ((struckLabels S x).card:ℤ)*f x) =
    strikeLinear (fun x => ((struckLabels S x).card:ℤ)*f x) A S from rfl,strike_linear_read]
  exact sum_congr rfl fun _ _ => by ring

theorem quadratic_read (f : ℕ → ℤ) (hr : ∀ x ∈ A, f x ≠ 0 → (struckLabels S x).card < 3) :
    2*(∑ x ∈ unstruck A S, f x) + 3*strikeLinear f A S =
      2*(∑ x ∈ A, f x) + strikeJoint f A S := by
  rw [strike_linear_read,strike_joint_read,unstruck,sum_filter,mul_sum,mul_sum,mul_sum,
    ←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases hf : f x = 0
  · simp [hf]
  have he := hr x hx hf
  generalize (struckLabels S x).card = m at *
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by
    rcases Nat.eq_zero_or_pos m with h|h
    · exact Or.inl h
    rcases Nat.eq_or_lt_of_le h with h1|h1
    · exact Or.inr (Or.inl h1.symm)
    exact Or.inr (Or.inr (by linarith))) with h|h|h <;> rw [h] <;> norm_num <;> ring

/-- No higher-order change to a pair projection: even an arbitrary
    subset of earlier labels can be removed without changing this sum. -/
theorem pair_stable (ha : A ⊆ shellSet N) (hb : N < (b+1)^3)
    (hs : S ⊆ gapPrimes b N.sqrt) (hp : p ∈ gapPrimes b N.sqrt)
    (hq : q ∈ gapPrimes b N.sqrt) (hne : p ≠ q) (hp' : p ∉ S) (hq' : q ∉ S) :
    strikeMass (tileValue N) (unstruck A S) (p*q) = strikeMass (tileValue N) A (p*q) := by
  have he : strikeOn (unstruck A S) (p*q) = unstruck (strikeOn A (p*q)) S := by
    ext x
    simp only [unstruck,strikeOn,mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  unfold strikeMass
  rw [he]
  unfold unstruck
  apply sum_subset (filter_subset _ _)
  intro x hx hne'
  obtain ⟨h1,hd⟩ := mem_filter.mp hx
  have hr : 0 < (struckLabels S x).card := Nat.pos_of_ne_zero fun h => hne' (mem_filter.mpr ⟨hx,h⟩)
  obtain ⟨r,hr⟩ := card_pos.mp hr
  obtain ⟨hr,hrd⟩ := mem_filter.mp hr
  by_contra h
  have hl := tile_depth (ha h1) (Subset.refl _) hb h
  refine hl.not_ge (two_lt_card.mpr ⟨p,mem_filter.mpr ⟨hp,(dvd_mul_right p q).trans hd⟩,
    q,mem_filter.mpr ⟨hq,(dvd_mul_left q p).trans hd⟩,r,mem_filter.mpr ⟨hs hr,hrd⟩,
    hne,fun h' => hp' (h'.symm ▸ hr),fun h' => hq' (h'.symm ▸ hr)⟩)

/-- The predecessor term of the compensation still uses the current
    carrier. Only the paired part is independent of earlier strikes. -/
theorem stable_rebound (ha : A ⊆ shellSet N) (hb : N < (b+1)^3)
    (hs : S ⊆ gapPrimes b N.sqrt) (hp : p ∈ gapPrimes b N.sqrt)
    (hq : q ∈ gapPrimes b N.sqrt) (hne : p ≠ q) (hp' : p ∉ S) (hq' : q ∉ S) :
    let f := tileValue N
    compensation f (afterStrike (unstruck A S) p) q =
      compensation f (unstruck A S) q + (q:ℤ)*strikeMass f A (p*q) -
        strikeMass f (unstruck A S) p := by
  have hc := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne
  intro f
  rw [compensation_step _ _ hc,pair_stable ha hb hs hp hq hne hp' hq']

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
