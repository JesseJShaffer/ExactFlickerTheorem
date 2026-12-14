module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.AlternatingCousinRing

@[expose] public section

def bit : Bool → ℕ
  | true => 1
  | false => 0

def hits (f : ℕ → Bool) (a : ℕ) : ℕ := bit (f a) + bit (f (a + 4))
def cousinHit (f : ℕ → Bool) (a : ℕ) : Prop := f a = true ∧ f (a + 4) = true

private theorem pairBound (x y : Bool) (h : ¬ (x = true ∧ y = true)) :
    bit x + bit y ≤ 1 := by
  cases x <;> cases y <;> simp_all [bit]

theorem four_pairs (f : ℕ → Bool) (t : ℕ)
    (h : 5 ≤ (hits f (24*t+1) + hits f (24*t+7)) +
             (hits f (24*t+13) + hits f (24*t+19))) :
    cousinHit f (24*t+1) ∨ cousinHit f (24*t+7) ∨
    cousinHit f (24*t+13) ∨ cousinHit f (24*t+19) := by
  by_contra hn
  have b1 := pairBound _ _ (fun k => hn (Or.inl (show cousinHit f (24*t+1) from k)))
  have b2 := pairBound _ _ (fun k => hn (Or.inr (Or.inl (show cousinHit f (24*t+7) from k))))
  have b3 := pairBound _ _ (fun k => hn (Or.inr (Or.inr (Or.inl (show cousinHit f (24*t+13) from k)))))
  have b4 := pairBound _ _ (fun k => hn (Or.inr (Or.inr (Or.inr (show cousinHit f (24*t+19) from k)))))
  exact Nat.not_succ_le_self 4 (h.trans (Nat.add_le_add (Nat.add_le_add b1 b2) (Nat.add_le_add b3 b4)))

def primeBit (n : ℕ) : Bool := if Nat.Prime n then true else false

theorem five_primes_force_cousins (t : ℕ)
    (h : 5 ≤ (hits primeBit (24*t+1) + hits primeBit (24*t+7)) +
             (hits primeBit (24*t+13) + hits primeBit (24*t+19))) :
    ∃ a ∈ [24*t+1, 24*t+7, 24*t+13, 24*t+19], Nat.Prime a ∧ Nat.Prime (a+4) := by
  have g : ∀ a, cousinHit primeBit a → Nat.Prime a ∧ Nat.Prime (a+4) := by
    intro a ha
    simpa [cousinHit, primeBit] using ha
  rcases four_pairs primeBit t h with h1 | h2 | h3 | h4
  · exact ⟨24*t+1, by simp, g _ h1⟩
  · exact ⟨24*t+7, by simp, g _ h2⟩
  · exact ⟨24*t+13, by simp, g _ h3⟩
  · exact ⟨24*t+19, by simp, g _ h4⟩

end

end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.AlternatingCousinRing
