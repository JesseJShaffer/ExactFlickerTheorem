import MURClosure.GeneralCofactorRows
import Mathlib.Data.Nat.Squarefree

/-!
# Newton exponent families in the full physical loss ledger

The top-level research/5UP_Exponent_Reciprocity_v36 construction separates
squarefree composite profiles (K) from profiles with a repeated prime (N).
These are coarse channels, not replacements for the indexed RSC species.

The semiprime catalog already counts its diagonal prime squares.  Therefore
K/N split only the residual loss set when used together with that catalog.
No powered address is discarded, and no cubic restriction is imposed.
The final receiver retains the strict cardinal margin as an explicit premise.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators

/-- A powered channel is exactly a prime-square divisor, with multiplicity retained. -/
theorem not_squarefree_iff_prime_square_dvd (n : ℕ) :
    ¬ Squarefree n ↔ ∃ p, p.Prime ∧ p * p ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  push Not
  rfl

/-- On positive addresses, N is exactly the existence of an exponent at least two. -/
theorem not_squarefree_iff_repeated_exponent {n : ℕ} (hn : n ≠ 0) :
    ¬ Squarefree n ↔ ∃ p, p.Prime ∧ 2 ≤ n.factorization p := by
  rw [Nat.squarefree_iff_factorization_le_one hn]
  push Not
  constructor
  · rintro ⟨p, hp⟩
    have hprime : p.Prime := by
      by_contra hnot
      rw [Nat.factorization_eq_zero_of_not_prime n hnot] at hp
      omega
    exact ⟨p, hprime, by omega⟩
  · rintro ⟨p, _, hp⟩
    exact ⟨p, by omega⟩

/-- Repeated prime support cannot be erased by multiplying the address. -/
theorem newton_channel_absorbs_multiplication {n m : ℕ}
    (hn : ¬ Squarefree n) : ¬ Squarefree (n * m) := by
  intro hproduct
  exact hn (hproduct.squarefree_of_dvd (dvd_mul_right n m))

/-- A nontrivial whole-square factor certifies the Newton channel. -/
theorem whole_square_factor_is_newton {D T : ℕ} (hT : 1 < T) :
    ¬ Squarefree (D * T ^ 2) := by
  apply (not_squarefree_iff_prime_square_dvd _).mpr
  have hp : T.minFac.Prime := Nat.minFac_prime (by omega)
  have hd : T.minFac ∣ T := Nat.minFac_dvd T
  refine ⟨T.minFac, hp, (mul_dvd_mul hd hd).trans ?_⟩
  simpa only [pow_two] using (dvd_mul_left (T * T) D)

/-- In a valid D*T² representation with squarefree D and positive T, K/PA have T=1. -/
theorem squarefree_DT_iff {D T : ℕ} (hD : Squarefree D) (hT : 0 < T) :
    Squarefree (D * T ^ 2) ↔ T = 1 := by
  constructor
  · intro h
    by_contra hne
    exact whole_square_factor_is_newton (by omega : 1 < T) h
  · rintro rfl
    simpa using hD

/-- On the same representation, T>1 is exactly the powered Newton channel. -/
theorem newton_DT_iff {D T : ℕ} (hD : Squarefree D) (hT : 0 < T) :
    ¬ Squarefree (D * T ^ 2) ↔ 1 < T := by
  rw [squarefree_DT_iff hD hT]
  omega

/-- Residual squarefree losses; semiprimes already in the catalog are excluded. -/
def remainingKLosses (E : ℕ) (D owners : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  (remainingCompositeLosses E D owners L U).filter (fun a => Squarefree (E - a))

/-- Residual powered losses; a prime square already in the catalog is not charged twice. -/
def remainingNLosses (E : ℕ) (D owners : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  (remainingCompositeLosses E D owners L U).filter (fun a => ¬ Squarefree (E - a))

theorem remaining_KN_disjoint (E : ℕ) (D owners : Finset ℕ) (L U : ℕ) :
    Disjoint (remainingKLosses E D owners L U) (remainingNLosses E D owners L U) := by
  apply Finset.disjoint_left.mpr
  intro a hK hN
  exact (Finset.mem_filter.mp hN).2 (Finset.mem_filter.mp hK).2

/-- The K and N channels exhaust the residual set without changing its physical domain. -/
theorem remaining_KN_union (E : ℕ) (D owners : Finset ℕ) (L U : ℕ) :
    remainingKLosses E D owners L U ∪ remainingNLosses E D owners L U =
      remainingCompositeLosses E D owners L U := by
  ext a
  simp only [remainingKLosses, remainingNLosses, Finset.mem_union, Finset.mem_filter]
  tauto

theorem remaining_KN_card (E : ℕ) (D owners : Finset ℕ) (L U : ℕ) :
    (remainingKLosses E D owners L U).card +
      (remainingNLosses E D owners L U).card =
        (remainingCompositeLosses E D owners L U).card := by
  exact Finset.card_filter_add_card_filter_not
    (s := remainingCompositeLosses E D owners L U) (fun a => Squarefree (E - a))

/-- A residual N address has an actual repeated prime exponent whenever the upper address is positive. -/
theorem mem_remainingN_repeated_exponent {E L U a : ℕ} {D owners : Finset ℕ}
    (hphysical : a < E) :
    a ∈ remainingNLosses E D owners L U ↔
      a ∈ remainingCompositeLosses E D owners L U ∧
        ∃ p, p.Prime ∧ 2 ≤ (E - a).factorization p := by
  simp only [remainingNLosses, Finset.mem_filter]
  rw [not_squarefree_iff_repeated_exponent (by omega : E - a ≠ 0)]

/-- Every cataloged semiprime, including its squares, is absent from both residual channels. -/
theorem cataloged_semiprime_not_residual {E L U a : ℕ} {D owners : Finset ℕ}
    (ha : E - a ∈ semiprimeProducts owners L U) :
    a ∉ remainingKLosses E D owners L U ∧ a ∉ remainingNLosses E D owners L U := by
  have hrest : a ∉ remainingCompositeLosses E D owners L U := by
    intro h
    exact (Finset.mem_filter.mp h).2.2 ha
  constructor
  · intro h
    exact hrest (Finset.mem_filter.mp h).1
  · intro h
    exact hrest (Finset.mem_filter.mp h).1

/-- The full donor ledger retains winners, semiprimes, residual K, and residual N exactly. -/
theorem full_donor_balance_KN (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (howners : ∀ p ∈ owners, p.Prime) :
    (D.filter (fun a => (E - a).Prime)).card +
      (semiprimeDonorLosses E D owners L U).card +
      (remainingKLosses E D owners L U).card +
      (remainingNLosses E D owners L U).card = D.card := by
  have hbalance := full_donor_balance E D owners L U howners
  have hsplit := remaining_KN_card E D owners L U
  omega

/-- Explicit K/N caps can feed the receiver; a scale-uniform strict margin remains to be proved. -/
theorem prime_pair_of_reciprocal_KN_margin
    (E : ℕ) (D owners : Finset ℕ) (L U : ℕ)
    (cap : ℕ → ℕ) (Kcap Ncap : ℕ)
    (hD : ∀ a ∈ D, a.Prime ∧ a ≤ E)
    (howners : ∀ p ∈ owners, p.Prime)
    (hcaps : ∀ p ∈ owners, (alignedCofactors E D L U p).card ≤ cap p)
    (hK : (remainingKLosses E D owners L U).card ≤ Kcap)
    (hN : (remainingNLosses E D owners L U).card ≤ Ncap)
    (margin : (∑ p ∈ owners, cap p) + Kcap + Ncap < D.card) :
    ∃ a ∈ D, a.Prime ∧ (E - a).Prime ∧ a + (E - a) = E := by
  apply prime_pair_of_reciprocal_margin E D owners L U cap (Kcap + Ncap)
    hD howners hcaps
  · have hsplit := remaining_KN_card E D owners L U
    omega
  · omega

end FiveUP.MUR.ReciprocalCofactor
