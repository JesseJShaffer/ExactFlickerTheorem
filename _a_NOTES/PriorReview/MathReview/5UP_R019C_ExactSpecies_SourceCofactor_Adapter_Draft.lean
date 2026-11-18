import Mathlib

/-!
R019C isolated Mathlib-only staging source, canonical parent R018B.
Actual FiberSpace V72 BC15 and BC16 imports are a second host consumer.
All universal arithmetic formulae here are definitions or a simple signed-count lemma.
The substantive finite set decomposition is a pending Lean proof task.
The draft is NOT host compiled in this runtime.
-/

namespace FiveUP.R019C

open Classical

/-- Physical odd lower source coordinates for E=2M, E≥6. -/
def oddLower (E : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (E / 2)).filter Odd

/-- Prime-self guarded small-prefix screen. -/
def properClear (z n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ≤ z → (p ∣ n → n = p)

/-- Pair's genuine proper-prefix carrier: includes prime-self edges. -/
noncomputable def properBase (E z : ℕ) : Finset ℕ :=
  (oddLower E).filter (fun x =>
    properClear z x ∧ properClear z (E - x))

/-- Semiprimes with both factors strictly above cubic prefix z. -/
def zSemiprime (z n : ℕ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
    z < p ∧ p ≤ q ∧ n = p * q

noncomputable def pp (E z : ℕ) : Finset ℕ :=
  (properBase E z).filter (fun x => Nat.Prime x ∧ Nat.Prime (E-x))

noncomputable def ps (E z : ℕ) : Finset ℕ :=
  (properBase E z).filter (fun x => Nat.Prime x ∧ zSemiprime z (E-x))

noncomputable def sp (E z : ℕ) : Finset ℕ :=
  (properBase E z).filter (fun x => zSemiprime z x ∧ Nat.Prime (E-x))

noncomputable def ss (E z : ℕ) : Finset ℕ :=
  (properBase E z).filter (fun x => zSemiprime z x ∧ zSemiprime z (E-x))

/-- Sources: prime lower endpoint and proper-z-cleared upper endpoint. -/
noncomputable def sourceRows (E z : ℕ) : Finset ℕ :=
  (properBase E z).filter Nat.Prime

/-- Upper-semiprime envelope; no lower primality is used. -/
noncomputable def upperCofactorRows (E z : ℕ) : Finset ℕ :=
  (properBase E z).filter (fun x => zSemiprime z (E-x))

/-- The finite integer cancellation underlying source/cofactor exchange. -/
theorem signed_species_exchange (PP PS SS : ℕ) :
    (PP : ℤ) + PS - ((PS : ℤ) + SS) = (PP : ℤ) - SS := by
  omega

/-- An independently verified source lower bound and cofactor upper bound
    support the same strict arithmetic comparison. -/
theorem strict_provider_comparison
    (source cofactor low high : ℕ)
    (hlow : low ≤ source) (hhigh : cofactor ≤ high)
    (hstrict : high < low) : cofactor < source := by
  omega

/-!
Host proof tasks requiring the actual pinned FiberSpace imports:
  1. Under E≥6 even and E−3<(z+1)^3, every point in properBase
     lies in exactly one of pp/ps/sp/ss.
  2. sourceRows = pp ∪ ps, upperCofactorRows = ps ∪ ss;
     all pairs disjoint where their labels differ.
  3. Establish card sourceRows - card upperCofactorRows (in Int) =
     card pp - card ss from those disjoint finite sets.
  4. The cubic guard proves z-rough composite → semiprime;
     retain prime-square q=q and mixed q<k cases.
  5. Connect sourceRows to native BC15 sourceRows at M=E/2,
     owner=q, cofactor=k, radius=q*k−M, Qstar and prime-self guards.
     The R019 upperCofactorRows is a SUPERSET of actual BC15 obstructions.
  6. Map to BC16 exact_carrier_exchange/weighted_carrier_exchange,
     preserving Raw=Qstar⊔K and clipped window weights.
  7. Prove the independent provider inequality for all even E≥E0.
     This final strict numerical input is the all-even closure objective.
Print imported axioms only after a successful host build.
-/

end FiveUP.R019C
