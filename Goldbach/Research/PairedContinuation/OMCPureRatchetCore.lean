module

public import Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
public import Goldbach.Research.SquareTailCoverage

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource (factorialExec)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair hasGoldbachPair_iff_goldbachPrimePair)
open ExactFlickerTheorem.Goldbach.Research.SquareTailCoverage (goldbach_through_4194304)

/-! Pure `module`-compatible OMC six-cardinality & coset-ratchet core (`Appendix A.5, A.7, A.9`). -/

private theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,
      fun ha => if hp : p a then Or.inl ⟨ha, hp⟩ else Or.inr ⟨ha, hp⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

def omcLowerPrimes (W_win : Finset ℕ) : Finset ℕ := W_win.filter Nat.Prime
def omcUpperPrimes (E : ℕ) (W_win : Finset ℕ) : Finset ℕ := W_win.filter (fun a => Nat.Prime (E - a))
def omcWitnessPA (E : ℕ) (W_win : Finset ℕ) : Finset ℕ := W_win.filter (fun a => Nat.Prime a ∧ Nat.Prime (E - a))
def omcMissSet (E : ℕ) (W_win : Finset ℕ) : Finset ℕ := W_win.filter (fun a => Nat.Prime a ∧ ¬ Nat.Prime (E - a))
def omcCCSet (E : ℕ) (W_win : Finset ℕ) : Finset ℕ := W_win.filter (fun a => ¬ Nat.Prime a ∧ ¬ Nat.Prime (E - a))

theorem omc_six_cardinality_conservation (E : ℕ) (W_win : Finset ℕ) :
    (omcLowerPrimes W_win).card = (omcWitnessPA E W_win).card + (omcMissSet E W_win).card ∧
    (omcWitnessPA E W_win).card + W_win.card =
      (omcLowerPrimes W_win).card + (omcUpperPrimes E W_win).card + (omcCCSet E W_win).card := by
  have h1 : (omcLowerPrimes W_win).card = (omcWitnessPA E W_win).card + (omcMissSet E W_win).card := by
    have hsplit := card_filter_add_not (omcLowerPrimes W_win) (fun a => Nat.Prime (E - a))
    have hA : (omcLowerPrimes W_win).filter (fun a => Nat.Prime (E - a)) = omcWitnessPA E W_win := by
      ext a; simp [omcLowerPrimes, omcWitnessPA, and_assoc]
    have hB : (omcLowerPrimes W_win).filter (fun a => ¬ Nat.Prime (E - a)) = omcMissSet E W_win := by
      ext a; simp [omcLowerPrimes, omcMissSet, and_assoc]
    rw [hA, hB] at hsplit; exact hsplit.symm
  have h2 : (W_win.filter (fun a => ¬ Nat.Prime a)).card =
      (W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a))).card + (omcCCSet E W_win).card := by
    have hsplit := card_filter_add_not (W_win.filter (fun a => ¬ Nat.Prime a)) (fun a => Nat.Prime (E - a))
    have hA : (W_win.filter (fun a => ¬ Nat.Prime a)).filter (fun a => Nat.Prime (E - a)) =
        W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a)) := by ext a; simp [and_assoc]
    have hB : (W_win.filter (fun a => ¬ Nat.Prime a)).filter (fun a => ¬ Nat.Prime (E - a)) =
        omcCCSet E W_win := by ext a; simp [omcCCSet, and_assoc]
    rw [hA, hB] at hsplit; exact hsplit.symm
  have h3 : (omcUpperPrimes E W_win).card =
      (omcWitnessPA E W_win).card + (W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a))).card := by
    have hsplit := card_filter_add_not (omcUpperPrimes E W_win) (fun a => Nat.Prime a)
    have hA : (omcUpperPrimes E W_win).filter (fun a => Nat.Prime a) = omcWitnessPA E W_win := by
      ext a; simp only [omcUpperPrimes, omcWitnessPA, Finset.mem_filter]; tauto
    have hB : (omcUpperPrimes E W_win).filter (fun a => ¬ Nat.Prime a) =
        W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a)) := by
      ext a; simp only [omcUpperPrimes, Finset.mem_filter]; tauto
    rw [hA, hB] at hsplit; exact hsplit.symm
  have htot := card_filter_add_not W_win Nat.Prime
  change (omcLowerPrimes W_win).card + (W_win.filter (fun a => ¬ Nat.Prime a)).card = W_win.card at htot
  exact ⟨h1, by linarith⟩

def lpfOwnerSlice (E : ℕ) (W_win : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (omcMissSet E W_win).filter (fun a => (E - a).minFac = q)

theorem disjoint_lpf_owner_partition {E : ℕ} {W_win : Finset ℕ}
    (hwin : ∀ a ∈ W_win, a + 2 ≤ E) :
    let Q := (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime
    (Q : Set ℕ).PairwiseDisjoint (lpfOwnerSlice E W_win) ∧
    (∑ q ∈ Q, (lpfOwnerSlice E W_win q).card) = (omcMissSet E W_win).card ∧
    (omcWitnessPA E W_win).card + (∑ q ∈ Q, (lpfOwnerSlice E W_win q).card) =
      (omcLowerPrimes W_win).card := by
  intro Q
  have hdisj : (Q : Set ℕ).PairwiseDisjoint (lpfOwnerSlice E W_win) := fun q₁ _ q₂ _ hne =>
    Finset.disjoint_left.mpr fun a h1 h2 =>
      hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  have hbi : Q.biUnion (lpfOwnerSlice E W_win) = omcMissSet E W_win := by
    ext a; simp only [Finset.mem_biUnion, lpfOwnerSlice, Finset.mem_filter]
    refine ⟨fun ⟨_, _, ha_m, _⟩ => ha_m, fun ha_m => ?_⟩
    have ha_w : a ∈ W_win := (Finset.mem_filter.mp ha_m).1
    have hnp : ¬ Nat.Prime (E - a) := (Finset.mem_filter.mp ha_m).2.2
    have hu2 : 2 ≤ E - a := Nat.le_sub_of_add_le (Nat.add_comm a 2 ▸ hwin a ha_w)
    have hne1 : E - a ≠ 1 := fun h1 => absurd (h1 ▸ hu2) (by norm_num)
    let q := (E - a).minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime hne1
    have hq_sq : q * q ≤ E - a := by
      simpa [pow_two] using Nat.minFac_sq_le_self (lt_of_lt_of_le (by norm_num) hu2) hnp
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le,
      Nat.le_sqrt.mpr (le_trans hq_sq (Nat.sub_le E a))⟩, hq_pr⟩, ha_m, rfl⟩
  have hsum : (∑ q ∈ Q, (lpfOwnerSlice E W_win q).card) = (omcMissSet E W_win).card := by
    rw [← Finset.card_biUnion hdisj, hbi]
  have hcons := (omc_six_cardinality_conservation E W_win).1
  exact ⟨hdisj, hsum, by linarith⟩

def chi4Sign (x : ℕ) : ℤ := if x % 4 = 1 then 1 else if x % 4 = 3 then -1 else 0
def omcChiralSignedCount (E : ℕ) (W_win : Finset ℕ) : ℤ := ∑ a ∈ omcWitnessPA E W_win, chi4Sign a

theorem midpoint_repeating_middle_overlap_and_growth {H Δ : ℕ}
    (h4H : 4 ∣ H) (h4D : 4 ∣ Δ) (hD : Δ ≤ 2 * H) :
    (H + Δ) / 4 ≤ 3 * H / 4 ∧
    (3 * H / 4 - (H + Δ) / 4) = H / 2 - Δ / 4 ∧
    (3 * (H + Δ) / 4 - (H + Δ) / 4) = (3 * H / 4 - H / 4) + Δ / 2 := by
  rcases h4H with ⟨h, rfl⟩; rcases h4D with ⟨d, rfl⟩
  have h1 : (4 * h + 4 * d) / 4 = h + d := by
    rw [show 4 * h + 4 * d = 4 * (h + d) by ring, Nat.mul_div_right _ (by norm_num)]
  have h2 : 3 * (4 * h) / 4 = 3 * h := by
    rw [show 3 * (4 * h) = 4 * (3 * h) by ring, Nat.mul_div_right _ (by norm_num)]
  have h3 : 3 * (4 * h + 4 * d) / 4 = 3 * (h + d) := by
    rw [show 3 * (4 * h + 4 * d) = 4 * (3 * (h + d)) by ring, Nat.mul_div_right _ (by norm_num)]
  have h4 : 4 * h / 2 = 2 * h := by rw [show 4 * h = 2 * (2 * h) by ring, Nat.mul_div_right _ (by norm_num)]
  have h5 : 4 * d / 4 = d := Nat.mul_div_right d (by norm_num)
  have h6 : 4 * h / 4 = h := Nat.mul_div_right h (by norm_num)
  have h7 : 4 * d / 2 = 2 * d := by rw [show 4 * d = 2 * (2 * d) by ring, Nat.mul_div_right _ (by norm_num)]
  rw [h1, h2, h3, h4, h5, h6, h7]
  have hd2h : d ≤ 2 * h := by linarith
  exact ⟨by linarith, by zify [show h + d ≤ 3 * h by linarith, hd2h]; ring,
    by zify [show h + d ≤ 3 * (h + d) by linarith, show h ≤ 3 * h by linarith]; ring⟩

def properUpperShadowMult (E a : ℕ) : ℕ :=
  ((Finset.Icc 2 (Nat.sqrt E)).filter (fun q => Nat.Prime q ∧ q * q ≤ E - a ∧ q ∣ (E - a))).card

def FactorialCosetSteppingSurvivalGate (N₀ : ℕ) : Prop :=
  ∀ E : ℕ, (factorialExec N₀) ^ 2 ≤ E → 2 ∣ E →
    ∃ W_win : Finset ℕ, W_win ⊆ Finset.Icc 3 (E / 2) ∧ (omcWitnessPA E W_win).Nonempty

theorem binary_goldbach_of_factorial_coset_stepping_above_fact6_sq
    (h_step : FactorialCosetSteppingSurvivalGate 6) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E := by
  intro E h4 hEven
  rcases lt_or_ge E ((factorialExec 6) ^ 2) with hlt | hge
  · have hle : E ≤ 4194304 := by
      have hval : (factorialExec 6) ^ 2 = 518400 := by norm_num [factorialExec]
      exact le_trans (Nat.le_of_lt (hval ▸ hlt)) (by norm_num)
    exact hasGoldbachPair_iff_goldbachPrimePair.mpr
      (goldbach_through_4194304 h4 hle (Nat.mod_eq_zero_of_dvd hEven))
  · obtain ⟨W_win, hsub, ⟨a, ha⟩⟩ := h_step E hge hEven
    have haw := Finset.mem_Icc.mp (hsub (Finset.mem_filter.mp ha).1)
    exact ⟨a, Nat.le_trans (by norm_num) haw.1, haw.2,
      (Finset.mem_filter.mp ha).2.1, (Finset.mem_filter.mp ha).2.2⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCPureRatchetCore
