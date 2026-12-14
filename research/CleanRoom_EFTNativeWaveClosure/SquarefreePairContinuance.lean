module

public import SquarefreePrefixGrowth

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Topologies.ModularTopologies (unitResidueFinset)
open FlickerWaveform.PrefixCoset_Definition

@[expose] public section

/-- The actual cardinal of the frozen unit mask, before later strikes. -/
def prefixUnitCount (n : ℕ) : ℕ := (unitResidueFinset (genPrimorial n)).card

theorem prefix_unit_promotion (n : ℕ) :
    prefixUnitCount (n+1) = (genPrimeAt (n+1)-1)*prefixUnitCount n := by
  have h : ¬ genPrimeAt (n+1) ∣ genPrimorial n := fun hd =>
    (genPrimeAt_step_lt n).not_ge
      (((genPrimeAt_and_genPrimorial_spec n).2.2.2.1 _ (genPrimeAt_prime (n+1))).mp hd)
  unfold prefixUnitCount
  rw [genPrimorial_succ]
  exact card_prefixSurvivors_mul_prime ((by norm_num : 1 ≤ 2).trans (genPrimorial_two_le n))
    (genPrimeAt_prime _) h

private theorem units_zero : prefixUnitCount 0 = 1 := by
  rw [prefixUnitCount,genPrimorial_zero,unitResidueFinset_card_eq_totient,
      Nat.totient_prime Nat.prime_two]

private theorem step_two (n : ℕ) : genPrimeAt (n+1)+2 ≤ genPrimeAt (n+2) := by
  have h := genPrimeAt_step_lt (n+1)
  have hp := (genPrimeAt_prime n).two_le.trans_lt (genPrimeAt_step_lt n)
  obtain ⟨u,hu⟩ := (genPrimeAt_prime (n+1)).odd_of_ne_two hp.ne'
  obtain ⟨v,hv⟩ := (genPrimeAt_prime (n+2)).odd_of_ne_two (hp.trans h).ne'
  have hlt : u < v := by linarith
  linarith [Nat.succ_le_of_lt hlt]

theorem prefix_unit_factorial (n : ℕ) :
    2*n+1 ≤ genPrimeAt n ∧ 2^n*n.factorial ≤ prefixUnitCount n := by
  induction n with
  | zero => rw [units_zero, genPrimeAt_zero]; norm_num
  | succ n ih =>
    have hq : 2*(n+1)+1 ≤ genPrimeAt (n+1) := by
      cases n with
      | zero => rw [genPrimeAt_small_values.1]
      | succ j => linarith [step_two j, ih.1]
    refine ⟨hq,?_⟩
    rw [prefix_unit_promotion,pow_succ,Nat.factorial_succ,
      show 2^n * 2 * ((n+1)*n.factorial)=2*(n+1)*(2^n*n.factorial) by ring]
    exact Nat.mul_le_mul (Nat.le_sub_of_add_le hq) ih.2

private theorem stage_ratio_step {W P p q : ℕ}
    (h : W^2 ≤ 3*p*P^2) (hp : p+2 ≤ q) :
    (q*W)^2 ≤ 3*q*((q-1)*P)^2 := by
  have h1 : 1 ≤ q := by linarith
  have hq : p*q ≤ (q-1)^2 := by
    nlinarith [Nat.sub_add_cancel h1,Nat.mul_le_mul_right q hp]
  calc
    (q*W)^2 = q^2*W^2 := by ring
    _ ≤ q^2*(3*p*P^2) := Nat.mul_le_mul_left _ h
    _ = 3*q*(p*q)*P^2 := by ring
    _ ≤ 3*q*((q-1)^2)*P^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq)
    _ = _ := by ring

theorem prefix_unit_ratio (n : ℕ) :
    (genPrimorial (n+1))^2 ≤ 3*genPrimeAt (n+1)*(prefixUnitCount (n+1))^2 := by
  induction n with
  | zero =>
    rw [prefix_unit_promotion,units_zero,genPrimeAt_small_values.1,
        genPrimeAt_small_values.2.2.2.1]
    norm_num
  | succ n ih =>
    rw [genPrimorial_succ (n+1),prefix_unit_promotion (n+1)]
    exact stage_ratio_step ih (step_two n)

private theorem factorial_eventual (n : ℕ) (hn : 31 ≤ n) :
    (2^(n+4))^4 ≤ 2^n*n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    calc
      (2^(m+1+4))^4 = 16*(2^(m+4))^4 := by rw [show m+1+4=m+4+1 by ring,pow_succ 2 (m+4)]; ring
      _ ≤ (2*(m+1))*(2^m*m.factorial) := Nat.mul_le_mul (by linarith) ih
      _ = _ := by rw [Nat.factorial_succ,pow_succ]; ring

theorem prefix_price_bounds {n : ℕ} (hn : 31 ≤ n) :
    3*genPrimorial n ≤ (genPrimeAt (n+1)-1)*prefixUnitCount n ∧
      genPrimeAt (n+1)^4 ≤ prefixUnitCount n := by
  have h2 := (prefix_unit_factorial n).2
  have hq := (Nat.pow_le_pow_left (next_prime_from_squarefree_prefix n) 4).trans
    ((factorial_eventual n hn).trans h2)
  refine ⟨?_,hq⟩
  have hp : 27 ≤ genPrimeAt n := by linarith [(prefix_unit_factorial n).1]
  have hr : (genPrimorial n)^2 ≤ 3*genPrimeAt n*(prefixUnitCount n)^2 := by
    cases n with
    | zero => norm_num at hn
    | succ n => exact prefix_unit_ratio n
  have hs : (3*genPrimorial n)^2 ≤ (genPrimeAt n*prefixUnitCount n)^2 := by
    have hg := Nat.mul_le_mul_right (genPrimeAt n * (prefixUnitCount n)^2) hp
    nlinarith
  have hh : 3*genPrimorial n ≤ genPrimeAt n*prefixUnitCount n := le_of_not_gt (fun h => (Nat.pow_lt_pow_left h (by norm_num : 2 ≠ 0)).not_ge hs)
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (genPrimeAt_step_lt n)))

private theorem price_sufficient {W P q : ℕ} (h1 : 3*W ≤ (q-1)*P) (h2 : q^4 ≤ P) :
    9*(W*P^2+(q-1)*(q*W)^2) ≤ 4*(q-1)*P^3 := by
  have hh : 3*W ≤ q*P := h1.trans (Nat.mul_le_mul_right _ (Nat.sub_le q 1))
  have hs : 9*(q*W)^2 ≤ P^3 := by
    calc
      9*(q*W)^2 = q^2*(3*W)^2 := by ring
      _ ≤ q^2*(q*P)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
      _ = q^4*P^2 := by ring
      _ ≤ P*P^2 := Nat.mul_le_mul_right _ h2
      _ = _ := by ring
  linarith [Nat.mul_le_mul_right (P^2) h1,Nat.mul_le_mul_left (q-1) hs]

/-- At every generated stage from index 31 on, at least one eighteenth
of the old unit lanes are squarefree in both waves throughout the
takeover strip. There is no assumed count of live lanes. -/
theorem squarefree_pair_continuance {n t : ℕ} (hn : 31 ≤ n)
    (ht : genPrimorial n ≤ t)
    (hu : genPrimorial n*t + 2*genPrimorial n ≤ genPrimorial (n+1)^2) :
    prefixUnitCount n ≤ 18*(sharedSquarefreeLanes (genPrimorial n) t).card := by
  have h := generated_eighteenth_at_promotion n t
  rw [(generatedStage_invariant n).2.2.1] at h
  rw [genPrimorial_succ] at hu
  exact h ht hu (price_sufficient (prefix_price_bounds hn).1 (prefix_price_bounds hn).2)

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
