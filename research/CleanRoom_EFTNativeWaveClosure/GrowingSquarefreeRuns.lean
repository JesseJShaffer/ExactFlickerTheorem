module

public import SquarefreePairContinuance

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Topologies.ModularTopologies (unitResidueFinset)

@[expose] public section

private theorem factorial_fifth (n : ℕ) (hn : 64 ≤ n) :
    (2^(n+4))^5 ≤ 2^n*n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    calc
      (2^(m+1+4))^5 = 32*(2^(m+4))^5 := by rw [show m+1+4=m+4+1 by ring,pow_succ 2 (m+4)]; ring
      _ ≤ (2*(m+1))*(2^m*m.factorial) := Nat.mul_le_mul (by linarith) ih
      _ = _ := by rw [Nat.factorial_succ,pow_succ]; ring

private theorem pair_scale {P q W k : ℕ}
    (hr : W^2 ≤ 3*(q-1)*P^2) (hs : 48*k^2 ≤ q-1) :
    4*k*W ≤ (q-1)*P := by
  have h : (4*k*W)^2 ≤ ((q-1)*P)^2 := by
    calc
      (4*k*W)^2 = 16*k^2*W^2 := by ring
      _ ≤ 16*k^2*(3*(q-1)*P^2) := Nat.mul_le_mul_left _ hr
      _ = (48*k^2)*((q-1)*P^2) := by ring
      _ ≤ (q-1)*((q-1)*P^2) := Nat.mul_le_mul_right _ hs
      _ = _ := by ring
  exact le_of_not_gt fun he => (Nat.pow_lt_pow_left he (by norm_num : 2 ≠ 0)).not_ge h

private theorem pair_large_price {P q W k D F : ℕ} (hk : 1 ≤ k)
    (hr : W^2 ≤ 3*(q-1)*P^2) (hs : 48*k^2 ≤ q-1)
    (hp : q^5 ≤ P) (hD : P < 4*k*(D+1)) (hf : F*(D+1)^2 ≤ (q*W)^2) :
    8*k*F ≤ P := by
  have hkl : 384*k^3 ≤ q^2 := by
    have hu := Nat.pow_le_pow_left (hs.trans (Nat.sub_le q 1)) 2
    have h3 := Nat.mul_le_mul_left (k^3) hk
    nlinarith [Nat.zero_le (k^3)]
  have hP : 0 < P := by
    have hq : 0 < q := (show 0 < 48*k^2 by positivity).trans_le (hs.trans (Nat.sub_le q 1))
    exact (pow_pos hq 5).trans_le hp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < P^2 from pow_pos hP 2)
  calc
    8*k*F*P^2 ≤ 8*k*F*(4*k*(D+1))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD.le 2)
    _ = 128*k^3*(F*(D+1)^2) := by ring
    _ ≤ 128*k^3*(q*W)^2 := Nat.mul_le_mul_left _ hf
    _ = 128*k^3*q^2*W^2 := by ring
    _ ≤ 128*k^3*q^2*(3*q*P^2) := Nat.mul_le_mul_left _ (hr.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le q 1))))
    _ = 384*k^3*(q^3*P^2) := by ring
    _ ≤ q^2*(q^3*P^2) := Nat.mul_le_mul_right _ hkl
    _ = q^5*P^2 := by ring
    _ ≤ P*P^2 := Nat.mul_le_mul_right _ hp

private theorem pair_leak {P b F D W k R : ℕ} (hb : 1 ≤ b)
    (hD : 4*k*D ≤ P) (hw : 4*k*W ≤ 2*b*P) (hf : 8*k*F ≤ P)
    (hu : (P : ℚ) ≤ (R : ℚ) + D/2 + W/(2*(b : ℚ)) + F) :
    2*k*P ≤ 2*k*R + P := by
  have h1 : 4*(k : ℚ)*D ≤ P := by exact_mod_cast hD
  have h2 : 4*(k : ℚ)*W ≤ 2*b*P := by exact_mod_cast hw
  have h3 : 8*(k : ℚ)*F ≤ P := by exact_mod_cast hf
  have h4 : 4*(k : ℚ)*(W/(2*(b : ℚ))) ≤ P := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have h : 2*(k : ℚ)*P ≤ 2*k*R + P := by
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℚ) k)]
  exact_mod_cast h

/-- At most 1/(2k) of the unit lanes can be lost to squares on a
prescribed pair. The partition is chosen from the generated unit count. -/
theorem squarefree_pair_loss {n t k : ℕ} (hn : 64 ≤ n) (hk : 1 ≤ k)
    (hs : 48*k^2 ≤ genPrimeAt (n+1)-1) (ht : genPrimorial n ≤ t)
    (hu : genPrimorial n*t + 2*genPrimorial n ≤ genPrimorial (n+1)^2) :
    2*k*prefixUnitCount n ≤ 2*k*(sharedSquarefreeLanes (genPrimorial n) t).card +
      prefixUnitCount n := by
  let W := genPrimorial n
  let P := prefixUnitCount n
  let q := genPrimeAt (n+1)
  let D := P/(4*k)
  have hD : 4*k*D ≤ P := Nat.mul_div_le P _
  have hD' : P < 4*k*(D+1) := Nat.lt_mul_div_succ P (by positivity : 0 < 4*k)
  have hr : W^2 ≤ 3*(q-1)*P^2 := by
    have h : W^2 ≤ 3*genPrimeAt n*P^2 := by
      unfold W P
      cases n with
      | zero => norm_num at hn
      | succ n => exact prefix_unit_ratio n
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt
      (genPrimeAt_step_lt n))))
  have hq : q^5 ≤ P := (Nat.pow_le_pow_left (next_prime_from_squarefree_prefix n) 5).trans
    ((factorial_fifth n hn).trans (prefix_unit_factorial n).2)
  rw [genPrimorial_succ] at hu
  have hf := pair_large_price hk hr hs hq hD' ((Nat.div_mul_le_self _ _).trans hu)
  have hW := pair_scale hr hs
  have hprime : 2 < q := (genPrimeAt_prime n).two_le.trans_lt (genPrimeAt_step_lt n)
  obtain ⟨b,hbe⟩ := (genPrimeAt_prime (n+1)).odd_of_ne_two hprime.ne'
  change q=2*b+1 at hbe
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h => by rw [h] at hbe; linarith)
  have hc := adjacent_square_cap (W := W) ((by norm_num : 1 ≤ 2).trans (genPrimorial_two_le n))
    ht hb (fun p hp h => by
      rw [← hbe] at h
      have hd := native_prime_below_next_dvd_stage n p hp h
      rwa [(generatedStage_invariant n).2.2.1] at hd) D
  rw [hbe, Nat.add_sub_cancel] at hW
  exact pair_leak hb hD hW hf hc

/-- Remove the union of all pair failures, retaining the physical slot. -/
def squarefreeRunLanes (W t k : ℕ) : Finset ℕ :=
  unitResidueFinset W \ (Finset.range k).biUnion (fun j =>
    unitResidueFinset W \ sharedSquarefreeLanes W (t+2*j))

/-- At least half the old unit lanes remain squarefree through every
one of the 2k successive physical waves. -/
theorem squarefree_run_half {n t k : ℕ} (hn : 64 ≤ n) (hk : 1 ≤ k)
    (hs : 48*k^2 ≤ genPrimeAt (n+1)-1) (ht : genPrimorial n ≤ t)
    (hu : genPrimorial n*(t+2*k) ≤ genPrimorial (n+1)^2) :
    prefixUnitCount n ≤ 2*(squarefreeRunLanes (genPrimorial n) t k).card := by
  let W := genPrimorial n
  let S := unitResidueFinset W
  let bad := fun j => S \ sharedSquarefreeLanes W (t+2*j)
  let B := (Finset.range k).biUnion bad
  have half (j : ℕ) (hj : j ∈ Finset.range k) : 2*k*(bad j).card ≤ S.card := by
    have h1 : W ≤ t+2*j := ht.trans (Nat.le_add_right _ _)
    have h2 : W*(t+2*j)+2*W ≤ genPrimorial (n+1)^2 := by
      have hle : t+2*j+2 ≤ t+2*k := by linarith [Nat.succ_le_of_lt (Finset.mem_range.mp hj)]
      rw [show W*(t+2*j)+2*W = W*(t+2*j+2) by ring]
      exact (Nat.mul_le_mul_left W hle).trans hu
    have h := squarefree_pair_loss hn hk hs h1 h2
    change 2*k*S.card ≤ 2*k*(sharedSquarefreeLanes W (t+2*j)).card+S.card at h
    have hc : (bad j).card + (sharedSquarefreeLanes W (t+2*j)).card = S.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    linarith [congrArg (fun z => 2*k*z) hc]
  have htot : 2*k*B.card ≤ k*S.card := by
    apply (Nat.mul_le_mul_left _ (show B.card ≤ ∑ j ∈ Finset.range k, (bad j).card from
      Finset.card_biUnion_le)).trans
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum half).trans_eq (by simp)
  have hB : B ⊆ S := by
    intro r hr
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hr
    exact (Finset.mem_sdiff.mp hj).1
  have hbc : 2*B.card ≤ S.card :=
    Nat.le_of_mul_le_mul_left (by linarith : k*(2*B.card) ≤ k*S.card) hk
  change S.card ≤ 2*(S \ B).card
  linarith [Finset.card_sdiff_add_card_eq_card hB]

theorem squarefree_run_placement {W t k r : ℕ} (hr : r ∈ squarefreeRunLanes W t k)
    {j : ℕ} (hj : j < 2*k) : Squarefree (W*(t+j)+r) := by
  have hi : j/2 < k := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)).mpr
    (by rwa [mul_comm])
  obtain ⟨hu,hb⟩ := Finset.mem_sdiff.mp hr
  have hm : r ∈ sharedSquarefreeLanes W (t+2*(j/2)) := by
    by_contra h
    exact hb (Finset.mem_biUnion.mpr ⟨j/2,Finset.mem_range.mpr hi,Finset.mem_sdiff.mpr ⟨hu,h⟩⟩)
  obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hm).2
  rcases Nat.mod_two_eq_zero_or_one j with h|h
  · rwa [show t+j=t+2*(j/2) by linarith [Nat.div_add_mod j 2]]
  · rwa [show t+j=t+2*(j/2)+1 by linarith [Nat.div_add_mod j 2]]

open ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)

/-- The source list, including its terminal prime, is released on every
step before the next reset, on exactly the squarefree run just counted. -/
theorem squarefree_run_disjoint_sources {n t k r i j : ℕ}
    (hs : 48*k^2 ≤ genPrimeAt (n+1)-1) (ht : genPrimorial n ≤ t)
    (hr : r ∈ squarefreeRunLanes (genPrimorial n) t k) (hi : i < j) (hj : j < 2*k) :
    Squarefree (nativeFullFlickerRead n (t+i) r).physical ∧
    Squarefree (nativeFullFlickerRead n (t+j) r).physical ∧
    Disjoint (primeSupportFinset (nativeFullFlickerRead n (t+i) r).physical)
      (primeSupportFinset (nativeFullFlickerRead n (t+j) r).physical) := by
  have hu : r ∈ (generatedStage n).rawUnitCoset := by
    rw [(generatedStage_invariant n).2.2.2.1]
    exact (Finset.mem_sdiff.mp hr).1
  have ht1 : 1 ≤ t := (by norm_num : 1 ≤ 2).trans ((genPrimorial_two_le n).trans ht)
  have hq : j < genPrimeAt (n+1) := by
    have hge : 1 ≤ k := by by_contra h; rw [Nat.eq_zero_of_not_pos h] at hj; linarith
    nlinarith [hs.trans (Nat.sub_le _ 1)]
  refine ⟨?_,?_,native_full_source_sets_disjoint_before_reset n t r i j ht1 hu hi hq⟩
  · simpa only [nativeFullFlickerRead,(generatedStage_invariant n).2.2.1] using
      squarefree_run_placement hr (hi.trans hj)
  · simpa only [nativeFullFlickerRead,(generatedStage_invariant n).2.2.1] using
      squarefree_run_placement hr hj

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
