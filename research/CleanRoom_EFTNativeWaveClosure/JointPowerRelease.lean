module

public import PowerBoundaryTurnover

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure

open Topologies.Domains.ExactExponentDomains_PrimeEx
open FlickerWaveform.PrimeFlicker_Definitions
open Goldbach.Research.PairedContinuation.BilateralOMCRatchetAndSecondCompositeBridge (shadowExcess)

@[expose] public section

/-- Each label may have a different target depth. -/
def tierStrikes (P : Finset ℕ) (E : ℕ → ℕ) (A r t : ℕ) : Finset ℕ :=
  P.filter fun p => p^(E p) ∣ A*t+r

private theorem tier_count_eq {A r p : ℕ} (hp : p.Prime) (e t₀ J : ℕ) :
    shiftedClockCountNat A (p^e) t₀ J (r : ℤ) =
    ((Finset.Ico t₀ (t₀+J)).filter fun t => p^e ∣ A*t+r).card := by
  rw [(shiftedClockCountNat_eq_intFloor_and_card (r : ℤ) (pow_pos hp.pos e)).2]
  refine congrArg Finset.card (Finset.filter_congr fun t _ => ?_)
  exact_mod_cast (Iff.rfl : p^e ∣ A*t+r ↔ p^e ∣ A*t+r)

/-- The inverse shadow count and every collision correction use exactly
the same physical clip, even when there are no complete periods. -/
theorem tier_release_exact {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (E : ℕ → ℕ) (A r t₀ J : ℕ) :
    let I := Finset.Ico t₀ (t₀+J)
    let S := tierStrikes P E A r
    (I.filter (fun t => S t = ∅)).card +
      ∑ p ∈ P, shiftedClockCountNat A (p^(E p)) t₀ J (r : ℤ) =
      J + ∑ t ∈ I, shadowExcess (S t).card := by
  intro I S
  have hcount : (∑ p ∈ P, shiftedClockCountNat A (p^(E p)) t₀ J (r : ℤ)) =
      ∑ t ∈ I, (S t).card := by
    calc
      _ = ∑ p ∈ P, (I.filter fun t => p^(E p) ∣ A*t+r).card :=
        Finset.sum_congr rfl fun p h => tier_count_eq (hP p h) _ _ _
      _ = _ := by
        simp only [S,tierStrikes,Finset.card_filter]
        exact Finset.sum_comm
  have hj : (∑ _t ∈ I, (1 : ℕ)) = J := by simp [I]
  rw [hcount, ← hj, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : S t = ∅
  · simp [h,shadowExcess]
  · rw [ite_eq_right h,zero_add,shadowExcess,
        Nat.add_sub_of_le (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h))]

private theorem tier_gap {A r p i j e : ℕ} (hA : 1 ≤ A) (hp : p.Prime)
    (hi : p^e ∣ A*i+r) (hj : p^e ∣ A*j+r) (hij : i < j) :
    p^(e - eDepthExec A p) ≤ j-i := by
  have hsub : p^e ∣ A*(j-i) := by
    rw [Nat.mul_sub_left_distrib, ← Nat.add_sub_add_right (A*j) r (A*i)]
    exact Nat.dvd_sub hj hi
  have hji := Nat.sub_pos_of_lt hij
  have he := (wave_depth_iff (Nat.mul_pos hA hji) hp.two_le e).mpr hsub
  rw [eDepthExec_mul hA hji hp, add_comm] at he
  exact Nat.le_of_dvd hji ((wave_depth_iff hji hp.two_le _).mp (Nat.sub_le_iff_le_add.mpr he))

theorem tier_release_one_hit {A r p e t₀ J : ℕ} (hA : 1 ≤ A) (hp : p.Prime)
    (hJ : J ≤ p^(e - eDepthExec A p)) :
    shiftedClockCountNat A (p^e) t₀ J (r : ℤ) ≤ 1 := by
  rw [tier_count_eq hp]
  refine Finset.card_le_one.mpr fun i hi j hj => ?_
  obtain ⟨hi,hdi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,hdj⟩ := Finset.mem_filter.mp hj
  obtain ⟨hil,hiu⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hjl,hju⟩ := Finset.mem_Ico.mp hj
  rcases lt_trichotomy i j with h|h|h
  · have hgap := hJ.trans (tier_gap hA hp hdi hdj h)
    have ht := Nat.sub_add_cancel h.le
    linarith
  · exact h
  · have hgap := hJ.trans (tier_gap hA hp hdj hdi h)
    have ht := Nat.sub_add_cancel h.le
    linarith

theorem tier_release_floor {P : Finset ℕ} {E : ℕ → ℕ} {A J : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hA : 1 ≤ A)
    (hJ : ∀ p ∈ P, J ≤ p^(E p - eDepthExec A p)) (r t₀ : ℕ) :
    let I := Finset.Ico t₀ (t₀+J)
    let S := tierStrikes P E A r
    J + (∑ t ∈ I, shadowExcess (S t).card) ≤
      (I.filter (fun t => S t = ∅)).card + P.card := by
  intro I S
  apply le_trans (tier_release_exact hP E A r t₀ J).symm.le
  apply Nat.add_le_add_left
  exact (Finset.sum_le_sum (s := P) (fun p h =>
    tier_release_one_hit (r := r) (t₀ := t₀) hA (hP p h) (hJ p h))).trans_eq (by simp)

/-- In every window with one more copy than tracked labels, some copy
has no extra depth at any of them, provided every label exceeds their
number. This conclusion is local to the specified bank. -/
theorem simultaneous_depth_release {P : Finset ℕ} {A : ℕ}
    (hA : 1 ≤ A) (hP : ∀ p ∈ P, p.Prime ∧ P.card < p) {r : ℕ} (hr : 1 ≤ r)
    (t₀ : ℕ) :
    ∃ t ∈ Finset.Ico t₀ (t₀+(P.card+1)), ∀ p ∈ P, eDepthExec (A*t+r) p ≤ eDepthExec A p := by
  let E := fun p => eDepthExec A p + 1
  have hd (p : ℕ) (hp : p ∈ P) : P.card+1 ≤ p^(E p - eDepthExec A p) := by
    simpa [E] using (Nat.succ_le_of_lt (hP p hp).2)
  have hh := tier_release_floor (fun p h => (hP p h).1) hA hd r t₀
  let I := Finset.Ico t₀ (t₀+(P.card+1))
  let S := tierStrikes P E A r
  have hc : P.card+1 ≤ (I.filter (fun t => S t = ∅)).card + P.card :=
    (Nat.le_add_right _ _).trans hh
  have hx : 0 < (I.filter (fun t => S t = ∅)).card := by linarith
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hx
  obtain ⟨hi,hs⟩ := Finset.mem_filter.mp ht
  refine ⟨t,hi,fun p h => Nat.le_of_not_gt fun hd' => ?_⟩
  have hh' : p ∈ S t := Finset.mem_filter.mpr ⟨h,
    (wave_depth_iff (hr.trans (Nat.le_add_left _ _)) (hP p h).1.two_le (E p)).mp hd'⟩
  rw [hs] at hh'
  exact Finset.notMem_empty p hh'

end
end ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
