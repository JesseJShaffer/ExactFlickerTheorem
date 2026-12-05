import Goldbach.Research.MirroredMUR.ReciprocalShadow

/-! First and second moments of the signed physical margin, after the
prospective charges have been placed. These moments retain early shadows
which can carry a second late-source charge. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open LegendreClosure.LegendreSingleSquareShellCapstone

noncomputable def physicalRowMargin (T resolved : Finset ℕ) (wheel : ℕ → ℕ)
    (z S A B n : ℕ) : ℤ :=
  cellVoidMargin (({n} : Finset ℕ).filter (· ∈ T)) {n} (bp2Primes z S) resolved wheel S A B

private theorem singleton_cofactor_cap {w S A B q n : ℕ} (qp : 0 < q) :
    (clippedCofactors {n} w S A B q).card ≤ if q ∣ n then 1 else 0 := by
  have physical (r : ℕ) (slot : r ∈ clippedCofactors {n} w S A B q) : q*r = n :=
    Finset.mem_singleton.mp (Finset.mem_filter.mp slot).2.2.2.1
  by_cases hit : q ∣ n
  · rw [ite_eq_left hit, ← Finset.card_singleton (n/q)]
    apply Finset.card_le_card
    intro r slot
    apply Finset.mem_singleton.mpr
    rw [← physical r slot, Nat.mul_div_cancel_left _ qp]
  · rw [ite_eq_right hit, Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro r slot
    exact hit ⟨r, (physical r slot).symm⟩

/-- Every physical score is in {-2,-1,0,1}. The +1 events are exactly
the selected primes. The cofactor wheel may vary between owners. -/
theorem physical_row_margin_values {ws z S A B n : ℕ} {T resolved : Finset ℕ} (wheel : ℕ → ℕ)
    (pos : 0 < n) (top : n ≤ B) (shell : SingleSquareShell S A B) (cube : B < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors ws z A B) (done : resolved ⊆ bp2Primes z S)
    (fits : ∀ q ∈ bp2Primes z S, cofactorWheelFits (wheel q) S B q) :
    let m := physicalRowMargin T resolved wheel z S A B n
    (-2 : ℤ) ≤ m ∧ m ≤ 1 ∧ (m = 1 ↔ n ∈ primesOnSubset T) := by
  classical
  by_cases live : n ∈ T
  · have sub := Finset.singleton_subset_iff.mpr (rough live)
    have exactRow := rough_clip_margin_exact wheel shell cube sub fits resolved done
    by_cases prime : n.Prime <;>
      simp [physicalRowMargin, Finset.filter_singleton, live, exactRow, primesOnSubset, prime]
  · let Q := bp2Primes z S
    have cap : (∑ q ∈ Q \ resolved, (clippedCofactors {n} (wheel q) S A B q).card) ≤ 2 := calc
      _ ≤ ∑ q ∈ Q \ resolved, if q ∣ n then 1 else 0 := Finset.sum_le_sum (fun q hq =>
        singleton_cofactor_cap (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2.pos)
      _ = ((Q \ resolved).filter (· ∣ n)).card := by simp
      _ ≤ (Q.filter (· ∣ n)).card := Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
      _ ≤ 2 := physical_late_source_cap pos top cube
    change (∑ q ∈ bp2Primes z S \ resolved, _) ≤ 2 at cap
    simp [physicalRowMargin, Finset.filter_singleton, live, cellVoidMargin,
      prospectiveVoidMargin, remainingVoids, primesOnSubset]
    rw [← Nat.cast_sum]
    have hcap : ((∑ q ∈ bp2Primes z S \ resolved,
        (clippedCofactors {n} (wheel q) S A B q).card : ℕ) : ℤ) ≤ 2 := Nat.cast_le.mpr cap
    have hnonneg : (0 : ℤ) ≤ ((∑ q ∈ bp2Primes z S \ resolved,
        (clippedCofactors {n} (wheel q) S A B q).card : ℕ) : ℤ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith, by intro h; linarith⟩

/-- For a signed score in [-2,1], the quadratic m²+2m gives -1 for a
single shadow, 0 for a double shadow or a zero, and 3 for a winner. -/
theorem shell_shadow_moment_floor {ws z S A B : ℕ} {T D resolved : Finset ℕ} (wheel : ℕ → ℕ)
    (shell : SingleSquareShell S A B) (cube : B < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors ws z A B) (clip : T ⊆ D) (range : ∀ n ∈ D, 0 < n ∧ n ≤ B)
    (done : resolved ⊆ bp2Primes z S) (fits : ∀ q ∈ bp2Primes z S, cofactorWheelFits (wheel q) S B q) :
    let m := physicalRowMargin T resolved wheel z S A B
    ∑ n ∈ D, ((m n)^2 + 2*m n) ≤ 3 * ((primesOnSubset T).card : ℤ) := by
  classical
  let m := physicalRowMargin T resolved wheel z S A B
  let P := primesOnSubset T
  have selected : D.filter (· ∈ P) = P := by
    ext n
    exact Finset.mem_filter.trans ⟨And.right, fun hp => ⟨clip (Finset.mem_filter.mp hp).1, hp⟩⟩
  calc
    ∑ n ∈ D, ((m n)^2 + 2*m n) ≤ ∑ n ∈ D, if n ∈ P then (3 : ℤ) else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨lo, hi, win⟩ := physical_row_margin_values wheel (range n hn).1 (range n hn).2
        shell cube rough done fits
      change -2 ≤ m n at lo
      change m n ≤ 1 at hi
      change m n = 1 ↔ n ∈ P at win
      by_cases present : n ∈ P
      · rw [ite_eq_left present, win.mpr present]
        norm_num
      · rw [ite_eq_right present]
        have miss := mt win.mp present
        have hle0 : m n ≤ 0 := Int.le_of_lt_add_one (lt_of_le_of_ne hi miss)
        have hge0 : 0 ≤ m n + 2 := by linarith
        calc (m n)^2 + 2 * m n = m n * (m n + 2) := by ring
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 hge0
    _ = 3 * (P.card : ℤ) := by rw [← Finset.sum_filter, selected]; simp [mul_comm]

/-- The exact quadratic correction only needs the number of double shadows
when the first and second moments are known. -/
theorem shell_shadow_second_moment_exact {ws z S A B : ℕ} {T D resolved : Finset ℕ} (wheel : ℕ → ℕ)
    (shell : SingleSquareShell S A B) (cube : B < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors ws z A B) (clip : T ⊆ D) (range : ∀ n ∈ D, 0 < n ∧ n ≤ B)
    (done : resolved ⊆ bp2Primes z S) (fits : ∀ q ∈ bp2Primes z S, cofactorWheelFits (wheel q) S B q) :
    let m := physicalRowMargin T resolved wheel z S A B
    ∑ n ∈ D, ((m n)^2 + m n) =
      2 * (((primesOnSubset T).card : ℤ) + ((D.filter (fun n => m n = -2)).card : ℤ)) := by
  classical
  let m := physicalRowMargin T resolved wheel z S A B
  let P := primesOnSubset T
  have selected : D.filter (· ∈ P) = P := by
    ext n
    exact Finset.mem_filter.trans ⟨And.right, fun hp => ⟨clip (Finset.mem_filter.mp hp).1, hp⟩⟩
  calc
    ∑ n ∈ D, ((m n)^2 + m n) = ∑ n ∈ D,
        ((if n ∈ P then (2 : ℤ) else 0) + (if m n = -2 then (2 : ℤ) else 0)) := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨lo, hi, win⟩ := physical_row_margin_values wheel (range n hn).1 (range n hn).2
        shell cube rough done fits
      change -2 ≤ m n at lo
      change m n ≤ 1 at hi
      change m n = 1 ↔ n ∈ P at win
      simp only [← win]
      have possibilities : m n = -2 ∨ m n = -1 ∨ m n = 0 ∨ m n = 1 := by
        rcases eq_or_lt_of_le lo with h | h
        · exact Or.inl h.symm
        · have h1 : (-1 : ℤ) ≤ m n := Int.add_one_le_iff.mpr h
          rcases eq_or_lt_of_le h1 with h | h
          · exact Or.inr (Or.inl h.symm)
          · have h2 : (0 : ℤ) ≤ m n := Int.add_one_le_iff.mpr h
            rcases eq_or_lt_of_le h2 with h | h
            · exact Or.inr (Or.inr (Or.inl h.symm))
            · have h3 : (1 : ℤ) ≤ m n := Int.add_one_le_iff.mpr h
              exact Or.inr (Or.inr (Or.inr (le_antisymm hi h3)))
      rcases possibilities with v | v | v | v <;> norm_num [v]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, selected]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Reflection bijects primes in the upper clip with all native FTDM winners
whose upper endpoint belongs to that clip. A diagonal prime contributes once. -/
theorem reflected_prime_card_eq_frame {width M : ℕ} {T : Finset ℕ} (pos : 0 < width)
    (donors : ∀ n ∈ T, M ≤ n ∧ n ≤ 2*M ∧ (2*M-n).Prime) :
    (primesOnSubset T).card =
      ((FlickerFTDMTransmission.frameWinners width (2*M)).filter (fun a => 2*M-a ∈ T)).card := by
  classical
  apply Finset.card_bij (fun n _ => 2*M-n)
  · intro n hn
    obtain ⟨slot, prime⟩ := Finset.mem_filter.mp hn
    obtain ⟨above, physical, donor⟩ := donors n slot
    have reflect : 2*M-(2*M-n) = n := Nat.sub_sub_self physical
    have halfBound : 2*M-n ≤ (2*M)/2 := by
      rw [Nat.mul_div_cancel_left M Nat.zero_lt_two]
      exact Nat.sub_le_iff_le_add.mpr ((two_mul M).le.trans (Nat.add_le_add_left above M))
    exact Finset.mem_filter.mpr ⟨(ForwardBitmapStepping.mem_frameWinners pos).mpr
      ⟨⟨donor.two_le, halfBound⟩, donor, by rwa [reflect]⟩, by rwa [reflect]⟩
  · intro n hn k hk same
    have first := (donors n (Finset.mem_filter.mp hn).1).2.1
    have second := (donors k (Finset.mem_filter.mp hk).1).2.1
    exact (Nat.sub_sub_self first).symm.trans
      ((congrArg (2*M - ·) same).trans (Nat.sub_sub_self second))
  · intro a ha
    obtain ⟨win, slot⟩ := Finset.mem_filter.mp ha
    obtain ⟨⟨_, half⟩, _, prime⟩ := (ForwardBitmapStepping.mem_frameWinners pos).mp win
    exact ⟨2*M-a, Finset.mem_filter.mpr ⟨slot, prime⟩,
      Nat.sub_sub_self (half.trans (Nat.div_le_self (2*M) 2))⟩

/-- Exact correction and prospective floor for the number of distinct paired
FTDM addresses at the prescribed even, for every positive read width. -/
theorem received_frame_count_of_shadow_moments {width M ws z S A B : ℕ} {T D resolved : Finset ℕ}
    (pos : 0 < width) (wheel : ℕ → ℕ) (shell : SingleSquareShell S A B) (cube : B < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors ws z A B) (clip : T ⊆ D) (range : ∀ n ∈ D, 0 < n ∧ n ≤ B)
    (done : resolved ⊆ bp2Primes z S) (fits : ∀ q ∈ bp2Primes z S, cofactorWheelFits (wheel q) S B q)
    (donors : ∀ n ∈ T, M ≤ n ∧ n ≤ 2*M ∧ (2*M-n).Prime) :
    let m := physicalRowMargin T resolved wheel z S A B
    let pairs := (FlickerFTDMTransmission.frameWinners width (2*M)).filter (fun a => 2*M-a ∈ T)
    (∑ n ∈ D, ((m n)^2 + m n)) =
        2 * ((pairs.card : ℤ) + ((D.filter (fun n => m n = -2)).card : ℤ)) ∧
      (∑ n ∈ D, ((m n)^2 + 2*m n)) ≤ 3 * (pairs.card : ℤ) := by
  have exactCount := shell_shadow_second_moment_exact wheel shell cube rough clip range done fits
  have lower := shell_shadow_moment_floor wheel shell cube rough clip range done fits
  rw [reflected_prime_card_eq_frame pos donors] at exactCount lower
  exact ⟨exactCount, lower⟩

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
