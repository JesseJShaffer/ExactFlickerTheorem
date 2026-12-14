import Goldbach.Research.MirroredMUR.AdmissibleWaveOffsets
import Goldbach.Research.MirroredMUR.AllStrikeProfile
import Operations.OMC.SignedOMC5iBER_Arithmetic
import Mathlib.Tactic.Ring

/-! A fixed finite set of nonnegative corrections for prime differences on a
wave. Its cardinality is effective. Its largest element is existential. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open Operations.OMC.SignedOMC5iBER_Arithmetic (signedOMCComplement)

theorem recurring_zero_difference : recurringPrimeDifference 0 := by
  intro N
  obtain ⟨q, above, prime⟩ := Nat.exists_infinite_primes N
  exact ⟨q, above, prime, by simpa using prime⟩

private def copyCovered (W : ℕ) (A : Finset ℕ) (u : ℕ) : Prop :=
  ∃ i ∈ A, i ≤ u ∧ recurringPrimeDifference (W*(u-i))

/-- The least uncovered copy can be added only while the bank has fewer
than K elements. Earlier copies remain covered from below, including zero. -/
theorem finite_backward_difference_offsets {W K : ℕ}
    (forced : ∀ U : Finset ℕ, K ≤ U.card →
      ∃ i ∈ U, ∃ j ∈ U, i < j ∧ recurringPrimeDifference (W*(j-i))) :
    ∃ F : Finset ℕ, F.card < K ∧ ∀ u, ∃ i ∈ F, i ≤ u ∧ recurringPrimeDifference (W*(u-i)) := by
  classical
  let independent := fun (A : Finset ℕ) => ∀ i ∈ A, ∀ j ∈ A, i < j → ¬recurringPrimeDifference (W*(j-i))
  have few (A : Finset ℕ) (avoid : independent A) : A.card < K := by
    by_contra! big
    obtain ⟨i, hi, j, hj, lt, recurs⟩ := forced A big
    exact avoid i hi j hj lt recurs
  have build (fuel : ℕ) : ∀ A : Finset ℕ, K ≤ A.card+fuel → independent A →
      (∀ i ∈ A, ∀ u ≤ i, copyCovered W A u) →
      ∃ F : Finset ℕ, F.card < K ∧ ∀ u, copyCovered W F u := by
    induction fuel with
    | zero =>
      intro A size avoid _
      exact absurd (few A avoid) (Nat.not_lt_of_ge (size.trans_eq (Nat.add_zero A.card)))
    | succ fuel ih =>
      intro A size avoid coveredBefore
      by_cases done : ∀ u, copyCovered W A u
      · exact ⟨A, few A avoid, done⟩
      push Not at done
      let u := Nat.find done
      have miss : ¬copyCovered W A u := Nat.find_spec done
      have greater (i : ℕ) (hi : i ∈ A) : i < u := by
        by_contra! below
        exact miss (coveredBefore i hi u below)
      have fresh : u ∉ A := fun hu => (lt_irrefl _) (greater u hu)
      have keep (n : ℕ) (old : copyCovered W A n) : copyCovered W (insert u A) n := by
        obtain ⟨i, hi, le, pair⟩ := old
        exact ⟨i, Finset.mem_insert_of_mem hi, le, pair⟩
      apply ih (insert u A)
        (by rw [Finset.card_insert_of_notMem fresh, Nat.add_right_comm, Nat.add_assoc]; exact size)
      · intro i hi j hj lt pair
        rcases Finset.mem_insert.mp hi with rfl | here
        · rcases Finset.mem_insert.mp hj with rfl | there
          · exact (lt_irrefl _) lt
          · exact (lt_asymm lt) (greater j there)
        · rcases Finset.mem_insert.mp hj with rfl | there
          · exact miss ⟨i, here, lt.le, pair⟩
          · exact avoid i here j there lt pair
      · intro i hi n prior
        rcases Finset.mem_insert.mp hi with rfl | here
        · rcases lt_or_eq_of_le prior with before | rfl
          · exact keep n (not_not.mp (Nat.find_min done before))
          · exact ⟨u, Finset.mem_insert_self .., le_rfl, by simpa using recurring_zero_difference⟩
        · exact keep n (coveredBefore i here n prior)
  exact build K ∅ (by simp) (by simp [independent]) (by simp)

/-- The copy and the physical phase determine the allowed correction.
For each fixed phase there are fewer than K choices, uniformly in the target. -/
theorem difference_offsets_on_each_phase {W K : ℕ} (pos : 0 < W)
    (tuples : twoPrimesInTranslates 50) (enough : 50 ≤ residueSieveSupply W tuplePrimes50 K) :
    ∃ F : Finset ℕ, F.card < K ∧ ∀ E, ∃ i ∈ F,
      W*i + E%W ≤ E ∧ recurringPrimeDifference (E-(W*i+E%W)) := by
  obtain ⟨F, size, cover⟩ := finite_backward_difference_offsets
    (recurring_difference_on_wave pos tuples tuplePrimes50 (fun p hp => ((tuplePrimes50_spec p).mp hp).1)
      (fun p pp small => (tuplePrimes50_spec p).mpr ⟨pp,small⟩) enough)
  refine ⟨F, size, fun E => ?_⟩
  obtain ⟨i, hi, below, pair⟩ := cover (E/W)
  have le := Nat.mul_le_mul_left W below
  have coord := Nat.div_add_mod E W
  refine ⟨i, hi, (Nat.add_le_add_right le (E % W)).trans_eq coord, ?_⟩
  rwa [show E-(W*i+E%W) = W*(E/W-i) by
    calc E - (W * i + E % W)
        = (W * (E / W) + E % W) - (W * i + E % W) := congrArg (· - (W * i + E % W)) coord.symm
      _ = W * (E / W) - W * i := by rw [Nat.add_sub_add_right]
      _ = W * (E / W - i) := by rw [Nat.mul_sub]]

/-- On the zero target phase this is a single fixed set of physical offsets.
The correction never exceeds the target, and every corrected gap recurs. -/
theorem difference_offsets_on_multiples {W K : ℕ} (pos : 0 < W)
    (tuples : twoPrimesInTranslates 50) (enough : 50 ≤ residueSieveSupply W tuplePrimes50 K) :
    ∃ offsets : Finset ℕ, offsets.card < K ∧ (∀ X ∈ offsets, W ∣ X) ∧
      ∀ E, W ∣ E → ∃ X ∈ offsets, X ≤ E ∧ recurringPrimeDifference (E-X) := by
  obtain ⟨F, size, cover⟩ := difference_offsets_on_each_phase pos tuples enough
  refine ⟨F.image (W*·), Finset.card_image_le.trans_lt size, ?_, ?_⟩
  · intro X hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    exact dvd_mul_right W i
  · intro E phase
    obtain ⟨i, hi, cap, pair⟩ := cover E
    rw [Nat.mod_eq_zero_of_dvd phase, Nat.add_zero] at cap pair
    exact ⟨W*i, Finset.mem_image_of_mem _ hi, cap, pair⟩

/-- With DHL[50,2], every even uses one of at most 151 fixed even corrections.
Their magnitudes are independent of E. -/
theorem signed_even_151_offsets (tuples : twoPrimesInTranslates 50) :
    ∃ offsets : Finset ℕ, offsets.card ≤ 151 ∧ (∀ X ∈ offsets, 2 ∣ X) ∧
      ∀ E, 2 ∣ E → ∃ X ∈ offsets, X ≤ E ∧ recurringPrimeDifference (E-X) := by
  obtain ⟨F, count, rest⟩ := difference_offsets_on_multiples (W := 2) (K := 152)
    (by norm_num) tuples wave_supply_50.1.ge
  exact ⟨F, Nat.le_of_lt_succ count, rest⟩

/-- On 420k, 70 fixed corrections suffice and every correction preserves
the entire 420 phase. -/
theorem signed_420_seventy_offsets (tuples : twoPrimesInTranslates 50) :
    ∃ offsets : Finset ℕ, offsets.card ≤ 70 ∧ (∀ X ∈ offsets, 420 ∣ X) ∧
      ∀ E, 420 ∣ E → ∃ X ∈ offsets, X ≤ E ∧ recurringPrimeDifference (E-X) := by
  obtain ⟨F, count, rest⟩ := difference_offsets_on_multiples (W := 420) (K := 71)
    (by norm_num) tuples wave_supply_50.2.2.2.2.2.1.ge
  exact ⟨F, Nat.le_of_lt_succ count, rest⟩

/-- Actual odd prime endpoints on the signed branch. On both physical
magnitudes the complete square-onset obstruction profile is empty at every read width. -/
theorem received_signed_difference_of_offset {E X : ℕ} (below : X ≤ E)
    (recurs : recurringPrimeDifference (E-X)) (N width : ℕ) :
    ∃ q ≥ max N 3, ∃ p ≥ q, p.Prime ∧ q.Prime ∧
      (E : ℤ) = (p : ℤ) - q + X ∧ signedOMCComplement ((E : ℤ)-X) p = -(q : ℤ) ∧
      properSources width p = ∅ ∧ properSources width q = ∅ := by
  obtain ⟨q, above, primeQ, primeP⟩ := recurs (max N 3)
  refine ⟨q, above, q+(E-X), Nat.le_add_right q (E-X), primeP, primeQ, ?_, ?_,
    (properSources_empty_iff primeP.two_le).mpr primeP, (properSources_empty_iff primeQ.two_le).mpr primeQ⟩
  · rw [Nat.cast_add, Nat.cast_sub below]
    ring
  · unfold signedOMCComplement
    rw [Nat.cast_add, Nat.cast_sub below]
    ring

/-- A single absolute bound for every even with two distinct odd primes.
If a small target uses its own correction, 5 - 3 gives a positive gap
within the same bound. Above the fixed bank every chosen gap recurs. -/
theorem bounded_distinct_signed_slack (tuples : twoPrimesInTranslates 50) :
    ∃ C : ℕ, ∀ E ≥ 4, 2 ∣ E → ∃ X ≤ C, X < E ∧ 2 ∣ X ∧
      ∃ p q : ℕ, 3 ≤ q ∧ q < p ∧ p.Prime ∧ q.Prime ∧ (E : ℤ) = (p : ℤ)-q+X := by
  obtain ⟨F, _, even, cover⟩ := signed_even_151_offsets tuples
  refine ⟨F.sup id, fun E big two => ?_⟩
  obtain ⟨X, hx, below, recurs⟩ := cover E two
  have cap : X ≤ F.sup id := Finset.le_sup (f := id) hx
  rcases lt_or_eq_of_le below with smaller | rfl
  · obtain ⟨q, large, primeQ, primeP⟩ := recurs 3
    exact ⟨X, cap, smaller, even X hx, q+(E-X), q, large,
      Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt smaller), primeP, primeQ,
      by rw [Nat.cast_add, Nat.cast_sub smaller.le]; ring⟩
  · exact ⟨X-2, (Nat.sub_le X 2).trans cap,
      Nat.sub_lt ((by norm_num : 0 < 4).trans_le big) Nat.zero_lt_two,
      Nat.dvd_sub two (dvd_refl 2), 5, 3, by norm_num, by norm_num,
      by norm_num, Nat.prime_three, by
        have h53 : ((5 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) := by norm_num
        rw [h53, ← Nat.cast_add, Nat.add_sub_of_le ((by norm_num : 2 ≤ 4).trans big)]⟩

noncomputable def recurringCopiesIn (W lo hi : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc lo hi).filter (fun t => recurringPrimeDifference (W*t))

/-- Counts actual recurring gaps on a prescribed copy window widened on
the left by the largest correction. At a zero lower endpoint no extension
is needed, irrespective of the unknown locations of the offsets. -/
theorem recurring_copy_window_count {W : ℕ} {F : Finset ℕ}
    (cover : ∀ u, ∃ i ∈ F, i ≤ u ∧ recurringPrimeDifference (W*(u-i))) (lo hi : ℕ) :
    (Finset.Icc lo hi).card ≤ F.card * (recurringCopiesIn W (lo-F.sup id) hi).card := by
  classical
  let G := recurringCopiesIn W (lo-F.sup id) hi
  have sub : Finset.Icc lo hi ⊆ (F.product G).image (fun x => x.1 + x.2) := by
    intro u hu
    obtain ⟨bottom, top⟩ := Finset.mem_Icc.mp hu
    obtain ⟨i, here, before, gap⟩ := cover u
    have bound : i ≤ F.sup id := Finset.le_sup (f := id) here
    have physical : u-i ∈ G := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr
        ⟨Nat.sub_le_iff_le_add'.mpr
          (bottom.trans ((Nat.add_sub_of_le before).symm.trans_le (Nat.add_le_add_right bound (u - i)))),
         (Nat.sub_le u i).trans top⟩, gap⟩
    exact Finset.mem_image.mpr ⟨(i,u-i), Finset.mem_product.mpr ⟨here,physical⟩,
      Nat.add_sub_of_le before⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (Finset.card_product F G))

/-- Explicit cardinal floor for every prefix on a fixed wavelength.
It includes zero once and gives a lower bound for positive recurring gaps
after subtracting that one position. -/
theorem recurring_copy_prefix_from_tuples {W K : ℕ} (pos : 0 < W)
    (tuples : twoPrimesInTranslates 50) (enough : 50 ≤ residueSieveSupply W tuplePrimes50 K) (N : ℕ) :
    N+1 ≤ (K-1) * (recurringCopiesIn W 0 N).card := by
  obtain ⟨F, size, cover⟩ := finite_backward_difference_offsets
    (recurring_difference_on_wave pos tuples tuplePrimes50 (fun p hp => ((tuplePrimes50_spec p).mp hp).1)
      (fun p pp small => (tuplePrimes50_spec p).mpr ⟨pp,small⟩) enough)
  have atZero := recurring_copy_window_count cover 0 N
  simp only [Nat.card_Icc, Nat.zero_sub, Nat.sub_zero] at atZero
  exact atZero.trans (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt size))

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
