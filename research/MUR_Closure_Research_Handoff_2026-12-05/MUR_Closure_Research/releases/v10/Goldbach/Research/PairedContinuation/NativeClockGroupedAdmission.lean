module

public import Goldbach.Research.PairedContinuation.NativePhaseClockFibers
public import Goldbach.Research.PairedContinuation.ShortWindowGroupedSurvival

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators

noncomputable section

theorem phaseWindowCount_union_exact (f g : ℕ → Prop) (a n : ℕ) :
    phaseWindowCount (fun k => f k ∨ g k) a n =
      phaseWindowCount f a n + phaseWindowCount g a n -
        phaseWindowCount (fun k => f k ∧ g k) a n := by
  classical
  let F := (Finset.range n).filter (fun i => f (a + i))
  let G := (Finset.range n).filter (fun i => g (a + i))
  have hu : phaseWindowCount (fun k => f k ∨ g k) a n = (F ∪ G).card := by
    unfold phaseWindowCount
    apply congrArg Finset.card
    ext i
    simp only [F, G, Finset.mem_filter, Finset.mem_union]
    tauto
  have hi : phaseWindowCount (fun k => f k ∧ g k) a n = (F ∩ G).card := by
    unfold phaseWindowCount
    apply congrArg Finset.card
    ext i
    simp only [F, G, Finset.mem_filter, Finset.mem_inter]
    tauto
  rw [hu, hi, Finset.card_union]
  rfl

theorem nativeClock_lcm_iff (t s : ℕ) (x : ℤ) :
    ((Nat.lcm t s : ℕ) : ℤ) ∣ x ↔ (t : ℤ) ∣ x ∧ (s : ℤ) ∣ x := by
  rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]

/-- Two source hits are grouped with their exact common-hit clock removed once. -/
def nativePairClockMass (f : ℕ → Prop) (a P n A t s : ℕ) (u : ℤ) : ℕ :=
  nativePhaseClockMass f a P n A t u + nativePhaseClockMass f a P n A s u -
    nativePhaseClockMass f a P n A (Nat.lcm t s) u

theorem phaseWindowCount_pair_eq_nativePhaseClock (f : ℕ → Prop)
    (a P n A t s : ℕ) (u : ℤ) (hP : 0 < P) (ht : 0 < t) (hs : 0 < s)
    (hf : Function.Periodic f P) :
    phaseWindowCount (fun k => f k ∧
      ((t : ℤ) ∣ (A : ℤ) * k + u ∨ (s : ℤ) ∣ (A : ℤ) * k + u)) a n =
      nativePairClockMass f a P n A t s u := by
  have hu : (fun k => f k ∧
      ((t : ℤ) ∣ (A : ℤ) * k + u ∨ (s : ℤ) ∣ (A : ℤ) * k + u)) =
      (fun k => (f k ∧ (t : ℤ) ∣ (A : ℤ) * k + u) ∨
        (f k ∧ (s : ℤ) ∣ (A : ℤ) * k + u)) := by
    funext k
    exact propext and_or_left
  have hi : (fun k => (f k ∧ (t : ℤ) ∣ (A : ℤ) * k + u) ∧
      (f k ∧ (s : ℤ) ∣ (A : ℤ) * k + u)) =
      (fun k => f k ∧ ((Nat.lcm t s : ℕ) : ℤ) ∣ (A : ℤ) * k + u) := by
    funext k
    rw [nativeClock_lcm_iff]
    exact propext (by tauto)
  rw [hu, phaseWindowCount_union_exact, hi,
    phaseWindowCount_eq_nativePhaseClock _ a P n A t u hP ht hf,
    phaseWindowCount_eq_nativePhaseClock _ a P n A s u hP hs hf,
    phaseWindowCount_eq_nativePhaseClock _ a P n A (Nat.lcm t s) u hP
      (Nat.lcm_pos ht hs) hf]
  rfl

theorem phaseWindowCount_lower_pair_eq_nativePhaseClock (f : ℕ → Prop)
    (a P n A t s : ℕ) (hP : 0 < P) (ht : 0 < t) (hs : 0 < s)
    (hf : Function.Periodic f P) :
    phaseWindowCount (fun k => f k ∧ (t ∣ A * k ∨ s ∣ A * k)) a n =
      nativePairClockMass f a P n A t s 0 := by
  have heq : (fun k => f k ∧ (t ∣ A * k ∨ s ∣ A * k)) =
      (fun k => f k ∧ ((t : ℤ) ∣ (A : ℤ) * k + 0 ∨
        (s : ℤ) ∣ (A : ℤ) * k + 0)) := by
    funext k
    exact propext (and_congr_right fun _ =>
      or_congr (nativeLowerStrike_iff_int A t k) (nativeLowerStrike_iff_int A s k))
  rw [heq]
  exact phaseWindowCount_pair_eq_nativePhaseClock f a P n A t s 0 hP ht hs hf

theorem nativeReflectedCongruence_iff_int (E A m k : ℕ) :
    (A * k) % m = E % m ↔ (m : ℤ) ∣ (A : ℤ) * k + -(E : ℤ) := by
  change A * k ≡ E [MOD m] ↔ _
  rw [Nat.modEq_iff_dvd, Int.natCast_mul]
  have heq : (A : ℤ) * k + -(E : ℤ) = -((E : ℤ) - (A : ℤ) * k) := by ring
  rw [heq, Int.dvd_neg]

theorem phaseWindowCount_congruence_eq_nativePhaseClock (f : ℕ → Prop)
    (E a P n A m : ℕ) (hP : 0 < P) (hm : 0 < m) (hf : Function.Periodic f P) :
    phaseWindowCount (fun k => f k ∧ (A * k) % m = E % m) a n =
      nativePhaseClockMass f a P n A m (-(E : ℤ)) := by
  have heq : (fun k => f k ∧ (A * k) % m = E % m) =
      (fun k => f k ∧ (m : ℤ) ∣ (A : ℤ) * k + -(E : ℤ)) := by
    funext k
    exact propext (and_congr_right fun _ => nativeReflectedCongruence_iff_int E A m k)
  rw [heq]
  exact phaseWindowCount_eq_nativePhaseClock f a P n A m (-(E : ℤ)) hP hm hf


/-- Two omission sources share one union charge; all other sources remain explicit. -/
theorem phaseWindowCount_pair_correction (f g : ℕ → Prop) (O : Finset ℕ)
    (A a n t s : ℕ)
    (hclear : ∀ k, g k → (∀ j ∈ O, ¬ j ∣ A * k) → f k) :
    phaseWindowCount g a n -
      (phaseWindowCount (fun k => g k ∧ (t ∣ A * k ∨ s ∣ A * k)) a n +
        ∑ j ∈ O \ {t, s}, phaseWindowCount (fun k => g k ∧ j ∣ A * k) a n) ≤
      phaseWindowCount f a n := by
  classical
  let R := O \ {t, s}
  let hit := fun j k => if j = t then (t ∣ A * k ∨ s ∣ A * k) else j ∣ A * k
  have htR : t ∉ R := by simp [R]
  have h := phaseWindowCount_grouped_correction f g hit (insert t R) a n (by
    intro k hg hc
    apply hclear k hg
    intro j hj hd
    have hpair : ¬ (t ∣ A * k ∨ s ∣ A * k) := by
      simpa only [hit, ite_true] using hc t (Finset.mem_insert_self t R)
    by_cases hjt : j = t
    · exact hpair (Or.inl (hjt ▸ hd))
    · by_cases hjs : j = s
      · exact hpair (Or.inr (hjs ▸ hd))
      · have hjR : j ∈ R := by simp [R, hj, hjt, hjs]
        have hn := hc j (Finset.mem_insert_of_mem hjR)
        exact hn (by simpa only [hit, ite_eq_right hjt] using hd))
  have hsum : (∑ j ∈ insert t R, phaseWindowCount (fun k => g k ∧ hit j k) a n) =
      phaseWindowCount (fun k => g k ∧ (t ∣ A * k ∨ s ∣ A * k)) a n +
        ∑ j ∈ R, phaseWindowCount (fun k => g k ∧ j ∣ A * k) a n := by
    rw [Finset.sum_insert htR]
    simp only [hit, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hjt : j ≠ t := by
      intro heq
      exact htR (heq ▸ hj)
    simp only [ite_eq_right hjt]
  rw [hsum] at h
  exact h

/-- Native clocks charge one selected pair by its exact union. -/
def nativePairCorrectionLower (g : ℕ → Prop) (O : Finset ℕ)
    (a P n A t s : ℕ) : ℕ :=
  nativePhaseBaseMass g a P n -
    (nativePairClockMass g a P n A t s 0 +
      ∑ j ∈ O \ {t, s}, nativePhaseClockMass g a P n A j 0)

theorem nativePairCorrectionLower_le_count (f g : ℕ → Prop) (O : Finset ℕ)
    (a P n A t s : ℕ) (hP : 0 < P) (ht : 0 < t) (hs : 0 < s)
    (hO : ∀ j ∈ O, 0 < j) (hg : Function.Periodic g P)
    (hclear : ∀ k, g k → (∀ j ∈ O, ¬ j ∣ A * k) → f k) :
    nativePairCorrectionLower g O a P n A t s ≤ phaseWindowCount f a n := by
  classical
  have h := phaseWindowCount_pair_correction f g O A a n t s hclear
  have hsum : (∑ j ∈ O \ {t, s}, phaseWindowCount (fun k => g k ∧ j ∣ A * k) a n) =
      ∑ j ∈ O \ {t, s}, nativePhaseClockMass g a P n A j 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    exact phaseWindowCount_lower_eq_nativePhaseClock g a P n A j hP
      (hO j (Finset.mem_sdiff.mp hj).1) hg
  rw [phaseWindowCount_eq_nativePhaseBase g a P n hP hg,
    phaseWindowCount_lower_pair_eq_nativePhaseClock g a P n A t s hP ht hs hg, hsum] at h
  exact h

/-- Both sides use exact retained-phase clocks; omitted ownership remains charged. -/
def nativePairPhaseBound (E p r : ℕ) (S L₀ B : Finset ℕ) (a n t s : ℕ) : ℕ :=
  let P := reducedGroupedPeriod r L₀ B
  let g := groupedPhaseMask E p r S L₀ B
  nativePairCorrectionLower g (earlierPrimeSources p \ L₀) a P n p t s -
    ∑ j ∈ earlierPrimeSources r \ B, nativePhaseClockMass g a P n p j (-(E : ℤ))

theorem nativePairPhaseBound_le_floor (E p r : ℕ) (S L₀ B : Finset ℕ)
    (a n t s : ℕ) (hr : r.Prime)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r)
    (ht : t ∈ earlierPrimeSources p \ L₀) (hs : s ∈ earlierPrimeSources p \ L₀) :
    nativePairPhaseBound E p r S L₀ B a n t s ≤
      phaseVetoFloor (groupedPhaseMask E p r S (earlierPrimeSources p) B)
        (fun j k => (p * k) % j = E % j) (earlierPrimeSources r \ B) a n := by
  classical
  let P := reducedGroupedPeriod r L₀ B
  let g := groupedPhaseMask E p r S L₀ B
  let f := groupedPhaseMask E p r S (earlierPrimeSources p) B
  have hpos : ∀ j ∈ earlierPrimeSources p, 0 < j :=
    fun j hj => (Finset.mem_filter.mp hj).2.pos
  have hO : ∀ j ∈ earlierPrimeSources p \ L₀, 0 < j :=
    fun j hj => hpos j (Finset.mem_sdiff.mp hj).1
  have hP : 0 < P := reducedGroupedPeriod_pos r L₀ B hr.pos
    (fun j hj => hpos j (hL₀ hj))
    (fun j hj => (Finset.mem_filter.mp (hB hj)).2.pos)
  have hg : Function.Periodic g P := reducedGroupedPeriod_periodic E p r S L₀ B
  have hl := nativePairCorrectionLower_le_count f g (earlierPrimeSources p \ L₀)
    a P n p t s hP (hO t ht) (hO s hs) hO hg (by
      intro k hk hc
      refine ⟨hk.1, ?_, hk.2.2⟩
      intro j hj hz
      by_cases hj₀ : j ∈ L₀
      · exact hk.2.1 j hj₀ hz
      · exact hc j (Finset.mem_sdiff.mpr ⟨hj, hj₀⟩) (Nat.dvd_of_mod_eq_zero hz))
  have hu : (∑ j ∈ earlierPrimeSources r \ B,
      phaseWindowCount (fun k => f k ∧ (p * k) % j = E % j) a n) ≤
      ∑ j ∈ earlierPrimeSources r \ B, nativePhaseClockMass g a P n p j (-(E : ℤ)) := by
    apply Finset.sum_le_sum
    intro j hj
    have hjpos : 0 < j := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.pos
    have hm := phaseWindowCount_mono_pred
      (fun k => f k ∧ (p * k) % j = E % j)
      (fun k => g k ∧ (p * k) % j = E % j) a n (by
        intro k hk
        exact ⟨groupedPhaseMask_mono_lower E p r S (earlierPrimeSources p) L₀ B hL₀ k hk.1,
          hk.2⟩)
    rw [phaseWindowCount_congruence_eq_nativePhaseClock g E a P n p j hP hjpos hg] at hm
    exact hm
  exact (Nat.sub_le_sub_right hl _).trans (Nat.sub_le_sub_left hu _)

/-- The reciprocal interval and the proper reflected square onset are inherited exactly. -/
theorem physical_grouped_floor_ge_native_pair (E L U p r : ℕ) (S L₀ B : Finset ℕ)
    (t s : ℕ) (hp : p.Prime) (hr : r.Prime)
    (hE : r * r ≤ E) (hUE : U ≤ E)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r)
    (ht : t ∈ earlierPrimeSources p \ L₀) (hs : s ∈ earlierPrimeSources p \ L₀) :
    let a := groupedCofactorLower L p
    let n := groupedCofactorUpper E U p r + 1 - a
    nativePairPhaseBound E p r S L₀ B a n t s ≤
      groupedAdmissionFloor (physicalProperCredit (groupedOwnedCofactorWindow L U p S) E p r)
        (earlierPrimeSources r) B (fun j k => j ∣ E - p * k) := by
  dsimp only
  rw [physical_grouped_floor_eq_phase_floor E L U p r S B hp hE hUE hB]
  exact nativePairPhaseBound_le_floor E p r S L₀ B _ _ t s hr hL₀ hB ht hs

/-- An invalid pair contributes zero; every existing short-window policy is retained. -/
def concreteNativeClockRowGain (M p r : ℕ) (L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) (t s : ℕ) : ℕ :=
  max (concreteShortWindowRowGain M p r L₀ B I D)
    (if 5 ≤ p ∧ r * r ≤ 2 * M ∧
        t ∈ earlierPrimeSources p \ L₀ ∧ s ∈ earlierPrimeSources p \ L₀ then
      let A := activeReflectedBlock (2 * M) p (earlierPrimeSources p) B
      let a := groupedCofactorLower 3 p
      let n := groupedCofactorUpper (2 * M) (M - 1) p r + 1 - a
      nativePairPhaseBound (2 * M) p r (concreteCollisionResidues (2 * M) p) L₀ A a n t s
    else 0)

theorem concreteShortWindowRowGain_le_nativeClock (M p r : ℕ) (L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) (t s : ℕ) :
    concreteShortWindowRowGain M p r L₀ B I D ≤
      concreteNativeClockRowGain M p r L₀ B I D t s := le_max_left _ _

theorem concreteNativeClockRowGain_zero_of_low_owner (M p r : ℕ) (L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) (t s : ℕ) (hp : p < 5) :
    concreteNativeClockRowGain M p r L₀ B I D t s = 0 := by
  have hp5 : ¬ 5 ≤ p := not_le.mpr hp
  simp [concreteNativeClockRowGain, concreteShortWindowRowGain, hp5]

theorem concrete_native_clock_row_gain_le_floor (M p r : ℕ) (L₀ B I : Finset ℕ)
    (D : ℕ → Finset ℕ) (t s : ℕ)
    (hp : p.Prime) (hr : r.Prime) (hpE : ¬ p ∣ 2 * M)
    (hL₀ : L₀ ⊆ earlierPrimeSources p) (hB : B ⊆ earlierPrimeSources r)
    (hD : ∀ j ∈ I, D j ⊆ earlierPrimeSources p)
    (hcover : ∀ j ∈ earlierPrimeSources p \ L₀, ∃ i ∈ I, j ∈ D i) :
    concreteNativeClockRowGain M p r L₀ B I D t s ≤
      groupedAdmissionFloor (concreteProperCredit M p r)
        (earlierPrimeSources r) B (fun j k => j ∣ 2 * M - p * k) := by
  classical
  unfold concreteNativeClockRowGain
  apply max_le (concrete_short_window_row_gain_le_floor M p r L₀ B I D
    hp hr hpE hL₀ hB hD hcover)
  split_ifs with h
  · let A := activeReflectedBlock (2 * M) p (earlierPrimeSources p) B
    have hA : A ⊆ earlierPrimeSources r := (activeReflectedBlock_subset _ _ _ _).trans hB
    have hUE : M - 1 ≤ 2 * M := (Nat.sub_le M 1).trans (by linarith)
    have hb := physical_grouped_floor_ge_native_pair
      (2 * M) 3 (M - 1) p r (concreteCollisionResidues (2 * M) p) L₀ A t s
      hp hr h.2.1 hUE hL₀ hA h.2.2.1 h.2.2.2
    rw [← physical_grouped_floor_active_block (2 * M) 3 (M - 1) p r
      (concreteCollisionResidues (2 * M) p) B hp hUE hpE] at hb
    simpa only [concreteProperCredit, concreteJointCofactors,
      ite_eq_right (not_lt.mpr h.1)] using hb
  · exact Nat.zero_le _

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
