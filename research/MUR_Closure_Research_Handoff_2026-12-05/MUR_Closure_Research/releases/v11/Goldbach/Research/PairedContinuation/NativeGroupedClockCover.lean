module

public import Goldbach.Research.PairedContinuation.NativeClockGroupedAdmission

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators

noncomputable section

/-- Each covered position is assigned to its least hitting label. -/
theorem phaseWindowCount_firstHit_sum (f : ℕ → Prop) (T : Finset ℕ)
    (hit : ℕ → ℕ → Prop) (a n : ℕ) :
    phaseWindowCount (fun k => f k ∧ ∃ t ∈ T, hit t k) a n =
      ∑ t ∈ T, phaseWindowCount
        (fun k => (f k ∧ ∀ s ∈ T, s < t → ¬ hit s k) ∧ hit t k) a n := by
  classical
  let cells : Finset ((_ : ℕ) × ℕ) := T.sigma (fun t =>
    (Finset.range n).filter (fun i =>
      (f (a + i) ∧ ∀ s ∈ T, s < t → ¬ hit s (a + i)) ∧ hit t (a + i)))
  have hcard : cells.card =
      ((Finset.range n).filter (fun i => f (a + i) ∧ ∃ t ∈ T, hit t (a + i))).card := by
    apply Finset.card_bij (fun z _ => z.2)
    · intro z hz
      obtain ⟨ht, hi⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hin, ⟨hf, _⟩, hhit⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hin, hf, z.1, ht, hhit⟩
    · intro z hz w hw heq
      obtain ⟨ht, hi⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hs, hj⟩ := Finset.mem_sigma.mp hw
      obtain ⟨_, ⟨_, hc⟩, hh⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, ⟨_, hd⟩, hk⟩ := Finset.mem_filter.mp hj
      have hlabels : z.1 = w.1 := by
        rcases lt_trichotomy z.1 w.1 with h | h | h
        · exact False.elim (hd z.1 ht h (by simpa only [heq] using hh))
        · exact h
        · exact False.elim (hc w.1 hs h (by simpa only [heq] using hk))
      exact Sigma.ext hlabels (heq_of_eq heq)
    · intro i hi
      obtain ⟨hin, hf, hex⟩ := Finset.mem_filter.mp hi
      let t := Nat.find hex
      have ht : t ∈ T ∧ hit t (a + i) := Nat.find_spec hex
      refine ⟨⟨t, i⟩, Finset.mem_sigma.mpr
        ⟨ht.1, Finset.mem_filter.mpr ⟨hin, ⟨hf, ?_⟩, ht.2⟩⟩, rfl⟩
      intro s hs hst hh
      exact Nat.find_min hex hst ⟨hs, hh⟩
  have hcount : phaseWindowCount (fun k => f k ∧ ∃ t ∈ T, hit t k) a n =
      ((Finset.range n).filter (fun i => f (a + i) ∧ ∃ t ∈ T, hit t (a + i))).card := by
    unfold phaseWindowCount
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter]
  rw [hcount, ← hcard]
  simp only [cells, Finset.card_sigma, phaseWindowCount]

theorem phaseWindowCount_clear_eq_sub_cover (f : ℕ → Prop) (T : Finset ℕ)
    (hit : ℕ → ℕ → Prop) (a n : ℕ) :
    phaseWindowCount (fun k => f k ∧ ∀ t ∈ T, ¬ hit t k) a n =
      phaseWindowCount f a n -
        phaseWindowCount (fun k => f k ∧ ∃ t ∈ T, hit t k) a n := by
  classical
  let C := (Finset.range n).filter (fun i => f (a + i))
  have h : phaseWindowCount (fun k => f k ∧ ∃ t ∈ T, hit t k) a n +
      phaseWindowCount (fun k => f k ∧ ∀ t ∈ T, ¬ hit t k) a n =
        phaseWindowCount f a n := by
    simpa only [C, phaseWindowCount, Finset.filter_filter, not_exists, not_and] using
      (Finset.card_filter_add_card_filter_not
        (s := C) (fun i => ∃ t ∈ T, hit t (a + i)))
  rw [← h, Nat.add_sub_cancel_left]

/-- A prior mask contains only explicit affine divisibility exclusions. -/
def nativeGroupedClockPriorMask (f : ℕ → Prop) (T : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (A t k : ℕ) : Prop :=
  f k ∧ ∀ s ∈ T, s < t → ¬ (m s : ℤ) ∣ (A : ℤ) * k + u s

/-- Earlier moduli enlarge the period once each, even when labels share a modulus. -/
def nativeGroupedClockPeriod (P : ℕ) (T : Finset ℕ) (m : ℕ → ℕ) (t : ℕ) : ℕ :=
  Nat.lcm P (∏ d ∈ (T.filter (fun s => s < t)).image m, d)

theorem nativeGroupedClockPeriod_pos (P : ℕ) (T : Finset ℕ) (m : ℕ → ℕ) (t : ℕ)
    (hP : 0 < P) (hm : ∀ s ∈ T, 0 < m s) :
    0 < nativeGroupedClockPeriod P T m t := by
  apply Nat.lcm_pos hP
  apply Finset.prod_pos
  intro d hd
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
  exact hm s (Finset.mem_filter.mp hs).1

theorem nativeGroupedClockPeriod_base_dvd (P : ℕ) (T : Finset ℕ)
    (m : ℕ → ℕ) (t : ℕ) : P ∣ nativeGroupedClockPeriod P T m t :=
  Nat.dvd_lcm_left _ _

theorem nativeGroupedClockPeriod_source_dvd (P : ℕ) (T : Finset ℕ)
    (m : ℕ → ℕ) (t s : ℕ) (hs : s ∈ T) (hst : s < t) :
    m s ∣ nativeGroupedClockPeriod P T m t := by
  have hmem : m s ∈ (T.filter (fun s => s < t)).image m :=
    Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hst⟩, rfl⟩
  exact (Finset.dvd_prod_of_mem (fun d : ℕ => d) hmem).trans (Nat.dvd_lcm_right _ _)

theorem nativeAffineStrike_periodic (A m P : ℕ) (u : ℤ) (hmP : m ∣ P) :
    Function.Periodic (fun k : ℕ => (m : ℤ) ∣ (A : ℤ) * k + u) P := by
  intro k
  apply propext
  have hd : (m : ℤ) ∣ (A : ℤ) * (P : ℤ) := by
    obtain ⟨d, hd⟩ := hmP
    refine ⟨(A : ℤ) * d, ?_⟩
    rw [hd]
    push_cast
    ring
  have heq : (A : ℤ) * (k + P : ℕ) + u =
      ((A : ℤ) * k + u) + (A : ℤ) * P := by
    push_cast
    ring
  dsimp only
  rw [heq]
  constructor
  · intro h
    have hsub := dvd_sub h hd
    simpa only [add_sub_cancel_right] using hsub
  · intro h
    exact dvd_add h hd

theorem nativeGroupedClockPriorMask_periodic (f : ℕ → Prop) (T : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (P A t : ℕ) (hf : Function.Periodic f P) :
    Function.Periodic (nativeGroupedClockPriorMask f T m u A t)
      (nativeGroupedClockPeriod P T m t) := by
  let Q := nativeGroupedClockPeriod P T m t
  have hfQ : Function.Periodic f Q := by
    obtain ⟨d, hd⟩ := nativeGroupedClockPeriod_base_dvd P T m t
    change Function.Periodic f (nativeGroupedClockPeriod P T m t)
    rw [hd]
    simpa only [Nat.cast_id, Nat.mul_comm] using hf.nat_mul d
  intro k
  unfold nativeGroupedClockPriorMask
  rw [hfQ k]
  congr 1
  apply propext
  constructor <;> intro hc s hs hst hh
  · have hperiod := nativeAffineStrike_periodic A (m s) Q (u s)
      (nativeGroupedClockPeriod_source_dvd P T m t s hs hst)
    exact hc s hs hst (Eq.mpr (hperiod k) hh)
  · have hperiod := nativeAffineStrike_periodic A (m s) Q (u s)
      (nativeGroupedClockPeriod_source_dvd P T m t s hs hst)
    exact hc s hs hst (Eq.mp (hperiod k) hh)

/-- Positive first-hit masses retain distinct offsets and all earlier exclusions. -/
def nativeGroupedClockMass (f : ℕ → Prop) (T : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (a P n A : ℕ) : ℕ :=
  ∑ t ∈ T, nativePhaseClockMass (nativeGroupedClockPriorMask f T m u A t)
    a (nativeGroupedClockPeriod P T m t) n A (m t) (u t)

theorem phaseWindowCount_eq_nativeGroupedClock (f : ℕ → Prop) (T : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (a P n A : ℕ)
    (hP : 0 < P) (hm : ∀ t ∈ T, 0 < m t) (hf : Function.Periodic f P) :
    phaseWindowCount (fun k => f k ∧ ∃ t ∈ T, (m t : ℤ) ∣ (A : ℤ) * k + u t) a n =
      nativeGroupedClockMass f T m u a P n A := by
  rw [phaseWindowCount_firstHit_sum]
  apply Finset.sum_congr rfl
  intro t ht
  exact phaseWindowCount_eq_nativePhaseClock (nativeGroupedClockPriorMask f T m u A t)
    a (nativeGroupedClockPeriod P T m t) n A (m t) (u t)
    (nativeGroupedClockPeriod_pos P T m t hP hm) (hm t ht)
    (nativeGroupedClockPriorMask_periodic f T m u P A t hf)

theorem phaseWindowCount_clear_eq_nativeGroupedClock (f : ℕ → Prop) (T : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (a P n A : ℕ)
    (hP : 0 < P) (hm : ∀ t ∈ T, 0 < m t) (hf : Function.Periodic f P) :
    phaseWindowCount (fun k => f k ∧ ∀ t ∈ T, ¬ (m t : ℤ) ∣ (A : ℤ) * k + u t) a n =
      nativePhaseBaseMass f a P n - nativeGroupedClockMass f T m u a P n A := by
  rw [phaseWindowCount_clear_eq_sub_cover,
    phaseWindowCount_eq_nativePhaseBase f a P n hP hf,
    phaseWindowCount_eq_nativeGroupedClock f T m u a P n A hP hm hf]

theorem nativeGroupedClockMass_le_base (f : ℕ → Prop) (T : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (a P n A : ℕ)
    (hP : 0 < P) (hm : ∀ t ∈ T, 0 < m t) (hf : Function.Periodic f P) :
    nativeGroupedClockMass f T m u a P n A ≤ nativePhaseBaseMass f a P n := by
  rw [← phaseWindowCount_eq_nativeGroupedClock f T m u a P n A hP hm hf,
    ← phaseWindowCount_eq_nativePhaseBase f a P n hP hf]
  exact phaseWindowCount_mono_pred _ _ a n (fun _ hk => hk.1)

theorem nativeGroupedClockMass_mono (f : ℕ → Prop) (T U : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (a P n A : ℕ) (hTU : T ⊆ U)
    (hP : 0 < P) (hm : ∀ t ∈ U, 0 < m t) (hf : Function.Periodic f P) :
    nativeGroupedClockMass f T m u a P n A ≤ nativeGroupedClockMass f U m u a P n A := by
  rw [← phaseWindowCount_eq_nativeGroupedClock f T m u a P n A hP
      (fun t ht => hm t (hTU ht)) hf,
    ← phaseWindowCount_eq_nativeGroupedClock f U m u a P n A hP hm hf]
  apply phaseWindowCount_mono_pred
  rintro k ⟨hk, t, ht, hh⟩
  exact ⟨hk, t, hTU ht, hh⟩

theorem nativeGroupedClockMass_empty (f : ℕ → Prop)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (a P n A : ℕ) :
    nativeGroupedClockMass f ∅ m u a P n A = 0 := by
  simp [nativeGroupedClockMass]

theorem phaseWindowCount_lower_union_eq_nativeGroupedClock (f : ℕ → Prop)
    (T : Finset ℕ) (a P n A : ℕ) (hP : 0 < P)
    (hT : ∀ t ∈ T, 0 < t) (hf : Function.Periodic f P) :
    phaseWindowCount (fun k => f k ∧ ∃ t ∈ T, t ∣ A * k) a n =
      nativeGroupedClockMass f T id (fun _ => 0) a P n A := by
  have heq : (fun k => f k ∧ ∃ t ∈ T, t ∣ A * k) =
      (fun k => f k ∧ ∃ t ∈ T, (t : ℤ) ∣ (A : ℤ) * k + 0) := by
    funext k
    simp only [nativeLowerStrike_iff_int A]
  rw [heq]
  exact phaseWindowCount_eq_nativeGroupedClock f T id (fun _ => 0) a P n A hP hT hf

theorem phaseWindowCount_congruence_union_eq_nativeGroupedClock (f : ℕ → Prop)
    (T : Finset ℕ) (E a P n A : ℕ) (hP : 0 < P)
    (hT : ∀ t ∈ T, 0 < t) (hf : Function.Periodic f P) :
    phaseWindowCount (fun k => f k ∧ ∃ t ∈ T, (A * k) % t = E % t) a n =
      nativeGroupedClockMass f T id (fun _ => -(E : ℤ)) a P n A := by
  have heq : (fun k => f k ∧ ∃ t ∈ T, (A * k) % t = E % t) =
      (fun k => f k ∧ ∃ t ∈ T, (t : ℤ) ∣ (A : ℤ) * k + -(E : ℤ)) := by
    funext k
    simp only [nativeReflectedCongruence_iff_int E A]
  rw [heq]
  exact phaseWindowCount_eq_nativeGroupedClock f T id (fun _ => -(E : ℤ)) a P n A hP hT hf

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
