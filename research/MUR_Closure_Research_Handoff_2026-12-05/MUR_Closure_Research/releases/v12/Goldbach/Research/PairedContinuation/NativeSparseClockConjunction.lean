module

public import Goldbach.Research.PairedContinuation.NativeGroupedClockCover

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators

noncomputable section

/-- A shared-modulus guard is retained before forming the single merged clock. -/
def nativeSparseMergeOffset (m n : ℕ) (u v : ℤ) : ℤ :=
  let g := m.gcd n
  u + (m : ℤ) * (((v - u) / (g : ℤ)) * Nat.gcdA (m / g) (n / g))

theorem nativeSparseMergeOffset_left (m n : ℕ) (u v : ℤ) :
    (m : ℤ) ∣ nativeSparseMergeOffset m n u v - u := by
  refine ⟨((v - u) / (m.gcd n : ℤ)) * Nat.gcdA (m / m.gcd n) (n / m.gcd n), ?_⟩
  simp only [nativeSparseMergeOffset]
  ring

theorem nativeSparseMergeOffset_right (m n : ℕ) (u v : ℤ) (hn : 0 < n)
    (hcompat : (m.gcd n : ℤ) ∣ v - u) :
    (n : ℤ) ∣ nativeSparseMergeOffset m n u v - v := by
  let g := m.gcd n
  let a := m / g
  let b := n / g
  let d : ℤ := (v - u) / (g : ℤ)
  let inv := Nat.gcdA a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have ha : (g : ℤ) * a = m := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hb : (g : ℤ) * b = n := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hd : v - u = (g : ℤ) * d := by
    rw [mul_comm]
    exact (Int.ediv_mul_cancel hcompat).symm
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hinv : (a : ℤ) * inv ≡ 1 [ZMOD (b : ℤ)] := by
    simpa [inv, hcop.gcd_eq_one] using Int.gcd_a_modEq a b
  have hz : (a : ℤ) * inv - 1 ≡ 0 [ZMOD (b : ℤ)] := by
    simpa only [sub_self] using hinv.sub_right 1
  obtain ⟨q, hq⟩ := Int.modEq_zero_iff_dvd.mp hz
  refine ⟨d * q, ?_⟩
  calc
    nativeSparseMergeOffset m n u v - v = (m : ℤ) * d * inv - (v - u) := by
      dsimp [nativeSparseMergeOffset, d, inv, a, b, g]
      ring
    _ = (g : ℤ) * d * ((a : ℤ) * inv - 1) := by rw [← ha, hd]; ring
    _ = (n : ℤ) * (d * q) := by rw [hq, ← hb]; ring

theorem nativeSparseClock_compatibility (m n : ℕ) (x u v : ℤ)
    (hm : (m : ℤ) ∣ x + u) (hn : (n : ℤ) ∣ x + v) :
    (m.gcd n : ℤ) ∣ v - u := by
  have hgm : (m.gcd n : ℤ) ∣ (m : ℤ) := by exact_mod_cast Nat.gcd_dvd_left m n
  have hgn : (m.gcd n : ℤ) ∣ (n : ℤ) := by exact_mod_cast Nat.gcd_dvd_right m n
  convert dvd_sub (hgn.trans hn) (hgm.trans hm) using 1; ring

theorem nativeSparseClock_offset_iff (m : ℕ) (x u w : ℤ)
    (hshift : (m : ℤ) ∣ w - u) :
    (m : ℤ) ∣ x + w ↔ (m : ℤ) ∣ x + u := by
  constructor
  · intro h
    convert dvd_sub h hshift using 1; ring
  · intro h
    convert dvd_add h hshift using 1; ring

/-- The shared-source guard and the full original offsets both survive the merge. -/
theorem nativeSparseClock_merge_iff (m n : ℕ) (x u v : ℤ) (hn : 0 < n)
    (hcompat : (m.gcd n : ℤ) ∣ v - u) :
    (Nat.lcm m n : ℤ) ∣ x + nativeSparseMergeOffset m n u v ↔
      (m : ℤ) ∣ x + u ∧ (n : ℤ) ∣ x + v := by
  rw [nativeClock_lcm_iff]
  exact and_congr
    (nativeSparseClock_offset_iff m x u _ (nativeSparseMergeOffset_left m n u v))
    (nativeSparseClock_offset_iff n x v _ (nativeSparseMergeOffset_right m n u v hn hcompat))

def nativeSparseClockHit (s : Option (ℕ × ℤ)) (x : ℤ) : Prop :=
  match s with
  | none => False
  | some z => (z.1 : ℤ) ∣ x + z.2

def nativeSparseClockValid (s : Option (ℕ × ℤ)) : Prop :=
  match s with
  | none => True
  | some z => 0 < z.1

def nativeSparseClockMerge (s t : Option (ℕ × ℤ)) : Option (ℕ × ℤ) := by
  classical
  exact match s, t with
  | some (m, u), some (n, v) =>
      if (m.gcd n : ℤ) ∣ v - u then
        some (Nat.lcm m n, nativeSparseMergeOffset m n u v)
      else none
  | _, _ => none

theorem nativeSparseClockMerge_valid (s t : Option (ℕ × ℤ))
    (hs : nativeSparseClockValid s) (ht : nativeSparseClockValid t) :
    nativeSparseClockValid (nativeSparseClockMerge s t) := by
  rcases s with _ | ⟨m, u⟩ <;> rcases t with _ | ⟨n, v⟩
  · trivial
  · trivial
  · trivial
  · dsimp only [nativeSparseClockMerge]
    split
    · exact Nat.lcm_pos hs ht
    · trivial

theorem nativeSparseClockHit_merge (s t : Option (ℕ × ℤ)) (x : ℤ)
    (_hs : nativeSparseClockValid s) (ht : nativeSparseClockValid t) :
    nativeSparseClockHit (nativeSparseClockMerge s t) x ↔
      nativeSparseClockHit s x ∧ nativeSparseClockHit t x := by
  rcases s with _ | ⟨m, u⟩ <;> rcases t with _ | ⟨n, v⟩
  · simp [nativeSparseClockMerge, nativeSparseClockHit]
  · simp [nativeSparseClockMerge, nativeSparseClockHit]
  · simp [nativeSparseClockMerge, nativeSparseClockHit]
  · by_cases hc : (m.gcd n : ℤ) ∣ v - u
    · simpa only [nativeSparseClockMerge, ite_eq_left hc, nativeSparseClockHit] using
        nativeSparseClock_merge_iff m n x u v ht hc
    · simp only [nativeSparseClockMerge, ite_eq_right hc, nativeSparseClockHit, false_iff]
      rintro ⟨hm, hn⟩
      exact hc (nativeSparseClock_compatibility m n x u v hm hn)

/-- An empty state contributes zero; a nonempty state uses the native shifted floor clock. -/
def nativeSparseClockMass (f : ℕ → Prop) (a P n A : ℕ) (s : Option (ℕ × ℤ)) : ℕ :=
  match s with
  | none => 0
  | some z => nativePhaseClockMass f a P n A z.1 z.2

theorem nativeSparseClockMass_eq_count (f : ℕ → Prop) (a P n A : ℕ)
    (s : Option (ℕ × ℤ)) (hP : 0 < P) (hf : Function.Periodic f P)
    (hs : nativeSparseClockValid s) :
    nativeSparseClockMass f a P n A s =
      phaseWindowCount (fun k => f k ∧ nativeSparseClockHit s ((A : ℤ) * k)) a n := by
  rcases s with _ | ⟨m, u⟩
  · simp [nativeSparseClockMass, nativeSparseClockHit, phaseWindowCount]
  · exact (phaseWindowCount_eq_nativePhaseClock f a P n A m u hP hs hf).symm

theorem phaseWindowCount_avoid_exact (f g : ℕ → Prop) (a n : ℕ) :
    phaseWindowCount (fun k => f k ∧ ¬ g k) a n =
      phaseWindowCount f a n - phaseWindowCount (fun k => f k ∧ g k) a n := by
  simpa using phaseWindowCount_clear_eq_sub_cover f {0} (fun _ k => g k) a n

/-- Recursive exclusions retain the original mask period; empty merged branches stop. -/
def nativeSparseClearMass (f : ℕ → Prop) (a P n A : ℕ) :
    List (ℕ × ℤ) → Option (ℕ × ℤ) → ℕ
  | _, none => 0
  | [], some z => nativeSparseClockMass f a P n A (some z)
  | z :: zs, some w =>
      nativeSparseClearMass f a P n A zs (some w) -
        nativeSparseClearMass f a P n A zs (nativeSparseClockMerge (some w) (some z))

/-- Exact sparse exclusion recurrence, with every terminal count a native clock. -/
theorem nativeSparseClearMass_eq_count (f : ℕ → Prop) (a P n A : ℕ)
    (Z : List (ℕ × ℤ)) (s : Option (ℕ × ℤ))
    (hP : 0 < P) (hf : Function.Periodic f P)
    (hZ : ∀ z ∈ Z, 0 < z.1) (hs : nativeSparseClockValid s) :
    nativeSparseClearMass f a P n A Z s =
      phaseWindowCount (fun k => f k ∧ nativeSparseClockHit s ((A : ℤ) * k) ∧
        ∀ z ∈ Z, ¬ (z.1 : ℤ) ∣ (A : ℤ) * k + z.2) a n := by
  induction Z generalizing s with
  | nil =>
    rcases s with _ | z
    · simp [nativeSparseClearMass, nativeSparseClockHit, phaseWindowCount]
    · simpa only [nativeSparseClearMass, List.not_mem_nil, false_implies, forall_const,
        and_true] using nativeSparseClockMass_eq_count f a P n A (some z) hP hf hs
  | cons z Z ih =>
    have hz : 0 < z.1 := hZ z (List.mem_cons_self)
    have htail : ∀ w ∈ Z, 0 < w.1 := fun w hw => hZ w (List.mem_cons_of_mem _ hw)
    rcases s with _ | w
    · simp [nativeSparseClearMass, nativeSparseClockHit, phaseWindowCount]
    · rw [nativeSparseClearMass, ih (some w) htail hs,
        ih (nativeSparseClockMerge (some w) (some z)) htail
          (nativeSparseClockMerge_valid _ _ hs hz)]
      let F := fun k => f k ∧ nativeSparseClockHit (some w) ((A : ℤ) * k) ∧
        ∀ t ∈ Z, ¬ (t.1 : ℤ) ∣ (A : ℤ) * k + t.2
      let H := fun k : ℕ => (z.1 : ℤ) ∣ (A : ℤ) * k + z.2
      have hmerge : (fun k => f k ∧ nativeSparseClockHit
          (nativeSparseClockMerge (some w) (some z)) ((A : ℤ) * k) ∧
          ∀ t ∈ Z, ¬ (t.1 : ℤ) ∣ (A : ℤ) * k + t.2) =
          (fun k => F k ∧ H k) := by
        funext k
        rw [nativeSparseClockHit_merge (some w) (some z) ((A : ℤ) * k) hs hz]
        dsimp [F, H, nativeSparseClockHit]
        exact propext (by tauto)
      rw [hmerge, ← phaseWindowCount_avoid_exact F H a n]
      congr 1
      funext k
      dsimp [F, H]
      simp only [List.mem_cons, forall_eq_or_imp]
      exact propext (by tauto)

def nativeSparseSourceList (T : Finset ℕ) (m : ℕ → ℕ) (u : ℕ → ℤ) : List (ℕ × ℤ) :=
  T.toList.map (fun t => (m t, u t))

theorem nativeSparseSourceList_pos (T : Finset ℕ) (m : ℕ → ℕ) (u : ℕ → ℤ)
    (hm : ∀ t ∈ T, 0 < m t) :
    ∀ z ∈ nativeSparseSourceList T m u, 0 < z.1 := by
  intro z hz
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
  exact hm t (Finset.mem_toList.mp ht)

theorem nativeSparseSourceList_clear_iff (T : Finset ℕ) (m : ℕ → ℕ) (u : ℕ → ℤ)
    (x : ℤ) :
    (∀ z ∈ nativeSparseSourceList T m u, ¬ (z.1 : ℤ) ∣ x + z.2) ↔
      ∀ t ∈ T, ¬ (m t : ℤ) ∣ x + u t := by
  simp only [nativeSparseSourceList, List.forall_mem_map, Finset.mem_toList]

def nativeSparseFirstHitMass (f : ℕ → Prop) (T : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (a P n A t : ℕ) : ℕ :=
  nativeSparseClearMass f a P n A
    (nativeSparseSourceList (T.filter (fun s => s < t)) m u) (some (m t, u t))

theorem nativeSparseFirstHitMass_eq_count (f : ℕ → Prop) (T : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (a P n A t : ℕ)
    (hP : 0 < P) (hf : Function.Periodic f P)
    (hm : ∀ s ∈ T, 0 < m s) (ht : t ∈ T) :
    nativeSparseFirstHitMass f T m u a P n A t =
      phaseWindowCount
        (fun k => (f k ∧ ∀ s ∈ T, s < t → ¬ (m s : ℤ) ∣ (A : ℤ) * k + u s) ∧
          (m t : ℤ) ∣ (A : ℤ) * k + u t) a n := by
  rw [nativeSparseFirstHitMass, nativeSparseClearMass_eq_count f a P n A _ (some (m t, u t)) hP hf
    (nativeSparseSourceList_pos _ m u (fun s hs => hm s (Finset.mem_filter.mp hs).1)) (hm t ht)]
  congr 1
  funext k
  rw [nativeSparseSourceList_clear_iff]
  simp only [nativeSparseClockHit, Finset.mem_filter, and_imp]
  exact propext (by tauto)

def nativeSparseGroupedMass (f : ℕ → Prop) (T : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (a P n A : ℕ) : ℕ :=
  ∑ t ∈ T, nativeSparseFirstHitMass f T m u a P n A t

/-- The sparse recurrence evaluates the same exact grouped native union. -/
theorem nativeSparseGroupedMass_eq_nativeGroupedClockMass (f : ℕ → Prop) (T : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (a P n A : ℕ)
    (hP : 0 < P) (hf : Function.Periodic f P) (hm : ∀ t ∈ T, 0 < m t) :
    nativeSparseGroupedMass f T m u a P n A =
      nativeGroupedClockMass f T m u a P n A := by
  rw [← phaseWindowCount_eq_nativeGroupedClock f T m u a P n A hP hm hf,
    phaseWindowCount_firstHit_sum]
  apply Finset.sum_congr rfl
  intro t ht
  exact nativeSparseFirstHitMass_eq_count f T m u a P n A t hP hf hm ht

/-- Clearing all sources uses only the retained mask's original period. -/
theorem nativeSparseClearMass_eq_nativeGroupedClear (f : ℕ → Prop) (T : Finset ℕ)
    (m : ℕ → ℕ) (u : ℕ → ℤ) (a P n A : ℕ)
    (hP : 0 < P) (hf : Function.Periodic f P) (hm : ∀ t ∈ T, 0 < m t) :
    nativeSparseClearMass f a P n A (nativeSparseSourceList T m u) (some (1, 0)) =
      nativePhaseBaseMass f a P n - nativeGroupedClockMass f T m u a P n A := by
  rw [nativeSparseClearMass_eq_count f a P n A _ _ hP hf
    (nativeSparseSourceList_pos T m u hm) (by norm_num [nativeSparseClockValid])]
  have heq : (fun k => f k ∧ nativeSparseClockHit (some (1, 0)) ((A : ℤ) * k) ∧
      ∀ z ∈ nativeSparseSourceList T m u, ¬ (z.1 : ℤ) ∣ (A : ℤ) * k + z.2) =
      (fun k => f k ∧ ∀ t ∈ T, ¬ (m t : ℤ) ∣ (A : ℤ) * k + u t) := by
    funext k
    rw [nativeSparseSourceList_clear_iff]
    simp [nativeSparseClockHit]
  rw [heq]
  exact phaseWindowCount_clear_eq_nativeGroupedClock f T m u a P n A hP hm hf

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
