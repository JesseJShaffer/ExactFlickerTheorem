module

public import Goldbach.Research.PairedContinuation.GroupedPhaseGainBounds
public import FlickerWaveform.PrimeFlicker_Definitions

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open scoped BigOperators
open FlickerWaveform.PrimeFlicker_Definitions
  (shiftedClockCountNat shiftedClockCountNat_eq_intFloor_and_card)

noncomputable section

/-- The length is used only for an actual phase `c < min P n`. -/
def nativePhaseFiberLength (P n c : ℕ) : ℕ :=
  1 + (n - 1 - c) / P

theorem nativePhaseFiber_lt_iff {P n c j : ℕ} (hP : 0 < P) (hc : c < n) :
    j < nativePhaseFiberLength P n c ↔ c + P * j < n := by
  have hc' : c ≤ n - 1 := Nat.le_sub_one_of_lt hc
  have hn : 1 ≤ n := (Nat.succ_le_of_lt hc).trans' (Nat.succ_le_succ (Nat.zero_le c))
  have heq : n - 1 - c + c + 1 = n := by
    rw [Nat.sub_add_cancel hc', Nat.sub_add_cancel hn]
  rw [nativePhaseFiberLength, Nat.add_comm, Nat.lt_succ_iff,
    Nat.le_div_iff_mul_le hP]
  constructor <;> intro h <;> nlinarith

/-- Reconstruction is injective when the first coordinate is a genuine residue. -/
theorem nativePhaseFiber_reconstruction_injective {P c d j k : ℕ}
    (hc : c < P) (hd : d < P) (h : c + P * j = d + P * k) :
    c = d ∧ j = k := by
  have hP : 0 < P := (Nat.zero_le c).trans_lt hc
  have hcd := congrArg (fun x => x % P) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt hd] at hcd
  have hjk : j = k := by
    have hm : P * j = P * k := Nat.add_left_cancel (hcd ▸ h)
    exact Nat.eq_of_mul_eq_mul_left hP hm
  exact ⟨hcd, hjk⟩

/-- Every physical offset has one residue and one quotient in the clipped fibers. -/
theorem nativePhaseFiber_decomposition {P n i : ℕ} (hP : 0 < P) (hi : i < n) :
    i % P < min P n ∧
      i / P < nativePhaseFiberLength P n (i % P) ∧
      i % P + P * (i / P) = i := by
  have hcP : i % P < P := Nat.mod_lt i hP
  have hcn : i % P < n := (Nat.mod_le i P).trans_lt hi
  have heq : i % P + P * (i / P) = i := Nat.mod_add_div i P
  exact ⟨lt_min hcP hcn,
    (nativePhaseFiber_lt_iff hP hcn).mpr (by rwa [heq]), heq⟩

def nativePhaseFiberCount (f : ℕ → Prop) (a P n c : ℕ) : ℕ := by
  classical
  exact ((Finset.range (nativePhaseFiberLength P n c)).filter
    (fun j => f (a + c + P * j))).card

/-- Exact finite decomposition at the original physical starting address. -/
theorem phaseWindowCount_eq_nativePhaseFibers (f : ℕ → Prop) (a P n : ℕ)
    (hP : 0 < P) :
    phaseWindowCount f a n =
      ∑ c ∈ Finset.range (min P n), nativePhaseFiberCount f a P n c := by
  classical
  let fibers : Finset ((_ : ℕ) × ℕ) :=
    (Finset.range (min P n)).sigma (fun c =>
      (Finset.range (nativePhaseFiberLength P n c)).filter
        (fun j => f (a + c + P * j)))
  have hcard : fibers.card = ((Finset.range n).filter (fun i => f (a + i))).card := by
    apply Finset.card_bij (fun z _ => z.1 + P * z.2)
    · intro z hz
      obtain ⟨hc, hj⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hj, hf⟩ := Finset.mem_filter.mp hj
      have hcmin := Finset.mem_range.mp hc
      have hcn : z.1 < n := (lt_min_iff.mp hcmin).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · exact (nativePhaseFiber_lt_iff hP hcn).mp (Finset.mem_range.mp hj)
      · simpa only [Nat.add_assoc] using hf
    · intro z hz w hw heq
      have hc := Finset.mem_range.mp (Finset.mem_sigma.mp hz).1
      have hd := Finset.mem_range.mp (Finset.mem_sigma.mp hw).1
      obtain ⟨hcd, hjk⟩ := nativePhaseFiber_reconstruction_injective
        (lt_min_iff.mp hc).1 (lt_min_iff.mp hd).1 heq
      exact Sigma.ext hcd (heq_of_eq hjk)
    · intro i hi
      obtain ⟨hin, hf⟩ := Finset.mem_filter.mp hi
      obtain ⟨hc, hj, heq⟩ := nativePhaseFiber_decomposition hP (Finset.mem_range.mp hin)
      refine ⟨⟨i % P, i / P⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr hc, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩⟩, heq⟩
      simpa only [Nat.add_assoc, heq] using hf
  unfold phaseWindowCount nativePhaseFiberCount
  rw [← hcard]
  exact Finset.card_sigma _ _

theorem periodic_nativePhaseFiber (f : ℕ → Prop) {P : ℕ}
    (hf : Function.Periodic f P) (a c j : ℕ) :
    f (a + c + P * j) = f (a + c) := by
  simpa only [Nat.cast_id, Nat.mul_comm] using hf.nat_mul j (a + c)

/-- Base mass retains the exact number of physical copies of every allowed phase. -/
def nativePhaseBaseMass (f : ℕ → Prop) (a P n : ℕ) : ℕ := by
  classical
  exact ∑ c ∈ Finset.range (min P n),
    if f (a + c) then nativePhaseFiberLength P n c else 0

theorem phaseWindowCount_eq_nativePhaseBase (f : ℕ → Prop) (a P n : ℕ)
    (hP : 0 < P) (hf : Function.Periodic f P) :
    phaseWindowCount f a n = nativePhaseBaseMass f a P n := by
  classical
  rw [phaseWindowCount_eq_nativePhaseFibers f a P n hP]
  unfold nativePhaseBaseMass
  apply Finset.sum_congr rfl
  intro c _
  unfold nativePhaseFiberCount
  simp only [periodic_nativePhaseFiber f hf]
  by_cases hc : f (a + c) <;> simp [hc]

/-- The native signed-offset clock retains its gcd guard and its original phase. -/
def nativePhaseClockMass (f : ℕ → Prop) (a P n A m : ℕ) (u : ℤ) : ℕ := by
  classical
  exact ∑ c ∈ Finset.range (min P n),
    if f (a + c) then
      shiftedClockCountNat (A * P) m 0 (nativePhaseFiberLength P n c)
        ((A * (a + c) : ℕ) + u)
    else 0

theorem nativePhaseFiberClock_eq_card (a P n c A m : ℕ) (u : ℤ) (hm : 0 < m) :
    shiftedClockCountNat (A * P) m 0 (nativePhaseFiberLength P n c)
        ((A * (a + c) : ℕ) + u) =
      ((Finset.range (nativePhaseFiberLength P n c)).filter
        (fun j => (m : ℤ) ∣ (A : ℤ) * (a + c + P * j : ℕ) + u)).card := by
  classical
  rw [(shiftedClockCountNat_eq_intFloor_and_card
    ((A * (a + c) : ℕ) + u) hm).2]
  have hformula (j : ℕ) :
      ((A * P : ℕ) : ℤ) * j + ((A * (a + c) : ℕ) + u) =
        (A : ℤ) * (a + c + P * j : ℕ) + u := by
    push_cast
    ring
  congr 1
  ext j
  simp only [Nat.zero_add, Finset.mem_filter, Finset.mem_Ico, Nat.zero_le,
    true_and, Finset.mem_range, hformula]

/-- Exact periodic-mask and affine-strike mass, with no coprimality approximation. -/
theorem phaseWindowCount_eq_nativePhaseClock (f : ℕ → Prop) (a P n A m : ℕ)
    (u : ℤ) (hP : 0 < P) (hm : 0 < m) (hf : Function.Periodic f P) :
    phaseWindowCount (fun k => f k ∧ (m : ℤ) ∣ (A : ℤ) * k + u) a n =
      nativePhaseClockMass f a P n A m u := by
  classical
  rw [phaseWindowCount_eq_nativePhaseFibers _ a P n hP]
  unfold nativePhaseClockMass
  apply Finset.sum_congr rfl
  intro c _
  unfold nativePhaseFiberCount
  simp only [periodic_nativePhaseFiber f hf]
  by_cases hc : f (a + c)
  · simp only [hc, true_and, ite_true]
    exact (nativePhaseFiberClock_eq_card a P n c A m u hm).symm
  · simp [hc]

theorem nativeLowerStrike_iff_int (A m k : ℕ) :
    m ∣ A * k ↔ (m : ℤ) ∣ (A : ℤ) * k + 0 := by
  simpa only [Int.natCast_mul, add_zero] using
    (Int.natCast_dvd_natCast.symm : m ∣ A * k ↔ (m : ℤ) ∣ (A * k : ℕ))

/-- Natural reflection is converted only inside its physical upper clip. -/
theorem nativeReflectedStrike_iff_int (E A m k : ℕ) (hclip : A * k ≤ E) :
    m ∣ E - A * k ↔ (m : ℤ) ∣ (A : ℤ) * k + -(E : ℤ) := by
  rw [← Int.natCast_dvd_natCast, Int.natCast_sub hclip, Int.natCast_mul]
  have heq : (A : ℤ) * k + -(E : ℤ) = -((E : ℤ) - (A : ℤ) * k) := by ring
  rw [heq, Int.dvd_neg]

theorem phaseWindowCount_lower_eq_nativePhaseClock (f : ℕ → Prop)
    (a P n A m : ℕ) (hP : 0 < P) (hm : 0 < m) (hf : Function.Periodic f P) :
    phaseWindowCount (fun k => f k ∧ m ∣ A * k) a n =
      nativePhaseClockMass f a P n A m 0 := by
  have heq : (fun k => f k ∧ m ∣ A * k) =
      (fun k => f k ∧ (m : ℤ) ∣ (A : ℤ) * k + 0) := by
    funext k
    exact propext (and_congr_right fun _ => nativeLowerStrike_iff_int A m k)
  rw [heq]
  exact phaseWindowCount_eq_nativePhaseClock f a P n A m 0 hP hm hf

theorem phaseWindowCount_reflected_eq_nativePhaseClock (f : ℕ → Prop)
    (E a P n A m : ℕ) (hP : 0 < P) (hm : 0 < m) (hf : Function.Periodic f P)
    (hclip : ∀ i ∈ Finset.range n, A * (a + i) ≤ E) :
    phaseWindowCount (fun k => f k ∧ m ∣ E - A * k) a n =
      nativePhaseClockMass f a P n A m (-(E : ℤ)) := by
  classical
  calc
    phaseWindowCount (fun k => f k ∧ m ∣ E - A * k) a n =
        phaseWindowCount (fun k => f k ∧ (m : ℤ) ∣ (A : ℤ) * k + -(E : ℤ)) a n := by
      unfold phaseWindowCount
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hfi, hd⟩
        exact ⟨hi, hfi, (nativeReflectedStrike_iff_int E A m (a + i) (hclip i hi)).mp hd⟩
      · rintro ⟨hi, hfi, hd⟩
        exact ⟨hi, hfi, (nativeReflectedStrike_iff_int E A m (a + i) (hclip i hi)).mpr hd⟩
    _ = nativePhaseClockMass f a P n A m (-(E : ℤ)) :=
      phaseWindowCount_eq_nativePhaseClock f a P n A m (-(E : ℤ)) hP hm hf

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
