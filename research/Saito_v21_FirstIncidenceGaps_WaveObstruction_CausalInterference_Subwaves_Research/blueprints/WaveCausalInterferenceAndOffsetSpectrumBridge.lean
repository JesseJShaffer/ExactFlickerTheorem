import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import FlickerWaveform.WaveSegmentDefinition

namespace Saito.Run39A.Wave

open ExactFlickerTheorem.FlickerWaveform

/-- The prefix in both conventions has index zero. -/
def grid (A w x : ℕ) : Prop := w*A ≤ x ∧ x < (w+1)*A

def physical (A w x : ℕ) : Prop := w*A < x ∧ x ≤ (w+1)*A

theorem grid_image_cone {A w k x : ℕ} (hk : 0 < k) (h : grid A w x) :
    (k*w)*A ≤ k*x ∧ k*x < (k*w+k)*A := by
  constructor
  · simpa [Nat.mul_assoc] using Nat.mul_le_mul_left k h.1
  · calc
      k*x < k*((w+1)*A) := Nat.mul_lt_mul_of_pos_left h.2 hk
      _ = (k*w+k)*A := by ring

theorem physical_image_cone {A w k x : ℕ} (hk : 0 < k) (h : physical A w x) :
    (k*w)*A < k*x ∧ k*x ≤ (k*w+k)*A := by
  constructor
  · simpa [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left h.1 hk
  · calc
      k*x ≤ k*((w+1)*A) := Nat.mul_le_mul_left k h.2
      _ = (k*w+k)*A := by ring

theorem survivor_image_lower {A w k x : ℕ} (hA : 2 ≤ A) (hw : 1 ≤ w)
    (hk : 0 < k) (h : x ∈ WaveSegmentDefinition.waveSurvivorSegment A w) :
    (k*w)*A ≤ k*x := by
  obtain ⟨hx,_⟩ := (WaveSegmentDefinition.mem_waveSurvivorSegment_iff hA hw).mp h
  have hz := Finset.mem_Ico.mp hx
  have hg : grid A w x :=
    ⟨by simpa [Nat.mul_comm] using hz.1, by simpa [Nat.mul_comm] using hz.2⟩
  exact (grid_image_cone hk hg).1

theorem grid_owner_square_silence {A w m p x : ℕ} (hA : 0 < A)
    (hp : grid A w p) (hx : grid A m x) (ho : p*p ≤ x) :
    w*w*A ≤ m := by
  have hs := Nat.mul_le_mul hp.1 hp.1
  have hc : (w*w*A)*A < (m+1)*A := by
    calc (w*w*A)*A = (w*A)*(w*A) := by ring
         _ ≤ p*p := hs
         _ ≤ x := ho
         _ < (m+1)*A := hx.2
  exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right hA).mp hc)

theorem physical_owner_square_silence {A w m p x : ℕ} (hA : 0 < A)
    (hp : physical A w p) (hx : physical A m x) (ho : p*p ≤ x) :
    w*w*A ≤ m := by
  have hs : (w*A)*(w*A) < p*p := Nat.mul_self_lt_mul_self hp.1
  have hc : (w*w*A)*A < (m+1)*A := by
    calc (w*w*A)*A = (w*A)*(w*A) := by ring
         _ < p*p := hs
         _ ≤ x := ho
         _ ≤ (m+1)*A := hx.2
  exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right hA).mp hc)

/-- Rank j is the first representative after the left prime of one framing. -/
def relativeOffsets (A gap : ℕ) : Finset ℕ :=
  (Finset.range A).filter fun j => j < gap-A

theorem offset_spectrum (A gap : ℕ) :
    (relativeOffsets A gap).card = min A (gap-A) := by
  have h : relativeOffsets A gap = Finset.range (min A (gap-A)) := by
    ext j
    simp [relativeOffsets, lt_min_iff]
  rw [h, Finset.card_range]

theorem relative_start_inside_iff {p A g j : ℕ} (h : A ≤ g) :
    p+j+A < p+g ↔ j < g-A := by
  have e := Nat.sub_add_cancel h
  constructor <;> intro h' <;> linarith

/-- Relabeling the offset circle by any permutation leaves its cardinality fixed. -/
theorem offset_relabel {A g : ℕ} {α : Type*} [DecidableEq α]
    (f : ℕ → α) (hf : Set.InjOn f (↑(relativeOffsets A g) : Set ℕ)) :
    ((relativeOffsets A g).image f).card = min A (g-A) :=
  (Finset.card_image_of_injOn hf).trans (offset_spectrum A g)

/-- The physical phase translation is injective on all relative frame ranks. -/
theorem physical_offset_count {A r : ℕ} (hr : r < A) (g : ℕ) :
    ((relativeOffsets A g).image (fun j => (r+j) % A)).card = min A (g-A) := by
  apply offset_relabel
  intro i hi j hj he
  have hi' : i < A := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hj' : j < A := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hu := Nat.sub_add_cancel hr.le
  have ei : r+i+(A-r) = i+A := by linarith
  have ej : r+j+(A-r) = j+A := by linarith
  change (r+i) % A = (r+j) % A at he
  calc i = (r+i+(A-r)) % A := by rw [ei]; simp [Nat.mod_eq_of_lt hi']
       _ = (r+j+(A-r)) % A := by
         rw [Nat.add_mod (r+i) (A-r), Nat.add_mod (r+j) (A-r), he]
       _ = j := by rw [ej]; simp [Nat.mod_eq_of_lt hj']

end Saito.Run39A.Wave
