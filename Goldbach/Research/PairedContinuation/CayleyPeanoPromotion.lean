import Goldbach.Research.TernaryContinuance.PeanoOffset
import Goldbach.Research.SecantCubeFloorPtolemyDecoder
import Mathlib.Data.ZMod.Basic

/-! The paired source at a single physical copy of a primorial segment.
The Cayley reflection moves the upper strike during a Peano step. A row is
identified by its lower address throughout, including at the midpoint. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

open FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
  (PnPlusOneEvolutionStep clippedBilateralClockTrack)
open Goldbach.Research.SecantCubeFloorPtolemyDecoder (secantJ secantJ_identities_and_dvd_iff)
open Goldbach.Research.TernaryContinuance (cayleyReflection cayley_peano_translation)
open Goldbach.Research.PairedFTDMWave (firstPulseOwner firstPulseOwner_eq)
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)

/-- At copy displacement z the lower address represented by i is z+i.
The two bins are the possible residues of i on which a divisibility pulse fires. -/
def strikePhases {d : ℕ} (E z : ZMod d) : Finset (ZMod d) := {-z, E-z}

theorem mem_strikePhases {d : ℕ} (E z i : ZMod d) :
    i ∈ strikePhases E z ↔ z+i = 0 ∨ E-(z+i) = 0 := by
  simp only [strikePhases, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl (by abel)
    · exact Or.inr (by abel)
  · rintro (hl | hu)
    · exact Or.inl (by linear_combination hl)
    · exact Or.inr (by linear_combination -hu)

/-- Exact phase of the old clipped bilateral FTDM clock at an actual copy t. -/
theorem mem_clipped_clock_iff {A d E i t L J : ℕ} :
    t ∈ clippedBilateralClockTrack A d i E L J ↔
      L ≤ t ∧ t < L+J ∧ (i : ZMod d) ∉ strikePhases E ((A : ZMod d)*(t : ZMod d)) := by
  rw [clippedBilateralClockTrack, Finset.mem_filter, Finset.mem_Ico, mem_strikePhases]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [sub_eq_zero, not_or, ne_comm (a := (E : ZMod d))]
  tauto

/-- The quadratic Cayley decoder and the two bins at a physical radius. -/
theorem secant_strike_iff {q M r : ℕ} (hq : q.Prime) (hr : r ≤ M) :
    q ∣ secantJ q M r ↔ ((M-r : ℕ) : ZMod q) ∈ strikePhases (2*(M : ZMod q)) 0 := by
  rw [(secantJ_identities_and_dvd_iff hq.pos hr).2.2, hq.dvd_mul, mem_strikePhases,
    zero_add, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  have eqn : 2*(M : ZMod q) - ((M-r : ℕ) : ZMod q) = ((M+r : ℕ) : ZMod q) := by
    rw [Nat.cast_sub hr, Nat.cast_add]
    ring
  rw [eqn]

/-- The two-coordinate group action moves the apex by h and the physical
copy by k. On the Peano step h=2, k=0 only the reflected bin moves. -/
theorem cayley_copy_transport {d : ℕ} (E z h k : ℤ) :
    strikePhases ((E+h : ℤ) : ZMod d) ((z+k : ℤ) : ZMod d) =
      {(-(z : ZMod d)) - k,
       (((cayleyReflection (E+h) * cayleyReflection E) (E-z) : ℤ) : ZMod d) - k} := by
  rw [cayley_peano_translation]
  push_cast
  unfold strikePhases
  congr 1 <;> congr 1 <;> ring

/-- Exactly when there is a displacement at which one source can erase both
rows. This criterion retains the signed distance to the reflected branch. -/
theorem common_strike_iff {d : ℕ} (E u v : ZMod d) :
    (∃ z, u ∈ strikePhases E z ∧ v ∈ strikePhases E z) ↔
      v-u = 0 ∨ v-u = E ∨ v-u = -E := by
  simp only [strikePhases, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨z, hu | hu, hv | hv⟩
    · exact Or.inl (by rw [hu, hv, sub_self])
    · exact Or.inr (Or.inl (by rw [hu, hv]; abel))
    · exact Or.inr (Or.inr (by rw [hu, hv]; abel))
    · exact Or.inl (by rw [hu, hv, sub_self])
  · rintro (h | h | h)
    · exact ⟨-u, Or.inl (by simp), Or.inl (by simpa using (sub_eq_zero.mp h))⟩
    · exact ⟨-u, Or.inl (by simp), Or.inr (by linear_combination h)⟩
    · exact ⟨E-u, Or.inr (by abel), Or.inl (by linear_combination h)⟩

/-- Occupied lower residues of a finite bank of physical base addresses. -/
def occupiedPhases (d : ℕ) (T : Finset ℕ) : Finset (ZMod d) :=
  T.image (fun i : ℕ => (i : ZMod d))

theorem source_escape_iff {d : ℕ} (T : Finset ℕ) (E z : ZMod d) :
    (∃ i ∈ T, (i : ZMod d) ∉ strikePhases E z) ↔
      ¬ occupiedPhases d T ⊆ strikePhases E z := by
  rw [Finset.not_subset]
  simp [occupiedPhases]

/-- One occupied bin suffices beyond the number of distinct strike bins.
There is one bin for q dividing E and two otherwise. -/
theorem source_escape_of_occupancy {d : ℕ} (T : Finset ℕ) (E z : ZMod d)
    (hs : (if E = 0 then 1 else 2) < (occupiedPhases d T).card) :
    ∃ i ∈ T, (i : ZMod d) ∉ strikePhases E z := by
  apply (source_escape_iff T E z).mpr
  intro sub
  have hc := Finset.card_le_card sub
  by_cases he : E = 0
  · simp [he, strikePhases] at hc hs
    exact (Nat.not_lt.mpr hc) hs
  · have hne : -z ≠ E-z := by
      intro h
      exact he (by linear_combination -h)
    simp [strikePhases, hne, he] at hc hs
    exact (Nat.not_lt.mpr hc) hs

/-- Two disjoint bins when E is nonzero. Equal residues at E=0 count once. -/
theorem source_loss_count {d : ℕ} (T : Finset ℕ) (E z : ZMod d) :
    (T.filter fun i : ℕ => (i : ZMod d) ∈ strikePhases E z).card =
      (T.filter fun i : ℕ => (i : ZMod d) = -z).card +
        (if E = 0 then 0 else (T.filter fun i : ℕ => (i : ZMod d) = E-z).card) := by
  by_cases he : E = 0
  · simp [strikePhases, he]
  · simp only [strikePhases, Finset.mem_insert, Finset.mem_singleton, ite_eq_right he]
    rw [Finset.filter_or, Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂
    have hl := (Finset.mem_filter.mp h₁).2
    have hu := (Finset.mem_filter.mp h₂).2
    exact he (by linear_combination hl - hu)

/-- A project prime seed clears every earlier proper owner, including when
the seed lies below q. The other branch is the least-source cutoff. -/
def earlierOwnersClear (A q n : ℕ) : Prop :=
  firstPulseOwner A n = n ∨ q ≤ firstPulseOwner A n

/-- Construct the parent bank using only primes strictly below q. -/
theorem earlierOwnersClear_iff {A q n : ℕ} (hn : 2 ≤ n) :
    earlierOwnersClear A q n ↔ ∀ p < q, p.Prime → p ∣ n → p = n := by
  rw [earlierOwnersClear, firstPulseOwner_eq hn]
  constructor
  · rintro (he | hq) p hlt hp hd
    · exact (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_def_minFac.mpr ⟨hn,he⟩)).mp hd
    · exact False.elim (hlt.not_ge (hq.trans (Nat.minFac_le_of_dvd hp.two_le hd)))
  · intro h
    by_cases hlo : n.minFac < q
    · exact Or.inl (h _ hlo (Nat.minFac_prime (by linarith)) (Nat.minFac_dvd n))
    · exact Or.inr (le_of_not_gt hlo)

theorem prime_at_square_stop (s : PnPlusOneEvolutionStep) {A n : ℕ}
    (hn : 2 ≤ n) (hsq : n < s.p_after ^ 2) (hr : earlierOwnersClear A s.p_next n) :
    n.Prime ↔ n = s.p_next ∨ ¬ s.p_next ∣ n := by
  constructor
  · intro hp
    exact or_iff_not_imp_right.mpr fun hd =>
      ((Nat.prime_dvd_prime_iff_eq s.hp_next hp).mp (not_not.mp hd)).symm
  · rintro (rfl | hclear)
    · exact s.hp_next
    · by_contra hc
      rw [earlierOwnersClear, firstPulseOwner_eq hn] at hr
      rcases hr with he | hq
      · exact hc ((Nat.prime_def_minFac.mpr ⟨hn, he⟩))
      · have hmf := Nat.minFac_prime (show n ≠ 1 by linarith)
        have hbelow : n.minFac < s.p_after := by
          by_contra! h
          exact (not_le.mpr hsq) ((Nat.pow_le_pow_left h 2).trans
            (Nat.minFac_sq_le_self (by linarith) hc))
        have he := hq.eq_or_lt.resolve_right fun h => s.h_adj _ h hbelow hmf
        exact hclear (he.symm ▸ Nat.minFac_dvd n)

private theorem physical_bins {d A t i E : ℕ} (h : A*t+i ≤ E) :
    ((A*t+i : ℕ) : ZMod d) = (A : ZMod d)*t+i ∧
    ((E-(A*t+i) : ℕ) : ZMod d) = (E : ZMod d)-((A : ZMod d)*t+i) := by
  push_cast [Nat.cast_sub h]
  exact ⟨rfl, rfl⟩

/-- A pointwise full-receiver test on the last square-root stage, keeping
both self-prime exceptions. The quotient and the physical half-window are fixed. -/
theorem final_copy_row (s : PnPlusOneEvolutionStep) {A t i E : ℕ} (hA : 0 < A)
    (hx : 2 ≤ A*t+i) (hm : A*t+i ≤ E/2) (hstop : E-(A*t+i) < s.p_after^2)
    (hl : earlierOwnersClear A s.p_next (A*t+i))
    (hu : earlierOwnersClear A s.p_next (E-(A*t+i))) :
    A*t+i ∈ frameWinners A E ↔
      (A*t+i = s.p_next ∨ (A : ZMod s.p_next)*t+i ≠ 0) ∧
      (E-(A*t+i) = s.p_next ∨ (E : ZMod s.p_next)-((A : ZMod s.p_next)*t+i) ≠ 0) := by
  have h2le : 2 * (A * t + i) ≤ E :=
    (Nat.mul_le_mul_left 2 hm).trans (Nat.mul_div_le E 2)
  have hleE : A * t + i ≤ E := by linarith
  have hlo_lt_hi : A * t + i ≤ E - (A * t + i) := Nat.le_sub_of_add_le (by linarith)
  have hu2 : 2 ≤ E - (A * t + i) := hx.trans hlo_lt_hi
  have hlstop : A * t + i < s.p_after ^ 2 := lt_of_le_of_lt hlo_lt_hi hstop
  obtain ⟨h₁,h₂⟩ := physical_bins (d := s.p_next) hleE
  rw [mem_frameWinners hA, prime_at_square_stop s hx hlstop hl,
    prime_at_square_stop s hu2 hstop hu, ← ZMod.natCast_eq_zero_iff,
    ← ZMod.natCast_eq_zero_iff, h₁, h₂]
  simp [hx, hm]

/-- A certificate in terms of the earlier owners and distinct base phases.
The stride is the native primorial and t is the prescribed copy. -/
theorem final_copy_of_occupancy (s : PnPlusOneEvolutionStep) (T : Finset ℕ) (t E : ℕ)
    (bank : ∀ i ∈ T, let x := s.W_n*t+i
      2 ≤ x ∧ x ≤ E/2 ∧ E-x < s.p_after^2 ∧
      earlierOwnersClear s.W_n s.p_next x ∧ earlierOwnersClear s.W_n s.p_next (E-x))
    (occ : (if (E : ZMod s.p_next) = 0 then 1 else 2) < (occupiedPhases s.p_next T).card) :
    ∃ i ∈ T, s.W_n*t+i ∈ frameWinners s.W_n E := by
  obtain ⟨i, hi, hesc⟩ := source_escape_of_occupancy T (E : ZMod s.p_next)
    ((s.W_n : ZMod s.p_next)*t) occ
  rw [mem_strikePhases, not_or] at hesc
  obtain ⟨hx, hm, hstop, hl, hu⟩ := bank i hi
  exact ⟨i, hi, (final_copy_row s ((Nat.zero_lt_two).trans_le s.hW_pos) hx hm hstop hl hu).mpr
    ⟨Or.inr hesc.1, Or.inr hesc.2⟩⟩

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
