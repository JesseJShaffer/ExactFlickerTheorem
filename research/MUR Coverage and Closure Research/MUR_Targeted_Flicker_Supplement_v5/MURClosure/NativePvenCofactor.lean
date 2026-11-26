import MURClosure.GeneralCofactorRows
import Goldbach.Research.PvenFlickerFTDMBridge

/-!
# Native owned Pven tails in reciprocal cofactor coordinates

The native composite Pven tail is clipped in physical endpoint coordinates.
Its exact reciprocal representation retains the prior-primorial ownership gate
on every cofactor, including composite cofactors of arbitrary rank.  The lower
cofactor bound preserves the source-square onset and excludes the prime head.

Reflection uses the actual endpoint E - p*k and an explicit subtraction guard.
The donor bank can be any finite set; primality is not needed for the exact set
and cardinality bridges.  No cubic horizon or positive-margin assumption occurs.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open ExactFlickerTheorem.ExactSpecies.PvenDefinitions
  (disjointOwnedCompositePven)
open ExactFlickerTheorem.Goldbach.Research.PvenFlickerFTDMBridge
  (mem_owned_iff chiLPF_pven_iff_prior_primorial_coset)
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor
  (chiLPF)

/-- The existing native composite owner tail, with an additional lower clip. -/
def nativeOwnedCompositeWindow (L U p : ℕ) : Finset ℕ :=
  (disjointOwnedCompositePven U p).filter (fun n => L ≤ n)

/-- All reciprocal cofactors satisfying the native prior-primorial owner gate. -/
def ownedPvenCofactors (L U p : ℕ) : Finset ℕ :=
  (cofactorSlots L U p).filter (fun k => k.Coprime (primorialUpTo (p - 1)))

/-- Cofactors whose actual reflected endpoint belongs to the chosen donor bank. -/
def alignedOwnedPvenCofactors (E : ℕ) (D : Finset ℕ) (L U p : ℕ) : Finset ℕ :=
  (ownedPvenCofactors L U p).filter (fun k => p * k ≤ E ∧ E - p * k ∈ D)

/-- The corresponding physical subset of the native owned composite tail. -/
def alignedOwnedPvenProducts (E : ℕ) (D : Finset ℕ) (L U p : ℕ) : Finset ℕ :=
  (nativeOwnedCompositeWindow L U p).filter (fun n => n ≤ E ∧ E - n ∈ D)

/-- Ambient owned endpoints failing the physical donor-alignment conditions. -/
def nonalignedOwnedPvenProducts (E : ℕ) (D : Finset ℕ) (L U p : ℕ) : Finset ℕ :=
  (nativeOwnedCompositeWindow L U p).filter (fun n => ¬ (n ≤ E ∧ E - n ∈ D))

/-- Actual donor addresses whose reflections lie in this native composite row. -/
def ownedPvenDonorLosses (E : ℕ) (D : Finset ℕ) (L U p : ℕ) : Finset ℕ :=
  D.filter (fun a => E - a ∈ nativeOwnedCompositeWindow L U p)

/-- Native endpoint membership, including all physical and composite guards. -/
theorem mem_nativeOwnedCompositeWindow {L U p n : ℕ} :
    n ∈ nativeOwnedCompositeWindow L U p ↔
      2 ≤ n ∧ L ≤ n ∧ n ≤ U ∧ ¬ n.Prime ∧ n.minFac = p := by
  constructor
  · intro hn
    obtain ⟨hnative, hL⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI, _, _⟩ := Finset.mem_filter.mp hnative
    obtain ⟨h2, hU⟩ := Finset.mem_Icc.mp hI
    exact ⟨h2, hL, hU, (mem_owned_iff h2 hU).mp hnative⟩
  · rintro ⟨h2, hL, hU, hnp, hmin⟩
    exact Finset.mem_filter.mpr ⟨(mem_owned_iff h2 hU).mpr ⟨hnp, hmin⟩, hL⟩

theorem not_mem_nativeOwnedCompositeWindow_of_prime {L U p n : ℕ}
    (hn : n.Prime) : n ∉ nativeOwnedCompositeWindow L U p := by
  intro hmem
  exact (mem_nativeOwnedCompositeWindow.mp hmem).2.2.2.1 hn

/-- The reciprocal interval is inclusive and remains valid when empty. -/
theorem mem_ownedPvenCofactors {L U p k : ℕ} (hp : 0 < p) :
    k ∈ ownedPvenCofactors L U p ↔
      p ≤ k ∧ L ≤ p * k ∧ p * k ≤ U ∧ k.Coprime (primorialUpTo (p - 1)) := by
  simp only [ownedPvenCofactors, Finset.mem_filter, mem_cofactorSlots hp]
  tauto

/-- The substantive bridge uses the native LPF/primorial equivalence, without
assuming that the cofactor is prime or imposing a rank cutoff. -/
theorem mem_ownedPvenCofactors_iff_product {L U p k : ℕ} (hp : p.Prime) :
    k ∈ ownedPvenCofactors L U p ↔ p * k ∈ nativeOwnedCompositeWindow L U p := by
  constructor
  · intro hk
    obtain ⟨hpk, hL, hU, hcop⟩ := (mem_ownedPvenCofactors hp.pos).mp hk
    have hkpos : 0 < k := hp.pos.trans_le hpk
    have hk1 : 1 ≤ k := hkpos
    have hn2 : 2 ≤ p * k := hp.two_le.trans (Nat.le_mul_of_pos_right p hkpos)
    have hgate : chiLPF (p * k) p = 1 :=
      (chiLPF_pven_iff_prior_primorial_coset hp hk1).mpr hcop
    have hmin : (p * k).minFac = p := by
      simpa [chiLPF, hn2] using hgate
    have hnp : ¬ (p * k).Prime :=
      Nat.not_prime_mul hp.ne_one (ne_of_gt (hp.one_lt.trans_le hpk))
    exact mem_nativeOwnedCompositeWindow.mpr ⟨hn2, hL, hU, hnp, hmin⟩
  · intro hn
    obtain ⟨hn2, hL, hU, hnp, hmin⟩ := mem_nativeOwnedCompositeWindow.mp hn
    have hnpos : 0 < p * k := (by norm_num : 0 < (2 : ℕ)).trans_le hn2
    have hsq : p * p ≤ p * k := by
      simpa only [hmin, pow_two] using Nat.minFac_sq_le_self hnpos hnp
    have hpk : p ≤ k := Nat.le_of_mul_le_mul_left hsq hp.pos
    have hk1 : 1 ≤ k := hp.one_le.trans hpk
    have hgate : chiLPF (p * k) p = 1 := by simp [chiLPF, hn2, hmin]
    exact (mem_ownedPvenCofactors hp.pos).mpr
      ⟨hpk, hL, hU, (chiLPF_pven_iff_prior_primorial_coset hp hk1).mp hgate⟩

/-- The same finite cofactor set can be read directly through its native FTDM LPF gate. -/
theorem ownedPvenCofactors_eq_lpf_gate (L U p : ℕ) (hp : p.Prime) :
    ownedPvenCofactors L U p =
      (cofactorSlots L U p).filter (fun k => chiLPF (p * k) p = 1) := by
  ext k
  by_cases hk : k ∈ cofactorSlots L U p
  · have hk1 : 1 ≤ k := hp.one_le.trans ((mem_cofactorSlots hp.pos).mp hk).1
    simp only [ownedPvenCofactors, Finset.mem_filter, hk, true_and]
    exact (chiLPF_pven_iff_prior_primorial_coset hp hk1).symm
  · simp only [ownedPvenCofactors, Finset.mem_filter, hk, false_and]

/-- Exact physical product representation of the native owned composite window. -/
theorem nativeOwnedCompositeWindow_eq_image (L U p : ℕ) (hp : p.Prime) :
    nativeOwnedCompositeWindow L U p = (ownedPvenCofactors L U p).image (p * ·) := by
  ext n
  constructor
  · intro hn
    have hmin : n.minFac = p := (mem_nativeOwnedCompositeWindow.mp hn).2.2.2.2
    have hdiv : p ∣ n := hmin ▸ Nat.minFac_dvd n
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hdiv
    refine Finset.mem_image.mpr ⟨n / p, ?_, hmul⟩
    apply (mem_ownedPvenCofactors_iff_product hp).mpr
    simpa only [hmul] using hn
  · rintro hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    exact (mem_ownedPvenCofactors_iff_product hp).mp hk

theorem card_nativeOwnedCompositeWindow (L U p : ℕ) (hp : p.Prime) :
    (nativeOwnedCompositeWindow L U p).card = (ownedPvenCofactors L U p).card := by
  rw [nativeOwnedCompositeWindow_eq_image L U p hp]
  apply Finset.card_image_of_injOn
  intro k _ j _ h
  exact Nat.mul_left_cancel hp.pos h

/-- Dropping only the owner gate gives the full reciprocal slot cap. -/
theorem card_nativeOwnedCompositeWindow_le_slots (L U p : ℕ) (hp : p.Prime) :
    (nativeOwnedCompositeWindow L U p).card ≤ U / p + 1 - lowerCofactor L p := by
  rw [card_nativeOwnedCompositeWindow L U p hp]
  calc
    (ownedPvenCofactors L U p).card ≤ (cofactorSlots L U p).card :=
      Finset.card_filter_le _ _
    _ = U / p + 1 - lowerCofactor L p := Nat.card_Icc _ _

/-- Restricting the full owner row to prime cofactors recovers the existing
semiprime construction exactly, including its square. -/
theorem ownedPvenCofactors_prime_slice (L U p : ℕ) (hp : p.Prime) :
    (ownedPvenCofactors L U p).filter Nat.Prime = primeCofactors L U p := by
  ext k
  constructor
  · intro hk
    obtain ⟨hk, hprime⟩ := Finset.mem_filter.mp hk
    obtain ⟨hpk, hL, hU, _⟩ := (mem_ownedPvenCofactors hp.pos).mp hk
    exact (mem_primeCofactors hp.pos).mpr ⟨hprime, hpk, hL, hU⟩
  · intro hk
    obtain ⟨hprime, hpk, hL, hU⟩ := (mem_primeCofactors hp.pos).mp hk
    refine Finset.mem_filter.mpr ⟨?_, hprime⟩
    apply (mem_ownedPvenCofactors_iff_product hp).mpr
    exact mem_nativeOwnedCompositeWindow.mpr
      ⟨hp.two_le.trans (Nat.le_mul_of_pos_right p hprime.pos), hL, hU,
        Nat.not_prime_mul hp.ne_one hprime.ne_one,
        ordered_prime_product_minFac hp hprime hpk⟩

theorem alignedOwnedPvenProducts_eq_image (E : ℕ) (D : Finset ℕ) (L U p : ℕ)
    (hp : p.Prime) :
    alignedOwnedPvenProducts E D L U p =
      (alignedOwnedPvenCofactors E D L U p).image (p * ·) := by
  ext n
  simp only [alignedOwnedPvenProducts, nativeOwnedCompositeWindow_eq_image L U p hp,
    alignedOwnedPvenCofactors, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hE, hD⟩
    exact ⟨k, ⟨hk, hE, hD⟩, rfl⟩
  · rintro ⟨k, ⟨hk, hE, hD⟩, rfl⟩
    exact ⟨⟨k, hk, rfl⟩, hE, hD⟩

theorem card_alignedOwnedPvenProducts (E : ℕ) (D : Finset ℕ) (L U p : ℕ)
    (hp : p.Prime) :
    (alignedOwnedPvenProducts E D L U p).card =
      (alignedOwnedPvenCofactors E D L U p).card := by
  rw [alignedOwnedPvenProducts_eq_image E D L U p hp]
  apply Finset.card_image_of_injOn
  intro k _ j _ h
  exact Nat.mul_left_cancel hp.pos h

/-- Composite membership supplies the reflection guard even for an arbitrary donor bank. -/
theorem ownedPvenDonorLosses_eq_image (E : ℕ) (D : Finset ℕ) (L U p : ℕ) :
    ownedPvenDonorLosses E D L U p =
      (alignedOwnedPvenProducts E D L U p).image (fun n => E - n) := by
  ext a
  constructor
  · intro ha
    obtain ⟨haD, hn⟩ := Finset.mem_filter.mp ha
    have h2 : 2 ≤ E - a := (mem_nativeOwnedCompositeWindow.mp hn).1
    have hpos : 0 < E - a := (by norm_num : 0 < (2 : ℕ)).trans_le h2
    have haE : a ≤ E := (Nat.sub_pos_iff_lt.mp hpos).le
    refine Finset.mem_image.mpr ⟨E - a, ?_, Nat.sub_sub_self haE⟩
    exact Finset.mem_filter.mpr
      ⟨hn, Nat.sub_le _ _, by simpa only [Nat.sub_sub_self haE] using haD⟩
  · intro ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hn, hnE, hD⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hD, by simpa only [Nat.sub_sub_self hnE] using hn⟩

theorem card_ownedPvenDonorLosses (E : ℕ) (D : Finset ℕ) (L U p : ℕ)
    (hp : p.Prime) :
    (ownedPvenDonorLosses E D L U p).card =
      (alignedOwnedPvenCofactors E D L U p).card := by
  rw [ownedPvenDonorLosses_eq_image E D L U p]
  have hinj : Set.InjOn (fun n => E - n) (alignedOwnedPvenProducts E D L U p) := by
    intro n hn m hm heq
    have hnE : n ≤ E := (Finset.mem_filter.mp hn).2.1
    have hmE : m ≤ E := (Finset.mem_filter.mp hm).2.1
    have htwice := congrArg (fun x : ℕ => E - x) heq
    simpa only [Nat.sub_sub_self hnE, Nat.sub_sub_self hmE] using htwice
  rw [Finset.card_image_of_injOn hinj]
  exact card_alignedOwnedPvenProducts E D L U p hp

/-- Exact physical ambient/aligned split, retaining out-of-target endpoints in the excess. -/
theorem card_nativeOwnedCompositeWindow_eq_aligned_add_excess
    (E : ℕ) (D : Finset ℕ) (L U p : ℕ) :
    (nativeOwnedCompositeWindow L U p).card =
      (alignedOwnedPvenProducts E D L U p).card +
      (nonalignedOwnedPvenProducts E D L U p).card := by
  exact (Finset.card_filter_add_card_filter_not
    (s := nativeOwnedCompositeWindow L U p) (fun n => n ≤ E ∧ E - n ∈ D)).symm

/-- The reciprocal owner count splits into actual donor losses and exact physical excess. -/
theorem card_ownedPvenCofactors_eq_donor_add_excess
    (E : ℕ) (D : Finset ℕ) (L U p : ℕ) (hp : p.Prime) :
    (ownedPvenCofactors L U p).card =
      (ownedPvenDonorLosses E D L U p).card +
      (nonalignedOwnedPvenProducts E D L U p).card := by
  calc
    (ownedPvenCofactors L U p).card = (nativeOwnedCompositeWindow L U p).card :=
      (card_nativeOwnedCompositeWindow L U p hp).symm
    _ = (alignedOwnedPvenProducts E D L U p).card +
        (nonalignedOwnedPvenProducts E D L U p).card :=
      card_nativeOwnedCompositeWindow_eq_aligned_add_excess E D L U p
    _ = (ownedPvenDonorLosses E D L U p).card +
        (nonalignedOwnedPvenProducts E D L U p).card := by
      rw [card_alignedOwnedPvenProducts E D L U p hp, card_ownedPvenDonorLosses E D L U p hp]

theorem card_ownedPvenDonorLosses_eq_ambient_sub_excess
    (E : ℕ) (D : Finset ℕ) (L U p : ℕ) (hp : p.Prime) :
    (ownedPvenDonorLosses E D L U p).card = (ownedPvenCofactors L U p).card -
      (nonalignedOwnedPvenProducts E D L U p).card := by
  exact Nat.eq_sub_of_add_eq (card_ownedPvenCofactors_eq_donor_add_excess E D L U p hp).symm

end FiveUP.MUR.ReciprocalCofactor
