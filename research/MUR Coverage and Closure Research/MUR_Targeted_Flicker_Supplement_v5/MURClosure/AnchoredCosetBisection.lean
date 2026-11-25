import MURClosure.SixFamilyCollision
import Goldbach.Research.PvenChannelPartition
import Mathlib.Data.Nat.Periodic

/-!
# Anchored exact coset counts and bisection

The anchor and the physical starting phase remain explicit.  For a frozen
periodic residue pattern, every complete period contributes its exact mass;
the centered discrepancy consists only of the final partial period.  The
specializations preserve the native prior-primorial owner gate and the exact
collision clock.  No periodicity of primes or of a changing source set is
asserted, and no positive Goldbach margin is assumed or concluded.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (primorialUpTo primorialUpTo_pos)

/-- Physical addresses in a half-open window with residues in a fixed pattern. -/
def residueWindow (D : ℕ) (R : Finset ℕ) (a n : ℕ) : Finset ℕ :=
  (Finset.Ico a (a + n)).filter fun k => k % D ∈ R

/-- Integer discrepancy, scaled to avoid division and preserve signed tails. -/
def residueDiscrepancy (D : ℕ) (R : Finset ℕ) (a n : ℕ) : ℤ :=
  (D : ℤ) * (residueWindow D R a n).card - (n : ℤ) * R.card

theorem mem_residueWindow {D a n k : ℕ} {R : Finset ℕ} :
    k ∈ residueWindow D R a n ↔ a ≤ k ∧ k < a + n ∧ k % D ∈ R := by
  simp only [residueWindow, Finset.mem_filter, Finset.mem_Ico]
  tauto

/-- Exact adjacent split, with the physical phase at the second start retained. -/
theorem card_residueWindow_add (D : ℕ) (R : Finset ℕ) (a n m : ℕ) :
    (residueWindow D R a (n + m)).card =
      (residueWindow D R a n).card + (residueWindow D R (a + n) m).card := by
  have hdisj : Disjoint (residueWindow D R a n) (residueWindow D R (a + n) m) := by
    apply Finset.disjoint_left.mpr
    intro k hk hl
    exact (not_le_of_gt (mem_residueWindow.mp hk).2.1) (mem_residueWindow.mp hl).1
  have heq : residueWindow D R a (n + m) =
      residueWindow D R a n ∪ residueWindow D R (a + n) m := by
    ext k
    simp only [Finset.mem_union, mem_residueWindow]
    constructor
    · rintro ⟨hlo, hhi, hr⟩
      rcases lt_or_ge k (a + n) with hk | hk
      · exact Or.inl ⟨hlo, hk, hr⟩
      · exact Or.inr ⟨hk, by linarith, hr⟩
    · rintro (⟨hlo, hhi, hr⟩ | ⟨hlo, hhi, hr⟩)
      · exact ⟨hlo, by linarith, hr⟩
      · exact ⟨by linarith, by linarith, hr⟩
  rw [heq, Finset.card_union_of_disjoint hdisj]

/-- The two integer halves cover every original address exactly once. -/
theorem card_residueWindow_two_halves (D : ℕ) (R : Finset ℕ) (a n : ℕ) :
    (residueWindow D R a n).card =
      (residueWindow D R a (n / 2)).card +
      (residueWindow D R (a + n / 2) (n - n / 2)).card := by
  have h := card_residueWindow_add D R a (n / 2) (n - n / 2)
  rwa [Nat.add_sub_of_le (Nat.div_le_self n 2)] at h

/-- Translating by whole periods is an exact cardinal transport. -/
theorem card_residueWindow_period_shift (D : ℕ) (R : Finset ℕ) (a n t : ℕ) :
    (residueWindow D R (a + t * D) n).card = (residueWindow D R a n).card := by
  symm
  apply Finset.card_bij (fun k _ => k + t * D)
  · intro k hk
    obtain ⟨hlo, hhi, hr⟩ := mem_residueWindow.mp hk
    apply mem_residueWindow.mpr
    exact ⟨by linarith, by linarith, by simpa using hr⟩
  · intro k hk j hj hkj
    exact Nat.add_right_cancel hkj
  · intro k hk
    obtain ⟨hlo, hhi, hr⟩ := mem_residueWindow.mp hk
    have hshift : t * D ≤ k := by linarith
    have hback : k - t * D + t * D = k := Nat.sub_add_cancel hshift
    refine ⟨k - t * D, mem_residueWindow.mpr ⟨by linarith, by linarith, ?_⟩, hback⟩
    have hmod := congrArg (fun x => x % D) hback
    have hmod' : (k - t * D) % D = k % D := by simpa using hmod
    exact hmod'.symm ▸ hr

/-- Each complete period has exactly the number of selected canonical residues. -/
theorem card_residueWindow_period (D : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.range D) (a : ℕ) :
    (residueWindow D R a D).card = R.card := by
  rw [residueWindow, Nat.filter_Ico_card_eq_of_periodic a D _
    (by intro k; simp), Nat.count_eq_card_filter_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, hr⟩
    simpa only [Nat.mod_eq_of_lt hk] using hr
  · intro hr
    have hk := Finset.mem_range.mp (hR hr)
    exact ⟨hk, by simpa only [Nat.mod_eq_of_lt hk] using hr⟩

/-- Complete periods accumulate without boundary loss. -/
theorem card_residueWindow_mul_period (D : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.range D) (a t : ℕ) :
    (residueWindow D R a (t * D)).card = t * R.card := by
  induction t with
  | zero => simp [residueWindow]
  | succ t ih =>
    rw [Nat.succ_mul, card_residueWindow_add, ih, card_residueWindow_period D R hR]
    ring

/-- The exact quotient/remainder law preserves the original starting phase. -/
theorem card_residueWindow_quotient_remainder (D : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.range D) (a n : ℕ) :
    (residueWindow D R a n).card =
      (n / D) * R.card + (residueWindow D R a (n % D)).card := by
  have hn : n / D * D + n % D = n := by
    simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div n D
  calc
    (residueWindow D R a n).card =
        (residueWindow D R a (n / D * D + n % D)).card :=
      congrArg (fun m => (residueWindow D R a m).card) hn.symm
    _ = _ := by
      rw [card_residueWindow_add, card_residueWindow_mul_period D R hR,
        card_residueWindow_period_shift]

/-- A partial-period count is bounded by both the physical length and full residue mass. -/
theorem card_residueWindow_partial_le (D : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.range D) (a r : ℕ) (hr : r ≤ D) :
    (residueWindow D R a r).card ≤ min r R.card := by
  apply le_min
  · have h := Finset.card_le_card (Finset.filter_subset
      (fun k => k % D ∈ R) (Finset.Ico a (a + r)))
    simpa only [residueWindow, Nat.card_Ico, Nat.add_sub_cancel_left] using h
  · rw [← card_residueWindow_period D R hR a]
    apply Finset.card_le_card
    intro k hk
    obtain ⟨hlo, hhi, hres⟩ := mem_residueWindow.mp hk
    exact mem_residueWindow.mpr ⟨hlo, lt_of_lt_of_le hhi (Nat.add_le_add_left hr a), hres⟩

/-- A phase-uniform envelope retains a sharper partial-period minimum. -/
theorem card_residueWindow_floor_bounds {D : ℕ} (hD : 0 < D) (R : Finset ℕ)
    (hR : R ⊆ Finset.range D) (a n : ℕ) :
    (n / D) * R.card ≤ (residueWindow D R a n).card ∧
    (residueWindow D R a n).card ≤ (n / D) * R.card + min (n % D) R.card := by
  rw [card_residueWindow_quotient_remainder D R hR]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left
    (card_residueWindow_partial_le D R hR a (n % D) (Nat.mod_lt n hD).le) _⟩

/-- Keeping an arbitrary certified prefix does not change the full-period tail law. -/
theorem card_residueWindow_anchor_extension (D : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.range D) (a H t r : ℕ) :
    (residueWindow D R a (H + t * D + r)).card =
      (residueWindow D R a H).card + t * R.card +
      (residueWindow D R (a + H) r).card := by
  rw [show H + t * D + r = H + (t * D + r) by ring,
    card_residueWindow_add, card_residueWindow_add,
    card_residueWindow_mul_period D R hR, card_residueWindow_period_shift]
  ring

/-- Complete periods make no contribution to the scaled discrepancy. -/
theorem residueDiscrepancy_full_periods (D : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.range D) (a t : ℕ) :
    residueDiscrepancy D R a (t * D) = 0 := by
  rw [residueDiscrepancy, card_residueWindow_mul_period D R hR]
  simp only [Nat.cast_mul]
  ring

/-- All discrepancy at an arbitrary horizon is confined to its partial period. -/
theorem residueDiscrepancy_eq_tail (D : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.range D) (a n : ℕ) :
    residueDiscrepancy D R a n = residueDiscrepancy D R a (n % D) := by
  have hn : (n : ℤ) = ((n / D : ℕ) : ℤ) * (D : ℤ) + ((n % D : ℕ) : ℤ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod n D).symm :
      n = n / D * D + n % D)
  simp only [residueDiscrepancy, card_residueWindow_quotient_remainder D R hR a n]
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [hn]
  ring

/-- The error is bounded independently of the number of full periods. -/
theorem abs_residueDiscrepancy_le {D : ℕ} (hD : 0 < D) (R : Finset ℕ)
    (hR : R ⊆ Finset.range D) (a n : ℕ) :
    |residueDiscrepancy D R a n| ≤ (D : ℤ) * R.card := by
  rw [residueDiscrepancy_eq_tail D R hR, residueDiscrepancy]
  have hc : ((residueWindow D R a (n % D)).card : ℤ) ≤ R.card := by
    exact_mod_cast (card_residueWindow_partial_le D R hR a (n % D)
      (Nat.mod_lt n hD).le).trans (min_le_right _ _)
  have hr : ((n % D : ℕ) : ℤ) ≤ D := by exact_mod_cast (Nat.mod_lt n hD).le
  have hc0 : (0 : ℤ) ≤ (residueWindow D R a (n % D)).card := Int.natCast_nonneg _
  have hr0 : (0 : ℤ) ≤ (n % D : ℕ) := Int.natCast_nonneg _
  have hD0 : (0 : ℤ) ≤ D := Int.natCast_nonneg _
  have hR0 : (0 : ℤ) ≤ R.card := Int.natCast_nonneg _
  apply abs_le.mpr
  constructor <;> nlinarith

/-- Anchored discrepancy retains the original prefix and only the final new tail. -/
theorem residueDiscrepancy_anchor_extension (D : ℕ) (R : Finset ℕ)
    (hR : R ⊆ Finset.range D) (a H t r : ℕ) :
    residueDiscrepancy D R a (H + t * D + r) =
      residueDiscrepancy D R a H + residueDiscrepancy D R (a + H) r := by
  simp only [residueDiscrepancy, card_residueWindow_anchor_extension D R hR]
  simp only [Nat.cast_add, Nat.cast_mul]
  ring

/-- Joint periodic pattern in the least common period, with no independent-count approximation. -/
def jointResiduePattern (D₁ : ℕ) (R₁ : Finset ℕ) (D₂ : ℕ) (R₂ : Finset ℕ) : Finset ℕ :=
  (Finset.range (Nat.lcm D₁ D₂)).filter fun r => r % D₁ ∈ R₁ ∧ r % D₂ ∈ R₂

/-- The actual intersection of two physical masks is one exact least-common-period mask. -/
theorem residueWindow_intersection {D₁ D₂ : ℕ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (R₁ R₂ : Finset ℕ) (a n : ℕ) :
    residueWindow D₁ R₁ a n ∩ residueWindow D₂ R₂ a n =
      residueWindow (Nat.lcm D₁ D₂) (jointResiduePattern D₁ R₁ D₂ R₂) a n := by
  ext k
  simp only [Finset.mem_inter, mem_residueWindow, jointResiduePattern,
    Finset.mem_filter, Finset.mem_range, Nat.mod_lt k (Nat.lcm_pos hD₁ hD₂), true_and,
    Nat.mod_mod_of_dvd k (Nat.dvd_lcm_left D₁ D₂),
    Nat.mod_mod_of_dvd k (Nat.dvd_lcm_right D₁ D₂)]
  tauto

/-- Joint ownership and phase gates retain their intersection mass and exact clipped tail. -/
theorem card_residueWindow_intersection_exact_periods {D₁ D₂ : ℕ}
    (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (R₁ R₂ : Finset ℕ) (a n : ℕ) :
    let W := Nat.lcm D₁ D₂
    let R := jointResiduePattern D₁ R₁ D₂ R₂
    (residueWindow D₁ R₁ a n ∩ residueWindow D₂ R₂ a n).card =
      (n / W) * R.card + (residueWindow W R a (n % W)).card := by
  dsimp only
  rw [residueWindow_intersection hD₁ hD₂]
  exact card_residueWindow_quotient_remainder _ _ (Finset.filter_subset _ _) a n

/-- The canonical prior-primorial cofactor pattern for a fixed owner. -/
def ownedResiduePattern (p : ℕ) : Finset ℕ :=
  (Finset.range (primorialUpTo (p - 1))).filter
    fun r => r.Coprime (primorialUpTo (p - 1))

/-- Native owner mass per full period is exactly the prior-primorial totient. -/
theorem card_ownedResiduePattern (p : ℕ) :
    (ownedResiduePattern p).card = (primorialUpTo (p - 1)).totient := by
  simpa only [ownedResiduePattern, Finset.range_eq_Ico, zero_add, Nat.coprime_comm]
    using Nat.filter_coprime_Ico_eq_totient (primorialUpTo (p - 1)) 0

private theorem cofactorSlots_half_open (L U p : ℕ) :
    cofactorSlots L U p = Finset.Ico (lowerCofactor L p)
      (lowerCofactor L p + (U / p + 1 - lowerCofactor L p)) := by
  by_cases h : lowerCofactor L p ≤ U / p + 1
  · rw [Nat.add_sub_of_le h, Finset.Ico_add_one_right_eq_Icc]
    rfl
  · have hrev : U / p + 1 ≤ lowerCofactor L p := le_of_lt (lt_of_not_ge h)
    rw [Nat.sub_eq_zero_of_le hrev, Nat.add_zero, Finset.Ico_self]
    exact Finset.Icc_eq_empty_of_lt (by linarith)

private theorem ownedResiduePattern_mem (p k : ℕ) :
    k % primorialUpTo (p - 1) ∈ ownedResiduePattern p ↔
      k.Coprime (primorialUpTo (p - 1)) := by
  have hW : 0 < primorialUpTo (p - 1) := primorialUpTo_pos (p - 1)
  simp only [ownedResiduePattern, Finset.mem_filter, Finset.mem_range,
    Nat.mod_lt k hW, true_and]
  simpa only [Nat.coprime_comm] using
    Iff.of_eq ((Nat.periodic_coprime (primorialUpTo (p - 1))).map_mod_nat k)

/-- Full-rank owned rows are exact residue windows, including empty clips. -/
theorem ownedPvenCofactors_eq_residueWindow (L U p : ℕ) :
    ownedPvenCofactors L U p =
      residueWindow (primorialUpTo (p - 1)) (ownedResiduePattern p)
        (lowerCofactor L p) (U / p + 1 - lowerCofactor L p) := by
  unfold ownedPvenCofactors residueWindow
  rw [cofactorSlots_half_open]
  apply Finset.filter_congr
  intro k _
  exact (ownedResiduePattern_mem p k).symm

/-- Exact owned-row count: whole periods plus the original-phase residual tail. -/
theorem ownedPvenCofactors_exact_periods (L U p : ℕ) :
    let W := primorialUpTo (p - 1)
    let n := U / p + 1 - lowerCofactor L p
    (ownedPvenCofactors L U p).card =
      (n / W) * W.totient +
      (residueWindow W (ownedResiduePattern p) (lowerCofactor L p) (n % W)).card := by
  dsimp only
  have hR : ownedResiduePattern p ⊆ Finset.range (primorialUpTo (p - 1)) :=
    Finset.filter_subset _ _
  rw [ownedPvenCofactors_eq_residueWindow,
    card_residueWindow_quotient_remainder _ _ hR,
    card_ownedResiduePattern]

/-- The period law counts actual native composite endpoints through the reciprocal bijection. -/
theorem nativeOwnedCompositeWindow_exact_periods (L U p : ℕ) (hp : p.Prime) :
    let W := primorialUpTo (p - 1)
    let n := U / p + 1 - lowerCofactor L p
    (nativeOwnedCompositeWindow L U p).card =
      (n / W) * W.totient +
      (residueWindow W (ownedResiduePattern p) (lowerCofactor L p) (n % W)).card := by
  rw [card_nativeOwnedCompositeWindow L U p hp]
  exact ownedPvenCofactors_exact_periods L U p

/-- The frozen-source collision pattern is invariant along a target coset modulo 12. -/
theorem cofactorCollisionResidues_target_coset (E p t : ℕ) :
    cofactorCollisionResidues (E + t * 12) p = cofactorCollisionResidues E p := by
  simp only [cofactorCollisionResidues, Nat.add_mul_mod_self_right]

private theorem collisionResidues_canonical (E p : ℕ) :
    cofactorCollisionResidues E p ⊆ Finset.range 12 := by
  intro r hr
  have h := cofactorCollisionResidues_subset E p hr
  simp only [ExactFlickerTheorem.Topologies.PrimeModularSignatures.mod12UnitRailsFinset,
    Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num

/-- The native collision clock uses precisely this physical residue window. -/
theorem cofactorCollisionSlots_eq_residueWindow (E L U p : ℕ) :
    cofactorCollisionSlots E L U p =
      residueWindow 12 (cofactorCollisionResidues E p) (lowerCofactor L p)
        (U / p + 1 - lowerCofactor L p) := by
  unfold cofactorCollisionSlots residueWindow
  rw [cofactorSlots_half_open]

/-- Exact full-period and tail decomposition of the existing shifted-clock sum. -/
theorem cofactorCollisionClock_exact_periods (E L U p : ℕ) :
    let n := U / p + 1 - lowerCofactor L p
    cofactorCollisionClockCount E L U p =
      (n / 12) * (cofactorCollisionResidues E p).card +
      (residueWindow 12 (cofactorCollisionResidues E p)
        (lowerCofactor L p) (n % 12)).card := by
  rw [← card_cofactorCollisionSlots, cofactorCollisionSlots_eq_residueWindow]
  exact card_residueWindow_quotient_remainder 12 _ (collisionResidues_canonical E p) _ _

/-- The all-six-family clock envelope has the exact four-or-two coefficient and bounded tail. -/
theorem cofactorCollisionClock_floor_bounds {E p : ℕ}
    (hp : p.Coprime 6) (hEven : E % 2 = 0) (L U : ℕ) :
    let n := U / p + 1 - lowerCofactor L p
    let c := if 3 ∣ E then 4 else 2
    (n / 12) * c ≤ cofactorCollisionClockCount E L U p ∧
    cofactorCollisionClockCount E L U p ≤ (n / 12) * c + min (n % 12) c := by
  rw [← card_cofactorCollisionResidues hp hEven]
  rw [← card_cofactorCollisionSlots, cofactorCollisionSlots_eq_residueWindow]
  exact card_residueWindow_floor_bounds (by norm_num) _ (collisionResidues_canonical E p) _ _

/-- Frozen owner/coset rows add without discarding their separate anchor phases. -/
theorem residueWindow_owner_sum_anchor_extension
    (P : Finset ℕ) (D a H t r : ℕ → ℕ) (R : ℕ → Finset ℕ)
    (hR : ∀ p ∈ P, R p ⊆ Finset.range (D p)) :
    (∑ p ∈ P, (residueWindow (D p) (R p) (a p) (H p + t p * D p + r p)).card) =
      (∑ p ∈ P, (residueWindow (D p) (R p) (a p) (H p)).card) +
      (∑ p ∈ P, t p * (R p).card) +
      (∑ p ∈ P, (residueWindow (D p) (R p) (a p + H p) (r p)).card) := by
  calc
    _ = ∑ p ∈ P, ((residueWindow (D p) (R p) (a p) (H p)).card +
        t p * (R p).card + (residueWindow (D p) (R p) (a p + H p) (r p)).card) :=
      Finset.sum_congr rfl fun p hp => card_residueWindow_anchor_extension
        (D p) (R p) (hR p hp) (a p) (H p) (t p) (r p)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

end FiveUP.MUR.ReciprocalCofactor
