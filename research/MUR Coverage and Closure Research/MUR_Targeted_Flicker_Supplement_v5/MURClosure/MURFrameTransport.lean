import MURClosure.NativeCayleyEscape

/-!
# Exact upper-donor transport between MUR frames

The upper prime donor stays at the same integer address while the midpoint
changes from M to M+d. The retained, removed, and newborn banks are exact
finite-set partitions for every natural d, including disjoint frame windows.
No primality or source ownership is transported for the lower endpoint.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open ExactFlickerTheorem.Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open ExactFlickerTheorem.Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)

/-- Physical upper prime donors present in both frames. -/
def retainedUpperPrimeBank (A M d : ℕ) (hM : 3 ≤ M) : Finset ℕ :=
  murUpperPrimeBank A M hM ∩ murUpperPrimeBank A (M + d) (by linarith)

/-- Old physical upper prime donors outside the new frame. -/
def removedUpperPrimeBank (A M d : ℕ) (hM : 3 ≤ M) : Finset ℕ :=
  murUpperPrimeBank A M hM \ murUpperPrimeBank A (M + d) (by linarith)

/-- New-frame upper prime donors absent from the old frame. -/
def newbornUpperPrimeBank (A M d : ℕ) (hM : 3 ≤ M) : Finset ℕ :=
  murUpperPrimeBank A (M + d) (by linarith) \ murUpperPrimeBank A M hM

private theorem frame_upper_bound_mono (M d : ℕ) :
    2 * M - 3 ≤ 2 * (M + d) - 3 :=
  Nat.sub_le_sub_right (by linarith) 3

/-- The overlap retains the new lower clip and the old upper clip. -/
theorem mem_retainedUpperPrimeBank {A M d g : ℕ} (hM : 3 ≤ M) :
    g ∈ retainedUpperPrimeBank A M d hM ↔
      M + d < g ∧ g ≤ 2 * M - 3 ∧ g.Prime := by
  constructor
  · intro hg
    obtain ⟨hold, hnew⟩ := Finset.mem_inter.mp hg
    exact ⟨((mem_murUpperPrimeBank (by linarith : 3 ≤ M + d)).mp hnew).1,
      ((mem_murUpperPrimeBank hM).mp hold).2⟩
  · rintro ⟨hlo, hhi, hp⟩
    exact Finset.mem_inter.mpr
      ⟨(mem_murUpperPrimeBank hM).mpr ⟨by linarith, hhi, hp⟩,
       (mem_murUpperPrimeBank (by linarith : 3 ≤ M + d)).mpr
         ⟨hlo, hhi.trans (frame_upper_bound_mono M d), hp⟩⟩

/-- Removal is clipped at the old upper endpoint even for large frame steps. -/
theorem mem_removedUpperPrimeBank {A M d g : ℕ} (hM : 3 ≤ M) :
    g ∈ removedUpperPrimeBank A M d hM ↔
      M < g ∧ g ≤ min (2 * M - 3) (M + d) ∧ g.Prime := by
  constructor
  · intro hg
    obtain ⟨hold, hnot⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨hlo, hhi, hp⟩ := (mem_murUpperPrimeBank hM).mp hold
    have hnewlo : g ≤ M + d := by
      by_contra h
      exact hnot ((mem_murUpperPrimeBank (by linarith : 3 ≤ M + d)).mpr
        ⟨lt_of_not_ge h, hhi.trans (frame_upper_bound_mono M d), hp⟩)
    exact ⟨hlo, le_min hhi hnewlo, hp⟩
  · rintro ⟨hlo, hhi, hp⟩
    refine Finset.mem_sdiff.mpr
      ⟨(mem_murUpperPrimeBank hM).mpr ⟨hlo, hhi.trans (min_le_left _ _), hp⟩, ?_⟩
    intro hnew
    exact (not_lt_of_ge (hhi.trans (min_le_right _ _)))
      (((mem_murUpperPrimeBank (by linarith : 3 ≤ M + d)).mp hnew).1)

/-- Birth uses both the new lower clip and the old upper boundary. -/
theorem mem_newbornUpperPrimeBank {A M d g : ℕ} (hM : 3 ≤ M) :
    g ∈ newbornUpperPrimeBank A M d hM ↔
      max (2 * M - 3) (M + d) < g ∧ g ≤ 2 * (M + d) - 3 ∧ g.Prime := by
  constructor
  · intro hg
    obtain ⟨hnew, hnot⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨hlo, hhi, hp⟩ :=
      (mem_murUpperPrimeBank (by linarith : 3 ≤ M + d)).mp hnew
    have holdhi : 2 * M - 3 < g := by
      by_contra h
      exact hnot ((mem_murUpperPrimeBank hM).mpr ⟨by linarith, le_of_not_gt h, hp⟩)
    exact ⟨max_lt holdhi hlo, hhi, hp⟩
  · rintro ⟨hlo, hhi, hp⟩
    refine Finset.mem_sdiff.mpr
      ⟨(mem_murUpperPrimeBank (by linarith : 3 ≤ M + d)).mpr
        ⟨(le_max_right _ _).trans_lt hlo, hhi, hp⟩, ?_⟩
    intro hold
    exact ((le_max_left _ _).trans_lt hlo).not_ge
      (((mem_murUpperPrimeBank hM).mp hold).2.1)

/-- The old frame splits into disjoint retained and removed physical donors. -/
theorem upperPrimeBank_old_partition (A M d : ℕ) (hM : 3 ≤ M) :
    murUpperPrimeBank A M hM =
      retainedUpperPrimeBank A M d hM ∪ removedUpperPrimeBank A M d hM ∧
    Disjoint (retainedUpperPrimeBank A M d hM) (removedUpperPrimeBank A M d hM) := by
  constructor
  · ext g
    simp only [retainedUpperPrimeBank, removedUpperPrimeBank, Finset.mem_union,
      Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · apply Finset.disjoint_left.mpr
    intro g hr hm
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_inter.mp hr).2

/-- The new frame splits into disjoint retained and newborn physical donors. -/
theorem upperPrimeBank_new_partition (A M d : ℕ) (hM : 3 ≤ M) :
    murUpperPrimeBank A (M + d) (by linarith) =
      retainedUpperPrimeBank A M d hM ∪ newbornUpperPrimeBank A M d hM ∧
    Disjoint (retainedUpperPrimeBank A M d hM) (newbornUpperPrimeBank A M d hM) := by
  constructor
  · ext g
    simp only [retainedUpperPrimeBank, newbornUpperPrimeBank, Finset.mem_union,
      Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · apply Finset.disjoint_left.mpr
    intro g hr hn
    exact (Finset.mem_sdiff.mp hn).2 (Finset.mem_inter.mp hr).1

/-- Exact bank conservation, including empty overlap and arbitrarily large steps. -/
theorem upperPrimeBank_frame_card_balance (A M d : ℕ) (hM : 3 ≤ M) :
    (murUpperPrimeBank A (M + d) (by linarith)).card +
      (removedUpperPrimeBank A M d hM).card =
        (murUpperPrimeBank A M hM).card + (newbornUpperPrimeBank A M d hM).card := by
  obtain ⟨hold, hdold⟩ := upperPrimeBank_old_partition A M d hM
  obtain ⟨hnew, hdnew⟩ := upperPrimeBank_new_partition A M d hM
  rw [hold, hnew, Finset.card_union_of_disjoint hdold, Finset.card_union_of_disjoint hdnew]
  ac_rfl

/-- Exact truncated prime-count formula for the physical overlap. -/
theorem card_retainedUpperPrimeBank (A M d : ℕ) (hM : 3 ≤ M) :
    (retainedUpperPrimeBank A M d hM).card =
      Nat.primeCounting (2 * M - 3) - Nat.primeCounting (M + d) := by
  have hEq : retainedUpperPrimeBank A M d hM =
      nativeRasterPrimeBank A (M + d + 1) (2 * M - 3) (by linarith) := by
    ext g
    simp only [mem_retainedUpperPrimeBank hM, mem_nativeRasterPrimeBank,
      Nat.add_one_le_iff]
  rw [hEq, card_nativeRasterPrimeBank]
  simp only [Nat.add_sub_cancel]

/-- Exact removed-prime count with an explicit minimum clip. -/
theorem card_removedUpperPrimeBank (A M d : ℕ) (hM : 3 ≤ M) :
    (removedUpperPrimeBank A M d hM).card =
      Nat.primeCounting (min (2 * M - 3) (M + d)) - Nat.primeCounting M := by
  have hEq : removedUpperPrimeBank A M d hM =
      nativeRasterPrimeBank A (M + 1) (min (2 * M - 3) (M + d)) (by linarith) := by
    ext g
    simp only [mem_removedUpperPrimeBank hM, mem_nativeRasterPrimeBank,
      Nat.add_one_le_iff]
  rw [hEq, card_nativeRasterPrimeBank]
  simp only [Nat.add_sub_cancel]

/-- Exact newborn-prime count with an explicit maximum lower clip. -/
theorem card_newbornUpperPrimeBank (A M d : ℕ) (hM : 3 ≤ M) :
    (newbornUpperPrimeBank A M d hM).card =
      Nat.primeCounting (2 * (M + d) - 3) -
        Nat.primeCounting (max (2 * M - 3) (M + d)) := by
  have hlo : 2 ≤ max (2 * M - 3) (M + d) + 1 := by
    have h := le_max_right (2 * M - 3) (M + d)
    linarith
  have hEq : newbornUpperPrimeBank A M d hM =
      nativeRasterPrimeBank A (max (2 * M - 3) (M + d) + 1)
        (2 * (M + d) - 3) hlo := by
    ext g
    simp only [mem_newbornUpperPrimeBank hM, mem_nativeRasterPrimeBank,
      Nat.add_one_le_iff]
  rw [hEq, card_nativeRasterPrimeBank]
  simp only [Nat.add_sub_cancel]

/-- Retained old radii are exactly those strictly beyond the midpoint step. -/
theorem retainedUpperPrimeBank_radius_image (A M d : ℕ) (hM : 3 ≤ M) :
    (retainedUpperPrimeBank A M d hM).image (fun g => g - M) =
      (nativeCayleyUpperRadii A M hM).filter (fun r => d < r) := by
  ext r
  constructor
  · intro hr
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hr
    have hold := (Finset.mem_inter.mp hg).1
    have hMg := ((mem_murUpperPrimeBank hM).mp hold).1
    have hnew := ((mem_retainedUpperPrimeBank hM).mp hg).1
    have hsum := Nat.sub_add_cancel hMg.le
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g, hold, rfl⟩, by linarith⟩
  · intro hr
    obtain ⟨hrOld, hdr⟩ := Finset.mem_filter.mp hr
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hrOld
    obtain ⟨hMg, hhi, hp⟩ := (mem_murUpperPrimeBank hM).mp hg
    have hsum := Nat.sub_add_cancel hMg.le
    exact Finset.mem_image.mpr
      ⟨g, (mem_retainedUpperPrimeBank hM).mpr ⟨by linarith, hhi, hp⟩, rfl⟩

/-- A retained physical donor has radius rho-d, with an exact inverse and new-bank membership. -/
theorem retained_radius_transport {A M d g : ℕ} (hM : 3 ≤ M)
    (hg : g ∈ retainedUpperPrimeBank A M d hM) :
    d < g - M ∧ g - (M + d) = (g - M) - d ∧
      g - (M + d) + d = g - M ∧
      g - (M + d) ∈ nativeCayleyUpperRadii A (M + d) (by linarith) := by
  have hlo := ((mem_retainedUpperPrimeBank hM).mp hg).1
  have hMg : M ≤ g := by linarith
  have hsum := Nat.sub_add_cancel hMg
  have hdr : d < g - M := by linarith
  have ht : g - (M + d) = (g - M) - d := (Nat.sub_sub g M d).symm
  refine ⟨hdr, ht, ?_, Finset.mem_image.mpr ⟨g, (Finset.mem_inter.mp hg).2, rfl⟩⟩
  rw [ht]
  exact Nat.sub_add_cancel hdr.le

/-- The translated radius still uniquely identifies a retained physical donor. -/
theorem retained_radius_transport_injective (A M d : ℕ) (hM : 3 ≤ M) :
    Set.InjOn (fun g : ℕ => g - (M + d)) (retainedUpperPrimeBank A M d hM) := by
  intro g hg k hk heq
  have hgM := ((mem_retainedUpperPrimeBank hM).mp hg).1.le
  have hkM := ((mem_retainedUpperPrimeBank hM).mp hk).1.le
  have h := congrArg (fun n => n + (M + d)) heq
  simpa only [Nat.sub_add_cancel hgM, Nat.sub_add_cancel hkM] using h

/-- Radius subtraction commutes exactly with the retained physical-donor image. -/
theorem retained_translated_radius_image (A M d : ℕ) (hM : 3 ≤ M) :
    (((retainedUpperPrimeBank A M d hM).image (fun g => g - M)).image
      (fun r => r - d)) =
        (retainedUpperPrimeBank A M d hM).image (fun g => g - (M + d)) := by
  rw [Finset.image_image]
  congr 1
  funext g
  exact Nat.sub_sub g M d

/-- The translated radius bank has exactly the retained physical-donor count. -/
theorem card_retained_translated_radii (A M d : ℕ) (hM : 3 ≤ M) :
    (((nativeCayleyUpperRadii A M hM).filter (fun r => d < r)).image
      (fun r => r - d)).card = (retainedUpperPrimeBank A M d hM).card := by
  rw [← retainedUpperPrimeBank_radius_image A M d hM,
    retained_translated_radius_image A M d hM]
  exact Finset.card_image_of_injOn (retained_radius_transport_injective A M d hM)

/-- Keeping g fixed advances the actual reflected lower endpoint by exactly 2d. -/
theorem retained_lower_endpoint_transport {A M d g : ℕ} (hM : 3 ≤ M)
    (hg : g ∈ retainedUpperPrimeBank A M d hM) :
    2 * (M + d) - g = (2 * M - g) + 2 * d := by
  have hgOld : g ≤ 2 * M :=
    (((mem_retainedUpperPrimeBank hM).mp hg).2.1).trans (Nat.sub_le _ _)
  have hgNew : g ≤ 2 * (M + d) := hgOld.trans (by linarith)
  have hold := Nat.sub_add_cancel hgOld
  have hnew := Nat.sub_add_cancel hgNew
  linarith

private theorem add_div_mod_carry (a b q : ℕ) (hq : 0 < q) :
    (a + b) / q = a / q + (a % q + b) / q ∧
      (a + b) % q = (a % q + b) % q := by
  constructor
  · calc
      (a + b) / q = ((a % q + b) + q * (a / q)) / q := by
        congr 1
        have h := Nat.mod_add_div a q
        linarith
      _ = (a % q + b) / q + a / q := Nat.add_mul_div_left _ _ hq
      _ = a / q + (a % q + b) / q := Nat.add_comm _ _
  · calc
      (a + b) % q = (a % q + b % q) % q := Nat.add_mod a b q
      _ = (a % q + b) % q := by
        simpa only [Nat.mod_mod] using (Nat.add_mod (a % q) b q).symm

/-- Full quotient and remainder carry at every positive modulus, including prime powers. -/
theorem retained_lower_div_mod_carry {A M d g : ℕ} (hM : 3 ≤ M)
    (hg : g ∈ retainedUpperPrimeBank A M d hM) (q : ℕ) (hq : 0 < q) :
    (2 * (M + d) - g) / q =
        (2 * M - g) / q + ((2 * M - g) % q + 2 * d) / q ∧
      (2 * (M + d) - g) % q = ((2 * M - g) % q + 2 * d) % q := by
  rw [retained_lower_endpoint_transport hM hg]
  exact add_div_mod_carry (2 * M - g) (2 * d) q hq

/-- The complete proper-source signature keeps both the onset and translated phase. -/
theorem retained_lower_proper_strike_iff {A M d g : ℕ} (hM : 3 ≤ M)
    (hg : g ∈ retainedUpperPrimeBank A M d hM) (q : ℕ) (hq : 0 < q) :
    (q * q ≤ 2 * (M + d) - g ∧ q ∣ 2 * (M + d) - g) ↔
      q * q ≤ (2 * M - g) + 2 * d ∧ ((2 * M - g) % q + 2 * d) % q = 0 := by
  rw [Nat.dvd_iff_mod_eq_zero, (retained_lower_div_mod_carry hM hg q hq).2,
    retained_lower_endpoint_transport hM hg]

/-- Old lower primality is not assumed: the next native winner requires primality
of the actual shifted lower endpoint. -/
theorem retained_new_winner_iff_shifted_lower_prime {A M d g : ℕ}
    (hA : 0 < A) (hM : 3 ≤ M) (hg : g ∈ retainedUpperPrimeBank A M d hM) :
    (2 * M - g) + 2 * d ∈ frameWinners A (2 * (M + d)) ↔
      ((2 * M - g) + 2 * d).Prime := by
  have hMd : 3 ≤ M + d := by linarith
  obtain ⟨hlo, hhi, hp⟩ := (mem_murUpperPrimeBank hMd).mp (Finset.mem_inter.mp hg).2
  have hgE : g ≤ 2 * (M + d) := hhi.trans (Nat.sub_le _ _)
  have hsum := Nat.sub_add_cancel hgE
  have hsub3 := Nat.sub_add_cancel (show 3 ≤ 2 * (M + d) by linarith)
  have hlow : 2 ≤ 2 * (M + d) - g := by linarith
  have hhalf : 2 * (M + d) - g ≤ 2 * (M + d) / 2 := by
    rw [Nat.mul_div_cancel_left (M + d) (by norm_num : 0 < 2)]
    linarith
  rw [← retained_lower_endpoint_transport hM hg, mem_frameWinners hA,
    Nat.sub_sub_self hgE]
  simp only [hlow, hhalf, hp, true_and, and_true]

end FiveUP.MUR.ReciprocalCofactor
