module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

set_option autoImplicit false

@[expose] public section

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation

/-- Exact prime interval with an open lower endpoint. -/
def purePrimeWindow (L U : ℕ) : Finset ℕ := Nat.primesLE U \ Nat.primesLE L

theorem mem_purePrimeWindow {L U g : ℕ} :
    g ∈ purePrimeWindow L U ↔ L < g ∧ g ≤ U ∧ g.Prime := by
  simp only [purePrimeWindow, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hU, hp⟩, hn⟩
    exact ⟨lt_of_not_ge (fun hL => hn ⟨hL, hp⟩), hU, hp⟩
  · rintro ⟨hL, hU, hp⟩
    exact ⟨⟨hU, hp⟩, fun h => hL.not_ge h.1⟩

theorem card_purePrimeWindow (L U : ℕ) :
    (purePrimeWindow L U).card = Nat.primeCounting U - Nat.primeCounting L := by
  by_cases h : L ≤ U
  · have hs : Nat.primesLE L ⊆ Nat.primesLE U := by
      intro g hg
      obtain ⟨hgL, hp⟩ := Nat.mem_primesLE.mp hg
      exact Nat.mem_primesLE.mpr ⟨hgL.trans h, hp⟩
    rw [purePrimeWindow, Finset.card_sdiff_of_subset hs,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  · have hUL : U ≤ L := (lt_of_not_ge h).le
    have hs : Nat.primesLE U ⊆ Nat.primesLE L := by
      intro g hg
      obtain ⟨hgU, hp⟩ := Nat.mem_primesLE.mp hg
      exact Nat.mem_primesLE.mpr ⟨hgU.trans hUL, hp⟩
    rw [purePrimeWindow, Finset.sdiff_eq_empty_iff_subset.mpr hs, Finset.card_empty,
      Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting hUL)]

/-- The frame parameter does not alter the underlying prime addresses. -/
def murUpperPrimeBank (_A M : ℕ) (_hM : 3 ≤ M) : Finset ℕ :=
  purePrimeWindow M (2 * M - 3)

theorem mem_murUpperPrimeBank {A M g : ℕ} (hM : 3 ≤ M) :
    g ∈ murUpperPrimeBank A M hM ↔ M < g ∧ g ≤ 2 * M - 3 ∧ g.Prime :=
  mem_purePrimeWindow

private def nativeRasterPrimeBank (_A L U : ℕ) (_hL : 2 ≤ L) : Finset ℕ :=
  purePrimeWindow (L - 1) U

private theorem mem_nativeRasterPrimeBank {A L U g : ℕ} {hL : 2 ≤ L} :
    g ∈ nativeRasterPrimeBank A L U hL ↔ L ≤ g ∧ g ≤ U ∧ g.Prime := by
  rw [nativeRasterPrimeBank, mem_purePrimeWindow]
  have hs := Nat.sub_add_cancel (show 1 ≤ L by linarith)
  constructor
  · rintro ⟨h, hU, hp⟩
    exact ⟨by linarith, hU, hp⟩
  · rintro ⟨h, hU, hp⟩
    exact ⟨by linarith, hU, hp⟩

private theorem card_nativeRasterPrimeBank (A L U : ℕ) (hL : 2 ≤ L) :
    (nativeRasterPrimeBank A L U hL).card =
      Nat.primeCounting U - Nat.primeCounting (L - 1) := card_purePrimeWindow _ _

/-- Natural radii retain the physical upper prime addresses. -/
def nativeCayleyUpperRadii (A M : ℕ) (hM : 3 ≤ M) : Finset ℕ :=
  (murUpperPrimeBank A M hM).image (fun g => g - M)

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



/-- Rational squared-chord expression on the physical chart. -/
def cayleyChordEnergyQ (M r s : ℚ) : ℚ :=
  4 * M ^ 2 * (s - r) ^ 2 / ((M ^ 2 + r ^ 2) * (M ^ 2 + s ^ 2))

/-- The rational insertion identity needs no ordering assumption. -/
theorem cayleyChordEnergyQ_insertion_drop {M : ℚ} (hM : 0 < M) (x y z : ℚ) :
    cayleyChordEnergyQ M x z - cayleyChordEnergyQ M x y - cayleyChordEnergyQ M y z =
      8 * M ^ 2 * (y - x) * (z - y) * (M ^ 2 + x * z) /
        ((M ^ 2 + x ^ 2) * (M ^ 2 + y ^ 2) * (M ^ 2 + z ^ 2)) := by
  have hx : M ^ 2 + x ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hy : M ^ 2 + y ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hz : M ^ 2 + z ^ 2 ≠ 0 := ne_of_gt (by positivity)
  dsimp [cayleyChordEnergyQ]
  field_simp [hx, hy, hz]
  ring


/-- Nonnegative ordered radii have nonnegative insertion drop. -/
theorem cayleyChordEnergyQ_insertion_nonneg {M x y z : ℚ} (hM : 0 < M)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    0 ≤ cayleyChordEnergyQ M x z - cayleyChordEnergyQ M x y -
      cayleyChordEnergyQ M y z := by
  rw [cayleyChordEnergyQ_insertion_drop hM]
  have hz : 0 ≤ z := hx.trans (hxy.trans hyz)
  have hleft : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hright : 0 ≤ z - y := sub_nonneg.mpr hyz
  positivity

private theorem cayleyChordEnergyQ_natural_insertion_nonneg {M : ℚ}
    (hM : 0 < M) {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    0 ≤ cayleyChordEnergyQ M x z - cayleyChordEnergyQ M x y -
      cayleyChordEnergyQ M y z :=
  cayleyChordEnergyQ_insertion_nonneg hM (by positivity)
    (by exact_mod_cast hxy) (by exact_mod_cast hyz)

/-- Adjacent squared-chord energy with two explicit, uncounted boundary sentinels. -/
def cayleyPathEnergyQ (M : ℚ) : ℕ → ℕ → List ℕ → ℚ
  | lo, hi, [] => cayleyChordEnergyQ M lo hi
  | lo, hi, r :: rs => cayleyChordEnergyQ M lo r + cayleyPathEnergyQ M r hi rs

/-- Sorted physical-bank energy; the boundary sentinels do not enter the bank. -/
def cayleyBankEnergyQ (M : ℚ) (lo hi : ℕ) (T : Finset ℕ) : ℚ :=
  cayleyPathEnergyQ M lo hi (T.sort (· ≤ ·))

private theorem cayleyPathEnergyQ_cons_le {M : ℚ} {lo hi r : ℕ} (hM : 0 < M)
    (hlo : lo ≤ r) (hhi : r ≤ hi) (rs : List ℕ) (hrs : ∀ s ∈ rs, r ≤ s) :
    cayleyPathEnergyQ M lo hi (r :: rs) ≤ cayleyPathEnergyQ M lo hi rs := by
  cases rs with
  | nil =>
      dsimp [cayleyPathEnergyQ]
      have hdrop := cayleyChordEnergyQ_natural_insertion_nonneg hM hlo hhi
      linarith
  | cons s ss =>
      dsimp [cayleyPathEnergyQ]
      have hdrop := cayleyChordEnergyQ_natural_insertion_nonneg hM hlo (hrs s (by simp))
      linarith

/-- Ordered refinement cannot increase the total squared-chord energy. -/
theorem cayleyPathEnergyQ_antitone_sublist {M : ℚ} {lo hi : ℕ} (hM : 0 < M)
    {coarse fine : List ℕ} (hsub : coarse.Sublist fine)
    (hord : fine.Pairwise (· ≤ ·)) (hbound : ∀ r ∈ fine, lo ≤ r ∧ r ≤ hi) :
    cayleyPathEnergyQ M lo hi fine ≤ cayleyPathEnergyQ M lo hi coarse := by
  induction hsub generalizing lo with
  | slnil => exact le_rfl
  | @cons coarse fine r hsub ih =>
      have hp := List.pairwise_cons.mp hord
      have hr := hbound r (by simp)
      have hb : ∀ s ∈ fine, lo ≤ s ∧ s ≤ hi := fun s hs => hbound s (by simp [hs])
      exact (cayleyPathEnergyQ_cons_le hM hr.1 hr.2 fine hp.1).trans (ih hp.2 hb)
  | @cons_cons coarse fine r hsub ih =>
      have hp := List.pairwise_cons.mp hord
      have hb : ∀ s ∈ fine, r ≤ s ∧ s ≤ hi :=
        fun s hs => ⟨hp.1 s hs, (hbound s (by simp [hs])).2⟩
      simpa only [cayleyPathEnergyQ] using
        add_le_add (le_refl (cayleyChordEnergyQ M lo r)) (ih hp.2 hb)

/-- Finite physical-bank inclusion gives the correctly oriented energy inequality. -/
theorem cayleyBankEnergyQ_antitone {M : ℚ} {lo hi : ℕ} (hM : 0 < M)
    {A B : Finset ℕ} (hAB : A ⊆ B) (hB : ∀ r ∈ B, lo ≤ r ∧ r ≤ hi) :
    cayleyBankEnergyQ M lo hi B ≤ cayleyBankEnergyQ M lo hi A := by
  have hs : A.sort (· ≤ ·) ⊆ B.sort (· ≤ ·) := by
    intro r hr
    exact (Finset.mem_sort _).mpr (hAB ((Finset.mem_sort _).mp hr))
  have hsub := List.sublist_of_subperm_of_pairwise
    (List.subperm_of_subset (A.sort_nodup (· ≤ ·)) hs)
    (A.pairwise_sort (· ≤ ·)) (B.pairwise_sort (· ≤ ·))
  exact cayleyPathEnergyQ_antitone_sublist hM hsub (B.pairwise_sort (· ≤ ·))
    (fun r hr => hB r ((Finset.mem_sort _).mp hr))


/-- A strict energy deficit on the same clipped carrier yields a missing address. -/
theorem cayleyBankEnergyQ_deficit_witness {M : ℚ} (hM : 0 < M)
    {lo hi : ℕ} (A C : Finset ℕ)
    (hC : ∀ r ∈ C, lo ≤ r ∧ r ≤ hi)
    (hgap : cayleyBankEnergyQ M lo hi A < cayleyBankEnergyQ M lo hi C) :
    ∃ r ∈ A, r ∉ C := by
  have hn : ¬ A ⊆ C := by
    intro hs
    exact (not_lt_of_ge (cayleyBankEnergyQ_antitone hM hs hC)) hgap
  exact Finset.not_subset.mp hn

/-- Squared-gap coalescence at one deleted natural address. -/
def discreteCoalescenceIncrement (x y z : ℕ) : ℕ := 2 * (y - x) * (z - y)

theorem squared_gap_deletion_increment {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - x) ^ 2 = (y - x) ^ 2 + (z - y) ^ 2 + discreteCoalescenceIncrement x y z := by
  have hx := Nat.sub_add_cancel hxy
  have hy := Nat.sub_add_cancel hyz
  have hz := Nat.sub_add_cancel (hxy.trans hyz)
  unfold discreteCoalescenceIncrement
  nlinarith

/-- Exact rational weight converting the squared-gap increment to the chord jump. -/
def chordCoalescenceWeightQ (M x y z : ℚ) : ℚ :=
  4 * M ^ 2 * (M ^ 2 + x * z) /
    ((M ^ 2 + x ^ 2) * (M ^ 2 + y ^ 2) * (M ^ 2 + z ^ 2))

theorem chord_deletion_eq_weighted_coalescence {M : ℚ} (hM : 0 < M)
    {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) :
    cayleyChordEnergyQ M x z - cayleyChordEnergyQ M x y - cayleyChordEnergyQ M y z =
      chordCoalescenceWeightQ M x y z * (discreteCoalescenceIncrement x y z : ℚ) := by
  rw [cayleyChordEnergyQ_insertion_drop hM]
  simp only [discreteCoalescenceIncrement, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub hxy, Nat.cast_sub hyz, chordCoalescenceWeightQ]
  ring


/-- One fixed lower address sees the upper endpoint advance by two. -/
theorem reflected_step_two_coprime {E a : ℕ} (ha : a ≤ E)
    (hodd : Odd (E - a)) :
    E + 2 - a = (E - a) + 2 ∧ Nat.gcd (E - a) (E + 2 - a) = 1 := by
  have hs := Nat.sub_add_cancel ha
  have ha2 : a ≤ E + 2 := by linarith
  have ht := Nat.sub_add_cancel ha2
  have heq : E + 2 - a = (E - a) + 2 := by linarith
  refine ⟨heq, ?_⟩
  rw [heq, Nat.add_comm (E - a) 2, Nat.gcd_add_self_right]
  exact (Nat.coprime_two_right.mpr hodd)

/-- The same proper source cannot divide both reflected endpoints. -/
theorem no_same_source_persistence {E a p : ℕ} (ha : a ≤ E)
    (hodd : Odd (E - a)) (hp : 1 < p) :
    ¬ (p ∣ E - a ∧ p ∣ E + 2 - a) := by
  rintro ⟨h0, h1⟩
  have hg := Nat.dvd_gcd h0 h1
  rw [(reflected_step_two_coprime ha hodd).2] at hg
  exact (ne_of_gt hp) (Nat.dvd_one.mp hg)

/-- Even targets and odd lower addresses supply the exact parity guard. -/
theorem odd_carrier_reflected_step_two {E a : ℕ} (ha : a ≤ E)
    (he : Even E) (ho : Odd a) :
    Nat.gcd (E - a) (E + 2 - a) = 1 :=
  (reflected_step_two_coprime ha (Nat.Even.sub_odd ha he ho)).2

/-- The midpoint core keeps exact integer endpoints. -/
def repeatingMiddleCore (H : ℕ) : Finset ℕ := Finset.Icc (H / 4) (3 * H / 4)

/-- Exact overlap of the two monotone middle cores. -/
theorem repeatingMiddleCore_inter (H D : ℕ) :
    repeatingMiddleCore H ∩ repeatingMiddleCore (H + D) =
      Finset.Icc ((H + D) / 4) (3 * H / 4) := by
  have hL : H / 4 ≤ (H + D) / 4 := Nat.div_le_div_right (by linarith)
  have hU : 3 * H / 4 ≤ 3 * (H + D) / 4 := Nat.div_le_div_right (by nlinarith)
  ext a
  simp only [repeatingMiddleCore, Finset.mem_inter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hhi⟩, hlo, _⟩
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨⟨hL.trans hlo, hhi⟩, hlo, hhi.trans hU⟩

/-- Divisible endpoints give the exact midpoint core width and overlap. -/
theorem repeatingMiddleCore_overlap_and_growth {H D : ℕ}
    (hH : 4 ∣ H) (hD : 4 ∣ D) (hsmall : D ≤ 2 * H) :
    (H + D) / 4 ≤ 3 * H / 4 ∧
    3 * H / 4 - (H + D) / 4 = H / 2 - D / 4 ∧
    3 * (H + D) / 4 - (H + D) / 4 = (3 * H / 4 - H / 4) + D / 2 := by
  obtain ⟨h, rfl⟩ := hH
  obtain ⟨d, rfl⟩ := hD
  have hsum : 4 * h + 4 * d = 4 * (h + d) := by ring
  have hmul : ∀ n : ℕ, 3 * (4 * n) = 4 * (3 * n) := by intro n; ring
  have hhalf : ∀ n : ℕ, 4 * n = 2 * (2 * n) := by intro n; ring
  simp only [hsum, hmul, Nat.mul_div_right _ (by norm_num : 0 < 4)]
  rw [hhalf h, hhalf d]
  simp only [Nat.mul_div_right _ (by norm_num : 0 < 2)]
  have hd : d ≤ 2 * h := by nlinarith
  have hsub1 := Nat.sub_add_cancel hd
  have hsub2 := Nat.sub_add_cancel (show h + d ≤ 3 * h by linarith)
  have hsub3 := Nat.sub_add_cancel (show h ≤ 3 * h by linarith)
  have hsub4 := Nat.sub_add_cancel (show h + d ≤ 3 * (h + d) by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The pinned upper arm replays exactly after a reset. -/
def pureRatchetPinnedUpper (H j : ℕ) : ℕ := H - 1 - 2 * j

theorem pureRatchet_reset_replay (H k j : ℕ) :
    pureRatchetPinnedUpper (H + 2 * k) (k + j) = pureRatchetPinnedUpper H j := by
  unfold pureRatchetPinnedUpper
  rw [Nat.sub_sub, Nat.sub_sub]
  have heq : 1 + 2 * (k + j) = (1 + 2 * j) + 2 * k := by ring
  rw [heq, Nat.add_sub_add_right]

/-- The repeating middle preserves the common physical upper overlap. -/
theorem pureExtremis_repeating_middle {H W D E a : ℕ}
    (hW : W ≤ H) (hE0 : H + 2 ≤ E) (hE1 : E ≤ H + D)
    (ha0 : D ≤ a) (ha1 : a + D < W) :
    H - W + D < E - a ∧ E - a ≤ H := by
  have hHW := Nat.sub_add_cancel hW
  have haE : a ≤ E := by linarith
  have hEa := Nat.sub_add_cancel haE
  constructor <;> linarith

/-- Every odd middle-core address has the same-source nonpersistence property. -/
theorem repeatingMiddleCore_zero_persistence {H a p : ℕ}
    (ha : a ∈ repeatingMiddleCore H) (he : Even H) (ho : Odd a) (hp : 1 < p) :
    ¬ (p ∣ H - a ∧ p ∣ H + 2 - a) := by
  have hhi := (Finset.mem_Icc.mp ha).2
  have hbound : 3 * H / 4 ≤ H := by
    apply (Nat.div_le_iff_le_mul_add_pred (by norm_num : 0 < 4)).mpr
    nlinarith
  have haH := hhi.trans hbound
  exact no_same_source_persistence haH (Nat.Even.sub_odd haH he ho) hp

/-- Actual lower prime addresses of the one-arm comparison. -/
def pureLowerPrimeCarrier (E : ℕ) : Finset ℕ := (Finset.Icc 3 (E / 2)).filter Nat.Prime

/-- Every actual lower prime in an even frame satisfies the source separation law. -/
theorem pureLowerPrimeCarrier_zero_persistence {E a p : ℕ}
    (ha : a ∈ pureLowerPrimeCarrier E) (he : Even E) (hp : 1 < p) :
    ¬ (p ∣ E - a ∧ p ∣ E + 2 - a) := by
  obtain ⟨hi, haP⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha3, haHalf⟩ := Finset.mem_Icc.mp hi
  have haE : a ≤ E := haHalf.trans (Nat.div_le_self E 2)
  have ho : Odd a := haP.odd_of_ne_two (by linarith)
  exact no_same_source_persistence haE (Nat.Even.sub_odd haE he ho) hp

def purePAWinners (E : ℕ) : Finset ℕ :=
  (pureLowerPrimeCarrier E).filter (fun a => (E - a).Prime)

def pureReleased (E E' : ℕ) : Finset ℕ :=
  (pureLowerPrimeCarrier E ∩ pureLowerPrimeCarrier E').filter
    (fun a => ¬ (E - a).Prime ∧ (E' - a).Prime)

def pureBlocked (E E' : ℕ) : Finset ℕ :=
  (pureLowerPrimeCarrier E ∩ pureLowerPrimeCarrier E').filter
    (fun a => (E - a).Prime ∧ ¬ (E' - a).Prime)

def pureEntrantWinners (E E' : ℕ) : Finset ℕ :=
  (pureLowerPrimeCarrier E' \ pureLowerPrimeCarrier E).filter (fun a => (E' - a).Prime)

def pureExitWinners (E E' : ℕ) : Finset ℕ :=
  (pureLowerPrimeCarrier E \ pureLowerPrimeCarrier E').filter (fun a => (E - a).Prime)

private theorem winner_loss_partition (E E' : ℕ) :
    purePAWinners E \ purePAWinners E' = pureBlocked E E' ∪ pureExitWinners E E' ∧
    Disjoint (pureBlocked E E') (pureExitWinners E E') := by
  constructor
  · ext a
    simp only [purePAWinners, pureBlocked, pureExitWinners, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_inter, Finset.mem_union]
    tauto
  · apply Finset.disjoint_left.mpr
    intro a hb he
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp hb).1).2

private theorem winner_gain_partition (E E' : ℕ) :
    purePAWinners E' \ purePAWinners E = pureReleased E E' ∪ pureEntrantWinners E E' ∧
    Disjoint (pureReleased E E') (pureEntrantWinners E E') := by
  constructor
  · ext a
    simp only [purePAWinners, pureReleased, pureEntrantWinners, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_inter, Finset.mem_union]
    tauto
  · apply Finset.disjoint_left.mpr
    intro a hr he
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp hr).1).1

/-- Pure prime-pair accounting keeps every birth, exit, release and block. -/
theorem purePA_winner_turnover (E E' : ℕ) :
    (purePAWinners E').card + (pureBlocked E E').card + (pureExitWinners E E').card =
      (purePAWinners E).card + (pureReleased E E').card + (pureEntrantWinners E E').card := by
  obtain ⟨hl, hld⟩ := winner_loss_partition E E'
  obtain ⟨hg, hgd⟩ := winner_gain_partition E E'
  have h0 := Finset.card_sdiff_add_card_inter (purePAWinners E) (purePAWinners E')
  have h1 := Finset.card_sdiff_add_card_inter (purePAWinners E') (purePAWinners E)
  rw [hl, Finset.card_union_of_disjoint hld] at h0
  rw [hg, Finset.card_union_of_disjoint hgd, Finset.inter_comm (purePAWinners E')] at h1
  linarith

/-- The signed two-step winner delta is the exact released-minus-blocked balance. -/
theorem purePA_step_two_delta (E : ℕ) :
    ((purePAWinners (E + 2)).card : ℤ) - (purePAWinners E).card =
      ((pureReleased E (E + 2)).card : ℤ) - (pureBlocked E (E + 2)).card +
      (((pureEntrantWinners E (E + 2)).card : ℤ) - (pureExitWinners E (E + 2)).card) := by
  have h := purePA_winner_turnover E (E + 2)
  have hz : ((purePAWinners (E + 2)).card : ℤ) + (pureBlocked E (E + 2)).card +
      (pureExitWinners E (E + 2)).card =
      (purePAWinners E).card + (pureReleased E (E + 2)).card +
      (pureEntrantWinners E (E + 2)).card := by exact_mod_cast h
  linarith


/-- Remove the first matching natural address. -/
def pureRemoveSortedNat (y : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = y then xs else x :: pureRemoveSortedNat y xs

/-- Exact adjacent-gap increment, with the endpoint convention retained. -/
def pureDeleteEnergyGainNat (y : ℕ) : List ℕ → ℕ
  | u :: x :: v :: rest =>
    if x = y then 2 * (x - u) * (v - x) else pureDeleteEnergyGainNat y (x :: v :: rest)
  | _ => 0

private theorem pureRemoveSortedNat_context (x y z : ℕ) (pre suffix : List ℕ)
    (hpre : y ∉ pre) (hxy : x ≠ y) :
    pureRemoveSortedNat y (pre ++ x :: y :: z :: suffix) = pre ++ x :: z :: suffix := by
  induction pre with
  | nil => simp [pureRemoveSortedNat, hxy]
  | cons a rest ih =>
      have ha : a ≠ y := fun h => hpre (by simp [h])
      have hr : y ∉ rest := fun h => hpre (by simp [h])
      simpa only [List.cons_append, pureRemoveSortedNat, ha, ↓reduceIte] using
        congrArg (List.cons a) (ih hr)

private theorem pureDeleteEnergyGainNat_context (x y z : ℕ) (pre suffix : List ℕ)
    (hpre : y ∉ pre) (hxy : x ≠ y) :
    pureDeleteEnergyGainNat y (pre ++ x :: y :: z :: suffix) =
      discreteCoalescenceIncrement x y z := by
  induction pre with
  | nil => simp [pureDeleteEnergyGainNat, discreteCoalescenceIncrement]
  | cons a rest ih =>
      have hr : y ∉ rest := fun h => hpre (by simp [h])
      cases rest with
      | nil => simp [pureDeleteEnergyGainNat, hxy, discreteCoalescenceIncrement]
      | cons b tail =>
          have hb : b ≠ y := fun h => hr (by simp [h])
          cases tail with
          | nil =>
              simpa only [List.cons_append, List.nil_append, pureDeleteEnergyGainNat, hb, ↓reduceIte] using ih hr
          | cons c rest =>
              simpa only [List.cons_append, pureDeleteEnergyGainNat, hb, ↓reduceIte] using ih hr

/-- Prefix and suffix contributions cancel for one live interior deletion. -/
theorem cayleyPathEnergyQ_local_deletion {M : ℚ} (hM : 0 < M)
    {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (pre suffix : List ℕ) (lo hi : ℕ) :
    cayleyPathEnergyQ M lo hi (pre ++ x :: z :: suffix) -
      cayleyPathEnergyQ M lo hi (pre ++ x :: y :: z :: suffix) =
        chordCoalescenceWeightQ M x y z * (discreteCoalescenceIncrement x y z : ℚ) := by
  induction pre generalizing lo with
  | nil =>
      simp only [List.nil_append, cayleyPathEnergyQ]
      have h := chord_deletion_eq_weighted_coalescence hM hxy hyz
      linarith
  | cons a rest ih =>
      simp only [List.cons_append, cayleyPathEnergyQ]
      have h := ih a
      linarith

/-- The actual first-deletion algorithm has precisely the weighted coalescence jump. -/
theorem cayleyPathEnergyQ_remove_eq_coalescence {M : ℚ} (hM : 0 < M)
    {x y z : ℕ} (hxy : x < y) (hyz : y ≤ z)
    (pre suffix : List ℕ) (lo hi : ℕ) (hpre : y ∉ pre) :
    let bank := pre ++ x :: y :: z :: suffix
    cayleyPathEnergyQ M lo hi (pureRemoveSortedNat y bank) -
      cayleyPathEnergyQ M lo hi bank =
        chordCoalescenceWeightQ M x y z * (pureDeleteEnergyGainNat y bank : ℚ) := by
  dsimp only
  rw [pureRemoveSortedNat_context x y z pre suffix hpre (ne_of_lt hxy),
    pureDeleteEnergyGainNat_context x y z pre suffix hpre (ne_of_lt hxy)]
  exact cayleyPathEnergyQ_local_deletion hM hxy.le hyz pre suffix lo hi

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation
