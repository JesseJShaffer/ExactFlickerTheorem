module

public import TwinPrimes.Research.TwinGrowthAndResonanceLocks.UnconditionalMergeSuperadditivityGrowth
public import TwinPrimes.Research.OneStepCRT.OldMeanFourChannelIdentity
public import TwinPrimes.Research.WakeBitmap.TwinWakePhiBetaCapstone
public import TwinPrimes.Research.OneStepCRT.Lifted163ChannelMultiplicity
public import TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
public import Topologies.CoordinateGridTopology
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.TwinGrowthAndResonanceLocks

@[expose] public section
open Finset TwinWakeAndBitmapRuns TwinOneStepFourChannelCRT
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
open Topologies.CoordinateGridTopology PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

variable {W p a b c i j T : ℕ} {S : Finset ℕ}

theorem board_bounds (hw : 0 < W) (hs : S ⊆ Ioc 0 W) (ha : a ∈ oldBoard W p S) :
    a ∈ Ioc 0 (p*W) := by
  obtain ⟨⟨k,u⟩,hm,rfl⟩ := mem_image.mp ha
  obtain ⟨hk,hu⟩ := mem_product.mp hm
  have ht := mem_range.mp hu
  obtain ⟨h1,_,_,_⟩ := lift_grid hw (hs hk) ht
  have he := ofGridCoord_toGridCoord hw (k+W*u-1)
  change (toGridCoord W hw (k+W*u-1)).t_wave = u at h1
  have hd : (k+W*u-1)/W = u := h1
  have hh := (lifted_quotient_remainder_identity (k+W*u-1) W p hw
    (Nat.zero_lt_of_lt ht)).2
  rw [Nat.mod_eq_of_lt (hd.trans_lt ht),add_comm] at hh
  change (ofGridCoord (toGridCoord W hw (k+W*u-1))) < p*W at hh
  rw [he] at hh
  change k+W*u ∈ Ioc 0 (p*W)
  rw [mem_Ioc]
  constructor <;> linarith [(mem_Ioc.mp (hs hk)).1, Nat.sub_add_cancel
    (show 1 ≤ k+W*u from (mem_Ioc.mp (hs hk)).1.trans_le (Nat.le_add_right k _))]

theorem round_phase (ha : a ∈ Ioc 0 T) (hb : b ∈ Ioc 0 T) (hd : p ∣ T) :
    0 < roundStep T a b ∧ a + roundStep T a b ≡ b [MOD p] := by
  obtain ⟨ha1,ha2⟩ := mem_Ioc.mp ha
  obtain ⟨hb1,_⟩ := mem_Ioc.mp hb
  unfold roundStep
  split
  · rename_i h
    rw [Nat.add_sub_of_le h.le]
    exact ⟨Nat.sub_pos_of_lt h, Nat.ModEq.refl _⟩
  rw [← add_assoc,Nat.add_sub_of_le ha2]
  exact ⟨by linarith, by simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right b⟩

theorem deleted_span (hp : p.Prime) (h5 : 5 ≤ p)
    (ha : a ∈ oldBoard W p S \ liftedCenters W p S)
    (hb : b ∈ oldBoard W p S \ liftedCenters W p S)
    {d : ℕ} (hd : 0 < d) (he : a+d ≡ b [MOD p]) :
    resonant p d ∧ twinArcA p ≤ d := by
  have strike (v : ℕ) (hv : v ∈ oldBoard W p S \ liftedCenters W p S) :
      v%p ∈ twinStrikeSet p := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
    exact by_contra fun h => hn (kept_iff.mpr ⟨hm,h⟩)
  have h0 := strike a ha
  have h1 : (a+d)%p ∈ twinStrikeSet p := by
    rw [show (a+d)%p=b%p from he]
    exact strike b hb
  obtain ⟨⟨k,u⟩,hk,hk'⟩ := mem_image.mp (mem_sdiff.mp ha).1
  change k+W*u=a at hk'
  have hu := (mem_product.mp hk).2
  have hr := strike_overlap hp h5 d (W:=W) (k:=k) (j:=u)
    (mem_filter.mpr ⟨hu,by rw [hk']; exact h0⟩)
    (mem_filter.mpr ⟨hu,by rw [add_right_comm,hk']; exact h1⟩)
  obtain ⟨_,_,_,hab,hb',_⟩ := twin_arc_spans_exact_laws hp h5
  refine ⟨hr,?_⟩
  rcases hr with h|h|h
  · exact (hab.trans hb').le.trans (Nat.le_of_dvd hd (Nat.dvd_of_mod_eq_zero h))
  · exact h ▸ Nat.mod_le d p
  · exact hab.le.trans (h ▸ Nat.mod_le d p)

theorem ch2_bilateral_resonant_inner_sum_ge_twinArcA
    (hp : p.Prime) (h5 : 5 ≤ p) (hw : 0 < W) (hs : S ⊆ Ioc 0 W)
    (hc : c ∈ liftedCenters W p S) (ch : liftChannel W p S c = 2)
    (hl : closest (oldBoard W p S) (fun i => roundStep (p*W) i c) a)
    (hr : closest (oldBoard W p S) (roundStep (p*W) c) b) :
    let x := roundStep (p*W) a c
    let y := roundStep (p*W) c b
    resonant p (x+y) ∧ twinArcA p ≤ x+y := by
  have sub : liftedCenters W p S ⊆ oldBoard W p S := fun _ h => (kept_iff.mp h).1
  let L := skipped (p*W) (oldBoard W p S) (liftedCenters W p S) c true
  let R := skipped (p*W) (oldBoard W p S) (liftedCenters W p S) c false
  change mergeClass L R = 2 at ch
  have both : 0 < L ∧ 0 < R := by
    rcases merge_class_exact L R with h|h|h|h
    · norm_num [h.1] at ch
    · norm_num [h.1] at ch
    · exact h.2
    · norm_num [h.1] at ch
  have ha : a ∉ liftedCenters W p S := fun h => both.1.ne' ((skipped_zero sub hl).2 h)
  have hb : b ∉ liftedCenters W p S := fun h => both.2.ne' ((skipped_zero sub hr).2 h)
  have hC := board_bounds hw hs (sub hc)
  obtain ⟨hx,ex⟩ := round_phase (board_bounds hw hs hl.1) hC (dvd_mul_right p W)
  obtain ⟨_,ey⟩ := round_phase hC (board_bounds hw hs hr.1) (dvd_mul_right p W)
  exact deleted_span hp h5 (mem_sdiff.mpr ⟨hl.1,ha⟩) (mem_sdiff.mpr ⟨hr.1,hb⟩)
    (Nat.add_pos_left hx _) (by rw [← add_assoc]; exact (ex.add_right _).trans ey)

/-- Turn both directions into distances increasing away from the live center. -/
def away (T c : ℕ) (back : Bool) (i : ℕ) :=
  if back then roundStep T i c else roundStep T c i

theorem away_injective (hc : c ∈ Ioc 0 T) (ha : a ∈ Ioc 0 T) (hb : b ∈ Ioc 0 T)
    {back : Bool} (he : away T c back a = away T c back b) : a = b := by
  have hm : a ≡ b [MOD T] := by
    cases back
    · have h : c + away T c false a ≡ a [MOD T] := (round_phase hc ha (dvd_refl T)).2
      rw [he] at h
      exact h.symm.trans (round_phase hc hb (dvd_refl T)).2
    · have h : a + away T c true a ≡ c [MOD T] := (round_phase ha hc (dvd_refl T)).2
      rw [he] at h
      exact Nat.ModEq.add_right_cancel' _ (h.trans (round_phase hb hc (dvd_refl T)).2.symm)
  obtain ⟨ha1,ha2⟩ := mem_Ioc.mp ha
  obtain ⟨hb1,hb2⟩ := mem_Ioc.mp hb
  have he' : a-1+1 ≡ b-1+1 [MOD T] := by
    rw [Nat.sub_add_cancel ha1,Nat.sub_add_cancel hb1]; exact hm
  have h1 := Nat.sub_add_cancel ha1
  have h2 := Nat.sub_add_cancel hb1
  have heq := (Nat.ModEq.add_right_cancel' 1 he').eq_of_lt_of_lt (by linarith) (by linarith)
  linarith

theorem ch3_merged_gap_ge_twinArcA_add_two
    (hp : p.Prime) (h5 : 5 ≤ p) (hw : 0 < W) (hs : S ⊆ Ioc 0 W)
    (hc : c ∈ liftedCenters W p S) (back : Bool)
    (ch : 2 ≤ skipped (p*W) (oldBoard W p S) (liftedCenters W p S) c back)
    {v : ℕ} (hv : v ∈ liftedCenters W p S) :
    twinArcA p + 2 ≤ away (p*W) c back v := by
  let D := away (p*W) c back
  let B := oldBoard W p S \ liftedCenters W p S
  let U := B.filter fun i => ∀ j ∈ liftedCenters W p S, D i < D j
  change 1 < U.card at ch
  have hC := board_bounds hw hs (kept_iff.mp hc).1
  have bounds (i : ℕ) (hi : i ∈ U) :=
    board_bounds hw hs (mem_sdiff.mp (mem_filter.mp hi).1).1
  have step (i j : ℕ) (hi : i ∈ U) (hj : j ∈ U) (he : D i < D j) :
      twinArcA p + 2 ≤ D v := by
    have hi' := (mem_filter.mp hi).1
    have hj' := (mem_filter.mp hj).1
    have hjv := (mem_filter.mp hj).2 v hv
    have hspan : 0 < D i ∧ twinArcA p ≤ D j - D i := by
      have hpos := Nat.sub_pos_of_lt he
      have hsum : D i + (D j - D i) = D j := Nat.add_sub_of_le he.le
      cases back
      · obtain ⟨h1,ei⟩ := round_phase hC (bounds i hi) (dvd_mul_right p W)
        obtain ⟨_,ej⟩ := round_phase hC (bounds j hj) (dvd_mul_right p W)
        refine ⟨h1,(deleted_span hp h5 hi' hj' hpos ?_).2⟩
        have et : c + D i ≡ i [MOD p] := ei
        exact (et.symm.add_right _).trans (by rw [add_assoc,hsum]; exact ej)
      · obtain ⟨h1,ei⟩ := round_phase (bounds i hi) hC (dvd_mul_right p W)
        obtain ⟨_,ej⟩ := round_phase (bounds j hj) hC (dvd_mul_right p W)
        refine ⟨h1,(deleted_span hp h5 hj' hi' hpos ?_).2⟩
        apply Nat.ModEq.add_right_cancel' (D i)
        rw [add_assoc,add_comm (D j - D i),hsum]
        exact ej.trans ei.symm
    linarith [hspan.1,Nat.sub_add_cancel he.le,hspan.2]
  obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp ch
  rcases lt_trichotomy (D i) (D j) with h|h|h
  · exact step i j hi hj h
  · exact (hn (away_injective hC (bounds i hi) (bounds j hj) h)).elim
  · exact step j i hj hi h

theorem generated_ch3_gap (n : ℕ) (h5 : 5 ≤ genPrimeAt (n+1)) (hw : 0 < W)
    (hs : S ⊆ Ioc 0 W) (hc : c ∈ liftedCenters W (genPrimeAt (n+1)) S)
    (ch : liftChannel W (genPrimeAt (n+1)) S c = 3) :
    let q := genPrimeAt (n+1)
    ∃ back : Bool, ∀ v ∈ liftedCenters W q S, twinArcA q + 2 ≤ away (q*W) c back v := by
  let q := genPrimeAt (n+1)
  let k := skipped (q*W) (oldBoard W q S) (liftedCenters W q S) c
  change mergeClass (k true) (k false) = 3 at ch
  rcases merge_class_exact (k true) (k false) with h|h|h|h
  · norm_num [h.1] at ch
  · norm_num [h.1] at ch
  · norm_num [h.1] at ch
  have two : ∃ back, 2 ≤ k back := by
    rcases h.2.2 with hl|hr
    · exact ⟨false,by linarith [h.2.1]⟩
    · exact ⟨true,by linarith [h.2.1]⟩
  obtain ⟨back,hb⟩ := two
  exact ⟨back,fun _ hv => ch3_merged_gap_ge_twinArcA_add_two
    (genPrimeAt_prime (n+1)) h5 hw hs hc back hb hv⟩

theorem mean_shift_surplus_square {X Y : GapCycle} {l : ℚ}
    (h5 : 5 ≤ p) (M : MergePartition X Y p) (mono : Monotone (X.w l)) :
    (meanGain Y l - meanGain X l)^2 =
      (2/(p-2:ℚ)*meanGain X l + deltaSup X Y l p)^2 := by
  have ht : (5:ℚ) ≤ p := by exact_mod_cast h5
  have h : (0:ℚ) < p-2 := by linarith
  rw [(meanGain_superadditivity_surplus h5 M mono).1]
  congr 1
  field_simp
  ring

end
end ExactFlickerTheorem.Research.TwinGrowthAndResonanceLocks
