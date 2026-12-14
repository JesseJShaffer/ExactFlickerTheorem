module

public import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
public import Goldbach.Research.PairedContinuation.AdaptiveBankWaveShearBridge
public import PrimePulseGenerator.PrimePulseGeneratorSource
public import FlickerWaveform.EuclideanAnchorBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHBlockGroupedAbel2

@[expose] public section

open PowerBitmapAndBackfillClock CleanRoom.EFTNativeWaveClosure
open PrimePulseGenerator.PrimePulseGeneratorSource FlickerWaveform.EuclideanAnchorBridge
open Finset

theorem flicker_sawtooth {q x : ℕ} (hq : 0 < q) (hx : 1 ≤ x) :
    (bPulse q 0 x : ℚ) = 1 / (q : ℚ) + (((x-1)%q : ℕ) - (x%q : ℕ) : ℚ) / q := by
  have h : (q : ℚ) ≠ 0 := by positivity
  have eq (n : ℕ) : ((n%q : ℕ) : ℚ) + (q : ℚ) * (n/q : ℕ) = n := by
    exact_mod_cast Nat.mod_add_div n q
  have e := eq (x-1)
  rw [Nat.cast_sub hx, Nat.cast_one] at e
  rw [bPulse, zero_add, Nat.cast_sub (Nat.div_le_div_right (Nat.sub_le _ _)),
    ← add_div, eq_div_iff h]
  linarith [eq x]

theorem squarorial_lock {p r n : ℕ} (hp : Nat.Prime p) (hn : p ∣ primorialAnchor.prod n)
    (hr : p^2 ∣ r) (t : ℕ) : ¬ Squarefree (t*squareorialAnchor.prod n + r) := by
  have hd : p^2 ∣ squareorialAnchor.prod n := by
    rw [(sc_ef02_squareorial_cuborial_pow_identities n).1]
    exact pow_dvd_pow_of_dvd hn 2
  intro h
  exact hp.ne_one (Nat.isUnit_iff.mp (h p (by
    rw [← pow_two]; exact static_squareful_mu_zero_bitmap hr hd t)))

theorem square_marks : squareorialAnchor.prod 2 = 36 ∧ squareorialAnchor.prod 3 = 900 :=
  ⟨rfl,rfl⟩

def sqBank (big : Bool) : Finset ℕ := if big then {4,9,25} else {4,9}

def stepRead (large : Bool) (x : ℕ) : Bool :=
  !(x % 4 == 0 || x % 9 == 0 || (large && x % 25 == 0))

/-- The prefix state is shifted by peak h and scaled by denominator b. -/
def scan (big : Bool) (a b h peak stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, c => c == stop
  | n+1, i, c =>
    let e := c + (if stepRead big i then b else 0)
    Nat.ble a e && Nat.ble (e-a) (2*h) && (!(i+1 == peak) || (e-a == 0)) &&
      scan big a b h peak stop n (i+1) (e-a)

theorem scan_append {big : Bool} {a b h peak mid stop n m i c : ℕ}
    (hl : scan big a b h peak mid n i c = true)
    (hr : scan big a b h peak stop m (i+n) mid = true) :
    scan big a b h peak stop (m+n) i c = true := by
  induction n generalizing i c with
  | zero =>
    simp only [scan, beq_iff_eq] at hl
    rw [hl]; exact hr
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at hl
    rw [Nat.add_succ, scan, Bool.and_eq_true]
    exact ⟨hl.1, ih hl.2 (by rwa [Nat.add_right_comm i 1 n])⟩

theorem scan_900 : scan true 16 25 57 177 57 900 0 57 = true := by
  refine scan_append (n := 60) (m := 840) (mid := 47) rfl ?_
  refine scan_append (n := 60) (m := 780) (mid := 62) rfl ?_
  refine scan_append (n := 60) (m := 720) (mid := 27) rfl ?_
  refine scan_append (n := 60) (m := 660) (mid := 67) rfl ?_
  refine scan_append (n := 60) (m := 600) (mid := 57) rfl ?_
  refine scan_append (n := 60) (m := 540) (mid := 47) rfl ?_
  refine scan_append (n := 60) (m := 480) (mid := 62) rfl ?_
  refine scan_append (n := 60) (m := 420) (mid := 52) rfl ?_
  refine scan_append (n := 60) (m := 360) (mid := 67) rfl ?_
  refine scan_append (n := 60) (m := 300) (mid := 57) rfl ?_
  refine scan_append (n := 60) (m := 240) (mid := 47) rfl ?_
  refine scan_append (n := 60) (m := 180) (mid := 87) rfl ?_
  refine scan_append (n := 60) (m := 120) (mid := 52) rfl ?_
  refine scan_append (n := 60) (m := 60) (mid := 67) rfl ?_
  rfl

theorem step_read (big : Bool) (x b : ℕ) :
    ((if stepRead big x then b else 0 : ℕ) : ℚ) = b * cofactorBankPulse (sqBank big) x := by
  have h : stepRead big x = true ↔ cofactorBankClear (sqBank big) x := by
    cases big <;> simp [stepRead, cofactorBankClear, sqBank, Nat.dvd_iff_mod_eq_zero, and_assoc]
  unfold cofactorBankPulse
  split <;> rename_i he
  · simp [h.mp he]
  · simp [mt h.mpr he]

def tilePrefix (S : Finset ℕ) (W t : ℕ) (δ : ℚ) (j : ℕ) :=
  ∑ i ∈ range j, (cofactorBankPulse S (t*W+i) - δ)

theorem scan_sound {big : Bool} {a b h peak W : ℕ} (hb : 0 < b) (hp : 0 < peak)
    (ok : scan big a b h peak h W 0 h = true) {j : ℕ} (hj : j ≤ W) :
    ∃ c : ℕ, (b : ℚ) * tilePrefix (sqBank big) W 0 (a/(b : ℚ)) j + h = c ∧
    c ≤ 2*h ∧ (j = peak → c = 0) ∧ scan big a b h peak h (W-j) j c = true := by
  induction j with
  | zero =>
    exact ⟨h, by simp [tilePrefix], by linarith, fun e => (hp.ne e).elim, ok⟩
  | succ j ih =>
    obtain ⟨c,he,_,_,ht⟩ := ih (Nat.le_of_succ_le hj)
    have hw : W-j = (W-(j+1))+1 := by
      rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt hj)]
    rw [hw, scan] at ht
    simp only [Bool.and_eq_true, Nat.ble_eq] at ht
    refine ⟨_, ?_, ht.1.1.2, ?_, ht.2⟩
    · rw [Nat.cast_sub ht.1.1.1, Nat.cast_add, step_read, ← he]
      unfold tilePrefix
      rw [sum_range_succ, zero_mul, zero_add]
      have hn : (b : ℚ) ≠ 0 := by positivity
      field_simp
      ring
    · intro e
      simpa [e] using ht.1.2

def TileLaw (big : Bool) (W peak : ℕ) (δ H : ℚ) : Prop :=
  peak ≤ W ∧ ∀ t, tilePrefix (sqBank big) W t δ W = 0 ∧
    (∀ j ≤ W, |tilePrefix (sqBank big) W t δ j| ≤ H) ∧
    tilePrefix (sqBank big) W t δ peak = -H

theorem scan_tile {big : Bool} {a b h peak W : ℕ} (hb : 0 < b) (hp : 0 < peak)
    (hle : peak ≤ W) (hd : ∀ d ∈ sqBank big, d ∣ W)
    (ok : scan big a b h peak h W 0 h = true) : TileLaw big W peak (a/(b:ℚ)) (h/(b:ℚ)) := by
  refine ⟨hle, fun t => ?_⟩
  have per (i : ℕ) : cofactorBankClear (sqBank big) (t*W+i) ↔
      cofactorBankClear (sqBank big) i := by
    rw [add_comm]
    exact cofactorBankClear_wave_period _ _ _ (fun d e => dvd_mul_of_dvd_right (hd d e) t)
  have shift (j : ℕ) : tilePrefix (sqBank big) W t (a/(b:ℚ)) j =
      tilePrefix (sqBank big) W 0 (a/(b:ℚ)) j := by
    refine sum_congr rfl fun i _ => ?_
    simp only [zero_mul, zero_add]
    by_cases e : cofactorBankClear (sqBank big) i
    · simp [cofactorBankPulse, e, (per i).mpr e]
    · simp [cofactorBankPulse, e, mt (per i).mp e]
  have pos : 0 < (b:ℚ) := by positivity
  refine ⟨?_, fun j hj => ?_, ?_⟩ <;> rw [shift]
  · obtain ⟨c,he,_,_,hc⟩ := scan_sound hb hp ok (le_refl W)
    simp only [Nat.sub_self, scan, beq_iff_eq] at hc
    rw [hc] at he
    exact (mul_eq_zero.mp (add_right_cancel (he.trans (zero_add _).symm))).resolve_left pos.ne'
  · obtain ⟨c,he,hu,_⟩ := scan_sound hb hp ok hj
    have hq : (c : ℚ) ≤ 2*h := by exact_mod_cast hu
    rw [le_div_iff₀ pos, mul_comm, ← abs_of_pos pos, ← abs_mul, abs_of_pos pos]
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℚ) c]
  · obtain ⟨c,he,_,hp',_⟩ := scan_sound hb hp ok hle
    rw [hp' rfl, Nat.cast_zero] at he
    rw [← neg_div, eq_div_iff pos.ne']
    linarith

/-- The exact DC mass is 24 or 576. A zero-based prefix reaches the negative
extremum at 29 or 177. No absolute values were taken between bank factors. -/
theorem waveTile_zeroDC_residual_split :
    TileLaw false 36 29 (2/3) (4/3) ∧ TileLaw true 900 177 (16/25) (57/25) := by
  constructor
  · exact scan_tile (big := false) (a := 2) (b := 3) (h := 4) (by norm_num)
      (by norm_num) (by norm_num) (by simp [sqBank]) rfl
  · exact scan_tile (big := true) (a := 16) (b := 25) (h := 57) (by norm_num)
      (by norm_num) (by norm_num) (by simp [sqBank]) scan_900

theorem tile_count {big : Bool} {W peak : ℕ} {δ H : ℚ} (hl : TileLaw big W peak δ H) (t : ℕ) :
    ∑ j ∈ range W, cofactorBankPulse (sqBank big) (t*W+j) = W*δ := by
  have e := (hl.2 t).1
  simpa [tilePrefix, sum_sub_distrib, sub_eq_zero] using e

theorem exact_tile_populations (t : ℕ) :
    (∑ j ∈ range 36, cofactorBankPulse (sqBank false) (t*36+j)) = 24 ∧
    (∑ j ∈ range 900, cofactorBankPulse (sqBank true) (t*900+j)) = 576 := by
  rw [tile_count waveTile_zeroDC_residual_split.1, tile_count waveTile_zeroDC_residual_split.2]
  norm_num

theorem tile_covariance (big : Bool) (T : Finset ℕ) (q : ℕ) (δ : ℚ) :
    cofactorBankPulse (sqBank big ∪ T) q =
      δ * cofactorBankPulse T q + (cofactorBankPulse (sqBank big) q - δ) * cofactorBankPulse T q :=
  cofactorBank_subwave_covariance _ _ _ _

theorem tile_pulse_product (big : Bool) {q : ℕ} (hq : 1 ≤ q) :
    cofactorBankPulse (sqBank big) q = ∏ d ∈ sqBank big, (1 - (bPulse d 0 q : ℚ)) := by
  have hd (d : ℕ) (h : d ∈ sqBank big) : 1 ≤ d := by
    cases big <;> simp [sqBank] at h
    · rcases h with rfl|rfl <;> norm_num
    · rcases h with rfl|rfl|rfl <;> norm_num
  have hx : 1 ≤ 0+q := by simpa using hq
  by_cases he : cofactorBankClear (sqBank big) q
  · simp only [cofactorBankPulse, ite_eq_left he]
    symm
    refine prod_eq_one fun d h => ?_
    rw [(bPulse_eq_zero_iff_not_dvd (hd d h) hx).mpr (by simpa using he d h)]
    simp
  · simp only [cofactorBankPulse, ite_eq_right he]
    unfold cofactorBankClear at he
    push Not at he
    obtain ⟨d,hd',hv⟩ := he
    symm
    refine prod_eq_zero hd' ?_
    rw [(bPulse_eq_one_iff_dvd (hd d hd') hx).mpr (by simpa using hv)]
    simp

/-- Only the omitted prime squares up to the physical square horizon remain. -/
def outsideBank (big : Bool) (q : ℕ) :=
  (((range (q.sqrt+1)).filter Nat.Prime).image fun p => p^2) \ sqBank big

theorem union_clear_iff (big : Bool) {q : ℕ} (hq : 0 < q) :
    cofactorBankClear (sqBank big ∪ outsideBank big q) q ↔ Squarefree q := by
  constructor
  · intro clear d hd
    apply Nat.isUnit_iff.mpr
    by_contra hn
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hn
    have e : p^2 ∣ q := (pow_dvd_pow_of_dvd hpd 2).trans (by rwa [pow_two])
    refine clear (p^2) (mem_union.mpr (or_iff_not_imp_left.mpr fun h => ?_)) e
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by rw [← pow_two]; exact Nat.le_of_dvd hq e))),hp⟩, rfl⟩,h⟩
  · intro hs d hd
    have no (p : ℕ) (hp : Nat.Prime p) : ¬p^2 ∣ q :=
      fun e => hp.ne_one (Nat.isUnit_iff.mp (hs p (by rwa [← pow_two])))
    rcases mem_union.mp hd with h|h
    · cases big <;> simp [sqBank] at h
      · rcases h with rfl|rfl
        exact no 2 Nat.prime_two
        exact no 3 Nat.prime_three
      · rcases h with rfl|rfl|rfl
        exact no 2 Nat.prime_two
        exact no 3 Nat.prime_three
        exact no 5 Nat.prime_five
    · obtain ⟨p,he,rfl⟩ := mem_image.mp (mem_sdiff.mp h).1
      exact no p (mem_filter.mp he).2

end

end ExactFlickerTheorem.Research.DirectRHBlockGroupedAbel2
