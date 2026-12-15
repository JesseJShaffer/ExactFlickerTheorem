import InteriorTower
import ShellOctaves
import AlignedSubinterval
import VerticalCrest
import SignedCrest
import SourceExchange
import ShellPressure
import ExteriorFloor
import PowerChange
import Goldbach.Research.JhObstruction.JhMarkRelay
import Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open FirstWave Goldbach.Research.PairedContinuation.LegendreShellMarginAndCrest30Bridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

/-- Inside a hypothetical empty shell the old bank reproduces every
endpoint against the same terminal value. -/
theorem interior_equal {N x : ℕ} (hn : 2 ≤ N) (hd : ¬ShellPrime N)
    (hx : N*N ≤ x) (hy : x ≤ shellTop N) :
    crestValue (shellTop N)*recycled x (shellTop N) =
      crestValue x * recycled (shellTop N) (shellTop N) := by
  have he : newSources x (shellTop N) = 1 := by
    apply le_antisymm _ (newSources_pos _ _)
    by_contra! hu
    obtain ⟨p,hp,h1,h2⟩ := (newSources_gt_one_iff _ _).mp hu
    exact hd ((shell_iff_new _).mpr ((newSources_gt_one_iff _ _).mpr
      ⟨p,hp,hx.trans_lt h1,h2⟩))
  rw [source_exchange hy (by linarith [(top_bounds hn).2]),he,mul_one]

theorem subinterval_pressure {N x y b : ℕ} (hn : 10 ≤ N) (hd : ¬ShellPrime N)
    (hc : shellTop N < (b+1)^3) (hx : N*N ≤ x) (hy : y ≤ shellTop N) (he : x ≤ y) :
    crestValue y * depthProduct (shellTop N/6) (firstMark x) ≤
      crestValue x * depthProduct (shellTop N/6) (firstMark y) * (shellTop N*N)^b := by
  have hN : 2 ≤ N := by linarith
  have h : crestValue y * recycled x (shellTop N) = crestValue x * recycled y (shellTop N) := by
    apply Nat.eq_of_mul_eq_mul_left (crest_pos (shellTop N))
    rw [mul_left_comm _ (crestValue y),mul_left_comm (crestValue (shellTop N)) (crestValue x),
      interior_equal hN hd hx (he.trans hy),interior_equal hN hd (hx.trans he) hy,mul_left_comm]
  rw [recycled,recycled,shell_top_root,← mul_assoc,← mul_assoc] at h
  apply Nat.le_of_mul_le_mul_right _ (depth_pos N (aboveMark x))
  rw [h,mul_assoc _ ((shellTop N*N)^b),mul_comm ((shellTop N*N)^b)]
  exact Nat.mul_le_mul_left _ (interior_tower hn hc hx hy he)

theorem broad_octave {k : ℕ} (hk : 50 ≤ k) :
    2*(400*(k+2))^3 ≤ 2^k ∧ 1000*(360*(k+2)+120) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    constructor
    · have hh := Nat.mul_le_mul (Nat.mul_le_mul hk hk) hk
      nlinarith only [hk,ih.1,hh,Nat.mul_le_mul_right (k*k) hk,Nat.mul_le_mul_right k hk]
    · linarith [ih.2]

def chargedWidth (N x y : ℕ) : Prop :=
  25*x+49*N ≤ 25*y ∨ (2^50 ≤ N ∧ 3*x+5*N ≤ 3*y)

theorem charged_price {N x y b : ℕ} (hn : 2^25 ≤ N) (hb : b^3 ≤ shellTop N)
    (hx : N*N ≤ x) (hy : y ≤ shellTop N) (hw : chargedWidth N x y) :
    crestValue x * (shellTop N*N)^b * 2^(2*N+3*N/20) < crestValue y := by
  let m := Nat.log 2 N + 2
  let k := y/30 - (x/30+1)
  have hl : x+60 ≤ y := by rcases hw with h|⟨_,h⟩ <;> linarith
  have hv := interval_lower hl (show y ≤ 2*x by
    linarith [(top_bounds (show 2 ≤ N by linarith)).2])
  have ha : y ≤ x+30*k+60 := by
    have ht := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 30)).mp (Nat.lt_succ_self (y/30))
    have hg : y/30 ≤ k+(x/30+1) := (Nat.sub_add_cancel (show x/30+1 ≤ y/30 from
      (Nat.le_div_iff_mul_le (by norm_num : 0 < 30)).mpr
        (by linarith only [hl,Nat.div_mul_le_self x 30]))).symm.le
    linarith only [ht,hg,Nat.mul_div_le x 30]
  obtain ⟨hx',hy',hz,hs⟩ := shell_heights hn hb
  have hr : 3*m*b+(2*N+3*N/20)+2*m*180+31 < 39*k := by
    rcases hw with hw|⟨hN,hw⟩
    · unfold m
      linarith only [hz,hs,ha,hw,Nat.div_mul_le_self (3*N) 20,hn]
    have hg := broad_octave (Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN)
    have he := Nat.pow_log_le_self 2 (show N ≠ 0 by linarith)
    have hz' : 400*m*b ≤ N := by
      apply (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp
      rw [mul_pow]
      have ht := (top_bounds (show 2 ≤ N by linarith)).2
      have hd : 2*(400*m)^3 ≤ N := hg.1.trans he
      exact (Nat.mul_le_mul_left _ (hb.trans ht)).trans
        (by nlinarith only [Nat.mul_le_mul_right (N*N) hd])
    have hs' : 1000*(360*m+120) ≤ N := hg.2.trans he
    linarith only [hz',hs',ha,hw,Nat.div_mul_le_self (3*N) 20,hn]
  refine Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_
    (show crestValue x * 2^(39*k) ≤ crestValue y * (y^180 * 2^31)
      by rw [← mul_assoc]; exact hv))
  rw [mul_assoc _ ((shellTop N*N)^b),mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (crest_pos _)
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hy' b))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hy.trans hx') 180))) ?_
  simp only [← pow_mul,← pow_add]
  unfold m at hr
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mpr (by linarith only [hr])

theorem subinterval_price {N x y b : ℕ} (hn : 2^25 ≤ N) (hb : b^3 ≤ shellTop N)
    (hx : N*N ≤ x) (hy : y ≤ shellTop N) (hw : 25*x+49*N ≤ 25*y) :
    crestValue x * (shellTop N*N)^b * 2^(2*N+3*N/20) < crestValue y :=
  charged_price hn hb hx hy (.inl hw)

/-- A simultaneous demand on a square of earlier endpoint pairs. -/
theorem interior_demand {N x y : ℕ} (hn : 2^25 ≤ N) (hd : ¬ShellPrime N)
    (hx : N*N ≤ x) (hy : y ≤ shellTop N) (hw : 25*x+49*N ≤ 25*y) :
    2^(3*N/20) * exteriorPhase N x < exteriorPhase N y := by
  obtain ⟨hb,hu⟩ := icbrtNat_spec (shellTop N)
  have hf := subinterval_price hn hb hx hy hw
  have hg := subinterval_pressure (show 10 ≤ N by linarith) hd hu hx hy (by linarith)
  have ha := (Nat.mul_lt_mul_of_pos_right hf
    (depth_pos (shellTop N/6) (firstMark x))).trans_le hg
  rw [mul_right_comm (crestValue x) _ ((shellTop N*N)^_),mul_assoc (crestValue x * _) (2^_)] at ha
  have h := (Nat.mul_le_mul_left (2^(2*N+3*N/20)) (exterior_split N x).1).trans_lt
    ((Nat.lt_of_mul_lt_mul_left ha).trans_le (exterior_split N y).2)
  rw [pow_add,pow_mul,show (2:ℕ)^2 = 4 by norm_num,mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_left h

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
