import StripCounts
import BalancedWidth
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N k b p s : ℕ}

/-- Price every column at a common lower endpoint s, even when the individual
    reciprocal window is shorter than the octave. -/
theorem tensor_column (hk : 16 ≤ k) (hb : 2^k ≤ b) (hp : 0 < p) (hsp : s ≤ p)
    (hscale : s*(2^k)^2 ≤ N) :
    (k+2)*s*(strikeOn (headRows N b) p).card ≤ 5*N := by
  let L := N*N
  let U := N*N+2*N
  let S := strikeOn (headRows N b) p
  have heq (x : ℕ) (h : x ∈ S) : p*(x/p)=x := Nat.mul_div_cancel' (mem_filter.mp h).2
  have hl : L/p ≤ U/p := Nat.div_le_div_right (Nat.le_add_right ..)
  have hin : Set.InjOn (fun x => x/p) S := by
    intro x hx y hy h
    exact (heq x hx).symm.trans ((congrArg (p*·) h).trans (heq y hy))
  have hm (x) (h : x ∈ S) : x/p ∈ Ioc (L/p) (U/p) := by
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1
    refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr ?_,Nat.div_le_div_right h2⟩
    rwa [mul_comm,heq x h]
  have hd : ∀ x ∈ S, ∀ q : ℕ, q.Prime → q ∣ x/p → 2^k < q :=
    fun x h q hq hd => hb.trans_lt (above_bank_iff.mp (mem_filter.mp (mem_filter.mp h).1).2
      q hq (hd.trans (Nat.div_dvd_of_dvd (mem_filter.mp h).2)))
  have hw : s*(U/p-L/p) ≤ 2*N+s := by
    rcases Nat.eq_zero_or_pos (U/p-L/p) with h|h
    · rw [h,mul_zero]; exact Nat.zero_le _
    have e := Nat.mul_le_mul_right (U/p-L/p-1) hsp
    rw [Nat.mul_sub s _ 1,Nat.mul_sub p _ 1,mul_one,mul_one] at e
    have ep := Nat.le_mul_of_pos_right p h
    have es := Nat.le_mul_of_pos_right s h
    have f : p*(U/p-L/p) ≤ 2*N+p := by
      rw [Nat.mul_sub]
      apply Nat.sub_le_iff_le_add.mpr
      have hx := Nat.mul_div_le U p
      have hy := Nat.div_add_mod L p
      have hr := Nat.mod_lt L hp
      unfold U at hx ⊢
      unfold L at hy hr ⊢
      linarith only [hx,hy,hr]
    have he := Nat.add_le_add_right e p
    linarith only [he,f,Nat.sub_add_cancel es,Nat.sub_add_cancel ep]

  have hs := strip_card hl hin hm hd
  have h18 : 18*s ≤ N := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show 18 ≤ (2^k)^2 from
      le_trans (by norm_num) (Nat.pow_le_pow_left
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) hk) 2))).trans hscale
  apply le_of_mul_le_mul_left _ (show 0 < k+2 by positivity)
  change (k+2)*((k+2)*s*S.card) ≤ _
  linarith only [Nat.mul_le_mul_left s hs,Nat.mul_le_mul_left (k+2) hw,
    hscale,Nat.mul_le_mul_right N hk,Nat.mul_le_mul_left (k+2) h18]

def tensorDepth (N : ℕ) := (Nat.log 2 N - 3) / 6

theorem tensor_scales (hl : 99 ≤ Nat.log 2 N) :
    let k := tensorDepth N
    let b := icbrtNat N
    let z := gridRoot N
    16 ≤ k ∧ 2 ≤ b ∧ 2^(2*k) ≤ b ∧ 2^k ≤ b ∧
      (b+1)*(2^(2*k))^2 ≤ N ∧ (z+1)*(2^k)^2 ≤ N := by
  let k := tensorDepth N
  let b := icbrtNat N
  let z := gridRoot N
  have hn : N ≠ 0 := by rintro rfl; norm_num at hl
  have hk : 16 ≤ k := (Nat.le_div_iff_mul_le (by norm_num : 0 < 6)).mpr
    (Nat.le_sub_of_add_le hl)
  have hi : 6*k ≤ Nat.log 2 N - 3 := Nat.mul_div_le _ _
  have hh : 2*2^(2*k) ≤ b := by
    apply le_icbrtNat_of_cube_le
    rw [←pow_succ',←pow_mul]
    have hh' := Nat.sub_add_cancel (show 3 ≤ Nat.log 2 N by linarith)
    exact (Nat.pow_le_pow_right (by norm_num : 0 < 2)
      (show (2*k+1)*3 ≤ Nat.log 2 N by linarith only [hh',hi])).trans (Nat.pow_log_le_self 2 hn)
  have he : 2 ≤ b := (Nat.le_mul_of_pos_right _ (by positivity)).trans hh
  have hw : 2^(2*k) ≤ b := (Nat.le_mul_of_pos_left _ (by norm_num)).trans hh
  have hzb : b ≤ z := by
    apply le_icbrtNat_of_cube_le
    exact (icbrtNat_spec N).1.trans ((Nat.le_mul_self N).trans (Nat.le_add_right ..))
  refine ⟨hk,he,hw,(Nat.pow_le_pow_right (by norm_num : 0 < 2) (by linarith : k ≤ 2*k)).trans hw,?_,?_⟩
  · have e : (b+1)*2^(2*k) ≤ b*b := by
      calc
        _ ≤ (2*b)*2^(2*k) := Nat.mul_le_mul_right _ (by linarith only [he])
        _ = b*(2*2^(2*k)) := by ring
        _ ≤ b*b := Nat.mul_le_mul_left _ hh
    rw [sq,←mul_assoc]
    exact (Nat.mul_le_mul e hw).trans (by rw [←sq,←pow_succ]; exact (icbrtNat_spec N).1)
  · change (z+1)*(2^k)^2 ≤ N
    rw [←pow_mul,mul_comm k 2]
    apply le_trans _ (two_cube_widths N)
    calc
      _ ≤ (2*z)*2^(2*k) := Nat.mul_le_mul_right _ (by linarith only [he,hzb])
      _ = (2*2^(2*k))*z := by ring
      _ ≤ b*z := Nat.mul_le_mul_right _ hh

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
