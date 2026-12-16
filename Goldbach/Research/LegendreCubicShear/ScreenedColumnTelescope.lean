import Goldbach.Research.LegendreCubicShear.ScreenedSquareEndpoint
import Goldbach.Research.LegendreCubicShear.FixedColumnCompensation
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.ReciprocalTensorClip
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N d s T L R : ℕ}

/-- Prefix points removed at exactly the screen transition. -/
def prefixLoss (N d : ℕ) :=
  screenPrefix N.sqrt d ((N+1)*(N+1)) \ screenPrefix (N+1).sqrt d ((N+1)*(N+1))

theorem prefix_shear (hd : 0 < d) (s T : ℕ) :
    (screenPrefix s d T).card = ((Ioc 0 (T/d)).filter fun u => isZRough s (d*u)).card := by
  have he := shear_sum 0 T hd (fun x => if isZRough s x then 1 else 0)
  simp only [Nat.zero_div,sum_boole,filter_filter] at he
  unfold screenPrefix
  have ht : (Ioc 0 T).filter (fun x => isZRough s x ∧ d ∣ x) =
      (Ioc 0 T).filter (fun x => d ∣ x ∧ isZRough s x) := by
    ext x
    simp only [mem_filter]
    exact and_congr_right fun _ => and_comm
  rw [ht]
  exact_mod_cast he

theorem prefix_loss_gated (h : ¬ (N+1).sqrt.Prime) : prefixLoss N d = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  obtain ⟨hi,hr,hd⟩ := mem_filter.mp ha
  refine hb (mem_filter.mpr ⟨hi, above_bank_iff.mpr fun p hp he => ?_, hd⟩)
  have hh : N.sqrt+1 ≤ p := above_bank_iff.mp hr _ hp he
  exact lt_of_le_of_ne ((Nat.sqrt_succ_le_succ_sqrt _).trans hh)
    (fun heq => h (heq.symm ▸ hp))

theorem prefix_loss_trigger (hx : (prefixLoss N d).Nonempty) :
    N+1 = (N.sqrt+1)*(N.sqrt+1) ∧ (N.sqrt+1).Prime := by
  have hp := not_not.mp (mt prefix_loss_gated hx.ne_empty)
  have hr : N.sqrt < (N+1).sqrt := by
    by_contra! hh
    have he := le_antisymm hh (Nat.sqrt_le_sqrt N.le_succ)
    exact hx.ne_empty (by unfold prefixLoss; rw [he,sdiff_self]; rfl)
  have h : (N+1).sqrt = N.sqrt+1 := le_antisymm (Nat.sqrt_succ_le_succ_sqrt N) (Nat.succ_le_of_lt hr)
  exact ⟨le_antisymm (Nat.lt_succ_sqrt _) (Nat.le_sqrt.mp hr),h ▸ hp⟩

theorem screened_flux (hz : gridRoot N < d) (hd : d ≤ N) :
    ((screenedColumn N d).card : ℤ) - (prefixLoss N d).card =
      ((screenPrefix (N+1).sqrt d ((N+1)*(N+1))).card : ℤ) -
        (screenPrefix N.sqrt d (N*N)).card := by
  have hs : screenPrefix (N+1).sqrt d ((N+1)*(N+1)) ⊆
      screenPrefix N.sqrt d ((N+1)*(N+1)) := by
    intro x hx
    obtain ⟨hi,hr,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hi,above_bank_iff.mpr fun p hp h =>
      (Nat.sqrt_le_sqrt N.le_succ).trans_lt (above_bank_iff.mp hr p hp h),he⟩
  unfold prefixLoss
  linarith only [screened_square_step hz hd,card_sdiff_add_card_eq_card hs]

/-- All intervening squares disappear. Screen changes have a separate, exact charge. -/
theorem screened_column_telescope (h : L ≤ R) (hl : d ≤ L) (hu : R*R ≤ d^3) :
    ∑ N ∈ Ico L R, (((screenedColumn N d).card : ℤ) - (prefixLoss N d).card) =
      ((screenPrefix R.sqrt d (R*R)).card : ℤ) - (screenPrefix L.sqrt d (L*L)).card := by
  rw [← sum_Ico_sub (fun k => ((screenPrefix k.sqrt d (k*k)).card : ℤ)) h]
  refine sum_congr rfl ?_
  intro N hN
  obtain ⟨ha,hb⟩ := mem_Ico.mp hN
  apply screened_flux _ (hl.trans ha)
  by_contra! he
  have hh := ((Nat.pow_le_pow_left he 3).trans (icbrtNat_spec _).1)
  have hh' := Nat.mul_le_mul (show N+1 ≤ R from hb) (show N+1 ≤ R from hb)
  nlinarith only [hh,hh',hu]

theorem column_entry_to_cube (d : ℕ) :
    ∑ N ∈ Ico d (d^3).sqrt, (((screenedColumn N d).card : ℤ) - (prefixLoss N d).card) =
      ((screenPrefix (d^3).sqrt.sqrt d ((d^3).sqrt*(d^3).sqrt)).card : ℤ) -
        (screenPrefix d.sqrt d (d*d)).card := by
  apply screened_column_telescope _ le_rfl (Nat.sqrt_le _)
  apply Nat.le_sqrt.mpr
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp
  rw [pow_succ,sq]
  exact Nat.le_mul_of_pos_right _ hd

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
