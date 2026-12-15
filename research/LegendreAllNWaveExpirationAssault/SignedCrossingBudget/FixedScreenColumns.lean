import RemainingCrossings
import LegendreClosure.KorialFTDMFilterBank
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import FixedColumnCompensation
import MovingDigitRead
import CrossingBalance
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.BilateralGrid
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalTurnover.TurnPulse
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock

variable {N p t x : ℕ}

/-- The entire physical column. No test for a previous owner appears here. -/
def fixedCharge (N p : ℕ) : ℤ := ∑ x ∈ screenedColumn N p, (1 - gridLoad N N x)

theorem column_overlap_neutral (hn : 4 ≤ N) (hp : N.sqrt < p) (hz : p ≤ gridRoot N)
    (hx : x ∈ screenedColumn N p) (hm : x.minFac ≠ p) :
    gridLoad N N x = 1 := by
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  obtain ⟨hs,hr⟩ := mem_filter.mp ha
  have h2 : 2 ≤ N.sqrt := Nat.le_sqrt.mpr hn
  have ho : Odd x := Nat.not_even_iff_odd.mp fun h =>
    (above_bank_iff.mp hr _ Nat.prime_two (even_iff_two_dvd.mp h)).not_ge h2
  have h0 : 1 < p := by linarith
  have lm := Nat.minFac_le_of_dvd h0 hd
  have nd : ¬x.Prime := by
    intro pr
    have hx' := (mem_Ioc.mp hs).1
    have he := (pr.eq_one_or_self_of_dvd _ hd).resolve_left h0.ne'
    have hu := hz.trans (grid_root_le N)
    nlinarith
  have hcut : N < (N.sqrt+1)^3 := by
    nlinarith only [Nat.lt_succ_sqrt N, Nat.le_mul_of_pos_right
      ((N.sqrt+1)*(N.sqrt+1)) (Nat.succ_pos N.sqrt)]
  have hi := middle_digits hs hr hcut (le_trans (by norm_num) h2) le_rfl
  have hu := upper_digits hs hr (le_trans (by norm_num) h2) le_rfl
  simp only [placedUpper,placedDigits,Ioc_self,filter_empty,notMem_empty,false_implies,
    implies_true,filter_true] at hu
  have st := terminal_read hs ho hr
  rw [lateValue,ite_eq_right nd,← hi,← hu] at st
  have h1 : p ∈ placedDigits N x N.sqrt (gridRoot N) :=
    (placed_digit_iff hs).mpr ⟨hp,hz,hd⟩
  have h2' : x.minFac ∈ placedDigits N x N.sqrt (gridRoot N) :=
    (placed_digit_iff hs).mpr ⟨(row_iff_min hs).mp ha,lm.trans hz,Nat.minFac_dvd x⟩
  have h3 : 1 < (placedDigits N x N.sqrt (gridRoot N)).card :=
    one_lt_card.mpr ⟨x.minFac,h2',p,h1,hm⟩
  have h4 : (1-((placedDigits N x N.sqrt (gridRoot N)).card:ℤ)) *
      (1-gridLoad N N x) = 0 := st
  rcases mul_eq_zero.mp h4 with h|h
  · linarith
  exact (sub_eq_zero.mp h).symm

theorem fixed_charge_step (hn : 4 ≤ N) (ht : N.sqrt ≤ t) (hz : t < gridRoot N) :
    unspent N t - unspent N (t+1) = fixedCharge N (t+1) := by
  let f := fun x => (1:ℤ) - gridLoad N N x
  have hr {i : ℕ} (ha : N.sqrt ≤ i) (hb : i ≤ gridRoot N) :
      ∑ x ∈ headRows N i, f x =
        (((shellSet N).filter Nat.Prime).card:ℤ) + unspent N i := by
    unfold f
    rw [sum_sub_distrib,grid_load_read,sum_const,nsmul_eq_mul,mul_one,unspent_grid_step ha hb]
  have eq := sum_sdiff (row_subset (N:=N) t.le_succ) (f:=f)
  rw [hr ht hz.le,hr (ht.trans t.le_succ) hz] at eq
  have hs : headRows N t \ headRows N (t+1) ⊆ screenedColumn N (t+1) := by
    intro x hx
    obtain ⟨_,h1,h2⟩ := row_exit_iff.mp hx
    have he := le_antisymm h2 (Nat.succ_le_of_lt h1)
    exact mem_filter.mpr ⟨row_subset ht (mem_sdiff.mp hx).1,he ▸ Nat.minFac_dvd x⟩
  have he : (∑ x ∈ headRows N t \ headRows N (t+1), f x) = fixedCharge N (t+1) := by
    refine sum_subset hs ?_
    intro x hx h
    have hn' : x.minFac ≠ t+1 := by
      intro hm
      exact h (row_exit_iff.mpr ⟨(mem_filter.mp (mem_filter.mp hx).1).1,
        hm.symm ▸ t.lt_succ_self,hm.le⟩)
    exact sub_eq_zero.mpr (column_overlap_neutral hn (ht.trans_lt t.lt_succ_self) hz hx hn').symm
  rw [he] at eq
  linarith

theorem fixed_column_suffix (hn : 4 ≤ N) (ht : N.sqrt ≤ t) (hz : t ≤ gridRoot N) :
    unspent N t = ∑ i ∈ Ico t (gridRoot N), fixedCharge N (i+1) := by
  have he := sum_congr (s₁ := Ico t (gridRoot N)) rfl
    (fun i hi => fixed_charge_step hn (ht.trans (mem_Ico.mp hi).1) (mem_Ico.mp hi).2)
  have hh := sum_Ico_sub (unspent N) hz
  rw [sum_sub_distrib,unspent_terminal] at hh
  rw [sum_sub_distrib] at he
  linarith

def fixedMoment (N b : ℕ) : ℤ :=
  ∑ t ∈ Ico b (gridRoot N), (t:ℤ) * fixedCharge N (t+1)^2

theorem charge_composite_zero (hn : 4 ≤ N) (ht : N.sqrt ≤ t) (hz : t < gridRoot N)
    (hp : ¬ (t+1).Prime) : fixedCharge N (t+1) = 0 := by
  have hs : 2 ≤ N.sqrt := Nat.le_sqrt.mpr hn
  have he : screenedColumn N (t+1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ha,hd⟩ := mem_filter.mp hx
    exact hp (cleared_digit_prime ha hd (by linarith) (hz.trans_le (grid_root_le N)))
  simp [fixedCharge,he]

open LegendreClosure.KorialFTDMFilterBank

/-- The same physical screen and same weight serve every phase. -/
theorem fixed_charge_phase (N p : ℕ) :
    (p:ℤ) * fixedCharge N p =
      ((headRows N N.sqrt).card:ℤ) - bilateralGrid N N.sqrt N +
      ∑ x ∈ headRows N N.sqrt, wOrthZ p x * (1 - gridLoad N N x) := by
  have h := compensation_channel (fun x => 1 - gridLoad N N x) (headRows N N.sqrt) p
  rw [compensation,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,grid_load_read] at h
  simp only [neg_mul,sum_neg_distrib] at h
  change (p:ℤ) * strikeMass (fun x => 1 - gridLoad N N x) (headRows N N.sqrt) p = _
  linarith

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
