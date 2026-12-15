import LiftedSupply
import MovingDigitRead
import FixedColumnCompensation
import FixedScreenColumns
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar

variable {N b p x t : ℕ}

def earlyColumn (N b p : ℕ) := (headRows N b).filter (p ∣ ·)
def earlyCharge (N b p : ℕ) : ℤ := ∑ x ∈ earlyColumn N b p, upperSign N x
def debitMass (N b p : ℕ) : ℤ := ∑ x ∈ earlyColumn N b p, max (-upperSign N x) 0

/-- Rows removed by the later screen can only have signs zero and one. -/
theorem deleted_sign (hb : N < (b+1)^3) (hs : N.sqrt < p)
    (hp : p.Prime) (hz : p ≤ gridRoot N)
    (hx : x ∈ earlyColumn N b p \ screenedColumn N p) :
    upperSign N x = if (outerBand N x).card = 0 then 1 else 0 := by
  obtain ⟨hx,h⟩ := mem_sdiff.mp hx
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  have ht := (mem_filter.mp ha).1
  have hm : x ∉ headRows N N.sqrt := fun hh => h (mem_filter.mpr ⟨hh,hd⟩)
  have hk : 0 < (lowerBand N.sqrt x).card :=
    Nat.pos_of_ne_zero (mt (first_short_iff ht).mp hm)
  obtain ⟨q,hq⟩ := card_pos.mp hk
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  have h1 : q ∈ lowerBand (gridRoot N) x :=
    mem_filter.mpr ⟨hq,hq'.trans (outer_cut_ge N)⟩
  have h2 : p ∈ lowerBand (gridRoot N) x :=
    mem_filter.mpr ⟨(proper_read_on_shell ht).mpr ⟨hp,hz.trans (grid_root_le N),hd⟩,hz⟩
  have h3 := two_lower_sign hb ha (one_lt_card.mpr ⟨q,h1,p,h2,(hq'.trans_lt hs).ne⟩)
  rcases Nat.eq_or_lt_of_le (Nat.zero_le (outerBand N x).card) with h0|h0
  · simp [upperSign,←h0]
  simp [upperSign,le_antisymm h3 h0]

theorem charge_refund (hn : 4 ≤ N) (hb : N < (b+1)^3) (hbs : b ≤ N.sqrt)
    (hs : N.sqrt < p) (hp : p.Prime) (hz : p ≤ gridRoot N) :
    earlyCharge N b p = fixedCharge N p +
      (((earlyColumn N b p \ screenedColumn N p).filter
        fun x => (outerBand N x).card = 0).card:ℤ) := by
  have hs' : screenedColumn N p ⊆ earlyColumn N b p := filter_subset_filter _ (row_subset hbs)
  have hu := sum_sdiff hs' (f := upperSign N)
  rw [sum_congr rfl (fun _ hx => deleted_sign hb hs hp hz hx),sum_boole,
    sum_congr (s₁:=screenedColumn N p) rfl
      (fun _ hx => upperSign_grid hn (mem_filter.mp hx).1)] at hu
  exact hu.symm.trans (add_comm ..)

theorem charge_interval (hn : 4 ≤ N) (hb : N < (b+1)^3) (hbs : b ≤ N.sqrt)
    (hs : N.sqrt < p) (hp : p.Prime) (hz : p ≤ gridRoot N) :
    -debitMass N b p ≤ fixedCharge N p ∧ fixedCharge N p ≤ earlyCharge N b p := by
  constructor
  · have hs' : screenedColumn N p ⊆ earlyColumn N b p := filter_subset_filter _ (row_subset hbs)
    apply neg_le.mp
    rw [fixedCharge,←sum_neg_distrib]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs'
      (f:=fun x => max (-upperSign N x) 0) (fun _ _ _ => le_max_right ..))
    apply sum_le_sum
    intro x hx
    rw [upperSign_grid hn (mem_filter.mp hx).1]
    exact le_max_left ..
  rw [charge_refund hn hb hbs hs hp hz]
  exact le_add_of_nonneg_right (by positivity)

def earlyMoment (N b : ℕ) : ℤ :=
  ∑ t ∈ Ico N.sqrt (gridRoot N), (t:ℤ)*earlyCharge N b (t+1)^2

def reversalPrice (N b : ℕ) : ℤ :=
  ∑ t ∈ Ico N.sqrt (gridRoot N),
    (t:ℤ) * max (debitMass N b (t+1)^2 - earlyCharge N b (t+1)^2) 0

theorem lifted_moment_le (hn : 4 ≤ N) (hb : N < (b+1)^3) (hbs : b ≤ N.sqrt) :
    fixedMoment N N.sqrt ≤ earlyMoment N b + reversalPrice N b := by
  rw [earlyMoment,reversalPrice,←sum_add_distrib]
  apply sum_le_sum
  intro t ht
  obtain ⟨l,r⟩ := mem_Ico.mp ht
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
  by_cases hp : (t+1).Prime
  · obtain ⟨ha,hc⟩ := charge_interval hn hb hbs (Nat.succ_le_succ l) hp r
    rcases le_total 0 (fixedCharge N (t+1)) with hd|hd
    · exact (pow_le_pow_left₀ hd hc 2).trans (le_add_of_nonneg_right (le_max_right ..))
    have he := pow_le_pow_left₀ (neg_nonneg.mpr hd) (neg_le.mp ha) 2
    rw [neg_sq] at he
    exact he.trans (by linarith only [le_max_left (debitMass N b (t+1)^2 - earlyCharge N b (t+1)^2) 0])
  rw [charge_composite_zero hn l r hp,zero_pow (by norm_num : 2 ≠ 0)]
  exact add_nonneg (sq_nonneg _) (le_max_right ..)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
