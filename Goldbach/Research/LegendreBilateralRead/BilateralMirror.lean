import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnProjected
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x b c p d : ℕ}

variable {a v z : ℕ}

def ownerStop (N b : ℕ) := Nat.sqrt ((N*N+2*N)/(b+1))

theorem owner_stop_spec (N b : ℕ) :
    ownerStop N b ≤ N ∧ N*N+2*N < (b+1)*(ownerStop N b+1)^2 := by
  constructor
  · apply Nat.le_of_lt_succ
    rw [ownerStop,Nat.sqrt_lt]
    exact (Nat.div_le_self ..).trans_lt (by nlinarith)
  rw [mul_comm (b+1),←Nat.div_lt_iff_lt_mul (Nat.succ_pos b),sq]
  exact Nat.lt_succ_sqrt _

/-- Scan only the shorter coordinate. An equal pair has no second return. -/
def forwardCells (z c a v : ℕ) :=
  (Ioc z (min a c)).filter fun p => p ∣ v ∧ p ≤ v/p

def mirrorCells (z c a v : ℕ) :=
  (forwardCells z c a v).filter fun p => p < v/p ∧ v/p ≤ c

def mirrorCount (z c a v : ℕ) :=
  (forwardCells z c a v).card + (mirrorCells z c a v).card

theorem forward_mem : p ∈ forwardCells z c a v ↔
    z < p ∧ p ≤ a ∧ p ≤ c ∧ p ∣ v ∧ p ≤ v/p := by
  simp only [forwardCells,mem_filter,mem_Ioc,le_min_iff,and_assoc]

/-- Both clips are imposed before counting. This is exact even in a
    short clip where the partner of an observed strike can be outside. -/
theorem mirror_count_read (hv : 0 < v) :
    mirrorCount z c a v =
      ((Ioc z c).filter (fun p => p ∣ v ∧ z < v/p ∧ min p (v/p) ≤ a)).card := by
  let T := (Ioc z c).filter (fun p => p ∣ v ∧ z < v/p ∧ min p (v/p) ≤ a)
  have hl : forwardCells z c a v = T.filter fun p => p ≤ v/p := by
    ext p
    simp only [forward_mem,T,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨hh,ha,hc,hd,he⟩
      exact ⟨⟨⟨hh,hc⟩,hd,hh.trans_le he,(min_le_left ..).trans ha⟩,he⟩
    rintro ⟨⟨⟨hh,hc⟩,hd,_,ha⟩,he⟩
    exact ⟨hh,(min_eq_left he).symm.trans_le ha,hc,hd,he⟩
  have hr : (mirrorCells z c a v).card = (T.filter fun p => ¬p ≤ v/p).card := by
    refine card_bij' (fun p _ => v/p) (fun p _ => v/p) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp,hlt,hc⟩ := mem_filter.mp hp
      obtain ⟨hz,ha,_,hd,_⟩ := forward_mem.mp hp
      simp only [T,mem_filter,mem_Ioc,Nat.div_div_self hd hv.ne',not_le]
      exact ⟨⟨⟨hz.trans hlt,hc⟩,Nat.div_dvd_of_dvd hd,hz,(min_le_right ..).trans ha⟩,hlt⟩
    · intro p hp
      simp only [T,mem_filter,mem_Ioc,not_le] at hp
      obtain ⟨⟨⟨_,hc⟩,hd,hz,ha⟩,hlt⟩ := hp
      simp only [mirrorCells,mem_filter,forward_mem,Nat.div_div_self hd hv.ne']
      exact ⟨⟨hz,(min_eq_right hlt.le).symm.trans_le ha,hlt.le.trans hc,
        Nat.div_dvd_of_dvd hd,hlt.le⟩,hlt,hc⟩
    · exact fun _ hp => Nat.div_div_self (forward_mem.mp (mem_filter.mp hp).1).2.2.2.1 hv.ne'
    exact fun _ hp => Nat.div_div_self (mem_filter.mp (mem_filter.mp hp).1).2.1 hv.ne'
  unfold mirrorCount
  rw [hr,hl,card_filter_add_card_filter_not]

/-- At a singleton the lower product is too small to supply even one
    false upper digit. Each visible strike therefore divides the residual. -/
theorem single_cells (hx : x ∈ shellSet N) (hr : isZRough b x) (hb : N < (b+1)^3)
    (hc : c ≤ N) (hl : shellBank N x ≤ gridRoot N) :
    clippedOuter N c x =
      (Ioc (gridRoot N) c).filter (fun p => p ∣ x / shellBank N x) := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have h1 : 0 < shellBank N x := Nat.pos_of_dvd_of_pos (bank_dvd _ h0) h0
  ext p
  rw [mem_filter,mem_Ioc]
  constructor
  · intro hp
    obtain ⟨hz,ht,_⟩ := (clipped_outer_mem hx hc).mp hp
    exact ⟨⟨hz,ht⟩,outer_dvd_residue hx (mem_filter.mp hp).1⟩
  rintro ⟨⟨hz,ht⟩,hd⟩
  have hd' : p ∣ x := hd.trans (Nat.div_dvd_of_dvd (bank_dvd _ h0))
  have hp : p.Prime := by
    by_contra hn
    exact hz.not_ge ((Nat.le_of_dvd h1
      (short_composite_absorbed hx hr hb hd' (ht.trans hc) hn)).trans hl)
  exact (clipped_outer_mem hx hc).mpr ⟨hz,ht,hp,hd'⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
