import ContactPriorPrice
import TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalSourceBands
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge
import LimitsAndBounds.LPFownershipRules
import LegendreClosure.KorialFTDMFilterBank

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open LimitsAndBounds.LPFownershipRules LegendreClosure.KorialFTDMFilterBank
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

/-- Retain the original shell addresses and advance only the first-owner clock. -/
def ownerRest (A : Finset ℕ) (t : ℕ) := A.filter (t < lpfOf ·)

variable {A : Finset ℕ} {N b y p : ℕ}

theorem owner_sweep_tick (A : Finset ℕ) (p : ℕ) :
    (ownerRest A (p+1)).card + (priorOwner A (p+1)).card = (ownerRest A p).card := by
  have he : ownerRest A (p+1) = (ownerRest A p).filter (fun x => ¬ lpfOf x = p+1) := by
    ext x
    simp only [ownerRest,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,Nat.lt_of_succ_lt h.2⟩,h.2.ne'⟩,
      fun h => ⟨h.1.1,lt_of_le_of_ne h.1.2 (Ne.symm h.2)⟩⟩
  have hf : priorOwner A (p+1) = (ownerRest A p).filter (fun x => lpfOf x = p+1) := by
    ext x
    simp only [ownerRest,priorOwner,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,by rw [h.2]; exact Nat.lt_succ_self _⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [he,hf,add_comm,card_filter_add_card_filter_not]

theorem owner_sweep_prime (ha : A ⊆ shellSet N) {x : ℕ} (hx : x ∈ A) :
    (lpfOf x).Prime :=
  Nat.minFac_prime (show 1 < x from (shell_bounds (ha hx)).1).ne'

theorem owner_sweep_skip (ha : A ⊆ shellSet N) (hp : ¬p.Prime) :
    priorOwner A p = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact hp (he ▸ owner_sweep_prime ha hx)

theorem owner_sweep_strike (hp : p.Prime) (A : Finset ℕ) :
    priorOwner A p = strikeOn (ownerRest A (p-1)) p := by
  ext x
  simp only [priorOwner,strikeOn,ownerRest,mem_filter]
  refine ⟨fun h => ⟨⟨h.1,by rw [h.2]; exact Nat.sub_lt hp.pos Nat.one_pos⟩,
    h.2 ▸ (Nat.minFac_dvd x : lpfOf x ∣ x)⟩,fun h => ⟨h.1.1,?_⟩⟩
  exact le_antisymm (Nat.minFac_le_of_dvd hp.two_le h.2)
    (by have ho := h.1.2; rw [←Nat.sub_add_cancel hp.pos]; exact ho)

theorem owner_sweep_compensation (hp : p.Prime) (A : Finset ℕ) :
    (p:ℤ)*(priorOwner A p).card - (ownerRest A (p-1)).card =
      ∑ x ∈ ownerRest A (p-1), wOrthZ p x := by
  have hc := compensation_channel (fun _ => 1) (ownerRest A (p-1)) p
  rw [owner_sweep_strike hp]
  simp only [compensation,strikeMass,sum_const,nsmul_eq_mul,mul_one,sum_neg_distrib] at hc
  linarith only [hc]

theorem owner_sweep_start (ha : A ⊆ rootWindow N b y) : ownerRest A b = A := by
  apply filter_true_of_mem
  intro x hx
  exact above_bank_iff.mp (mem_filter.mp (ha hx)).2.1 _ (owner_sweep_prime
    (fun _ h => (mem_filter.mp (ha h)).1) hx) (Nat.minFac_dvd x)

theorem owner_sweep_end (ha : A ⊆ rootWindow N b y) (hy : y ≤ N) :
    ownerRest A y = A.filter Nat.Prime := by
  apply filter_congr
  intro x hx
  have hs := (mem_filter.mp (ha hx)).1
  constructor
  · intro hl
    by_contra hn
    have ht := mt (actualProperSources_empty_iff_prime (shell_bounds hs).1).mp hn
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr ht
    obtain ⟨hp,le,hd⟩ := (proper_read_on_shell hs).mp hp
    exact hl.not_ge ((Nat.minFac_le_of_dvd hp.two_le hd).trans
      (window_source (ha hx) hp hd le).2)
  intro hp
  rw [lpfOf,hp.minFac_eq]
  have ht := (mem_Ioc.mp hs).1
  rw [←sq] at ht
  exact lt_of_le_of_lt (hy.trans (Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) N)) ht

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
