import Goldbach.Research.LegendreShortGrid.ShortRotorSupport
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill
import LimitsAndBounds.LPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open LimitsAndBounds.LPFownershipRules PowerBitmapAndBackfillClock
variable {N b x : ℕ}

/-- Two successive least-prime reads, both inside the lower generated bank. -/
def ownerCross (N x : ℕ) : Prop :=
  let a := lpfOf x
  let q := lpfOf (lpfCofactor x)
  q ≤ gridRoot N ∧ a < q ∧ q < lpfCofactor (lpfCofactor x) ∧ N < a*q

instance ownerCrossDecision (N x : ℕ) : Decidable (ownerCross N x) := by
  unfold ownerCross
  infer_instance

def crossedRows (N b : ℕ) := (headRows N b).filter (ownerCross N)

theorem owner_cross_shape (hx : x ∈ headRows N b) (hh : ownerCross N x) :
    let a := lpfOf x
    let q := lpfOf (lpfCofactor x)
    let v := lpfCofactor (lpfCofactor x)
    a*q*v = x ∧ a.Prime ∧ q.Prime ∧ v.Prime ∧ v ≤ N := by
  obtain ⟨_,ha,hq,hgate⟩ := hh
  let a := lpfOf x
  let q := lpfOf (lpfCofactor x)
  let v := lpfCofactor (lpfCofactor x)
  have hd := (mem_filter.mp hx).1
  have he : a*q*v = x := by
    rw [mul_assoc,lpfOf_mul_lpfCofactor,lpfOf_mul_lpfCofactor]
  have ha0 : a.Prime := Nat.minFac_prime
    (by linarith only [(CubicRSCTrapezoidGrammar.shell_bounds hd).1] : x ≠ 1)
  have hv : 1 < v := ha0.one_lt.trans (ha.trans hq)
  have hvd : v ∣ lpfCofactor x := dvd_trans (dvd_mul_left v q)
    (dvd_of_eq (lpfOf_mul_lpfCofactor _))
  have hq0 : q.Prime := Nat.minFac_prime (by
    intro h
    exact hv.not_ge ((Nat.dvd_one.mp (h ▸ hvd : v ∣ 1)).le))
  have hvN : v ≤ N := le_of_not_gt fun h =>
    hgate.not_ge ((reciprocal_shell_cut (he.symm ▸ hd)).mpr h)
  refine ⟨he,ha0,hq0,?_,hvN⟩
  by_contra hn
  have hv0 := Nat.zero_lt_of_lt hv
  have he' : q ≤ v.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime hv.ne').two_le ((Nat.minFac_dvd v).trans hvd)
  exact hgate.not_ge ((Nat.mul_le_mul (ha.le.trans he') he').trans
    (by simpa only [sq] using (Nat.minFac_sq_le_self hv0 hn).trans hvN))

theorem crossed_no_short (hx : x ∈ headRows N b) (hh : ownerCross N x) :
    shortEdges N b x = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨i,j⟩ h
  obtain ⟨hm,hij,hs⟩ := mem_filter.mp h
  obtain ⟨hi,hj⟩ := mem_product.mp hm
  have ha := (digit_read hi).2.2.2.2
  obtain ⟨pj,_,_,dj,_⟩ := digit_read hj
  have hp := (owner_cross_shape hx hh).2.1
  have dd := pj.dvd_mul.mp (dj.trans (dvd_of_eq (lpfOf_mul_lpfCofactor x).symm))
  have hq := dd.resolve_left (fun he =>
    (ha.trans_lt hij).ne' ((Nat.prime_dvd_prime_iff_eq pj hp).mp he))
  exact hh.2.2.2.not_ge ((Nat.mul_le_mul ha (Nat.minFac_le_of_dvd pj.two_le hq)).trans hs)

theorem crossed_capacity (hx : x ∈ headRows N b) (hh : ownerCross N x) :
    3 ≤ (digitSet N b x).card := by
  obtain ⟨he,pa,pq,pv,hv⟩ := owner_cross_shape hx hh
  obtain ⟨_,ha,hq,_⟩ := hh
  let a := lpfOf x
  let q := lpfOf (lpfCofactor x)
  let v := lpfCofactor (lpfCofactor x)
  have f (p : ℕ) (hp : p.Prime) (h : p ≤ v) (hd : p ∣ a*q*v) : p ∈ digitSet N b x := by
    have hdx := hd.trans (dvd_of_eq he)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨above_bank_iff.mp (mem_filter.mp hx).2 p hp hdx,h.trans hv⟩,hp⟩,hdx⟩
  have hs : ({a,q,v} : Finset ℕ) ⊆ digitSet N b x := by
    refine insert_subset (f a pa (ha.trans hq).le (dvd_mul_of_dvd_left (dvd_mul_right ..) _)) ?_
    refine insert_subset (f q pq hq.le (dvd_mul_of_dvd_left (dvd_mul_left ..) _)) ?_
    exact singleton_subset_iff.mpr (f v pv le_rfl (dvd_mul_left ..))
  have h3 : ({a,q,v} : Finset ℕ).card = 3 := by
    simp only [a,q,v]
    simp [ha.ne,hq.ne,(ha.trans hq).ne]
  exact h3.symm.le.trans (card_le_card hs)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
