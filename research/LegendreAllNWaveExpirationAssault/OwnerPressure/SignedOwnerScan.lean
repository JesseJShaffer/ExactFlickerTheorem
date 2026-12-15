import SignedOwnerRead
import OwnerResidualClock
import ContactPriorPrice
import TurnRelative
import TurnResidual
import TurnSingleton
import TurnHeadOnly
import TurnProjected
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b p r x q : ℕ} {A : Finset ℕ}

def ownerStop (N b : ℕ) := Nat.sqrt ((N*N+2*N)/(b+1))

theorem owner_stop_spec (N b : ℕ) :
    ownerStop N b ≤ N ∧ N*N+2*N < (b+1)*(ownerStop N b+1)^2 := by
  constructor
  · apply Nat.le_of_lt_succ
    rw [ownerStop,Nat.sqrt_lt]
    exact (Nat.div_le_self ..).trans_lt (by nlinarith)
  rw [mul_comm (b+1),←Nat.div_lt_iff_lt_mul (Nat.succ_pos b),sq]
  exact Nat.lt_succ_sqrt _

theorem residual_square_iff (hp : p.Prime) (hr : r.Prime) :
    (Nat.sqrt (p*r))^2 = p*r ↔ p = r := by
  constructor
  · intro h
    have hd : p ∣ (p*r).sqrt := hp.dvd_of_dvd_pow (n:=2) (by rw [h]; exact dvd_mul_right ..)
    have ht : p*p ∣ p*r := h ▸ (show p*p ∣ (p*r).sqrt^2 by
      rw [sq]; exact mul_dvd_mul hd hd)
    exact (Nat.prime_dvd_prime_iff_eq hp hr).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos ht)
  rintro rfl
  rw [Nat.sqrt_eq,sq]

/-- Only test the residual on a singleton lower bank. A repeated upper
    strike has one label. Distinct upper strikes have two. -/
def shortReturn (N b q x : ℕ) : ℤ :=
  if shellBank N x = q then
    if isZRough (ownerStop N b) (x/q) then 0
    else if (Nat.sqrt (x/q))^2 = x/q then 1 else 2
  else 0

theorem short_return_exact (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hq : q ∈ gapPrimes b N.sqrt) (hd : q ∣ x) :
    shortReturn N b q x = singleReturn N q x := by
  obtain ⟨hi,pq⟩ := mem_filter.mp hq
  obtain ⟨hl,hw⟩ := mem_Ioc.mp hi
  unfold shortReturn singleReturn
  by_cases he : shellBank N x = q
  · rw [ite_eq_left he,ite_eq_left he]
    have heq := he
    unfold shellBank at heq
    obtain ⟨hc,ht⟩ := owner_stop_spec N b
    have H := owner_residual_iff (y:=icbrtNat (N*N+2*N)) hx hc
      (ht.trans_le (Nat.mul_le_mul_right _ (hl.trans_eq heq.symm)))
    rw [heq] at H
    have hv : N < x/q := (reciprocal_shell_cut
      (show q*(x/q) ∈ shellSet N by rwa [Nat.mul_div_cancel' hd])).mp
      (hw.trans (Nat.sqrt_le_self _))
    have hne : 1 < x/q := (pq.one_lt.trans_le (hw.trans (Nat.sqrt_le_self _))).trans hv
    have he' : (outerBand N x).card = 0 ↔ isZRough (ownerStop N b) (x/q) := by
      simpa only [outerBand,hne.ne',false_or,hv,true_and] using H
    by_cases hz : isZRough (ownerStop N b) (x/q)
    · rw [ite_eq_left hz,he'.mpr hz,Int.natCast_zero]
    rw [ite_eq_right hz]
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero (mt he'.mp hz))
    obtain ⟨pp,_,_,r,pr,_,hs,hf⟩ := projected_strike_shape hx hr hb (he.le.trans hw) hp
    have hs' : x/q = p*r := by rw [hs,he,Nat.mul_div_cancel_left _ pq.pos]
    have ho := (hf.resolve_left fun h => pq.ne_one (he.symm.trans h.1)).2.2.2
    simp only [hs',residual_square_iff pp pr,ho]
    by_cases e : p = r
    · simp [e]
    simp [e]
  rw [ite_eq_right he,ite_eq_right he]

theorem signed_owner_short_read (ha : A ⊆ pulse1Survivors 2 N b)
    (hb : N < (b+1)^3) (h1 : 1 ≤ b) (hw : b ≤ N.sqrt) (hq : q ∈ gapPrimes b N.sqrt) :
    signedOwnerRead N A q =
      ∑ x ∈ priorOwner A q, (lowerSign N x - shortReturn N b q x) := by
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx,hd⟩ := mem_filter.mp (prior_owner_support _ _ hx)
  obtain ⟨hu,hr⟩ := mem_filter.mp (ha hx)
  have hs := (mem_filter.mp hu).1
  rw [short_return_exact hs hr hb hq hd,eq_sub_iff_add_eq]
  simpa only [singleReturn,short_owner_iff hs hr hb hq hd] using
    projected_sign hs hr hb h1 hw

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
