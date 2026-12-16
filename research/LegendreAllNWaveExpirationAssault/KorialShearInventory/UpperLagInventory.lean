import LagOwnerSplit
import ComplementLag
import PairExposure
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.PowerBitmapClock.PowerStretchBackfill

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset PowerBitmapAndBackfillClock
variable {N b q x y k : ℕ}

def upperLagStarts (N b q k : ℕ) :=
  (strikeOn (headRows N b) q).filter fun x => x+2*q*k ∈ headRows N b

theorem upper_lag_bounds (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ gridRoot N)
    (hq : q ∈ gapPrimes (gridRoot N) N) (hx : x ∈ strikeOn (headRows N b) q)
    (hy : y ∈ strikeOn (headRows N b) q) (h : x < y) :
    ∃ k ∈ Icc 1 b, y = x+2*q*k ∧ q*k < N := by
  obtain ⟨ha,dx⟩ := mem_filter.mp hx
  obtain ⟨ha',dy⟩ := mem_filter.mp hy
  obtain ⟨d,hd,hn,he⟩ := short_half_distance h2 ha ha' h
  obtain ⟨hz,hN⟩ := mem_Ioc.mp (mem_filter.mp hq).1
  have ht : q ∈ gapPrimes b N := mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hs.trans_lt hz,hN⟩,(mem_filter.mp hq).2⟩
  obtain ⟨k,rfl⟩ := (mem_filter.mp (pair_lag_dvd h2 ht he dx dy)).2
  refine ⟨k,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hd,?_⟩,by rwa [mul_assoc],hn⟩
  apply le_of_not_gt
  intro hk
  exact (paired_cube_cut hb).not_ge ((Nat.mul_le_mul hk hz).trans
    ((mul_comm k q).le.trans hn.le))

/-- No residual factor, including an exterior one, can be common to the two endpoints. -/
theorem upper_lag_coprime (h2 : 2 ≤ b) (hk : k ∈ Icc 1 b)
    (hx : x ∈ upperLagStarts N b q k) (hq : 0 < q) :
    Nat.Coprime (x/q) ((x+2*q*k)/q) := by
  obtain ⟨hx,_⟩ := mem_filter.mp hx
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  have he : x+2*q*k = q*(x/q+2*k) := by
    rw [mul_add,Nat.mul_div_cancel' hd]
    ring
  rw [he,Nat.mul_div_cancel_left _ hq,Nat.coprime_self_add_right]
  refine Nat.coprime_of_dvd fun p hp hdx hdk => ?_
  have h := above_bank_iff.mp (mem_filter.mp ha).2 p hp (hdx.trans (Nat.div_dvd_of_dvd hd))
  exact h.not_ge ((hp.dvd_mul.mp hdk).elim (fun e => (Nat.le_of_dvd (by norm_num) e).trans h2)
    (fun e => (Nat.le_of_dvd (mem_Icc.mp hk).1 e).trans (mem_Icc.mp hk).2))

theorem rising_pairs (S : Finset ℕ) :
    S.card * (S.card-1) = 2*(S.offDiag.filter fun a => a.1 < a.2).card := by
  have h : (S.offDiag.filter fun a => a.1 < a.2).card =
      (S.offDiag.filter fun a => ¬a.1 < a.2).card := by
    refine card_nbij Prod.swap ?_ (Prod.swap_injective.injOn) ?_
    · intro a ha
      obtain ⟨ha,hh⟩ := mem_filter.mp ha
      obtain ⟨h1,h2,_⟩ := mem_offDiag.mp ha
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨h2,h1,hh.ne'⟩,hh.not_gt⟩
    intro a ha
    obtain ⟨ha,hh⟩ := mem_filter.mp ha
    obtain ⟨h1,h2,he⟩ := mem_offDiag.mp ha
    exact ⟨a.swap,mem_filter.mpr ⟨mem_offDiag.mpr ⟨h2,h1,he.symm⟩,
      lt_of_le_of_ne (le_of_not_gt hh) he.symm⟩,rfl⟩
  rw [Nat.mul_sub_one,←offDiag_card,two_mul,←card_filter_add_card_filter_not (fun a => a.1 < a.2)]
  exact congrArg (_ + ·) h.symm

theorem upper_lag_pair_count (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ gridRoot N)
    (hq : q ∈ gapPrimes (gridRoot N) N) :
    let T := strikeOn (headRows N b) q
    T.card * (T.card-1) = 2 * ∑ k ∈ Icc 1 b, (upperLagStarts N b q k).card := by
  intro T
  have hq' := (mem_filter.mp hq).2.pos
  rw [rising_pairs,←card_sigma]
  congr 1
  symm
  refine card_bij (fun a _ => (a.2,a.2+2*q*a.1)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨hk,hx⟩ := mem_sigma.mp ha
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    have hk' : 0 < a.1 := (mem_Icc.mp hk).1
    have hl : a.2 < a.2+2*q*a.1 := Nat.lt_add_of_pos_right (by positivity)
    have hd := dvd_add (mem_filter.mp hx).2 (dvd_mul_of_dvd_left (dvd_mul_left q 2) a.1)
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,mem_filter.mpr ⟨hy,hd⟩,hl.ne⟩,hl⟩
  · rintro ⟨k,x⟩ _ ⟨l,y⟩ _ he
    have h := Prod.mk.inj he
    dsimp only at h
    obtain ⟨rfl,h⟩ := h
    have := Nat.eq_of_mul_eq_mul_left (show 0 < 2*q by positivity) (Nat.add_left_cancel h)
    rw [this]
  rintro ⟨x,y⟩ h
  obtain ⟨h,hl⟩ := mem_filter.mp h
  obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h
  obtain ⟨k,hk,he,_⟩ := upper_lag_bounds hb h2 hs hq hx hy hl
  exact ⟨⟨k,x⟩,mem_sigma.mpr ⟨hk,mem_filter.mpr ⟨hx,he ▸ (mem_filter.mp hy).1⟩⟩,Prod.ext rfl he.symm⟩

def upperLagPrice (N b : ℕ) :=
  ∑ k ∈ Icc 1 b, ∑ q ∈ gapPrimes (gridRoot N) N, 2*q*(upperLagStarts N b q k).card

theorem upper_lag_price (hb : N < (b+1)^3) (h2 : 2 ≤ b) (hs : b ≤ gridRoot N) :
    pairExposure (headRows N b) (gapPrimes (gridRoot N) N) (fun _ => 1) =
      upperLagPrice N b := by
  rw [pairExposure,upperLagPrice,sum_comm (s:=Icc 1 b)]
  apply sum_congr rfl
  intro q hq
  have e : netSlots (headRows N b) (fun _ => 1) q = (strikeOn (headRows N b) q).card := by
    simp [netSlots,strikeMass]
  rw [e,upper_lag_pair_count hb h2 hs hq,←mul_sum]
  ring

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
