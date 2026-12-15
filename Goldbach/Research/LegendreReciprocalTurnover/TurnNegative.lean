import Goldbach.Research.LegendreReciprocalTurnover.TurnSigns
import Goldbach.Research.LegendreReciprocalTurnover.TurnDepth
import Goldbach.Research.LegendreReciprocalTurnover.TurnTiles
import Goldbach.Research.LegendreReciprocalTurnover.TurnColumns

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

/-- The only labels used to construct this price are at most the shell cube root.
    No test for a small semiprime is made on the decoded coordinate. -/
def lowerProducts (N : ℕ) :=
  let L := gapPrimes N.sqrt (icbrtNat (N*N+2*N))
  ((L ×ˢ L).filter fun z => z.1 < z.2).image fun z => z.1*z.2

def returnSlots (N W b : ℕ) :=
  (lowerProducts N).filter fun v =>
    let d := oddClip ((N*N+2*N)/v)
    (b+1)^2 ≤ d ∧ d ≤ N.sqrt*N.sqrt ∧ isZRough b d ∧ v ∈ reciprocalTile N W d

def pairLoss (N b : ℕ) (A : Finset ℕ) :=
  A.filter fun x => 1 < (struckLabels (gapPrimes b N.sqrt) x).card ∧ tileValue N x < 0

variable {N W b x : ℕ} {A : Finset ℕ}

theorem negative_slot (hx : x ∈ shellSet N) (hw : x.Coprime W) (hW : 2 ∣ W)
    (hr : isZRough b x) (hb : N < (b+1)^3)
    (hk : 1 < (struckLabels (gapPrimes b N.sqrt) x).card) (hv : tileValue N x < 0) :
    let v := x / bankPart N.sqrt x
    tileValue N x = -1 ∧ v ∈ returnSlots N W b ∧ oddClip ((N*N+2*N)/v)*v = x := by
  intro v
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hk
  obtain ⟨hp,dp⟩ := mem_filter.mp hp
  obtain ⟨hq,dq⟩ := mem_filter.mp hq
  have hcp := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne
  have hd := hcp.mul_dvd_of_dvd_of_dvd dp dq
  have he := (pair_bank_column hx hr hb hp hq hne hd hv.ne).1
  have hh : p*q*v = x := by
    unfold v
    rw [he,Nat.mul_div_cancel' hd]
  obtain ⟨hg,_,hc,_⟩ := pair_placed hx hw hW hr hb hp hq hne hh hv.ne
  rcases pair_charge_cases hx hr hb hp hq hne hh hv.ne with h|h
  · exact (hv.not_ge (h.2.2 ▸ (by norm_num : (0:ℤ) ≤ 1))).elim
  obtain ⟨a,c,pa,pc,ha,hac,hz,hv',hm⟩ := h
  have hL : v ∈ lowerProducts N :=
    mem_image.mpr ⟨(a,c),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha,hac.le.trans hz⟩,pa⟩,
       mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha.trans hac,hz⟩,pc⟩⟩,hac⟩,hv'.symm⟩
  refine ⟨hm,mem_filter.mpr ⟨hL,?_⟩,by rwa [hc]⟩
  dsimp only
  rw [hc,sq]
  have hp' := mem_Ioc.mp (mem_filter.mp hp).1
  have hq' := mem_Ioc.mp (mem_filter.mp hq).1
  exact ⟨Nat.mul_le_mul hp'.1 hq'.1,Nat.mul_le_mul hp'.2 hq'.2,
    (bilateral_read.mp (hh.symm ▸ hr : isZRough b (p*q*v))).1,hg⟩

/-- One globally decoded short coordinate for each long product, even when
    the label sets overlap between different pairs. -/
theorem loss_injection (hW : 2 ∣ W) (hb : N < (b+1)^3)
    (ha : ∀ x ∈ A, x ∈ shellSet N ∧ x.Coprime W ∧ isZRough b x) :
    (pairLoss N b A).card ≤ (returnSlots N W b).card := by
  have he (x : ℕ) (hx : x ∈ pairLoss N b A) := by
    obtain ⟨hm,hh,hv⟩ := mem_filter.mp hx
    obtain ⟨hs,hw,hr⟩ := ha x hm
    exact negative_slot hs hw hW hr hb hh hv
  apply card_le_card_of_injOn (fun x => x / bankPart N.sqrt x)
  · exact fun a h => (he a h).2.1
  intro a ha' c hc' h
  change a / bankPart N.sqrt a = c / bankPart N.sqrt c at h
  have ht := (he a ha').2.2
  rw [h] at ht
  exact ht.symm.trans (he c hc').2.2

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
