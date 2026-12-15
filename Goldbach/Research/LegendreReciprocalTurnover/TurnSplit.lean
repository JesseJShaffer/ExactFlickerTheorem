import Goldbach.Research.LegendreReciprocalTurnover.TurnNegative
import Goldbach.Research.LegendreReciprocalTurnover.TurnSigns
import Goldbach.Research.LegendreReciprocalTurnover.TurnColumns
import Goldbach.Research.CubicRSC.NestingDollRSC

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

def decodedShort (N v : ℕ) := oddClip ((N*N+2*N)/v)

def splitSlots (N W b : ℕ) :=
  (returnSlots N W b).filter (fun v =>
    ∃ t ∈ properSplits (decodedShort N v), t.2 ≤ N.sqrt)

variable {N W b p q v x : ℕ}

theorem decoded_loss (hx : x ∈ shellSet N) (hw : x.Coprime W) (hW : 2 ∣ W)
    (hr : isZRough b x) (hb : N < (b+1)^3)
    (hk : 1 < (struckLabels (gapPrimes b N.sqrt) x).card) (hv : tileValue N x < 0) :
    x / bankPart N.sqrt x ∈ splitSlots N W b := by
  obtain ⟨_,hs,he⟩ := negative_slot hx hw hW hr hb hk hv
  refine mem_filter.mpr ⟨hs,?_⟩
  have h1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have h2 := Nat.mul_div_cancel' (bank_dvd N.sqrt h1)
  have ht : decodedShort N (x / bankPart N.sqrt x) = bankPart N.sqrt x :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left (h2.symm ▸ h1 :
      0 < bankPart N.sqrt x * (x / bankPart N.sqrt x))) (he.trans h2.symm)
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hk
  obtain ⟨hp,dp⟩ := mem_filter.mp hp
  obtain ⟨hq,dq⟩ := mem_filter.mp hq
  have hcp := (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne
  rw [ht,(pair_bank_column hx hr hb hp hq hne (hcp.mul_dvd_of_dvd_of_dvd dp dq) hv.ne).1]
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact ⟨(p,q),mem_properSplits.mpr ⟨rfl,(mem_filter.mp hp).2.one_lt,hl⟩,
      (mem_Ioc.mp (mem_filter.mp hq).1).2⟩
  exact ⟨(q,p),mem_properSplits.mpr ⟨mul_comm _ _,(mem_filter.mp hq).2.one_lt,hl⟩,
    (mem_Ioc.mp (mem_filter.mp hp).1).2⟩

theorem bank_of_split (hx : p*q*v ∈ shellSet N)
    (hp : p ∈ gapPrimes b N.sqrt) (hq : q ∈ gapPrimes b N.sqrt)
    (hne : p ≠ q) (hr : isZRough N.sqrt v) :
    bankPart N.sqrt (p*q*v) = p*q := by
  have h1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hc : (bankPart N.sqrt (p*q*v)).Coprime v :=
    Nat.coprime_of_dvd fun r pr hd hdv =>
      (above_bank_iff.mp hr r pr hdv).not_ge ((bank_support h1 pr).mp hd).2
  apply Nat.dvd_antisymm (hc.dvd_of_dvd_mul_right (bank_dvd _ h1))
  obtain ⟨ap,pp⟩ := mem_filter.mp hp
  obtain ⟨aq,pq⟩ := mem_filter.mp hq
  exact ((Nat.coprime_primes pp pq).mpr hne).mul_dvd_of_dvd_of_dvd
    ((bank_support h1 pp).mpr ⟨(dvd_mul_right p q).trans (dvd_mul_right _ _),(mem_Ioc.mp ap).2⟩)
    ((bank_support h1 pq).mpr ⟨(dvd_mul_left q p).trans (dvd_mul_right _ _),(mem_Ioc.mp aq).2⟩)

theorem lower_product_clear (hv : v ∈ lowerProducts N) : isZRough N.sqrt v := by
  obtain ⟨⟨a,c⟩,h,rfl⟩ := mem_image.mp hv
  obtain ⟨ha,hc⟩ := mem_product.mp (mem_filter.mp h).1
  have H (r : ℕ) (hr : r ∈ gapPrimes N.sqrt (icbrtNat (N*N+2*N))) : isZRough N.sqrt r := by
    apply above_bank_iff.mpr
    intro t ht hd
    rw [(Nat.prime_dvd_prime_iff_eq ht (mem_filter.mp hr).2).mp hd]
    exact (mem_Ioc.mp (mem_filter.mp hr).1).1
  exact bilateral_read.mpr ⟨H a ha,H c hc⟩

theorem lower_product_value (hx : p*q*v ∈ shellSet N)
    (hp : p ∈ gapPrimes b N.sqrt) (hq : q ∈ gapPrimes b N.sqrt) (hne : p ≠ q)
    (hl : icbrtNat (N*N+2*N) < p*q) (hv : v ∈ lowerProducts N) :
    tileValue N (p*q*v) = -1 := by
  have hr := lower_product_clear hv
  have he := bank_of_split hx hp hq hne hr
  have ht := (Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp hp).1).2
    (mem_Ioc.mp (mem_filter.mp hq).1).2).trans (Nat.sqrt_le N)
  have hu := (column_factor_limits hx he rfl hl ht).2.2.1
  obtain ⟨⟨a,c⟩,h,hv'⟩ := mem_image.mp hv
  obtain ⟨hmem,hac⟩ := mem_filter.mp h
  obtain ⟨ha,hc⟩ := mem_product.mp hmem
  change a*c = v at hv'
  have H (r : ℕ) (h : r ∈ gapPrimes N.sqrt (icbrtNat (N*N+2*N))) (hd : r ∣ v) :
      r ∈ innerBand N (p*q*v) := by
    obtain ⟨hi,pr⟩ := mem_filter.mp h
    obtain ⟨hr1,hr2⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(proper_read_on_shell hx).mpr
      ⟨pr,hr2.trans (hl.le.trans ht),dvd_mul_of_dvd_right hd _⟩,hr2⟩,hr1⟩
  have h1 := H a ha ⟨c,hv'.symm⟩
  have h2 := H c hc ⟨a,hv'.symm.trans (mul_comm _ _)⟩
  have hne' : a ≠ c := (show a < c from hac).ne
  obtain ⟨_,hi,ho⟩ := inner_pair_exact hx (by rw [he]) hu hr h1 h2 hne'
  rw [tileValue,ite_eq_left (he.trans_le ht),lateValue,hi,ho,card_pair hne']
  norm_num

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
