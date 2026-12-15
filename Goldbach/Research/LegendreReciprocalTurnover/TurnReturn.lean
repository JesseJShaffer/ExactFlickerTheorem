import Goldbach.Research.LegendreReciprocalTurnover.TurnSplit
import Goldbach.Research.LegendreReciprocalTurnover.TurnNegative
import Goldbach.Research.LegendreReciprocalTurnover.TurnTiles
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N b W x v : ℕ}

theorem cube_separation (hb : N < (b+1)^3) :
    icbrtNat (N*N+2*N) < (b+1)^2 := by
  have h : N*N+2*N < ((b+1)^2)^3 := calc
    _ < (N+1)^2 := by nlinarith
    _ ≤ ((b+1)^3)^2 := Nat.pow_le_pow_left hb _
    _ = _ := by rw [←pow_mul,←pow_mul]
  exact lt_of_not_ge fun he => h.not_ge ((Nat.pow_le_pow_left he 3).trans (icbrtNat_spec _).1)

/-- Both factors on the long side can be generated using only the b-bank. -/
theorem lower_labels_from_head (hb : N < (b+1)^3) (hl : b ≤ N.sqrt) :
    gapPrimes N.sqrt (icbrtNat (N*N+2*N)) =
      (Ioc N.sqrt (icbrtNat (N*N+2*N))).filter (isZRough b) := by
  ext p
  rw [gapPrimes,mem_filter,mem_filter]
  apply and_congr_right
  intro hi
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
  constructor
  · intro hp
    refine above_bank_iff.mpr fun r hr hd => ?_
    rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp hd]
    exact hl.trans_lt h1
  intro hr
  by_contra hn
  have hm := Nat.minFac_sq_le_self (Nat.zero_lt_of_lt h1) hn
  have hp : 1 < p := by
    have he : (b+1)^2 ≤ p → False := (h2.trans_lt (cube_separation hb)).not_ge
    by_contra! h
    have hh : b = 0 := by linarith
    apply he
    rw [hh]
    norm_num; linarith
  exact (h2.trans_lt (cube_separation hb)).not_ge
    ((Nat.pow_le_pow_left (above_head hp hr) 2).trans hm)

theorem slot_loss (hb : N < (b+1)^3) (hw : b ≤ N.sqrt) (hv : v ∈ splitSlots N W b) :
    let d := decodedShort N v
    d*v ∈ pairLoss N b (pulse1Survivors W N b) ∧ bankPart N.sqrt (d*v) = d := by
  intro d
  obtain ⟨hh,⟨p,q⟩,hs,hsq⟩ := mem_filter.mp hv
  obtain ⟨ha,hl,ht,hr,hu⟩ := mem_filter.mp hh
  obtain ⟨he,hp,hq⟩ := mem_properSplits.mp hs
  change p*q = d at he
  change 1 < p at hp
  change p < q at hq
  change q ≤ N.sqrt at hsq
  change isZRough b d at hr
  change v ∈ reciprocalTile N W d at hu
  have hd := Nat.mul_pos (Nat.zero_lt_of_lt hp) (Nat.zero_lt_of_lt hq)
  have hc : (b+1)^2 ≤ p*q := by rw [he]; exact hl
  have ht' : p*q ≤ N := (Nat.mul_le_mul (hq.le.trans hsq) hsq).trans (Nat.sqrt_le N)
  have hr' : isZRough b (p*q) := by rwa [he]
  have h := factor_forced hp (hp.trans hq) (ht'.trans_lt hb) hr'
  have hp' : p ∈ gapPrimes b N.sqrt := mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨above_bank_iff.mp hr' _ h.1 (dvd_mul_right _ _),hq.le.trans hsq⟩,h.1⟩
  have hq' : q ∈ gapPrimes b N.sqrt := mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨above_bank_iff.mp hr' _ h.2 (dvd_mul_left _ _),hsq⟩,h.2⟩
  rw [←he] at hu ⊢
  obtain ⟨hx,hpW,hvW⟩ := (tile_read hd).mp hu
  have hc' := lower_product_clear ha
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hx,
    Nat.coprime_mul_iff_left.mpr ⟨hpW,hvW⟩⟩,bilateral_read.mpr ⟨hr',?_⟩⟩,
    one_lt_card.mpr ⟨p,mem_filter.mpr ⟨hp',(dvd_mul_right p q).trans (dvd_mul_right _ _)⟩,
      q,mem_filter.mpr ⟨hq',(dvd_mul_left q p).trans (dvd_mul_right _ _)⟩,hq.ne⟩,?_⟩,
    bank_of_split hx hp' hq' hq.ne hc'⟩
  · exact above_bank_iff.mpr fun r hpr hdr => hw.trans_lt (above_bank_iff.mp hc' r hpr hdr)
  rw [lower_product_value hx hp' hq' hq.ne ((cube_separation hb).trans_le hc) ha]
  norm_num

theorem split_loss_exact (hW : 2 ∣ W) (hb : N < (b+1)^3) (hw : b ≤ N.sqrt) :
    (pairLoss N b (pulse1Survivors W N b)).card = (splitSlots N W b).card := by
  apply card_bij' (fun x _ => x / bankPart N.sqrt x) (fun v _ => decodedShort N v*v)
  · intro a ha
    obtain ⟨ha,hh,hv⟩ := mem_filter.mp ha
    obtain ⟨ha,hr⟩ := mem_filter.mp ha
    obtain ⟨hs,hu⟩ := mem_filter.mp ha
    exact decoded_loss hs hu hW hr hb hh hv
  · exact fun a h => (slot_loss hb hw h).1
  · intro a ha
    obtain ⟨ha,hh,hv⟩ := mem_filter.mp ha
    obtain ⟨ha,hr⟩ := mem_filter.mp ha
    obtain ⟨hs,hu⟩ := mem_filter.mp ha
    exact (negative_slot hs hu hW hr hb hh hv).2.2
  intro a ha
  have h := slot_loss hb hw ha
  have he := (mem_filter.mp (mem_filter.mp (mem_filter.mp h.1).1).1).1
  have hd := Nat.pos_of_mul_pos_right (Nat.one_le_of_lt (mem_Ioc.mp he).1)
  rw [h.2,Nat.mul_div_cancel_left a hd]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
