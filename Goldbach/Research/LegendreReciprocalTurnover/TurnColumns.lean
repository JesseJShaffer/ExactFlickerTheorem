import Goldbach.Research.LegendreReciprocalTurnover.TurnTiles
import Goldbach.Research.LegendreReciprocalTurnover.TurnResidual
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerPeel
import Goldbach.Research.LegendreWaveSurvival.PaidColumnBackfill

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

variable {N x d v b n W p q : ℕ}

theorem tile_stage_bilateral (hd : 0 < d) (hv : v ∈ reciprocalTile N (genPrimorial n) d) :
    isZRough (genPrimeAt (n+1)-1) d ∧ isZRough (genPrimeAt (n+1)-1) v :=
  ⟨cofactor_head_clear ((tile_read hd).mp hv).2.1,
   cofactor_head_clear ((tile_read hd).mp hv).2.2⟩

theorem residual_late_label (hx : x ∈ shellSet N) (he : bankPart N.sqrt x*v = x)
    (hp : p.Prime) (hl : N.sqrt < p) : p ∣ x ↔ p ∣ v := by
  have ha : ¬ p ∣ bankPart N.sqrt x := fun h =>
    hl.not_ge ((bank_support (Nat.one_le_of_lt (mem_Ioc.mp hx).1) hp).mp h).2
  exact ⟨fun h => (hp.dvd_mul.mp (he.symm ▸ h)).resolve_left ha,
    fun h => he ▸ dvd_mul_of_dvd_right h _⟩

theorem pair_bank_column (hx : x ∈ shellSet N) (hr : isZRough b x)
    (hb : N < (b+1)^3) (hp : p ∈ gapPrimes b N.sqrt)
    (hq : q ∈ gapPrimes b N.sqrt) (hne : p ≠ q) (hd : p*q ∣ x)
    (hv : tileValue N x ≠ 0) :
    bankPart N.sqrt x = p*q ∧ icbrtNat (N*N+2*N) < p*q := by
  have h1 := Nat.one_le_of_lt (mem_Ioc.mp hx).1
  have hD := bank_dvd N.sqrt h1
  have ht : bankPart N.sqrt x ≤ N := le_of_not_gt fun h =>
    hv (by rw [tileValue,ite_eq_right h.not_ge])
  obtain ⟨ap,pp⟩ := mem_filter.mp hp
  obtain ⟨aq,pq⟩ := mem_filter.mp hq
  have hd' := ((Nat.coprime_primes pp pq).mpr hne).mul_dvd_of_dvd_of_dvd
    ((bank_support h1 pp).mpr ⟨(dvd_mul_right p q).trans hd,(mem_Ioc.mp ap).2⟩)
    ((bank_support h1 pq).mpr ⟨(dvd_mul_left q p).trans hd,(mem_Ioc.mp aq).2⟩)
  have hm : (b+1)^2 ≤ p*q := by
    rw [sq]; exact Nat.mul_le_mul (mem_Ioc.mp ap).1 (mem_Ioc.mp aq).1
  constructor
  · obtain ⟨a,he⟩ := hd'
    have hpos : 0 < a := Nat.pos_of_mul_pos_left
      (he ▸ Nat.pos_of_dvd_of_pos hD h1 : 0 < p*q*a)
    have h2 : a = 1 := le_antisymm (le_of_not_gt fun h => by
      have ha := above_bank_iff.mp hr _ (Nat.minFac_prime h.ne')
        ((Nat.minFac_dvd a).trans ((dvd_mul_left a (p*q)).trans (he ▸ hD)))
      have hg := Nat.mul_le_mul hm (show b+1 ≤ a from ha.trans_le (Nat.minFac_le hpos))
      rw [←pow_succ,←he] at hg
      exact hb.not_ge (hg.trans ht)) hpos
    rwa [h2,mul_one] at he
  have ht' : N*N+2*N < (p*q)^3 := calc
    _ < (N+1)^2 := by nlinarith
    _ ≤ ((b+1)^3)^2 := Nat.pow_le_pow_left hb _
    _ = ((b+1)^2)^3 := by rw [← pow_mul,← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hm _
  exact lt_of_not_ge fun h =>
    ht'.not_ge ((Nat.pow_le_pow_left h 3).trans (icbrtNat_spec _).1)

theorem column_factor_limits (hx : x ∈ shellSet N) (he : bankPart N.sqrt x = d)
    (h : d*v = x) (hl : icbrtNat (N*N+2*N) < d) (ht : d ≤ N) :
    N < v ∧ v < (icbrtNat (N*N+2*N)+1)^2 ∧ v < (N.sqrt+1)^3 ∧ isZRough N.sqrt v := by
  have hd := Nat.zero_lt_of_lt hl
  have hr := bank_residual_clear N.sqrt (Nat.one_le_of_lt (mem_Ioc.mp hx).1)
  rw [he,←h,Nat.mul_div_cancel_left _ hd] at hr
  have hv : N < v := (reciprocal_shell_cut (show d*v ∈ shellSet N by rwa [h])).mp ht
  refine ⟨hv,?_,?_,hr⟩
  · by_contra! ha
    have hb := Nat.mul_le_mul hl ha
    rw [←pow_succ',h] at hb
    exact (icbrtNat_spec _).2.not_ge (hb.trans (mem_Ioc.mp hx).2)
  have hw := (outer_cut_ge N).trans_lt hl
  have hc : N+1 ≤ (N.sqrt+1)*(N.sqrt+1) := Nat.lt_succ_sqrt N
  have hu : x < (N.sqrt+1)^4 := calc
    x < (N+1)*(N+1) := lt_of_le_of_lt (mem_Ioc.mp hx).2 (by nlinarith)
    _ ≤ _ := (Nat.mul_le_mul hc hc).trans (by apply le_of_eq; ring)
  exact lt_of_not_ge fun ha => hu.not_ge (by rw [pow_succ',←h]; exact Nat.mul_le_mul hw ha)

/-- The sign computation on two strikes is paid on exactly one odd
    reciprocal tile, including the case of a repeated residual label. -/
theorem pair_placed (hx : x ∈ shellSet N) (hw : x.Coprime W) (hW : 2 ∣ W)
    (hr : isZRough b x) (hb : N < (b+1)^3) (hp : p ∈ gapPrimes b N.sqrt)
    (hq : q ∈ gapPrimes b N.sqrt) (hne : p ≠ q) (h : p*q*v = x)
    (hv : tileValue N x ≠ 0) :
    v ∈ reciprocalTile N W (p*q) ∧ N < v ∧ oddClip ((N*N+2*N)/v) = p*q ∧
    v < (N.sqrt+1)^3 ∧ isZRough N.sqrt v := by
  obtain ⟨he,hl⟩ := pair_bank_column hx hr hb hp hq hne ⟨_,h.symm⟩ hv
  have ht := (Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp hp).1).2
    (mem_Ioc.mp (mem_filter.mp hq).1).2).trans (Nat.sqrt_le N)
  have hd := Nat.zero_lt_of_lt hl
  have hu : v ∈ reciprocalTile N W (p*q) :=
    (tile_read hd).mpr ⟨by rwa [h],Nat.coprime_mul_iff_left.mp (by rwa [h])⟩
  exact ⟨hu,(tile_decode hW hd ht hu).1,(tile_decode hW hd ht hu).2,
    (column_factor_limits hx he h hl ht).2.2⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
