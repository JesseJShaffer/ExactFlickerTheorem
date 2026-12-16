import DepthPascal
import Goldbach.Research.LegendreReciprocalBands.ReciprocalDepthRead
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import ReciprocalCuts

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules
variable {N b x d : ℕ}

theorem bank_product_depth (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N)
    (hx : x ∈ headRows N b) (hd : d ∈ bankProductsAt N N x) :
    bigOmega d = 2 ∧ shellBank N d = d ∧ d ∣ x ∧ d ≤ N := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1
  obtain ⟨hi,hv⟩ := mem_filter.mp hd
  obtain ⟨hl,hn⟩ := mem_Ioc.mp hi
  have hd1 := Nat.one_le_of_lt hl
  have hdx := hv.trans (bank_dvd (gridRoot N) h0)
  have hc : isZRough b d := fun p hp h => (mem_filter.mp hx).2 _ hp (h.trans hdx)
  have hv2 : 2 ≤ d := hz.trans_lt hl
  have he (p : ℕ) (hp : p.Prime) (ha : p ∣ d) : p ≤ gridRoot N :=
    ((bank_support (z:=gridRoot N) h0 hp).mp (ha.trans hv)).2
  have hle : bigOmega d ≤ 2 :=
    Nat.le_of_lt_succ (power_stretch_reverse_backfill_omega_lt hd1 hc (hn.trans_lt hb))
  have hk : 1 < bigOmega d := lt_of_le_of_ne ((clock_nonunit hv2).trans (clock_bounds hd1))
    (fun h => hl.not_ge (he d (bigOmega_eq_one_imp_prime hv2 h.symm) (dvd_refl _)))
  refine ⟨le_antisymm hle hk,?_,hdx,hn⟩
  have hr := bank_residual_clear (gridRoot N) hd1
  have hg := bank_dvd (gridRoot N) hd1
  have ht : d/bankPart (gridRoot N) d = 1 := by
    by_contra hu
    have hp := Nat.minFac_prime hu
    have hv' := Nat.minFac_dvd (d/bankPart (gridRoot N) d)
    exact (he _ hp (hv'.trans (Nat.div_dvd_of_dvd hg))).not_gt
      (above_bank_iff.mp hr _ hp hv')
  change bankPart (gridRoot N) d = d
  simpa only [ht,mul_one] using Nat.mul_div_cancel' hg

theorem bundle_pascal_cap (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N) (hx : x ∈ headRows N b) :
    (bankProductsAt N N x).card ≤ (axisDepth N x).choose 2 := by
  have h0 := Nat.one_le_of_lt (mem_Ioc.mp (mem_filter.mp hx).1).1
  have hd := Nat.pos_of_dvd_of_pos (bank_dvd (gridRoot N) h0) h0
  apply le_trans _ (depth_pascal hd 2)
  exact card_le_card fun d he => mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨(mem_filter.mp he).2,hd.ne'⟩,(bank_product_depth hb hz hx he).1⟩

theorem bundle_four_cap (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N)
    (hx : x ∈ headRows N b) (hk : axisDepth N x = 4) : (bankProductsAt N N x).card ≤ 3 := by
  obtain ⟨hm,hr⟩ := mem_filter.mp hx
  have hx1 := Nat.one_le_of_lt (mem_Ioc.mp hm).1
  have hs := bank_four_absorbs hm hr (paired_cube_cut hb) hb hk.ge
  have he : bigOmega x = 4 := by rw [←hs]; exact hk
  let S := bankProductsAt N N x
  let R := S.image (x/·)
  have hu (d : ℕ) (hd : d ∈ S) :
      N < x/d ∧ x/d ∈ depthSlice x 2 ∧ x/(x/d) = d := by
    obtain ⟨hk',_,hdx,hN⟩ := bank_product_depth hb hz hx hd
    have hv := Nat.mul_div_cancel' hdx
    have hl := (shell_reciprocal_iff hm hv).mp hN
    have hd1 := Nat.pos_of_dvd_of_pos hdx hx1
    have hr1 := Nat.one_le_of_lt hl
    have hmul := (clock_hyperbola hd1 hr1).1
    rw [hv,he,hk'] at hmul
    exact ⟨hl,mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd hdx,Nat.ne_of_gt hx1⟩,by linarith only [hmul]⟩,
      Nat.div_div_self hdx (Nat.ne_of_gt hx1)⟩
  have hd : Disjoint S R := by
    refine disjoint_left.mpr ?_
    intro d hd h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (hu v hv).1.not_ge (bank_product_depth hb hz hx hd).2.2.2
  have hc : R.card = S.card := card_image_of_injOn fun d h e g hde =>
    (hu d h).2.2.symm.trans ((congrArg (x/·) hde).trans (hu e g).2.2)
  have hsub : S ∪ R ⊆ depthSlice x 2 := by
    intro d hd
    rcases mem_union.mp hd with h|h
    · obtain ⟨hk',_,hdx,_⟩ := bank_product_depth hb hz hx h
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdx,Nat.ne_of_gt hx1⟩,hk'⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (hu v hv).2.1
  have hfin := (card_le_card hsub).trans (depth_pascal hx1 2)
  rw [card_union_of_disjoint hd,hc,he,show Nat.choose 4 2 = 6 by norm_num [Nat.choose]] at hfin
  change S.card ≤ 3
  linarith only [hfin]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
