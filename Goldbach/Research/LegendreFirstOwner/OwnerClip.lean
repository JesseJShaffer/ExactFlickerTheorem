import Goldbach.Research.LegendreFirstOwner.OwnerReturn
import Goldbach.Research.LegendreFirstOwner.OwnerRung
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import LimitsAndBounds.LPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset
variable {N b p x y k P L M a d j : ℕ}
open LimitsAndBounds.LPFownershipRules

def returnGrid (x A d : ℕ) := (Ioc x (x+2*A)).filter fun y => 2*d ∣ y-x

theorem return_grid_card (x a : ℕ) (hd : 0<d) :
    (returnGrid x a d).card ≤ a/d := by
  rw [←Nat.card_Ioc 0 (a/d) |>.trans (Nat.sub_zero _)]
  refine card_le_card_of_injOn (fun y => (y-x)/(2*d)) ?_ ?_
  · intro y h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨hx,hu⟩ := mem_Ioc.mp ha
    have he := Nat.div_mul_cancel hb
    refine mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hx) hb) (by positivity),
      (Nat.le_div_iff_mul_le hd).mpr ?_⟩
    linarith only [he,Nat.sub_add_cancel hx.le,hu]
  intro u hu v hv he
  have h1 : u-x = v-x := (Nat.div_mul_cancel (mem_filter.mp hu).2).symm.trans
    ((congrArg (· * (2*d)) he).trans (Nat.div_mul_cancel (mem_filter.mp hv).2))
  linarith only [h1,Nat.sub_add_cancel (mem_Ioc.mp (mem_filter.mp hu).1).1.le,
    Nat.sub_add_cancel (mem_Ioc.mp (mem_filter.mp hv).1).1.le]

def openReturns (N b p L x : ℕ) :=
  (liveFiber N b p).filter fun y => x+2*p*L < y ∧ x.gcd y=p

def foldedReturns (N b p L x : ℕ) :=
  returnGrid x (p*L) p ∪
    ((gapPrimes b N).filter (· ∣ x)).biUnion fun q => returnGrid x N (p*q)

theorem live_forward_cover (hb : 2 ≤ b) (hn : N < (b+1)^3) (hp : p ∈ gapPrimes b N)
    (hx : x ∈ liveFiber N b p) (L : ℕ) :
    (liveFiber N b p).filter (x<·) ⊆
      openReturns N b p L x ∪ foldedReturns N b p L x := by
  intro y hy
  obtain ⟨hy,hl⟩ := mem_filter.mp hy
  let g := (lpfCofactor x).gcd (lpfCofactor y)
  obtain ⟨he,hd,hs,ho⟩ := live_return hb hn hp hx hy hl
  rcases ho with ha|⟨hq,hpq⟩
  · rw [ha,mul_one] at he hd
    by_cases h : x+2*p*L < y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h,he⟩)
    refine mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,?_⟩,hd⟩))
    rw [←mul_assoc]
    exact le_of_not_gt h
  refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨g,?_,?_⟩))
  · have hg : g ≤ p*g := Nat.le_mul_of_pos_left g (mem_filter.mp hp).2.pos
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1.trans_le hpq,hg.trans hs.le⟩,hq⟩,
      dvd_trans (dvd_mul_left _ _) (he ▸ Nat.gcd_dvd_left x y)⟩
  have hh := (live_gap hb (live_fiber_owner hp hx).1 (live_fiber_owner hp hy).1 hl).2
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by linarith [Nat.sub_add_cancel hl.le]⟩,hd⟩

theorem folded_price (hb : 2 ≤ b) (hn : N < (b+1)^3) (hp : p ∈ gapPrimes b N)
    (hx : x ∈ liveFiber N b p) (L : ℕ) :
    p * (foldedReturns N b p L x).card ≤ p*L + 5*(N/b) := by
  have hp0 := (mem_filter.mp hp).2.pos
  have ht := live_support_limit hn (live_fiber_owner hp hx).1
  unfold foldedReturns
  refine le_trans (Nat.mul_le_mul_left _ (card_union_le ..)) ?_
  rw [mul_add]
  refine Nat.add_le_add ?_ ?_
  · exact (Nat.mul_le_mul_left p (return_grid_card x (p*L) hp0)).trans (Nat.mul_div_le _ _)
  refine le_trans (Nat.mul_le_mul_left p card_biUnion_le) ?_
  rw [mul_sum]
  refine le_trans (sum_le_card_nsmul _ _ (N/b) ?_) (Nat.mul_le_mul_right _ ht)
  intro q hq
  have hl := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  apply (Nat.mul_le_mul_left p (return_grid_card x N (Nat.mul_pos hp0
    ((Nat.zero_le b).trans_lt hl)))).trans
  rw [mul_comm p q,←Nat.div_div_eq_div_mul]
  exact (Nat.mul_div_le ..).trans (Nat.div_le_div_left hl.le (by linarith))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
