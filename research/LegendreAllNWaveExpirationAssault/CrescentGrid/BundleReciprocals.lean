import PacketReciprocals
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N b y d : ℕ}

def freeColumns (N b : ℕ) := (Ioc (gridRoot N) N).filter (isZRough b)
def columnReciprocal (N b : ℕ) := ∑ d ∈ freeColumns N b, (1:ℚ)/d
def twoPrice (x y : ℕ) : ℚ := if x ≤ y then (1:ℚ)/x * (1/y) else 0

theorem triangle_payment (hb : 512 ≤ b) (hy : y^2 ≤ (b+1)^3)
    (ha : 2^84 ≤ b+1) :
    (∑ p ∈ gapPrimes b y, ∑ q ∈ gapPrimes b y, twoPrice p q) ≤ 19/100 := by
  let T := gapPrimes b y
  let f := fun (p : ℕ) => (1:ℚ)/p
  have h (p q : ℕ) : twoPrice p q + twoPrice q p =
      f p*f q + if p=q then f p*f p else 0 := by
    rcases lt_trichotomy p q with hl|rfl|hl
    · simp [twoPrice,f,hl.le,hl.not_ge,hl.ne]
    · simp [twoPrice,f]
    · simp [twoPrice,f,hl.le,hl.not_ge,hl.ne',mul_comm]
  have he : (∑ p ∈ T, ∑ q ∈ T, twoPrice p q) + (∑ p ∈ T, ∑ q ∈ T, twoPrice p q) =
      (∑ p ∈ T, f p)*(∑ q ∈ T, f q) + ∑ p ∈ T, f p*f p := by
    conv_lhs => rhs; rw [sum_comm]
    rw [←sum_add_distrib, sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [←sum_add_distrib,mul_sum]
    simp only [h,sum_add_distrib,sum_ite_eq,ite_eq_left hp]
  have hs : (∑ p ∈ T, f p) ≤ 59/96 := packet_double ha hy
  have h0 : 0 ≤ ∑ p ∈ T, f p := sum_nonneg fun _ _ => by unfold f; positivity
  have hd : ∑ p ∈ T, f p*f p ≤ (1/512)*(∑ p ∈ T, f p) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (by unfold f; positivity)
    exact one_div_le_one_div_of_le (by norm_num) (by
      exact_mod_cast hb.trans (mem_Ioc.mp (mem_filter.mp hp).1).1.le)
  change (∑ p ∈ T, ∑ q ∈ T, twoPrice p q) ≤ _
  linarith only [he,hd,hs,mul_self_le_mul_self h0 hs]

theorem column_split (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N)
    (hd : d ∈ freeColumns N b) (hn : ¬ d.Prime) :
    let p := d.minFac
    let q := d/p
    p ≤ q ∧ p ∈ gapPrimes b (N/(b+1)) ∧ q ∈ gapPrimes b (N/(b+1)) := by
  obtain ⟨hi,hr⟩ := mem_filter.mp hd
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have h1 := hz.trans_lt hl
  have hp := Nat.minFac_prime h1.ne'
  have hbp := above_head h1 hr
  let q := d/d.minFac
  have he : d.minFac*q = d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
  have hq : d.minFac ≤ q := by
    apply le_of_mul_le_mul_left _ hp.pos
    rw [he,←pow_two]
    exact Nat.minFac_sq_le_self (by linarith) hn
  have hv : q ≤ N/(b+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right q hbp).trans (he.le.trans hu))
  refine ⟨hq,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hbp,hq.trans hv⟩, hp⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hbp.trans_le hq,hv⟩,?_⟩⟩
  have hv' : isZRough b q := fun p ha hc => hr p ha (hc.trans (dvd_of_mul_left_eq d.minFac he))
  by_contra hc
  have h2 := hp.one_lt.trans_le hq
  have hm : (b+1)^2 ≤ q := (Nat.pow_le_pow_left (above_head h2 hv') 2).trans
    (Nat.minFac_sq_le_self (by linarith) hc)
  apply (hu.trans_lt hb).not_ge
  rw [←he,show (b+1)^3 = (b+1)*(b+1)^2 by ring]
  exact Nat.mul_le_mul (show b+1 ≤ d.minFac from hbp) hm

theorem free_columns_cap (hb : N < (b+1)^3) (hz : 1 ≤ gridRoot N)
    (ha : 2^84 ≤ b+1) (hbz : b ≤ gridRoot N)
    (h5 : N*N+2*N < (b+1)^5) (hg : N^2 ≤ (gridRoot N+1)^3) :
    columnReciprocal N b ≤ 81/100 := by
  let y := N/(b+1)
  have hy : y^2 ≤ (b+1)^3 := by
    apply le_of_mul_le_mul_right _ (show 0 < (b+1)^2 by positivity)
    rw [←mul_pow,←pow_add]
    exact (Nat.pow_le_pow_left (Nat.div_mul_le_self N (b+1)) 2).trans
      ((show N^2 ≤ N*N+2*N by nlinarith).trans h5.le)
  rw [columnReciprocal,←sum_filter_add_sum_filter_not _ Nat.Prime]
  have hp : (∑ d ∈ freeColumns N b with d.Prime, (1:ℚ)/d) ≤ 59/96 := by
    refine le_trans ?_ (packet_double (ha.trans (Nat.add_le_add_right hbz 1)) hg)
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  have hc : (∑ d ∈ freeColumns N b with ¬d.Prime, (1:ℚ)/d) ≤ 19/100 := by
    refine le_trans ?_ (triangle_payment (by linarith only [ha] : 512 ≤ b) hy ha)
    rw [←sum_product _ _ (fun e : ℕ × ℕ => twoPrice e.1 e.2)]
    let e := fun d : ℕ => (d.minFac,d/d.minFac)
    have hm (d : ℕ) : (e d).1*(e d).2 = d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
    apply sum_le_sum_of_injOn e
    · exact (Function.LeftInverse.injective (g:=fun r : ℕ × ℕ => r.1*r.2) hm).injOn
    · rintro _ hr
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hr
      exact mem_product.mpr (column_split hb hz (mem_filter.mp hd).1 (mem_filter.mp hd).2).2
    · intro d hd
      have he := (column_split hb hz (mem_filter.mp hd).1 (mem_filter.mp hd).2).1
      simp only [e,twoPrice,ite_eq_left he,one_div,←mul_inv,←Nat.cast_mul,
        Nat.mul_div_cancel' (Nat.minFac_dvd d), le_refl]
    · intro dq _ _
      unfold twoPrice
      split <;> positivity
  linarith only [hp,hc]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
