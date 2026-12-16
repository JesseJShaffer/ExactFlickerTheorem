import TensorProjection
import Goldbach.Research.LegendreReciprocalTurnover.TurnCompensation
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows
import Goldbach.Research.LegendreBilateralRead.GridTurnCells
import Goldbach.Research.LegendreBilateralRead.BilateralDigits
import Goldbach.Research.LegendreReciprocalTurnover.TurnHeadOnly
import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N p q b x : ℕ}

theorem strike_product_lt {r t : ℕ} (hx : 0 < x) (hw : x < (r+1)^(t+1)) :
    ((gapPrimes r N).filter (· ∣ x)).card ≤ t := by
  let S := (gapPrimes r N).filter (· ∣ x)
  have hs : S ⊆ x.primeFactors := fun _ h =>
    Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).2,
      (mem_filter.mp h).2,hx.ne'⟩
  have hd : (∏ i ∈ S, i) ∣ x :=
    (prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans (Nat.prod_primeFactors_dvd _)
  have hl : (r+1)^S.card ≤ ∏ i ∈ S, i := by
    rw [←prod_const]
    exact prod_le_prod fun i h => (show r+1 ≤ i from
      (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h).1).1).1)
  exact le_of_not_gt fun h => hw.not_ge
    ((Nat.pow_le_pow_right (Nat.succ_pos r) h).trans (hl.trans (Nat.le_of_dvd hx hd)))

theorem upper_tensor_rank (hx : x ∈ headRows N b) :
    ((gapPrimes (gridRoot N) N).filter (· ∣ x)).card ≤ 2 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  exact strike_product_lt (Nat.zero_le _ |>.trans_lt hl)
    (hu.trans_lt (icbrtNat_spec (N*N+2*N)).2)

theorem lower_tensor_rank (hb : N < (b+1)^3) (hq : q ∈ gapPrimes (gridRoot N) N)
    (hx : x ∈ strikeOn (headRows N b) q) :
    ((gapPrimes b (gridRoot N)).filter (· ∣ x)).card ≤ 3 := by
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp ha).1
  obtain ⟨h,qp⟩ := mem_filter.mp hq
  have hq' := (mem_Ioc.mp h).1
  obtain ⟨u,rfl⟩ := hd
  have hp : 0 < u := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hl)
  have he : q*(b+1)^4 ≥ (N+1)*(N+1) := by
    rw [show q*(b+1)^4 = ((b+1)*q)*(b+1)^3 by ring]
    have hc : N+1 ≤ (b+1)*(gridRoot N+1) := paired_cube_cut hb
    exact Nat.mul_le_mul (hc.trans (Nat.mul_le_mul_left _ hq')) hb
  have hw : u < (b+1)^4 := lt_of_not_ge fun hf => by
    have h' := he.trans ((Nat.mul_le_mul_left q hf).trans hu)
    linarith only [h']
  apply le_trans _ (strike_product_lt (N:=gridRoot N) hp hw)
  apply card_le_card
  intro p h
  obtain ⟨hs,hd⟩ := mem_filter.mp h
  obtain ⟨hi,pp⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hs, (pp.dvd_mul.mp hd).resolve_left fun h =>
    (lt_of_le_of_lt (mem_Ioc.mp hi).2 hq').ne ((Nat.prime_dvd_prime_iff_eq pp qp).mp h)⟩

theorem contact_rank_cap {A S : Finset ℕ} {r : ℕ}
    (hc : ∀ x ∈ strikeOn A p, (S.filter (· ∣ x)).card ≤ r) :
    ∑ q ∈ S, jointCount A p q ≤ r * ((strikeOn A p).card:ℚ) := by
  simp only [jointCount, strikeOn, ←sum_boole]
  rw [sum_comm]
  apply le_trans (b:=∑ _x ∈ strikeOn A p, (r:ℚ))
  · refine sum_le_sum fun x hx => ?_
    rw [sum_boole]
    exact_mod_cast hc x hx
  simp [strikeOn,mul_comm]

theorem joint_flip (A : Finset ℕ) (p q : ℕ) : jointCount A p q = jointCount A q p := by
  simp [jointCount,strikeOn,filter_filter,and_comm]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
