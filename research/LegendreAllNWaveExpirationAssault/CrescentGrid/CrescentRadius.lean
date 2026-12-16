import ReciprocalCuts
import ContactProjection
import Goldbach.Research.LegendreCubicShear.CubicEndpointShear
import Goldbach.Research.CubicRSC.OperationalBlockSums
import Goldbach.Research.PairedContinuation.CrescentOpenShellTimedInv3DAndWPromotionBridge

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Goldbach.Research.PairedContinuation.CrescentOpenShellTimedInv3DAndWPromotionBridge
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
variable {N b x d u M y : ℕ}

def radialMid (N y : ℕ) := Nat.sqrt (N*N+y*y) + 1
def hitRadius (h : ℕ × ℕ) := (h.1 / h.2 - h.2) / 2
def radialHit (N y : ℕ) := (trapezoidSum y (radialMid N y), radialMid N y - y)

theorem midpoint_at_radius (hm : y < M) (hx : trapezoidSum y M ∈ shellSet N) :
    M = radialMid N y := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have hd := trapezoidSum_eq_sq_diff hm.le
  have hN : N < M := Topologies.GeometricTopologies.lt_of_mul_self_lt_mul_self
    (by linarith only [hd,hl,Nat.zero_le (y*y)])
  obtain ⟨m,he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hN))
  rw [he] at hd hN hl hu ⊢
  unfold radialMid
  exact congrArg Nat.succ (Nat.eq_sqrt.mpr
    ⟨by nlinarith only [hu,hd,hN],by nlinarith only [hl,hd]⟩)

/-- Two summation forms on the long endpoint and a separate test on the short endpoint.
    No primality or squarefreeness requirement on d or u. -/
theorem dual_summation_test (hd : 1 ≤ d) (hu : u = d+2*y) :
    let x := d*u
    x = trapezoidSum y (y+d) ∧
    x = 2*yTrimSum u (y+1) + u ∧
    x3SumAlt0 u + x2HalfSum u + u = u*x + 2*y*u^2 ∧
    (x < x3SumAlt0 d + x2HalfSum d + d ↔ y < x2HalfSum d) := by
  dsimp only
  have hy : 2*y < u := by linarith
  have ht := (trim_exchange hy).1
  rw [show u-2*y = d from Nat.sub_eq_of_eq_add (by linarith),mul_comm u d] at ht
  rw [translated_trapezoid,x3SumAlt0_add_x2HalfSum_add_self,x3SumAlt0_add_x2HalfSum_add_self]
  refine ⟨by rw [hu],ht.symm,by rw [hu]; ring,?_⟩
  rw [pow_succ',sq,mul_lt_mul_iff_of_pos_left hd]
  have h := two_mul_x2HalfSum_add_self d
  constructor <;> intro <;> linarith

theorem net_bounds (h2 : 2 ≤ b) (hh : (x,d) ∈ netHits N b) :
    x ∈ shellSet N ∧ gridRoot N < d ∧ d ≤ N ∧ d ∣ x ∧ Odd x := by
  obtain ⟨ha,h⟩ := net_hit_read.mp hh
  have ht : d ∈ squareRemovedAt N 0 x := by
    unfold netDivisors at h
    split at h
    · exact (mem_filter.mp h).1
    exact h
  obtain ⟨hi,hd⟩ := mem_filter.mp ht
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hi).1
  refine ⟨(mem_filter.mp ha).1,hl,hu,hd,Nat.not_even_iff_odd.mp ?_⟩
  intro he
  exact h2.not_gt (above_bank_iff.mp (mem_filter.mp ha).2 _ Nat.prime_two
    (Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp he)))

theorem net_radius_recovery (h2 : 2 ≤ b) (hh : (x,d) ∈ netHits N b) :
    radialHit N (hitRadius (x,d)) = (x,d) ∧
    crescentZeroGcdDecode N d (x/d) = d ∧ hitRadius (x,d) < x2HalfSum d := by
  obtain ⟨hx,hz,hn,hd,ho⟩ := net_bounds h2 hh
  let u := x/d
  have he : d*u = x := Nat.mul_div_cancel' hd
  have hl := hn.trans_lt ((shell_reciprocal_iff hx he).mp hn)
  obtain ⟨ha,hc⟩ := Nat.odd_mul.mp (he ▸ ho : Odd (d*u))
  obtain ⟨ht,hm,hu⟩ := odd_mul_eq_trapezoidSum ha hc hl.le
  let y := (u-d)/2
  let M := (u+d)/2
  have hym : y < M := lt_of_not_ge (fun h => (Nat.zero_lt_of_lt hz).ne (by rw [←show M-y = d from hm,Nat.sub_eq_zero_of_le h]))
  have hm' : M = radialMid N y := midpoint_at_radius hym (ht ▸ he ▸ hx)
  have hy : u = d+2*y := by
    have h0 := Nat.sub_add_cancel hym.le
    change M-y = d at hm
    change M+y = u at hu
    linarith only [hm,hu,h0]
  have hd1 := Nat.one_le_of_lt hz
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hx
  have hcr := crescent_divisor_cofactor_recovery (c:=u) (N:=N) hd1 hn
    (by rw [he,openShellLo,sq]; exact hlo) (by rw [he,openShellHi,sq]; exact hhi)
  change radialHit N y = (x,d) ∧ _ ∧ y < x2HalfSum d
  refine ⟨?_,hcr.1,(dual_summation_test hd1 hy).2.2.2.mp ?_⟩
  · unfold radialHit
    rw [←hm']
    exact Prod.ext (ht.symm.trans he) hm
  rw [he,x3SumAlt0_add_x2HalfSum_add_self]
  exact (hhi.trans_lt (icbrtNat_spec _).2).trans_le (Nat.pow_le_pow_left hz 3)

theorem net_radius_injective (h2 : 2 ≤ b) :
    Set.InjOn hitRadius ↑(netHits N b) := by
  rintro ⟨x,d⟩ ha ⟨v,e⟩ hc he
  exact (net_radius_recovery h2 ha).1.symm.trans
    ((congrArg (radialHit N) he).trans (net_radius_recovery h2 hc).1)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
