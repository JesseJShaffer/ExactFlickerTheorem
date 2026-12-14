module

public import Goldbach.Research.LegendreM7.WideLeakYRoughCutoffs
public import Goldbach.Research.LegendreM7.LegendreM7AShieldBridgeCapstone
public import Goldbach.Research.JhObstruction.JhM6Frontier
public import Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
public import LimitsAndBounds.LPFownershipRules
public import LimitsAndBounds.GPFownershipRules
public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreCubeLPFGeode

@[expose] public section
open LimitsAndBounds.GPFownershipRules
open Finset FirstWave LegendreM7 PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.LPFownershipRules

variable {W t h p q a b z y U u : ℕ}

/-- Least simultaneous strict head, including the exact cube boundary. -/
def yCubeAll (z U : ℕ) := icbrtNat (U / (z+1))

theorem yCubeAll_le_iff : yCubeAll z U ≤ y ↔ U < (z+1)*(y+1)^3 := by
  rw [mul_comm, ← Nat.div_lt_iff_lt_mul (Nat.succ_pos z)]
  exact ⟨fun h => (icbrtNat_spec _).2.trans_le
    (Nat.pow_le_pow_left (Nat.succ_le_succ h) 3),
    fun h => Nat.le_of_lt_succ (icbrtNat_lt_of_lt_cube h)⟩

theorem yCubeAll_spec (z U : ℕ) :
    (z+1)*(yCubeAll z U)^3 ≤ U ∧ U < (z+1)*(yCubeAll z U+1)^3 := by
  refine ⟨?_, yCubeAll_le_iff.mp le_rfl⟩
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos z)).mp (icbrtNat_spec _).1

/-- At the frozen cube rung the second head fits under z automatically. -/
theorem cube_head_admissible_iff (hc : U < (z+1)^3) :
    (yCubeAll z U ≤ 3*W.sqrt ∧ yCubeAll z U ≤ z) ↔ U < (z+1)*(3*W.sqrt+1)^3 := by
  refine ⟨fun h => yCubeAll_le_iff.mp h.1, fun h => ⟨yCubeAll_le_iff.mpr h, ?_⟩⟩
  exact yCubeAll_le_iff.mpr (hc.trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos z)))

/-- Integer-only scale test eliminating z from the stage test. -/
theorem cube_head_of_ninth (hc : U < (z+1)^3) (hs : U^2 < (3*W.sqrt+1)^9) :
    yCubeAll z U ≤ 3*W.sqrt ∧ yCubeAll z U ≤ z := by
  apply (cube_head_admissible_iff hc).mpr
  apply (Nat.pow_lt_pow_iff_left (by norm_num : (3:ℕ) ≠ 0)).mp
  calc
    U^3 = U*U^2 := by ring
    _ ≤ (z+1)^3*U^2 := Nat.mul_le_mul_right _ hc.le
    _ < (z+1)^3*(3*W.sqrt+1)^9 := Nat.mul_lt_mul_of_pos_left hs (by positivity)
    _ = _ := by ring

def scanTop (n h : ℕ) := (scanEnd n h+h)*genPrimorial n-1

/-- Every generated stage has room for the whole block below the frozen product
threshold. This does not depend on sampling or on the admissibility cap. -/
theorem scan_stride_floor (n h : ℕ) (hh : 1 ≤ h) :
    h*genPrimorial n < (scanCut n h+1)*(yCubeAll (scanCut n h) (scanTop n h)+1) := by
  let W := genPrimorial n
  let U := scanTop n h
  let z := scanCut n h
  let y := yCubeAll z U
  have hq := (genPrimeAt_and_genPrimorial_spec (n+1)).2.1.two_le
  have he : h^2*W ≤ scanEnd n h := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr
    calc
      _ = h^2*2^2*W := by ring
      _ ≤ (h+1)^2*genPrimeAt (n+1)^2*W :=
        Nat.mul_le_mul_right W (Nat.mul_le_mul
          (Nat.pow_le_pow_left (Nat.le_succ h) 2) (Nat.pow_le_pow_left hq 2))
      _ ≤ _ := Nat.le_add_right _ 3
  have hl : (h*W)^2 ≤ U := by
    have hw : 1 ≤ h*W := Nat.mul_pos hh (lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n))
    calc
      _ = h^2*W*W := by ring
      _ ≤ scanEnd n h * W := Nat.mul_le_mul_right _ he
      _ ≤ U := by
        change _ ≤ (scanEnd n h+h)*W-1
        rw [add_mul]
        exact Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right hw)
  have hz : U < (z+1)^3 := (icbrtNat_spec U).2
  have hy : y ≤ z := yCubeAll_le_iff.mpr
    (hz.trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos z)))
  apply (Nat.pow_lt_pow_iff_left (by norm_num : (2:ℕ) ≠ 0)).mp
  calc
    _ ≤ U := hl
    _ < (z+1)*(y+1)^3 := (yCubeAll_spec _ _).2
    _ = (z+1)*(y+1)^2*(y+1) := by ring
    _ ≤ (z+1)*(y+1)^2*(z+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hy)
    _ = _ := by ring

/-- The frozen head contains the entire primorial bank starting at W = 30. -/
theorem scan_covers_base {n h : ℕ} (hn : 2 ≤ n) (hh : 1 ≤ h) :
    genPrimeAt n ≤ yCubeAll (scanCut n h) (scanTop n h) := by
  cases n with
  | zero => exact False.elim ((by norm_num : ¬ (2:ℕ) ≤ 0) hn)
  | succ j =>
    let V := genPrimorial j
    let b := genPrimeAt (j+1)
    let W := genPrimorial (j+1)
    let U := scanTop (j+1) h
    let z := scanCut (j+1) h
    have hv : 4 ≤ V := by
      change 4 ≤ genPrimorial j
      cases j with
      | zero => norm_num at hn
      | succ i =>
        rw [genPrimorial_succ]
        exact Nat.mul_le_mul (genPrimeAt_prime (i+1)).two_le (genPrimorial_two_le i)
    have hv3 : 16 ≤ V^3 := le_trans (by norm_num : 16 ≤ (4:ℕ)^3) (Nat.pow_le_pow_left hv 3)
    have hb8 : 8*b ≤ V^4 := by
      calc
        _ ≤ 16*V := by linarith only [hv,show b ≤ V+1 from genPrimeAt_le_genPrimorial_add_one j]
        _ ≤ V^3*V := Nat.mul_le_mul_right _ hv3
        _ = _ := by ring
    have he : b^2*W ≤ scanEnd (j+1) h := by
      apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr
      calc
        _ = 2^2*b^2*W := by ring
        _ ≤ (h+1)^2*genPrimeAt (j+1+1)^2*W :=
          Nat.mul_le_mul_right W (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ hh) 2)
            (Nat.pow_le_pow_left (genPrimeAt_step_lt (j+1)).le 2))
        _ ≤ _ := Nat.le_add_right _ 3
    have hw : 0 < W := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le _)
    have hu : b^2*W*W ≤ U := by
      refine (Nat.mul_le_mul_right W he).trans ?_
      change _ ≤ (scanEnd (j+1) h+h)*W-1
      rw [add_mul]
      exact Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right (Nat.mul_pos hh hw))
    have hb : 0 < b := (genPrimeAt_prime _).pos
    have hu1 : 1 ≤ U := le_trans (by positivity : 0 < b^2*W*W) hu
    have hz : 1 ≤ z := le_icbrtNat_of_cube_le (by simpa using hu1 : 1^3 ≤ U)
    apply le_icbrtNat_of_cube_le
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos z)).mpr
    apply (Nat.pow_le_pow_iff_left (by norm_num : (3:ℕ) ≠ 0)).mp
    calc
      (b^3*(z+1))^3 ≤ (b^3*(2*z))^3 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by linarith : z+1 ≤ 2*z)) 3
      _ = 8*b*b^8*z^3 := by ring
      _ ≤ V^4*b^8*U := Nat.mul_le_mul (Nat.mul_le_mul_right _ hb8) (icbrtNat_spec U).1
      _ = (b^2*W*W)^2*U := by rw [show W = b*V from genPrimorial_succ j]; ring
      _ ≤ U^2*U := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu 2)
      _ = U^3 := by ring

theorem scan_head_admissible {n h : ℕ}
    (hs : scanTop n h < (scanCut n h+1)*(3*(genPrimorial n).sqrt+1)^3) :
    let y := yCubeAll (scanCut n h) (scanTop n h)
    y ≤ 3*(genPrimorial n).sqrt ∧ y ≤ scanCut n h ∧
      ∀ t ≤ scanEnd n h, (t+h)*genPrimorial n-1 < (scanCut n h+1)*(y+1)^3 := by
  have hi := (icbrtNat_spec (scanTop n h)).2
  have hy := (cube_head_admissible_iff (W := genPrimorial n) hi).mpr hs
  refine ⟨hy.1, hy.2, fun t ht => ?_⟩
  exact (Nat.sub_le_sub_right (Nat.mul_le_mul_right _
    (Nat.add_le_add_right ht h)) 1).trans_lt (yCubeAll_spec _ _).2

theorem scan_scale_of_ninth {n h : ℕ}
    (hs : scanTop n h ^ 2 < (3*(genPrimorial n).sqrt+1)^9) :
    scanTop n h < (scanCut n h+1)*(3*(genPrimorial n).sqrt+1)^3 :=
  yCubeAll_le_iff.mp (cube_head_of_ninth (icbrtNat_spec _).2 hs).1

/-- Sorting fixes both owners even on the repeated-prime diagonal. -/
theorem ordered_lpf_pair (ha : a.Prime) (hb : b.Prime) (ho : a ≤ b) :
    (a*b).minFac = a ∧ lpfCofactor (a*b) = b := by
  have eq := (minFac_and_gpfOf_semiprime ha hb ho).1
  exact ⟨eq,by rw [lpfCofactor,eq,Nat.mul_div_cancel_left _ ha.pos]⟩

theorem strict_cube_head_admissible_and_pure_omega2
    (hc : (t+h)*W-1 < (z+1)*(y+1)^3) (hp : p ∈ trimmedSources W t h q z y)
    (hu : u ∈ wideLeaks W t h p y) :
    bigOmega u = 2 ∧ u.minFac.Prime ∧ (lpfCofactor u).Prime ∧ y < u.minFac ∧
    u.minFac ≤ lpfCofactor u ∧ u = u.minFac * lpfCofactor u ∧
    ∀ i j : ℕ, i.Prime → j.Prime → i ≤ j → u = i*j →
      i = u.minFac ∧ j = lpfCofactor u := by
  have hz := (mem_filter.mp hp).2.1
  obtain ⟨hd,i,j,hi,hj,hy,ho,he⟩ := wideLeaks_pure_two_factor_of_cube_cutoff hu
    (hc.trans_le (Nat.mul_le_mul_right _ hz))
  obtain ⟨hf,hg⟩ := ordered_lpf_pair hi hj ho
  rw [← he] at hf hg
  refine ⟨hd,hf.symm ▸ hi,hg.symm ▸ hj,hf.symm ▸ hy,by rwa [hf,hg],
    (lpfOf_mul_lpfCofactor u).symm,?_⟩
  rintro i j hi hj ho rfl
  exact ⟨(ordered_lpf_pair hi hj ho).1.symm,(ordered_lpf_pair hi hj ho).2.symm⟩

theorem strict_cube_gpf (hc : (t+h)*W-1 < (z+1)*(y+1)^3)
    (hp : p ∈ trimmedSources W t h q z y) (hu : u ∈ wideLeaks W t h p y) :
    gpfOf u = lpfCofactor u := by
  obtain ⟨_,ha,hb,_,ho,he,_⟩ := strict_cube_head_admissible_and_pure_omega2 hc hp hu
  exact (congrArg gpfOf he).trans (minFac_and_gpfOf_semiprime ha hb ho).2

theorem scan_shield_pure {n : ℕ}
    (ht : t ≤ scanEnd n h)
    (hp : p ∈ trimmedSources (genPrimorial n) t h q (scanCut n h)
      (yCubeAll (scanCut n h) (scanTop n h)))
    (hu : u ∈ shieldRows (genPrimorial n) t h p (yCubeAll (scanCut n h) (scanTop n h))) :
    bigOmega u = 2 := by
  rw [shield_rows_exact] at hu
  exact (strict_cube_head_admissible_and_pure_omega2
    ((Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right ht h)) 1).trans_lt
      (yCubeAll_spec _ _).2) hp hu).1

def iroot6 (U : ℕ) := icbrtNat U.sqrt

theorem sixth_root_iff {r : ℕ} : r ≤ iroot6 U ↔ r^6 ≤ U := by
  rw [show r^6 = (r^3)^2 by ring, ← Nat.le_sqrt']
  exact ⟨fun h => (Nat.pow_le_pow_left h 3).trans (icbrtNat_spec _).1,
    le_icbrtNat_of_cube_le⟩

theorem sixth_root_spec (U : ℕ) : iroot6 U ^ 6 ≤ U ∧ U < (iroot6 U+1)^6 :=
  ⟨sixth_root_iff.mp le_rfl,lt_of_not_ge fun h =>
    (Nat.lt_succ_self _).not_ge (sixth_root_iff.mpr h)⟩

theorem strict_cube_source_iff : U < p*(y+1)^3 ↔ U/(y+1)^3 < p :=
  (Nat.div_lt_iff_lt_mul (by positivity)).symm

/-- The rounded square ray hits the redundancy threshold exactly when the
next square lands at one of the next two addresses. -/
theorem sqrt_icbrt_eq_sixth_root_and_wide_gate_threshold (U z : ℕ) :
    let y := Nat.sqrt (2*z)
    Nat.sqrt (icbrtNat U) = iroot6 U ∧
    ((y+1)^2 ≤ 2*(z+1) ↔ y < Nat.sqrt (2*(z+1))) ∧
    ((y+1)^2 ≤ 2*(z+1) → ∀ p > z,
      p * max (2*p) ((y+1)^2) ≤ U ↔ p*(2*p) ≤ U) ∧
    (∀ p, U < p*(y+1)^3 ↔ U/(y+1)^3 < p) := by
  refine ⟨?_,Nat.le_sqrt'.symm,fun h _ hp => wide_gate_redundant hp h,fun _ => strict_cube_source_iff⟩
  apply le_antisymm
  · apply sixth_root_iff.mpr
    rw [show (Nat.sqrt (icbrtNat U))^6 = ((Nat.sqrt (icbrtNat U))^2)^3 by ring]
    exact (Nat.pow_le_pow_left (Nat.le_sqrt'.mp le_rfl) 3).trans (icbrtNat_spec _).1
  · apply Nat.le_sqrt'.mpr
    apply le_icbrtNat_of_cube_le
    rw [← pow_mul]
    exact (sixth_root_spec U).1

end
end ExactFlickerTheorem.Research.LegendreCubeLPFGeode
