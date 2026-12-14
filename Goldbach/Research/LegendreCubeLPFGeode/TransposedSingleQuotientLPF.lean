module

public import Goldbach.Research.LegendreCubeLPFGeode.StrictCubeHeadAdmissibility
public import Goldbach.Research.JhObstruction.JhM6Frontier
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import Goldbach.Research.LegendreM7.WideLeakYRoughCutoffs
public import Goldbach.Research.LegendreM7.LegendreM7AShieldBridgeCapstone
public import Goldbach.Research.JhObstruction.JhM6Split
public import Goldbach.Research.JhObstruction.JhReciprocal
public import Goldbach.Research.JhObstruction.JhOwners
public import Goldbach.Research.JhObstruction.JhHeadSteps
public import Topologies.CoordinateGridTopology
public import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
public import LimitsAndBounds.LPFownershipRules
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Goldbach.Research.JhObstruction.JhBoard
public import Operations.MUR.MURVariableWindowRules

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreCubeLPFGeode

@[expose] public section
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Finset FirstWave LegendreM7 Topologies.CoordinateGridTopology LimitsAndBounds.LPFownershipRules
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open Operations.MUR.MURVariableWindowRules

variable {W t h p q a b z y u : ℕ}

/-- Closed physical interval, with the composite modulus left intact. -/
def bWindow (W t h p a : ℕ) :=
  Icc (ceilDivExec (t*W) (p*a)) (((t+h)*W-1)/(p*a))

theorem ceil_le {x d : ℕ} (hd : 0 < d) : ceilDivExec x d ≤ b ↔ x ≤ d*b := by
  rw [ceilDivExec,Nat.add_sub_assoc hd,Nat.div_le_iff_le_mul_add_pred hd]
  exact ⟨Nat.le_of_add_le_add_right,fun he => Nat.add_le_add_right he _⟩

theorem mem_bWindow (hd : 0 < p*a) :
    b ∈ bWindow W t h p a ↔ t*W ≤ p*a*b ∧ p*a*b ≤ (t+h)*W-1 := by
  rw [bWindow,mem_Icc,ceil_le hd,Nat.le_div_iff_mul_le hd,mul_comm b]

/-- Nonempty endpoint excludes the degenerate natural subtraction 0-1. -/
theorem single_quotient_collapse_of_block_lt_pa
    (hend : 0 < (t+h)*W) (hd : 1 ≤ p*a) (hs : h*W ≤ p*a) :
    let U := (t+h)*W-1
    (bWindow W t h p a).card ≤ 1 ∧
    (bWindow W t h p a = {U/(p*a)} ↔ U%(p*a) < h*W) ∧
    (U%(p*a) ≥ h*W → bWindow W t h p a = ∅) := by
  let U := (t+h)*W-1
  have he : U+1 = t*W + h*W := (Nat.sub_add_cancel hend).trans (add_mul t h W)
  have hq := Nat.div_add_mod U (p*a)
  have unique (v : ℕ) (hv : v ∈ bWindow W t h p a) : v = U/(p*a) := by
    refine le_antisymm (mem_Icc.mp hv).2 (le_of_not_gt fun hlt => ?_)
    have hl := ((mem_bWindow hd).mp hv).1
    have hb := Nat.mul_le_mul_left (p*a) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hb
    linarith only [hl,hs,hb,he,hq,Nat.zero_le (U%(p*a))]
  have hit : U/(p*a) ∈ bWindow W t h p a ↔ U%(p*a) < h*W := by
    rw [mem_bWindow hd, and_iff_left (Nat.mul_div_le U (p*a))]
    constructor <;> intro H <;> linarith only [he,hq,H]
  refine ⟨card_le_one.mpr (fun i hi j hj => (unique i hi).trans (unique j hj).symm),⟨?_,?_⟩,?_⟩
  · intro hh
    exact hit.mp (hh.symm ▸ mem_singleton_self _)
  · intro hhit
    exact Subset.antisymm (fun v hv => mem_singleton.mpr (unique v hv))
      (singleton_subset_iff.mpr (hit.mpr hhit))
  · intro hn
    exact eq_empty_iff_forall_notMem.mpr fun v hv => hn.not_gt
      (hit.mp ((unique v hv) ▸ hv))

def aShell (W t h z y : ℕ) :=
  (Ioc y (Nat.sqrt (((t+h)*W-1)/(z+1)))).filter Nat.Prime

def pShell (W t h q z y a : ℕ) :=
  (trimmedSources W t h q z y).filter fun p => p ≤ ((t+h)*W-1)/a^2

def unitB (W t h p a : ℕ) :=
  (bWindow W t h p a).filter fun b =>
    max a (ceilDivExec (2*p) a) ≤ b ∧ b.Coprime W

/-- The outer key is the cofactor LPF. Retain the source even on shared addresses. -/
def Cap2Set (W t h q z y : ℕ) :=
  (aShell W t h z y).sigma fun a =>
    (pShell W t h q z y a).sigma fun p => unitB W t h p a

theorem unitB_single_digit (hend : 0 < (t+h)*W) (ha : 0 < a) (hp : 0 < p)
    (hs : h*W ≤ p*a) :
    let U := (t+h)*W-1
    let g := toGridCoord a ha U
    let b := g.t_wave / p
    unitB W t h p a =
      if g.r_slot + a*(g.t_wave%p) < h*W ∧
        max a (ceilDivExec (2*p) a) ≤ b ∧ b.Coprime W then {b} else ∅ := by
  dsimp only [toGridCoord]
  let U := (t+h)*W-1
  obtain ⟨_,hit,miss⟩ := single_quotient_collapse_of_block_lt_pa hend (Nat.mul_pos hp ha) hs
  rw [← lifted_quotient_eq U a p ha hp, ← lifted_remainder_eq U a p ha hp, unitB]
  by_cases hhit : U%(p*a) < h*W
  · rw [hit.mpr hhit,filter_singleton]
    simp only [hhit,true_and]
    rfl
  · rw [miss (le_of_not_gt hhit),filter_empty,ite_eq_right (fun h => hhit h.1)]

theorem trimmed_prime (hp : p ∈ trimmedSources W t h q z y) : p.Prime :=
  (mem_filter.mp (show p ∈ sourceBank q ((t+h)*W-1) from (mem_filter.mp hp).1)).2

theorem mem_unitB (ha : 0 < a) (hp : 0 < p) :
    b ∈ unitB W t h p a ↔
    (t*W ≤ p*a*b ∧ p*a*b ≤ (t+h)*W-1) ∧ (a ≤ b ∧ 2*p ≤ a*b) ∧ b.Coprime W := by
  rw [unitB,mem_filter,mem_bWindow (Nat.mul_pos hp ha),max_le_iff,ceil_le ha]

/-- No width test is needed at a generated stage with the frozen strict head. -/
theorem scan_unitB_single_digit {n : ℕ} (hh : 1 ≤ h)
    (ha : yCubeAll (scanCut n h) (scanTop n h) < a) (hp : scanCut n h < p) :
    let W := genPrimorial n
    let U := (t+h)*W-1
    let g := toGridCoord a (Nat.zero_le _ |>.trans_lt ha) U
    let b := g.t_wave / p
    h*W < p*a ∧
    unitB W t h p a =
      if g.r_slot + a*(g.t_wave%p) < h*W ∧
        max a (ceilDivExec (2*p) a) ≤ b ∧ b.Coprime W then {b} else ∅ := by
  have hstride := (scan_stride_floor n h hh).trans_le (Nat.mul_le_mul hp ha)
  have hw := lt_of_lt_of_le (by norm_num : 0 < 2) (genPrimorial_two_le n)
  have hend : 0 < (t+h)*genPrimorial n := Nat.mul_pos (hh.trans (Nat.le_add_left _ _)) hw
  exact ⟨hstride,unitB_single_digit hend ((Nat.zero_le _).trans_lt ha)
    ((Nat.zero_le _).trans_lt hp) hstride.le⟩

theorem leak_to_cap (hw : 0 < W) (ht : 1 ≤ t)
    (base : ∀ d : ℕ, d.Prime → d ∣ W → d ≤ y)
    (hc : (t+h)*W-1 < (z+1)*(y+1)^3) (hp : p ∈ trimmedSources W t h q z y)
    (hu : u ∈ wideLeaks W t h p y) :
    (⟨u.minFac,⟨p,lpfCofactor u⟩⟩ ∈ Cap2Set W t h q z y) ∧ (lpfCofactor u).Prime := by
  obtain ⟨_,ha,hb,hy,ho,he,_⟩ := strict_cube_head_admissible_and_pure_omega2 hc hp hu
  have hpp := (trimmed_prime hp).pos
  have hbnd : u ∈ cofactorBand W t h p := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hu).1).1).1
  have hL := (mem_Ico.mp (show p*u ∈ spanW W t h from ((mem_cofactorBand hw ht hpp).mp hbnd).2)).1
  have hU := (read_wide hu).2.2.2.2
  have hs : p*u.minFac^2 ≤ (t+h)*W-1 := by
    refine (Nat.mul_le_mul_left p ?_).trans hU
    rw [sq]
    exact (Nat.mul_le_mul_left _ ho).trans_eq he.symm
  have hz := (mem_filter.mp hp).2.1
  refine ⟨mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy,?_⟩,ha⟩,
    mem_sigma.mpr ⟨mem_filter.mpr ⟨hp,?_⟩,(mem_unitB ha.pos hpp).mpr ?_⟩⟩,hb⟩
  · apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos z)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ hz).trans hs
  · exact (Nat.le_div_iff_mul_le (pow_pos ha.pos 2)).mpr hs
  · rw [mul_assoc,← he]
    exact ⟨⟨hL,hU⟩,⟨ho,(read_wide hu).2.2.2.1⟩,hb.coprime_iff_not_dvd.mpr
      (fun hd => (hy.trans_le ho).not_ge (base _ hb hd))⟩

theorem prime_cap_to_leak (hw : 0 < W) (ht : 1 ≤ t)
    (hx : ⟨a,⟨p,b⟩⟩ ∈ Cap2Set W t h q z y) (hb : b.Prime) :
    p ∈ trimmedSources W t h q z y ∧ a*b ∈ wideLeaks W t h p y ∧
    (a*b).minFac = a ∧ lpfCofactor (a*b) = b := by
  obtain ⟨ha,hr⟩ := mem_sigma.mp hx
  obtain ⟨hp,hm⟩ := mem_sigma.mp hr
  have hs := (mem_filter.mp hp).1
  have hpp := trimmed_prime hs
  obtain ⟨hai,hap⟩ := mem_filter.mp ha
  have hy := (mem_Ioc.mp hai).1
  obtain ⟨⟨hl,hu⟩,⟨ho,hwide⟩,_⟩ := (mem_unitB hap.pos hpp.pos).mp hm
  have he : 0 < (t+h)*W := Nat.mul_pos (ht.trans (Nat.le_add_right _ _)) hw
  have hc : a*b ∈ cofactorBand W t h p := by
    apply (mem_cofactorBand hw ht hpp.pos).mpr
    refine ⟨by linarith [hpp.two_le],mem_Ico.mpr ?_⟩
    rw [← mul_assoc]
    exact ⟨hl,(Nat.le_sub_one_iff_lt he).mp hu⟩
  refine ⟨hs,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hc,?_⟩,?_⟩,hwide⟩,
    ordered_lpf_pair hap hb ho⟩
  · intro r hr hpr hd
    have hle := (mem_Icc.mp hr).2
    rcases hpr.dvd_mul.mp hd with h|h
    · exact hy.not_ge ((Nat.prime_dvd_prime_iff_eq hpr hap).mp h ▸ hle)
    · exact (hy.trans_le ho).not_ge ((Nat.prime_dvd_prime_iff_eq hpr hb).mp h ▸ hle)
  · exact fun h => Nat.not_prime_mul hap.ne_one hb.ne_one (mem_filter.mp h).2

theorem spill_eq_prime_cap_card (hw : 0 < W) (ht : 1 ≤ t)
    (base : ∀ d : ℕ, d.Prime → d ∣ W → d ≤ y) (hc : (t+h)*W-1 < (z+1)*(y+1)^3) :
    shieldSpill W t h q z y =
      ((Cap2Set W t h q z y).filter fun v => v.2.2.Prime).card := by
  rw [shieldSpill,← card_sigma]
  refine card_bij' (fun v _ => ⟨v.2.minFac,⟨v.1,lpfCofactor v.2⟩⟩)
    (fun v _ => ⟨v.2.1,v.1*v.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨p,u⟩ h
    obtain ⟨hp,hu⟩ := mem_sigma.mp h
    rw [shield_rows_exact] at hu
    exact mem_filter.mpr (leak_to_cap hw ht base hc hp hu)
  · rintro ⟨a,⟨p,b⟩⟩ h
    obtain ⟨hx,hb⟩ := mem_filter.mp h
    obtain ⟨hp,hu,_⟩ := prime_cap_to_leak hw ht hx hb
    exact mem_sigma.mpr ⟨hp,by rw [shield_rows_exact]; exact hu⟩
  · rintro ⟨p,u⟩ _
    exact congrArg (fun j : ℕ => (⟨p,j⟩ : Σ _ : ℕ, ℕ)) (lpfOf_mul_lpfCofactor u)
  · rintro ⟨a,⟨p,b⟩⟩ h
    obtain ⟨hx,hb⟩ := mem_filter.mp h
    obtain ⟨_,_,he,hg⟩ := prime_cap_to_leak hw ht hx hb
    dsimp only
    rw [he,hg]

theorem shieldSpill_eq_transposed_lpf_a_shell_of_cube_head
    (hw : 0 < W) (ht : 1 ≤ t) (base : ∀ d : ℕ, d.Prime → d ∣ W → d ≤ y)
    (hc : (t+h)*W-1 < (z+1)*(y+1)^3) :
    shieldSpill W t h q z y =
      ∑ a ∈ aShell W t h z y, ∑ p ∈ pShell W t h q z y a,
        ((unitB W t h p a).filter Nat.Prime).card := by
  rw [spill_eq_prime_cap_card hw ht base hc]
  simp only [Cap2Set,filter_sigma,card_sigma]

end
end ExactFlickerTheorem.Research.LegendreCubeLPFGeode
