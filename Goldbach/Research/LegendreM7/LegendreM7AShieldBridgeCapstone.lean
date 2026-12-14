module

public import Goldbach.Research.LegendreM7.WideLeakYRoughCutoffs
public import Goldbach.Research.LegendreM7.MultiRulerShieldFallback
public import Goldbach.Research.LegendreM7.CubicNearBandBridge
public import Goldbach.Research.JhObstruction.JhM6Split
public import Goldbach.Research.JhObstruction.JhM6Frontier
public import Goldbach.Research.JhObstruction.JhM6Relay
public import Goldbach.Research.JhObstruction.JhM6Trough
public import Goldbach.Research.JhObstruction.JhMarkRelay
public import Goldbach.Research.JhObstruction.JhSquareGap
public import Goldbach.Research.JhObstruction.JhShellGrid
public import Goldbach.Research.JhObstruction.JhHeadTurnover
public import Goldbach.Research.JhObstruction.JhReciprocal
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion
public import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreM7

@[expose] public section

open FirstWave Finset PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open Topologies.Domains.ExactExponentDomains_PrimeEx

/-- Only test multiplicity in the strict cube region. -/
def shieldRows (W t h p y : ℕ) :=
  if (t+h)*W-1 < p*(y+1)^2 then ∅ else
  (splitBank W t h p y \ pairBank W t h p).filter fun u =>
    2*p ≤ u ∧ ((t+h)*W-1 < p*(y+1)^3 → bigOmega u = 2)

theorem shield_rows_exact (W t h p y : ℕ) :
    shieldRows W t h p y = wideLeaks W t h p y := by
  by_cases hc : (t+h)*W-1 < p*(y+1)^2
  · rw [shieldRows,ite_eq_left hc,wideLeaks_empty_of_y_rough_cutoff hc]
  rw [shieldRows,ite_eq_right hc]
  have he := split_no_near_leaks W t h p y
  ext u
  refine ⟨fun hu => he ▸ (mem_filter.mp hu).1,fun hu => ?_⟩
  have hs : u ∈ splitBank W t h p y \ pairBank W t h p := by rwa [he]
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hs
  exact mem_filter.mpr ⟨hs,le_of_not_gt (fun hn => hb (near_no_debit hn ha)),
    fun h3 => (wideLeaks_pure_two_factor_of_cube_cutoff hu h3).1⟩

def shieldSpill (W t h q z y : ℕ) :=
  ∑ p ∈ trimmedSources W t h q z y, (shieldRows W t h p y).card

theorem shield_spill_exact (W t h q z y : ℕ) :
    shieldSpill W t h q z y = wideSpill W t h q z y := by
  rw [wideSpill_trim]
  exact sum_congr rfl fun p _ => congrArg Finset.card (shield_rows_exact W t h p y)

/-- Positivity is a strict comparison of natural numbers throughout. -/
theorem shield_balance_iff {n t h y : ℕ} (ht : t ∈ freshGaps n h) (hy : y ≤ scanCut n h) :
    let W := genPrimorial n
    let q := genPrimeAt (n+1)
    let z := scanCut n h
    shieldSpill W t h q z y < blockPure W t h ↔ splitBill W t h q z y < headSupply W t h q z := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
  have he := split_balance (generatedStage_invariant n).2.2.1.symm hl (scan_cube hu) hy
  dsimp only at he ⊢
  rw [shield_spill_exact]
  constructor <;> intro ha <;> linarith

/-- The head remains fixed across a stage, including disconnected fresh runs. -/
def ShieldPass (n h : ℕ) : Prop :=
  let W := genPrimorial n
  let q := genPrimeAt (n+1)
  let z := scanCut n h
  ∃ y, y ≤ 3*W.sqrt ∧ y ≤ z ∧
    let A := fun t => blockPure W t h
    let B := fun t => shieldSpill W t h q z y
    ∀ t ∈ freshGaps n h, marginTrough (freshGaps n h) A B t → B t < A t

theorem shield_pass_iff (n h : ℕ) : ShieldPass n h ↔ TroughPass n h := by
  unfold ShieldPass TroughPass
  dsimp only
  constructor
  · rintro ⟨y,hb,hy,hm⟩
    have he := (trough_reduction _ _ _).mp hm
    exact ⟨y,hb,hy,fun t ht _ => (shield_balance_iff ht hy).mp (he t ht)⟩
  · rintro ⟨y,hb,hy,hm⟩
    have he := (trough_reduction _ _ _).mp hm
    exact ⟨y,hb,hy,fun t ht _ => (shield_balance_iff ht hy).mpr (he t ht)⟩

/-- A shell can use any one certified ruler. The alternative is the
    uniform dual test on the reduced carrier, which remains open. -/
theorem legendre_m7a_shield_bridge_capstone {N : ℕ} (hn : 1 ≤ N)
    (test : (∃ k, 1 ≤ markHeight (genPrimorial k) N ∧
      markStart (genPrimorial k) N < JhSq (genPrimorial k) (markHeight (genPrimorial k) N)) ∨
      (∀ n, 3 ≤ n → ShieldPass n 2)) : ShellPrime N := by
  rcases test with hs | ht
  · exact shield_fallback_shell_prime hn hs
  · exact m6_dual_relay (fun n h => (shield_pass_iff n 2).mp (ht n h)) N hn

theorem shield_uniform_relay (test : ∀ n, 3 ≤ n → ShieldPass n 2) :
    ∀ N, 1 ≤ N → ShellPrime N :=
  fun _ hn => legendre_m7a_shield_bridge_capstone hn (Or.inr test)

end
end ExactFlickerTheorem.Research.LegendreM7
