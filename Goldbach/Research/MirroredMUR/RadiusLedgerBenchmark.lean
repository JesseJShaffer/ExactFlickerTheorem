import Goldbach.Research.MirroredMUR.ReceivedRadiusLedger
import Goldbach.Research.ProofPathChecks.SegmentedRailCoverage
import Mathlib.Tactic.Eval

/-! The three carrier-specific counts at midpoint 18,754. A square-onset
bitmap is generated once and independently checked by kernel reduction. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open ProofPathChecks.SegmentedRailCoverage (segmentPrime segmentPrime_bit)

private def benchmarkBits : ℕ := eval% segmentPrime 0 37509

set_option exponentiation.threshold 200000 in
set_option maxRecDepth 4096 in
private theorem checkedBits : benchmarkBits=segmentPrime 0 37509 := by with_unfolding_all rfl

private def pairBit (r : ℕ) : Bool :=
  benchmarkBits.testBit (18754-r) && benchmarkBits.testBit (18754+r)

private theorem bit_prime {n : ℕ} (h : n<37509) : benchmarkBits.testBit n=true ↔ n.Prime := by
  simp [checkedBits,segmentPrime_bit,h]

private theorem reads {A : ℕ} (pos : 0<A) (D : Finset ℕ) (fit : ∀ r∈D, r≤18752) :
    receivedCell A 18754 D (.P_A,.P_A)=D.filter (fun r => pairBit r=true) := by
  rw [received_prime_radii pos (by omega) D fit]
  apply Finset.filter_congr
  intro r hr
  have h := fit r hr
  simp [pairBit,checkedBits,segmentPrime_bit,show 18754-r<37509 by omega,show 18754+r<37509 by omega]

def predecessorBank18754 : Finset ℕ :=
  (Finset.Ico 1 6252).filter (fun r => (18754-r).Prime)

set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

private theorem horizonBits :
    (Finset.range 567).filter (fun r => pairBit r=true)={297,315,327,387,453,465,555} := by
  apply Finset.ext
  intro r
  by_cases h : r<567
  · have checked : ((List.range 567).all (fun i => pairBit i ==
        ([297,315,327,387,453,465,555] : List ℕ).contains i))=true := by rfl
    have eq := List.all_eq_true.mp checked r (List.mem_range.mpr h)
    simpa [Finset.mem_filter,h,beq_iff_eq] using congrArg (· = true) (beq_iff_eq.mp eq)
  · simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]; omega

private theorem clippedCount : ((Finset.Ico 1 6252).filter (fun r => pairBit r=true)).card=81 := by rfl

private theorem fullCount : ((Finset.range 18753).filter (fun r => pairBit r=true)).card=274 := by rfl

theorem three_carriers_at_18754 {A : ℕ} (pos : 0<A) :
    receivedCell A 18754 (Finset.range 567) (.P_A,.P_A)={297,315,327,387,453,465,555} ∧
    (receivedCell A 18754 predecessorBank18754 (.P_A,.P_A)).card=81 ∧
    (receivedCell A 18754 (Finset.range 18753) (.P_A,.P_A)).card=274 := by
  have horizon := reads pos (Finset.range 567) (by intro r hr; have := Finset.mem_range.mp hr; omega)
  have full := reads pos (Finset.range 18753) (by intro r hr; have := Finset.mem_range.mp hr; omega)
  have fit : ∀ r∈Finset.Ico 1 6252, r≤18752 := by intro r hr; have := Finset.mem_Ico.mp hr; omega
  have clipped := received_prime_radii pos (by omega : 2≤18754) predecessorBank18754
    (fun r hr => fit r (Finset.mem_filter.mp hr).1)
  have exactClip : receivedCell A 18754 predecessorBank18754 (.P_A,.P_A)=
      receivedCell A 18754 (Finset.Ico 1 6252) (.P_A,.P_A) := by
    rw [clipped,received_prime_radii pos (by omega) _ fit]
    ext r
    simp [predecessorBank18754]
    tauto
  exact ⟨horizon.trans horizonBits,congrArg Finset.card (exactClip.trans (reads pos _ fit)) |>.trans clippedCount,
    (congrArg Finset.card full).trans fullCount⟩

private def oldKey (a : ℕ) : Bool :=
  decide (a<18753) && benchmarkBits.testBit a && benchmarkBits.testBit (37506-a)

private def newKey (a : ℕ) : Bool := benchmarkBits.testBit a && benchmarkBits.testBit (37508-a)

private def clippedKeys := Finset.Ico 12503 18754

private theorem turnoverTable :
    let V := clippedKeys.filter (fun a => oldKey a=true)
    let U := clippedKeys.filter (fun a => newKey a=true)
    V.card=219 ∧ (U∩V).card=25 ∧ (U\V).card=56 ∧ (V\U).card=194 ∧ U.card=81 := by
  intro V U
  have keep : U∩V=clippedKeys.filter (fun a => (newKey a && oldKey a)=true) := by
    ext a; simp [U,V]; tauto
  have rel : U\V=clippedKeys.filter (fun a => (newKey a && !oldKey a)=true) := by
    ext a; by_cases h : a∈clippedKeys <;> simp [U,V,h]
  have blk : V\U=clippedKeys.filter (fun a => (oldKey a && !newKey a)=true) := by
    ext a; by_cases h : a∈clippedKeys <;> simp [U,V,h]
  rw [keep,rel,blk]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Exact turnover on the archived lower addresses, read once at each target. -/
theorem predecessor_turnover_at_18754 {A : ℕ} (pos : 0<A) :
    let V := Finset.Ico 12503 18753 ∩ FlickerFTDMTransmission.frameWinners A 37506
    let U := Finset.Ico 12503 18754 ∩ FlickerFTDMTransmission.frameWinners A 37508
    V.card=219 ∧ (U∩V).card=25 ∧ (U\V).card=56 ∧ (V\U).card=194 ∧ U.card=81 := by
  intro V U
  have old : V=clippedKeys.filter (fun a => oldKey a=true) := by
    ext a
    simp only [V,clippedKeys,Finset.mem_inter,Finset.mem_Ico,Finset.mem_filter,oldKey,
      ForwardBitmapStepping.mem_frameWinners pos,Bool.and_eq_true,decide_eq_true_eq]
    by_cases inside : 12503≤a ∧ a<18754
    · rw [bit_prime (by omega : a<37509),bit_prime (by omega : 37506-a<37509)]
      simp [inside.1,inside.2,show 2≤a by omega,show a≤37506/2 by omega,and_assoc]
    · tauto
  have new : U=clippedKeys.filter (fun a => newKey a=true) := by
    ext a
    simp only [U,clippedKeys,Finset.mem_inter,Finset.mem_Ico,Finset.mem_filter,newKey,
      ForwardBitmapStepping.mem_frameWinners pos,Bool.and_eq_true]
    by_cases inside : 12503≤a ∧ a<18754
    · rw [bit_prime (by omega : a<37509),bit_prime (by omega : 37508-a<37509)]
      simp [inside.1,inside.2,show 2≤a by omega,show a≤37508/2 by omega]
    · tauto
  rw [old,new]
  exact turnoverTable

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
