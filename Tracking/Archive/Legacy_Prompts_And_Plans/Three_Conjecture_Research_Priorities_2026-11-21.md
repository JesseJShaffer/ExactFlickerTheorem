# Research priorities for Goldbach, twin primes and the Riemann hypothesis

21 November 2026. **I recommend Goldbach first, twin primes second and RH third for this project’s next proof effort.** I give the most weight to whether the next result would establish something about actual prime placements and could be reused elsewhere in NewMagik. RH has the broadest potential mathematical impact. None of the evidence reviewed supports a numerical probability of resolving any of the three conjectures.

| Priority | Available information and prospect of progress | Wider impact |
|---|---|---|
| **1. Binary Goldbach** | The kernel has a certified prefix through 4,194,304, a target-specific square-root decoder, a two-unit transfer and counts by the actual first owner and cofactor. Thirty of the 135 archived advances retained zero old winning rows. The source-by-source release floor with head cutoff 2 was already positive on all thirty. These give a concrete route to a theorem about an unbounded family of targets. [Verified prefix](../Goldbach/Research/SquareTailCoverage.lean#L233) · [Residual capstone](../Goldbach/Research/CubeFloorSecantWing.lean#L340) · [Transfer data](Goldbach_Twin_Workspace_Review_2026-11-21.md#the-135-two-unit-advances) | A proof would settle a foundational problem in additive number theory. Public computation has already verified the binary conjecture through $4\cdot10^{18}$. A family theorem with a uniform proof is a more promising marginal contribution than another short numerical prefix. [Oliveira e Silva, Herzog and Pardi](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf) |
| **2. Twin primes** | Both-endpoint square-root screening, semiprime orientation and exact overlap counts already exist. For infinitude the kernel needs a surviving physical window beyond every starting bound. The current theorem makes the needed strict inequality explicit. Testing two-unit Goldbach transfers also tests these operations. [Reciprocal segment](../TwinPrimes/TwinReciprocalSegmentReduction.lean#L74) · [Unbounded-window criterion](../TwinPrimes/TwinSegmentRelayAndBisection.lean#L387) · [Transfer bound](../Goldbach/Research/TwinGoldbachTransfer.lean#L425) | Proving infinitely many gaps of exactly two would settle how closely consecutive primes can recur. Polymath’s unconditional bounded-gap result gives infinitely many gaps at most 246. [Polymath’s theorem](https://arxiv.org/abs/1407.4897) |
| **3. RH, with GRH as a separate stronger target** | The new phase proof identifies an actual zeta factor and the actual character functions. This is good material for a verified analytic library. In the critical strip the special phase has exactly the original zeros. A zero-location result needs independent control, such as positivity of the correct full form. The finite prime-power energy gives positivity of its own form. [FiberSpace inventory](FiberSpace_ESRH_Research_Inventory_2026-11-21.md) · [GRH research notes](Specsheets/Stage10_RiemannHypothesis_Specsheet.md#grh-research-note-of-21-november-2026) · [Finite energy](../RiemannHypothesis/ComplexBridge/SpectralPositivityAndSiegelGate.lean#L1161) | RH would control fluctuations in prime distribution. I rank it highest on breadth of scientific impact and lowest on the present project’s evidence for a full proof. [Clay Mathematics Institute](https://www.claymath.org/millennium/Riemann-Hypothesis/) |

## Why begin with the Goldbach rails 4 and 10

Write the destination as $E=2M$, with $M\ge6$. Assume $M$ and $E-3$ are composite, so the diagonal and the summand 3 are unavailable. If $E\equiv4$ or $10\bmod12$, then $E\equiv1\bmod3$. The two primes in any winning row must both be $2\bmod3$. The preceding upper endpoint is two smaller than the new upper prime, so it is an odd multiple of 3 greater than 3. Its least prime factor is exactly 3. Every winning coordinate therefore comes from an old composite with first owner 3. The Lean proof below establishes equality of the **sets of physical coordinates**, including the empty-set case. It strengthens the existing exclusion of a two-unit twin bridge on these rails. [Existing modulo-three lemma](../Goldbach/Research/MURPlacements.lean#L153) · [FTDM release and cofactor](../Goldbach/Research/TwinGoldbachTransfer.lean#L238)

At $50\to52$, the lower primes $5,11,23$ stay fixed while the upper addresses change as $45\to47$, $39\to41$, and $27\to29$. All three old upper endpoints have first owner 3 and different factorizations. An independent enumeration through destination 10,000 checked 533 eligible targets on rail 4 (35,255 winning coordinates) and 305 on rail 10 (22,829 coordinates). Every old upper endpoint had first owner 3. The exact set identity below applies to arbitrary size. Universal existence is a separate statement.

**Next milestone.** Use old upper addresses $3k$, destination upper addresses $3k+2$, and lower addresses $E-2-3k$. Select eligible cofactors from the old FTDM records, then use the two-ended square-root tail and the species of $3k$ to certify one release on an arithmetically specified unbounded subfamily of these residual targets. State the family using conditions checkable before testing the destination primes. A positive lower bound there advances Goldbach and tests the same overlap accounting used in the twin-prime work. [Owner-cofactor floor](../Goldbach/Research/TwinGoldbachTransfer.lean#L365) · [Prime-anchored composite-offset reduction](../Goldbach/Research/ForwardBitmapStepping.lean#L337)

## Checked owner identity

This research check imports the existing kernel definitions. It was elaborated in isolation on Lean 4.36.0 with warnings treated as errors. The axiom report returned `propext`, `Classical.choice` and `Quot.sound`. The proof is preserved here for replay.

```lean
import Goldbach.Research.TwinGoldbachTransfer
import LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover

set_option autoImplicit false
open ExactFlickerTheorem
open Goldbach.Research
open Goldbach.Research.FlickerFTDMTransmission (frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open Goldbach.Research.TwinGoldbachTransfer
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

namespace ResearchPriority

theorem residual_winners_eq_owner_three_releases {A M : ℕ} (hA : 0 < A) (hM : 6 ≤ M)
    (hres : ResidualMidpoint M) (hrail : (2*M)%3 = 1) :
    frameWinners A (2*M) =
      (released A (2*M-2)).filter (fun a => (oldUpper A (2*M-2) a).lpfDivisor = 3) := by
  classical
  obtain ⟨_, hdiag, hthree⟩ := hres
  have avoids {n : ℕ} (hp : n.Prime) (hne : n ≠ 3) : n%3 ≠ 0 := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  ext a
  constructor
  · intro ha
    obtain ⟨⟨hl, hu⟩, hp, hq⟩ := (mem_frameWinners hA).mp ha
    have haM : a ≠ M := fun he => hdiag (he ▸ hp)
    have ha3 : a ≠ 3 := fun he => hthree (he ▸ hq)
    have hl3 := avoids hp ha3
    have hu3 := avoids hq (by omega)
    have hodd : (2*M-a)%2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
    have hs : a + (2*M-a) = 2*M := by omega
    have hm : (a%3 + (2*M-a)%3)%3 = 1 := by rw [← Nat.add_mod, hs, hrail]
    have hb : (2*M-a)%3 = 2 := by omega
    have hshift : (2*M-2-a)+2 = 2*M-a := by omega
    have hm' : ((2*M-2-a)%3 + 2)%3 = 2 := by
      have h := (congrArg (fun n : ℕ => n % 3) hshift).trans hb
      change ((2*M-2-a)+2)%3 = 2 at h
      rw [Nat.add_mod (2*M-2-a) 2 3] at h
      exact h
    have hd : 3 ∣ 2*M-2-a := Nat.dvd_of_mod_eq_zero (by omega)
    have hcomp : ¬ (2*M-2-a).Prime := by
      intro hp'
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp').mp hd
      omega
    have hfac : (2*M-2-a).minFac = 3 := by
      have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
      have hlo := (Nat.minFac_prime (by omega : 2*M-2-a ≠ 1)).two_le
      have hne : (2*M-2-a).minFac ≠ 2 := by
        intro he
        have hm := Nat.minFac_dvd (2*M-2-a)
        rw [he] at hm
        omega
      omega
    have hadd : 2*M-2-a+2 = 2*M-a := by omega
    have hr := (mem_released (E := 2*M-2) hA).mpr
      ⟨⟨hl, by omega⟩, hp, hcomp, hadd.symm ▸ hq⟩
    exact Finset.mem_filter.mpr ⟨hr, (released_owner_cofactor hA hr).1.trans hfac⟩
  · intro ha
    have hr := (Finset.mem_filter.mp ha).1
    have hw : a ∈ frameWinners A (2*M-2+2) := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
    simpa only [show 2*M-2+2 = 2*M by omega] using hw

#print axioms residual_winners_eq_owner_three_releases
end ResearchPriority
```

