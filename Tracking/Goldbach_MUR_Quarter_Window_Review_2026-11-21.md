# Mirrored MUR and the aligned quarter-window

21 November 2026 · Review of the proposed modification to Goldbach option 1

**Recommendation.** Retain the address and both received FTDM samples when consuming first incidence. Use the existing square-onset strike to decide whether an address is lost. On the aligned quarter, the native `clippedFloor` then gives the exact number of ordinary Goldbach winners. The isolated Lean fixture below proves this for every fitting clip, wave modulus and alignment width. It also proves the connection to the existing species tensor. The result supplies a count for a prescribed target. A proof that this count is positive for at least one prescribed clip of each remaining even target would discharge the corresponding continuation step. [Native quarter](../Goldbach/Research/ProofPathChecks/SixRailWaveSync.lean#L322) · [Native tail and clipped floor](../Goldbach/Research/TwinGoldbachTransfer.lean#L78) · [Earlier bitmap coefficient](Goldbach_Legendre_Regression_2026-11-21.md#deconstructing-the-generalized-formula-in-ideasconvocontinued)

## What to retain at first incidence

For $E=2M$, a physical set $C\subseteq[2,M]$ and ordered species $\sigma,\tau$, keep the addresses where `pairedRead` returns $\sigma$ on the lower endpoint and $\tau$ on the upper endpoint. The existing `mirroredSpeciesPairTensor` takes radii and returns a cardinality. Putting $d=M-a$ is a bijection on the chosen clip. Its inverse is $a=M-d$, with $d=0$ covering the diagonal. The checked theorem `tensor_eq_physical_rows` equates the native tensor cell on those radii to the size of the received FTDM cell on $C$. This works for every ordered pair of species. In particular one may take $C$ to be a single first-owner fiber. [Tensor definition](../FlickerWaveform/ExactSpeciesBridge.lean#L132) · [Paired transmission and stepping](../Goldbach/Research/FlickerFTDMTransmission.lean#L405)

The five exponents in the proposed polynomial give the factorization shape. For example, 15 and 35 have the same corrected RSC tuple. The physical address $a$ provides the link back to the divisor, cofactor, two endpoint phases, prime subfamilies and source-specific depth pulses. The polynomial is a projection of these address records. On a ray $a=x+Wj$, positive $W$ makes distinct copy indices distinct addresses. When clips overlap, take the union of the physical addresses before counting pairs. [Sample fields](../FTDM_Orthogonal_WaveModulator/FTDMPulseLocalSet.lean#L17) · [Transmitted source bands](../Goldbach/Research/FlickerFTDMTransmission.lean#L268)

`TwoSourceReplay.strikes` tests $p\mid a$ or $p\mid E-a$. Its first charge is the least selected source meeting a row. The arithmetic loss predicate at endpoint $n$ is $p\mid n$ and $p^2\le n$. Raw divisibility can remove a prime seed when $n=p$. At $E=138$, $W=30$ and $a=7$, the raw source 7 fires but the lower endpoint 7 and its mirror 131 are both prime. The proper-strike predicate preserves this winner. Raw phase counts remain valid as upper bounds on losses and on selections where their equivalence to the proper predicate has been proved. [Replay charge](../Goldbach/Research/PairedContinuation/TwoSourceReplay.lean#L37) · [Proper square onset](../Goldbach/Research/CatalanCorrelatedOwners.lean#L23)

## Exact quarter-window count

Put $H=E-5\ge36$, $b=\lfloor\sqrt H/2\rfloor$ and $A_W=W\lfloor H/(4W)\rfloor$. Choose $W>0$ and $C\subseteq\{a:5\le a<A_W\}$. The lower bound $a\ge5$ keeps $E-a\le H$. Let $V$ be the rows in $C$ surviving both proper head screens through $b$. The wave modulus used by the FTDM may be $W$ or an independently chosen positive modulus.

* Each surviving lower endpoint is prime. A composite would have LPF at least $b+1$ and would therefore be at least $(b+1)^2$, beyond the lower clip.
* Since $4(b+1)^2>H$ and $b+1\ge4$, the upper endpoint is below $(b+1)^3$. A surviving upper composite has precisely two prime factors counted with multiplicity, $E-a=pq$ with $b<p\le q$. Ordered factors give one address and one proper future owner $p$. For $p<q$ the other divisor satisfies $q^2>pq$. At $p=q$ the upper label is SQ-A. At $p<q$ it is pure P-2 inside P-B.
* The existing `clippedFloor` equals $|C\cap\mathrm{frameWinners}|$. Equivalently, $|V|$ is the sum of the winning rows, the placed upper prime squares and the placed upper distinct semiprimes. No future upper row on this carrier can earn a second proper-owner credit. Earlier joint head strikes may still coincide. [General subcubic owner count](../Goldbach/Research/PairedContinuation/WaveOwnerCount.lean#L106) · [LPF/GPF product catalog](../Goldbach/Research/PairedContinuation/CofactorWindow.lean#L18)

## The first continuation test

Start with **$E_4$ and $E_{10}$**. On every rail a future square $p^2$ has $p>3$, so $p^2\equiv1\bmod24$. Its only possible lower phase is $a\equiv E-1\bmod24$. On these two rails $E\equiv4\bmod6$, which would make $3\mid a$. The lower endpoint is already prime and at least 5. This eliminates all SQ-A losses on both rails. On the other four rails the same congruence isolates a single lower phase modulo 24 for square losses. [Native square signature](../Topologies/SignedCoordinateGridTopology.lean#L211)

Choose the carrier from the incoming primorial wave and the legal $P_{n+1}$ shift before reading the winning bits. The mixed-loss catalog on these two rails is the set of prime pairs

$$
\{(p,q):b<p\le\lfloor\sqrt H\rfloor,\ p<q,\ pq\le H,\ E-pq\in V\}.
$$

The factors come from smaller prime tables. Indeed $p\ge b+1$ and $pq\le H<4(b+1)^2$ imply $q\le\lfloor H/p\rfloor<4(b+1)$. On a chosen ray $a=x+Wj$, the additional condition is $pq=E-x-Wj$ in the physical quotient interval. If $p\nmid W$, there is one possible residue of $j\bmod p$ for this source. A clip of at most $p$ consecutive indices therefore gives it at most one strike. If $p\mid W$, the required phase is $p\mid E-x$ and the quotient interval still applies. These are inputs for comparing the product count with $|V|$ without first testing upper primality.

The remaining statement should make the comparison strict on at least one prescribed clip, or their physical union, at each residual target. An arbitrary nonempty clip can be exhausted. At $E=136$, $W=30$, the admissible choice $C=\{17\}$ survives the head and has $E-17=119=7\cdot17$. The mixed count equals $|V|=1$. The quarter can also be empty when the alignment width exceeds the available span. The next even target beyond the current local binary prefix is 223,092,872. Stage 19 supplies coverage through 223,092,868 and the boundary pair is $613+223{,}092{,}257$. [Prefix and shift transfer](Goldbach_Legendre_Regression_2026-11-21.md#which-goldbach-obligations-coincide)

## The quarter clip at the 23# boundary

The earlier eight-slot experiment used $30\lfloor E/120\rfloor+r+30j$ for $r>0$ and $0\le j<8$, entirely above the aligned cut. For the same 10,000 even targets, from 223,092,872 through 223,112,870, I used $a=A_{30}-240+r+30j$ on the eight unit phases modulo 30. Every address now lies strictly below $A_{30}$. The calculation compared a segmented least-factor sieve on the physical endpoints against an ordered product catalog on the reflected interval. The head cutoff was $b=7{,}468$ throughout. [Earlier carrier definition](Goldbach_Legendre_Regression_2026-11-21.md#mur-regression-on-all-six-even-rails)

| Targets selected | Targets | First clip contains an ordinary pair | No row survives the head | Head rows survive and all are lost |
| --- | ---: | ---: | ---: | ---: |
| All six even rails | 10,000 | 7,471 | 2,140 | 389 |
| Only legal $P_{n+1}$ shifts with composite offset $E-P$ | 3,256 | 2,291 | 830 | 135 |

The full run gave 17,013 surviving row occurrences, comprising 15,131 winners and 1,882 distinct semiprimes. The upper endpoints all lie between $12{,}935^2$ and $12{,}936^2$, so this sample can exercise the mixed-product obstruction on all six rails. The smaller-scale run below exercises the square branch.

Two cases give a reproducible target for a continuance lemma. The table gives the first occupied all-loss clip in the composite-offset subset on each rail where upper prime squares are impossible. Each clip moves 240 units inward from its predecessor with the wave phase preserved.

| Rail | Target and step | First clip, sole survivor | Second clip | Third clip, prime pair |
| --- | --- | --- | --- | --- |
| $E_4$ | $E=223{,}093{,}252$, $P=223{,}093{,}237$, $Q=223{,}093{,}253$, $s=6$, offset 15 | $a=55{,}773{,}173$, $E-a=12{,}373\cdot13{,}523$ | Empty after the head | $55{,}772{,}789+167{,}320{,}463$ |
| $E_{10}$ | $E=223{,}092{,}946$, $P=223{,}092{,}937$, $Q=223{,}092{,}949$, $s=3$, offset 9 | $a=55{,}773{,}203$, $E-a=9{,}203\cdot18{,}181$ | Empty after the head | $55{,}772{,}687+167{,}320{,}259$ |

For both rows $E=P+3+2s\le Q+1$ with $Q$ the successor of $P$. The examples distinguish the two questions a continuation rule must address. It needs head-cleared addresses somewhere in its chosen family of clips, and it needs at least one of them outside the placed mixed-product catalog. [Shift characterization](../Goldbach/Research/ForwardBitmapStepping.lean#L152)

## Verification

On the full odd quarter at $E=138$, $W=30$, $H=133$, $b=5$ and $A_W=30$, the winning lower addresses are $7,11,29$. Address 17 sees the upper square 121. Addresses 5 and 19 see the upper products $133=7\cdot19$ and $119=7\cdot17$. The ledger reads $6=3+1+2$. Restricting to bilateral unit lanes modulo 30 removes the seed at 5 and gives $5=3+1+1$.

An independent Python replay checked every even $42\le E\le2400$ at widths 6, 30 and 210, for 3,540 target-width selections including 444 empty geometric windows. Factoring each surviving address and independently enumerating ordered prime products gave 64,197 head-surviving row occurrences, 49,952 winners, 1,427 square losses and 12,818 distinct-product losses. Each occurrence is counted in its own target and width. Square losses by rail $0,2,4,6,8,10$ were $369,296,0,387,375,0$.

Trial division also reproduced the LPF cycle $397\to421\to419\to397$ at $E=181{,}848$, the independent witness $311+181{,}537$, and both empty depth-4,003 banks with their outside witnesses at 317,395,192 and 361,497,412. A branch-by-branch continuation needs a descent or a separate coverage argument. [Logged cycle](Goldbach_Spec_sheet_v03.md#L303) · [Held-out banks and witnesses](../Goldbach/Research/PairedContinuation/PrimorialWaveSubspecies.lean#L157)

The Lean fixture was compiled with warnings as errors on the pinned 4.36.0 toolchain using cached project dependencies. Its ten public statements passed independent kernel replay. Axiom inspection of the ten reported only `propext`, `Classical.choice` and `Quot.sound`. Fixture SHA-256 `40ef1bcc77e94e59ead7f416dcefc7a140f92fcaff02a41828a1a8da096383f4`. Only Tracking documentation was edited in the project for this review.

<details>
<summary>Isolated Lean verification fixture</summary>

```lean
import Topologies.SignedCoordinateGridTopology
import FlickerWaveform.ExactSpeciesBridge
import Goldbach.Research.ProofPathChecks.SixRailWaveSync
import Goldbach.Research.PairedContinuation.CofactorWindow
import Goldbach.Research.PvenChannelPartition

namespace ExactFlickerTheorem.QuarterReview

open Goldbach.Research
open Goldbach.Research.ProofPathChecks.SixRailWaveSync
open Goldbach.Research.PairedContinuation
open Goldbach.Research.TwinGoldbachTransfer (cleared)
open Goldbach.Research.CatalanCorrelatedOwners (squareStrike cutoffPulseRows)
open Goldbach.Research.PairedFTDMWave (clockPulse_eq firstPulseOwner_eq)
open Goldbach.Research.FlickerFTDMTransmission (pairedRead pairedRead_at frameWinners)
open Goldbach.Research.ForwardBitmapStepping (mem_frameWinners)
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation (readTDMBurauState)
open FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet (decodeFTDMSample_reconstruct_and_rsc_sound)
open PrimePulseGenerator.FactorialPrimorialGeneratorSource (mem_derivedGeneratorFinset_iff_prime)
open ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 exactSpeciesOf)
open FlickerWaveform.ExactSpeciesBridge (mirroredSpeciesPairTensor exactSpeciesOf_eq_PA_iff_prime)
open Goldbach.OtherLocalLawsAndLimits (isPrimeSqrtExec_eq_true_iff_prime)

/-- Lower addresses of one typed cell, prior to any cardinal projection. -/
def rowCell (A E : ℕ) (C : Finset ℕ) (l u : ExactSpecies14) : Finset ℕ :=
  C.filter fun a =>
    let row := pairedRead A E (readTDMBurauState A a)
    row.1.species14 = l ∧ row.2.species14 = u

theorem rowCell_at {A M : ℕ} (hA : 0 < A) (C : Finset ℕ)
    (fit : ∀ a ∈ C, 2 ≤ a ∧ a ≤ M) (l u : ExactSpecies14) :
    rowCell A (2*M) C l u = C.filter (fun a => exactSpeciesOf a = l ∧ exactSpeciesOf (2*M-a) = u) := by
  apply Finset.filter_congr
  intro a ha
  obtain ⟨h₂, hm⟩ := fit a ha
  have sound (n : ℕ) (hn : 2 ≤ n) := (decodeFTDMSample_reconstruct_and_rsc_sound (A := A) hA hn).2.2.2.2.2.2.2.2.2.1.2.1
  simp only [pairedRead_at hA (by omega : a ≤ 2*M), sound a h₂, sound (2*M-a) (by omega)]

/-- The existing tensor uses radii; reflection is injective on the physical clip. -/
theorem tensor_eq_physical_rows {A M : ℕ} (hA : 0 < A) (C : Finset ℕ)
    (fit : ∀ a ∈ C, 2 ≤ a ∧ a ≤ M) (l u : ExactSpecies14) :
    mirroredSpeciesPairTensor M (C.image (fun a => M-a)) l u =
      (rowCell A (2*M) C l u).card := by
  rw [rowCell_at hA C fit]
  let good := C.filter fun a => exactSpeciesOf a = l ∧ exactSpeciesOf (2*M-a) = u
  have hset : (C.image (fun a => M-a)).filter (fun d => exactSpeciesOf (M-d) = l ∧
      exactSpeciesOf (M+d) = u) = good.image (fun a => M-a) := by
    ext d
    constructor
    · intro h
      obtain ⟨im, hl, hu⟩ := Finset.mem_filter.mp h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp im
      have hm := (fit a ha).2
      rw [show M-(M-a)=a by omega] at hl
      rw [show M+(M-a)=2*M-a by omega] at hu
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hl, hu⟩, rfl⟩
    · intro h
      obtain ⟨a, hg, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hl, hu⟩ := Finset.mem_filter.mp hg
      have hm := (fit a ha).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ha, by simpa only [show M-(M-a)=a by omega] using hl,
        by simpa only [show M+(M-a)=2*M-a by omega] using hu⟩
  unfold mirroredSpeciesPairTensor
  rw [hset]
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  have h₁ := (fit a (Finset.mem_filter.mp ha).1).2
  have h₂ := (fit b (Finset.mem_filter.mp hb).1).2
  change M-a=M-b at heq
  omega

theorem quarter_size {H : ℕ} (hH : 36 ≤ H) :
    let k := H.sqrt/2+1
    H < 4*k^2 ∧ H/k < k^2 := by
  intro k
  have hs := Nat.sqrt_lt'.mp (by dsimp [k]; omega : H.sqrt < 2*k)
  rw [mul_pow] at hs
  have hk : 4 ≤ k := by
    have h6 : 6 ≤ H.sqrt := Nat.le_sqrt.mpr hH
    dsimp [k]; omega
  have hfour : H < 4*k^2 := by norm_num at hs; omega
  refine ⟨hfour, (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr ?_⟩
  exact hfour.trans_le (by simpa only [Nat.mul_comm (k^2) k] using Nat.mul_le_mul_right (k^2) hk)

private theorem head_lpf {A b a : ℕ} {C : Finset ℕ} {f : ℕ → ℕ}
    (ha : a ∈ C) (hn : 2 ≤ f a) (miss : a ∉ cutoffPulseRows A b C f)
    (composite : ¬(f a).Prime) : b < (f a).minFac := by
  by_contra! h
  have hp := Nat.minFac_prime (show f a ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < f a) composite
  apply miss
  exact Finset.mem_biUnion.mpr ⟨_, mem_derivedGeneratorFinset_iff_prime.mpr ⟨h, hp⟩,
    Finset.mem_filter.mpr ⟨ha, (by simpa [sq] using hsq), by simp [clockPulse_eq hp.pos, Nat.minFac_dvd]⟩⟩

theorem quarter_row {A W E a : ℕ} {C : Finset ℕ} (hH : 36 ≤ E-5)
    (fit : ∀ x ∈ C, 5 ≤ x ∧ x < alignedQuarter W E)
    (ha : a ∈ cleared A ((E-5).sqrt/2) C id (fun x => E-x)) :
    a.Prime ∧ ((E-a).Prime ∨ ∃ p q, p.Prime ∧ q.Prime ∧ (E-5).sqrt/2 < p ∧
      p ≤ q ∧ E-a = p*q) := by
  obtain ⟨hC, hmiss⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨h5, hcut⟩ := fit a hC
  have hW : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter, Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  have hu : 2 ≤ E-a := by omega
  have lo : a.Prime := by
    by_contra hc
    have hmin := head_lpf (f := id) hC (by change 2 ≤ a; omega) (fun h => hmiss (Finset.mem_union_left _ h)) hc
    have upper := hcut.trans (aligned_quarter_below_square W E)
    have lower := Nat.minFac_sq_le_self (by omega : 0 < a) hc
    have hpow := Nat.pow_le_pow_left (by exact hmin : (E-5).sqrt/2+1 ≤ a.minFac) 2
    omega
  refine ⟨lo, ?_⟩
  by_cases hp : (E-a).Prime
  · exact Or.inl hp
  · right
    have hmin := head_lpf (f := (fun x => E-x)) hC hu (fun h => hmiss (Finset.mem_union_right _ h)) hp
    have hc : earlierOwnersClear A ((E-5).sqrt/2+1) (E-a) := by
      rw [earlierOwnersClear, firstPulseOwner_eq hu]
      exact Or.inr hmin
    have prod := composite_mem_upperProducts (A := A) (z := (E-5).sqrt/2+1) (L := 0) (H := E-5)
      (by omega) (Nat.zero_le _) (by omega) hu (quarter_size hH).2 hc hp
    obtain ⟨p, hpm, hqp⟩ := Finset.mem_biUnion.mp prod
    obtain ⟨q, hqm, hprod⟩ := Finset.mem_image.mp hqp
    obtain ⟨hpi, hprime⟩ := Finset.mem_filter.mp hpm
    obtain ⟨hqi, hqprime, _⟩ := Finset.mem_filter.mp hqm
    exact ⟨p,q,(isPrimeSqrtExec_eq_true_iff_prime _).mp hprime,
      (isPrimeSqrtExec_eq_true_iff_prime _).mp hqprime,(Finset.mem_Icc.mp hpi).1,
      (Finset.mem_Icc.mp hqi).1,hprod.symm⟩

private theorem upper_shape {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    exactSpeciesOf (p*q) = (if p=q then .SQ_A else .P_B) := by
  rw [← (PvenChannelPartition.pven_progression_exact hp hq.pos).2]
  split
  · rename_i he; subst q; exact (PvenChannelPartition.prime_power_steps hp).2.1
  · rename_i hne; exact (PvenChannelPartition.distinct_prime_step hp hq hne).1

/-- Exact three-cell identity for every selected subset of the aligned quarter. -/
theorem quarter_typed_balance {A W E : ℕ} {C : Finset ℕ} (hA : 0 < A) (hH : 36 ≤ E-5)
    (fit : ∀ x ∈ C, 5 ≤ x ∧ x < alignedQuarter W E) :
    let V := cleared A ((E-5).sqrt/2) C id (fun x => E-x)
    V.card = (V ∩ frameWinners A E).card +
      (V.filter (fun a => exactSpeciesOf (E-a) = .SQ_A)).card +
      (V.filter (fun a => exactSpeciesOf (E-a) = .P_B)).card := by
  intro V
  let f := fun a => exactSpeciesOf (E-a)
  let K : Finset ExactSpecies14 := {.P_A, .SQ_A, .P_B}
  have hcut : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter, Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  have bounds (a : ℕ) (ha : a ∈ V) : 5 ≤ a ∧ a ≤ E/2 := by
    have hh := fit a (Finset.mem_sdiff.mp ha).1
    omega
  have maps : (↑V : Set ℕ).MapsTo f K := by
    intro a ha
    obtain ⟨_, cases⟩ := quarter_row hH fit ha
    change f a ∈ K
    rcases cases with hp | ⟨p,q,hp,hq,_,_,hprod⟩
    · have hh := bounds a ha
      have hs := (exactSpeciesOf_eq_PA_iff_prime (n := E-a) (by omega)).mpr hp
      simp [f, K, hs]
    · dsimp only [f]; rw [hprod, upper_shape hp hq]
      by_cases he : p=q <;> simp [K, he]
  have wins : V.filter (fun a => f a = .P_A) = V ∩ frameWinners A E := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_inter, mem_frameWinners hA]
    apply and_congr_right
    intro ha
    have hh := bounds a ha
    have low := (quarter_row hH fit ha).1
    have pa := exactSpeciesOf_eq_PA_iff_prime (n := E-a) (by omega)
    simp [f, pa, low, show 2 ≤ a by omega, hh.2]
  have mass := Finset.card_eq_sum_card_fiberwise maps
  simp [K] at mass
  rw [← wins]
  dsimp only [f] at mass ⊢
  omega

/-- Only one source can pass the proper onset test at a surviving semiprime. -/
theorem proper_owner_of_product {d p q : ℕ} (hd : d.Prime) (hp : p.Prime) (hq : q.Prime)
    (hle : p ≤ q) (dvd : d ∣ p*q) (onset : d*d ≤ p*q) : d = p := by
  rcases hd.dvd_mul.mp dvd with dl | dr
  · exact (Nat.prime_dvd_prime_iff_eq hd hp).mp dl
  · have eq := (Nat.prime_dvd_prime_iff_eq hd hq).mp dr
    subst d
    have := Nat.le_of_mul_le_mul_right onset hq.pos
    omega

theorem cofactor_table_bound {H p q : ℕ} (hH : 36 ≤ H) (hp : H.sqrt/2 < p) (hi : p*q ≤ H) :
    q < 4*(H.sqrt/2+1) := by
  let k := H.sqrt/2+1
  have hs := (quarter_size hH).1
  change H < 4*k^2 at hs
  have hk : k ≤ p := hp
  by_contra! bad
  have prod := Nat.mul_le_mul hk bad
  change k*(4*k) ≤ p*q at prod
  nlinarith

/-- Source-square phase on the physical lower address. -/
theorem square_phase {a E p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hit : a + p*p = E) :
    a%24 = (E-1)%24 := by
  have n2 : p%2 ≠ 0 := fun h => by
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have n3 : p%3 ≠ 0 := fun h => by
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have sig := (Topologies.SignedCoordinateGridTopology.neg_coprime_six_sq_mod_6_12_24 n2 n3).2.2
  omega

theorem no_square_on_four_mod_six {E a p : ℕ} (ha : a.Prime) (h5 : 5 ≤ a)
    (hp : p.Prime) (hp3 : 3 < p) (rail : E % 6 = 4) : a+p*p ≠ E := by
  intro hit
  have phase := square_phase hp hp3 hit
  have nat3 : 3 ∣ a := by omega
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp nat3
  omega

private theorem prime_misses_onset {A p n : ℕ} (hp : p.Prime) (hn : n.Prime) :
    ¬ squareStrike A p n := by
  rintro ⟨onset, pulse⟩
  have hd : p ∣ n := by simpa [clockPulse_eq hp.pos] using pulse
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hn).mp hd
  nlinarith [hp.two_le]

/-- On an aligned quarter the existing numerical lower bound is the exact FTDM count. -/
theorem quarter_floor_exact {A W E : ℕ} {C : Finset ℕ} (hA : 0 < A) (hH : 36 ≤ E-5)
    (fit : ∀ x ∈ C, 5 ≤ x ∧ x < alignedQuarter W E) :
    TwinGoldbachTransfer.clippedFloor A (E-5) ((E-5).sqrt/2) C id (fun a => E-a) =
      (C ∩ frameWinners A E).card := by
  let b := (E-5).sqrt/2
  let V := cleared A b C id (fun a => E-a)
  let D := PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset (E-5).sqrt \
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset b
  let hits := TwinGoldbachTransfer.sourceHits A V id (fun a => E-a)
  have hcut : 4*alignedQuarter W E ≤ E-5 := by
    simpa only [alignedQuarter, Nat.mul_assoc] using Nat.mul_div_le (E-5) (4*W)
  have pr {d : ℕ} (hd : d ∈ D) : d.Prime := (mem_derivedGeneratorFinset_iff_prime.mp (Finset.mem_sdiff.mp hd).1).2
  have upper {a d : ℕ} (hd : d ∈ D) (ha : a ∈ hits d) : a ∈ V ∧ squareStrike A d (E-a) := by
    obtain ⟨hv, h⟩ := Finset.mem_filter.mp ha
    exact ⟨hv, h.resolve_left (prime_misses_onset (pr hd) (quarter_row hH fit hv).1)⟩
  have disj : (↑D : Set ℕ).PairwiseDisjoint hits := by
    intro d hd e he hne
    apply Finset.disjoint_left.mpr
    intro a had hae
    obtain ⟨hv, sd⟩ := upper hd had
    have se := (upper he hae).2
    rcases (quarter_row hH fit hv).2 with prime | ⟨p,q,hp,hq,_,hle,hprod⟩
    · exact prime_misses_onset (pr hd) prime sd
    · have only (r : ℕ) (hr : r.Prime) (s : squareStrike A r (E-a)) : r=p := by
        obtain ⟨onset, clock⟩ := s
        rw [hprod] at onset clock
        have divides : r ∣ p*q := by simpa [clockPulse_eq hr.pos] using clock
        exact proper_owner_of_product hr hp hq hle divides (by simpa only [sq] using onset)
      exact hne ((only d (pr hd) sd).trans (only e (pr he) se).symm)
  have sub : D.biUnion hits ⊆ V := Finset.biUnion_subset.mpr
    fun _ _ => Finset.filter_subset _ _
  have hh (a : ℕ) (ha : a ∈ C) : (2 ≤ id a ∧ id a ≤ E-5) ∧ (2 ≤ E-a ∧ E-a ≤ E-5) := by
    obtain ⟨_, _⟩ := fit a ha
    dsimp only [id]; omega
  have allWins : C.filter (fun a => (id a).Prime ∧ (E-a).Prime) = C ∩ frameWinners A E := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_inter, mem_frameWinners hA, id_eq]
    apply and_congr_right
    intro ha
    obtain ⟨_, _⟩ := fit a ha
    simp [show 2 ≤ a by omega, show a ≤ E/2 by omega]
  calc
    _ = V.card - ∑ d ∈ D, (hits d).card := rfl
    _ = (V \ D.biUnion hits).card := by rw [Finset.card_sdiff_of_subset sub, Finset.card_biUnion disj]
    _ = _ := congrArg Finset.card ((TwinGoldbachTransfer.tail_survivors_eq (A := A) (z := b)
      C id (fun a => E-a) hh).trans allWins)

end ExactFlickerTheorem.QuarterReview
```

</details>

<details>
<summary>Finite replay with trial factorization and ordered product enumeration</summary>

```python
"""Independent finite check of the proposed clipped quarter-wave identity."""
from collections import Counter
from math import isqrt

def prime(n):
    return n >= 2 and all(n%d for d in range(2, isqrt(n)+1))

def factors(n):
    result = []
    for d in range(2,isqrt(n)+1):
        while n%d == 0:
            result.append(d)
            n //= d
    if n>1:
        result.append(n)
    return result

def run():
    limit=2400
    primes=[p for p in range(2,limit+1) if prime(p)]
    primeset=set(primes)
    direct={n:factors(n) for n in range(2,limit+1)}
    counts=Counter()
    rails=Counter()
    for E in range(42,limit+1,2):
        H=E-5
        b=isqrt(H)//2
        products={}
        for p in primes:
            if p<=b:
                continue
            if p*p>H:
                break
            for q in primes:
                if q<p:
                    continue
                u=p*q
                if u>H:
                    break
                assert u not in products and q < 4*(b+1)
                products[u]=(p,q)
        for W in (6,30,210):
            t=W*(H//(4*W))
            inside=[]
            squares=[]
            mixed=[]
            for a in range(5,t,2):
                u=E-a
                if any(d<=b and d*d<=v for v in (a,u) for d in direct[v]):
                    continue
                assert a in primeset
                opts=[d for d in set(direct[u]) if b<d and d*d<=u]
                if u in primeset:
                    assert u not in products and not opts
                    inside.append(a)
                else:
                    p,q=products[u]
                    assert opts==[p] and direct[u]==[p,q]
                    if p==q:
                        assert E%12 not in (4,10) and a%24==(E-1)%24
                        squares.append(a)
                    else:
                        mixed.append(a)
            counts.update({'clips':1,'empty_geometric':t<=5,'head':len(inside)+len(squares)+len(mixed),
                           'pairs':len(inside),'sq':len(squares),'pure2':len(mixed)})
            rails[(E%12,'sq')]+=len(squares)
            if E==136 and W==30:
                assert 17 in mixed and products[E-17]==(7,17)
            if E==138 and W==30:
                assert inside==[7,11,29] and squares==[17] and mixed==[5,19]
                print("E=138 W=30", "b",b,"bound",t,"wins",inside,"squares",squares,"mixed",mixed)
    print("totals",sorted(counts.items()),"square rows per rail",sorted(rails.items()))
    E=181848
    for a in (397,421,419,311):
        print("cycle",a,factors(E-a))
    for E,shift,a in ((317395192,94302322,113),(361497412,138404542,83)):
        assert E==223092870+shift and prime(a) and prime(E-a)
        hits=[d for d in range(1,4004) if prime(223092870-d) and prime(shift+d)]
        assert not hits
        print("held out",E,"winning pair",(a,E-a), "depth-4003 hits",len(hits))
if __name__=='__main__':
    run()
```

</details>

<details>
<summary>Boundary replay and independent checks of the translated examples</summary>

```python
"""Check the physical quarter clip immediately below the aligned boundary."""
from collections import Counter, defaultdict
from math import gcd, isqrt
from bisect import bisect_right

def run():
    first, last, W, N = 223092872, 223112870, 30, 8
    phases=[r for r in range(W) if gcd(r,W)==1]
    cut=lambda E:W*((E-5)//(4*W))
    lo1,hi1=cut(first)-W*N, cut(last)-1
    lo2,hi2=first-hi1, last-lo1
    Hmax=last-5
    bmin=isqrt(first-5)//2
    bmax=isqrt(last-5)//2
    qmax=Hmax//(bmin+1)
    primes=[]
    flags=bytearray([1])*(qmax+1)
    flags[0]=flags[1]=0
    for n in range(2,qmax+1):
        if flags[n]:
            primes.append(n)
            if n*n<=qmax:
                flags[n*n::n]=bytes((qmax-n*n)//n+1)
    def factor_segment(lo,hi):
        """Each proper source starts at its square; keep the least owner."""
        own=list(range(lo,hi+1))
        for p in primes:
            if p*p>hi:
                break
            start=max(p*p,((lo+p-1)//p)*p)
            for n in range(start,hi+1,p):
                if own[n-lo]==n:
                    own[n-lo]=p
        return own
    lower=factor_segment(lo1,hi1)
    upper=factor_segment(lo2,hi2)
    catalog={}
    for p in primes:
        if p<=bmin:
            continue
        if p*p>hi2:
            break
        start=max(p,(lo2+p-1)//p)
        for q in range(start,hi2//p+1):
            if flags[q]:
                u=p*q
                assert u not in catalog
                catalog[u]=(p,q)
    def trial_prime(n):
        return n>=2 and all(n%p for p in primes if p*p<=n)
    first_anchor=first-3
    while not trial_prime(first_anchor):
        first_anchor-=2
    next_anchor=last+1
    while not trial_prime(next_anchor):
        next_anchor+=2
    clock_segment=factor_segment(first_anchor,next_anchor)
    anchors=[p for p in range(first_anchor,next_anchor+1) if clock_segment[p-first_anchor]==p]
    sums=defaultdict(Counter)
    composite_shifts=Counter()
    first_composite_miss={}
    upper_range=[last,0]
    mixed_only_miss={}
    empty_example={}
    for E in range(first,last+1,2):
        b=isqrt(E-5)//2
        end=cut(E)
        base=end-W*N
        legacy=W*(E//(4*W))
        assert legacy+min(phases)>end
        upper_range[0]=min(upper_range[0],E-(end-1))
        upper_range[1]=max(upper_range[1],E-(base+1))
        anchor_i=bisect_right(anchors,E-3)-1
        P,Q=anchors[anchor_i:anchor_i+2]
        offset=E-P
        assert (offset-3)%2==0 and P+3<=E<=Q+1 and 3<=offset<=qmax
        row=Counter()
        for r in phases:
            for j in range(N):
                a=base+r+W*j
                u=E-a
                pl,pu=lower[a-lo1],upper[u-lo2]
                assert 5<=a<end and (E-5)<(b+1)**3
                if (pl<a and pl<=b) or (pu<u and pu<=b):
                    continue
                assert pl==a
                row['rows']+=1
                factors=catalog.get(u)
                if factors is None or factors[0]<=b:
                    assert pu==u
                    row['PP']+=1
                else:
                    p,q=factors
                    assert pu==p and b<p<=q<4*(b+1)
                    if p==q:
                        assert a%24==(E-1)%24 and E%12 not in (4,10)
                        row['SQ']+=1
                    else:
                        row['P2']+=1
        assert row['rows']==row['PP']+row['SQ']+row['P2']
        rail=E%12
        sums[rail].update(row)
        sums[rail].update({'targets':1,'won':int(row['PP']>0),'empty':int(row['rows']==0),
                           'lost_with_rows':int(row['rows']>0 and row['PP']==0)})
        if not flags[offset]:
            composite_shifts.update({'targets':1, 'won':int(row['PP']>0),'empty':int(not row['rows']),
                'lost_with_rows':int(row['rows']>0 and row['PP']==0)})
            if row['rows'] and not row['PP']:
                first_composite_miss.setdefault(rail,(E,P,Q,(offset-3)//2,row['P2']))
        if not row['rows']:
            empty_example.setdefault(rail,E)
        if row['rows'] and not row['PP'] and not row['SQ']:
            mixed_only_miss.setdefault(rail,(E,row['P2']))
    assert 12935**2<upper_range[0]<=upper_range[1]<12936**2
    print("physical upper range", upper_range)
    print("only legal composite offsets",dict(composite_shifts))
    print("first occupied composite-offset loss by rail",sorted(first_composite_miss.items()))
    fields=['targets','won','empty','lost_with_rows','rows','PP','SQ','P2']
    print("b range",bmin,bmax)
    print("rail",*fields)
    for rail,row in sorted(sums.items()):
        print(rail,*[row[f] for f in fields])
    all_rows=sum(sums.values(),Counter())
    print("total",*[all_rows[f] for f in fields])
    print("first empty",sorted(empty_example.items()))
    print("first nonempty all mixed by rail",sorted(mixed_only_miss.items()))
    examples={223092880,223092946}
    examples.update(first_composite_miss[r][0] for r in (4,10))
    for E in sorted(examples):
        high=cut(E)
        i=bisect_right(anchors,E-3)-1
        P,Q=anchors[i:i+2]
        print("example step",E,P,Q,(E-P-3)//2,"offset",E-P)
        for slab in range(3):
            stop=high-W*N*slab
            survivors=[]
            for a in range(stop-W*N,stop):
                if gcd(a,W)>1 or not trial_prime(a):
                    continue
                u=E-a
                divs=[p for p in primes if p*p<=u and u%p==0]
                if divs and min(divs)<=isqrt(E-5)//2:
                    continue
                survivors.append((a,u,(min(divs),u//min(divs)) if divs else 'prime'))
            print("inward clip",slab+1,survivors)
if __name__=='__main__':
    run()
```

</details>
