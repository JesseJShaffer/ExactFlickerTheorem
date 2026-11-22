# Goldbach Python research log

## 21 November 2026 · Signed owner-3 rays and the half-square-root cutoff

### Test plan recorded before the new sweep

Use $E_t=7292+37{,}777{,}740t$ for every integer $0\le t\le32$. Keep the physical horizon $H=E-5$ and the head $b=\lfloor\tfrac12\lfloor\sqrt H\rfloor\rfloor$ fixed as rules. Include the first residual target on **each** mod-12 even rail at or above the family members with indices $t=0,1,8$ as controls. Select controls by the midpoint and $E-3$ composite condition before reading any pair counts. Also check the 49 square edge, the 2053 square onset, prime seeds and the 282-gap replay. [Input specification](Goldbach_Spec_sheet_v02.md#tests-before-the-all-target-capstone)

For each permitted direction, sieve both physical endpoint addresses through $b$. Independently enumerate the placed tail products $qr$ with primes $b<q\le r$ and $qr\le H$. Compare them source by source with the square-onset pulse positions on the head survivors. Record squares, mixed products, common owners and distinct-owner overlaps. Compare the resulting winner positions with an ordinary Eratosthenes sieve. Preserve signed floors, including zero and negative values.

Also test two upper bounds that can be computed before screening the partner through the full head. The first charges every eligible one-sided product on the two intervals. The second keeps only those whose partner clears the proper sources through 7 (or through $b$ when $b<7$). A positive floor from either would reduce the family theorem to fewer local counts. A failed bound stays in the log with its target.

### Primorial bisection design recorded before the aligned run

Take $W=17\#=510{,}510$ on the specified family. Bisect the physical lower interval $[5,M)$ at $W$ and at its interior multiple nearest the arithmetic middle, breaking ties downward. Also split at every interior multiple of $W$. Retain each original complement $u=E-a$, the quotient and residue of $E$ and the carry when reflecting $a$ to $u$. Compare the signed floor on the whole ray with the sum of the positive floors on disjoint children. Check every child against its own ordinary prime-pair count. An empty set of interior multiples leaves one interval.

Also place the symmetry axis itself at $M=W$ and $M=2W$ for $W=13\#,17\#,19\#$, and check the displaced control $M=W+2$ at each scale. These controls test when the two roots of a source coincide. Check the full-block CRT count and the clipped prefix through the primorial's largest prime against proper square-onset pulses, including prime selves. Compare the result with the supply after the additional sources through $b$. [Earlier primorial band experiment](../research/eft_stage08_all_species_closure/03_primorial_bisection_banded_convergence_audit.py) · [Primorial anchors](../FlickerWaveform/FactorialPrimorial_Anchor_Lighthouse.lean)

The first aligned run suggested a second cut. Before evaluating its margins, select $A_t=W\lfloor37t/2\rfloor$, the multiple just below $E_t/4$. Test whether the entire left child has zero lower-tail products, its head-17 supply is exactly $22{,}275\lfloor37t/2\rfloor$, and its upper cofactor charge alone leaves a positive floor. Separately test the limitation of using only the fixed first block for every $t$ by constructing one simultaneous composite obstruction with distinct upper sources.

### Whole-ray results

All 33 consecutive family targets and all 18 rail-control selections passed. Three control selections coincide with family members. Five boundary fixtures bring the total to **53 distinct targets and 59 signed rays**. On every ray the most conservative signed floor was positive. Its minimum was 2 at $E=68$. The independent odd Eratosthenes sieve agreed at every winning and losing address. A second count over all odd lower addresses, with 3 and the diagonal restored once per target, agreed with the sum of the oriented counts. [Ray ledger](Build_Audits/Goldbach_Half_Root_Family_2026-11-21.csv)

Here $V_b$ counts the paired head survivors. $U_0$ charges every eligible tail semiprime on either endpoint, including squares. $U_7$ charges it only when its partner clears the proper sources through $\min(7,b)$. The placed incidence $I$ charges an owner only on rows surviving both heads and counts a shared owner once. Two different late owners can hit a row once each. Adding that row back once recovers the exact count. The paired head, charges and overlaps all use the original $a$ and $E-a$.

| Family index | $E$ | $b$ | $V_b$ | $V_b-U_0$ | $V_b-U_7$ | $V_b-I$ | Exact pairs |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 7,292 | 42 | 94 | 31 | 50 | 67 | 67 |
| 1 | 37,785,032 | 3,073 | 111,223 | 30,075 | 60,396 | 96,489 | 96,698 |
| 8 | 302,229,212 | 8,692 | 662,239 | 138,500 | 334,741 | 582,745 | 583,832 |
| 22 | 831,117,572 | 14,414 | 1,628,300 | 325,529 | 813,813 | 1,440,798 | 1,443,166 |
| 32 | 1,208,894,972 | 17,384 | 2,382,024 | 564,865 | 1,246,075 | 2,113,446 | 2,116,774 |

The family totals were **8,807,345** for the unrestricted floor, **35,589,616** for the placed floor and **35,647,499** exact pairs. The difference of 57,883 is the measured distinct-owner overlap. The replay also checked $11+57{,}720t$ early overlap rows at all 33 targets. The 933 sample records retain the owner-3 source $3k$, both endpoint addresses, quotient and residue at grid widths 12 and 30, least and greatest prime divisors and cofactors, exponent factorization, R/S/C factors and both species labels. These records sample square, mixed-product, shared-owner, distinct-owner and winning cases. [Species and quotient traces](Build_Audits/Goldbach_Half_Root_Traces_2026-11-21.csv) · [Whole-ray replay](Build_Audits/audit_goldbach_half_root_family.py)

The proper pulses preserved 5 and 7 at their own sources, struck 49 when source 7 entered the head, and struck $2053^2$ opposite the prime 7 at $E=4{,}214{,}816$. Seven prescribed backward slots at $436{,}273{,}009$ supplied 338 pairs over the 141 shifts of its 282-gap replay, with one to six selected pairs per shift. The signed-owner baseline independently reproduced 680 pairs on the 74 small residual targets. The pre-existing first-incidence replayer also passed its 131 Lean endpoint samples and 60 paired rows. [Baseline](Build_Audits/audit_goldbach_signed_owner_rows.py) · [First-incidence replay](Build_Audits/audit_goldbach_first_incidence.py)

### What the primorial alignment counts exactly

For $W=17\#=510{,}510$, $E_t=7292+74Wt$ and $M_t=3646+37Wt$. Both endpoints on the family ray are $1\bmod 6$. For each $p=5,7,11,13,17$, the residues $a=0,E_t\bmod p$ are distinct. CRT gives **$3\cdot5\cdot9\cdot11\cdot15=22{,}275$** raw survivors per complete physical $W$-block on that ray. Direct enumeration on $[5,3646)$ gives 157 raw positions. The proper pulse restores exactly $a=13$. At every translate the upper endpoint has the same residues and is already past all five square onsets. Thus, for every $t\ge0$,

$$
V_{17}([5,M_t))=158+824{,}175t.
$$

This is a CRT and boundary-count derivation. Independent pulse masks checked it block by block through $t=32$. The later sources retain their local placement. For example, at $t=1$ the complete blocks with lower quotients 1 and 2 each have 22,275 positions after source 17. At head 3,073 these become 3,437 and 3,344, and the final pair counts are 2,980 and 2,917. For $a=hW+r_a$ the reflected address has quotient $q_E-h-\mathbf1_{r_a>r_E}$ and phase $(r_E-r_a)\bmod W$, where $E=q_EW+r_E$. The ledger records both address intervals and the number of rows with this borrow. [Physical block ledger](Build_Audits/Goldbach_Primorial_Blocks_2026-11-21.csv)

The run contains **19,593 block records on 42 targets and 48 signed rays**, including 19,569 family blocks. On the family, cutting once at $W$ or its multiple nearest the middle conserved the unrestricted whole-ray floor even after clipping each child's floor at zero. Cutting at every multiple gained **46** certified pairs on **12** targets. Every negative child was the final partial block. At $t=12$ it contained 19 head survivors, 15 unrestricted lower products, 12 upper products and 11 actual pairs. Its signed floor was $-8$, taking the whole-ray certificate from 209,637 to 209,645 when that child contributed zero. The same blockwise clipping gained six pairs for the partner-through-7 bound and zero for the placed bound. [Bisection comparisons](Build_Audits/Goldbach_Primorial_Bisection_2026-11-21.csv)

The nine controls placed the **actual symmetry axis** at $W$, $2W$ or $W+2$, for each of $13\#,17\#,19\#$. At $W=17\#$ and $M=W$ or $2W$, all five odd sources above 3 divide $E$. The two vetoes coincide, yielding $4\cdot6\cdot10\cdot12\cdot16=46{,}080$ raw rows per complete block **per direction**. At $M=W+2$ the two vetoes separate, yielding 22,275 on its single admissible direction. Each control agreed with the independent prime count after its actual endpoint clips and boundary terms. [Center and displaced controls](Build_Audits/Goldbach_Primorial_Bisection_2026-11-21.csv)

### A growing child with only an upper tail

Set $m=\lfloor37t/2\rfloor$ and $A_t=mW$. For $t\ge1$ the interval $[5,A_t)$ is nonempty. The difference $E_t/4-A_t$ is 1,823 for even $t$ and 257,078 for odd $t$. Thus $4A_t<E_t-5<(2(b+1))^2$. A surviving lower composite would have a least prime factor at least $b+1$, forcing $a\ge(b+1)^2$. Consequently every lower head survivor in this child is prime. The early supply here is exactly $22{,}275m$. The lower limit omits the raw residue $a=1$ and the prime self $a=13$ restores one row.

The unrestricted **upper** charge can be evaluated directly by quotient intervals. Sum, over primes $b<q\le\lfloor\sqrt{E_t-5}\rfloor$, the number of primes $r\ge q$ with $r\equiv q\pmod 6$ and $E_t-A_t<qr\le E_t-5$. Since $b\ge42$ on this family, $H<4(b+1)^2<(b+1)^3$. Every surviving upper composite therefore has exactly two prime factors counted with multiplicity, and only the smaller factor can fire a square-onset pulse. The two implementations agreed for every family member. Subtracting this charge from the bilateral head supply gave a positive certificate at **all 32 nonempty family cuts**, totalling **5,558,015** certified pairs. Restricting the upper charges to the surviving physical rows recovered every one of the **18,350,237** pairs there. At $t=0$ the growing child is empty and the base target has 67 pairs on its full ray.

| $t$ | Cut $A_t$ | Supply after 17 | Supply after $b$ | Upper cofactor charge | Certified floor | Exact pairs in child |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 9,189,180 | 400,950 | 55,813 | 37,880 | 17,933 | 48,773 |
| 8 | 75,555,480 | 3,296,700 | 340,219 | 250,117 | 90,102 | 301,577 |
| 32 | 302,221,920 | 13,186,800 | 1,220,734 | 871,554 | 349,180 | 1,089,665 |

The isolated Lean module specializes the existing upper-tail floor to this cut and proves equality of the surviving address set with the physical FTDM winners on the child for every $t$ and every positive read width. The exact count through 17 has the arithmetic derivation above. The family-wide positivity question is whether the later head losses plus the upper cofactor charge stay below $22{,}275m$, or whether the placed upper count forces a hit when that conservative inequality fails. [Lean specialization](../Goldbach/Research/ProofPathChecks/PrimorialBisection.lean) · [Existing outer-cone theorem](../Goldbach/Research/TwinGoldbachTransfer.lean#L42)

### A fixed first block can be empty

For every prime $a\equiv1\pmod6$ in $[5,W)$, choose a different prime $q_a>W$ coprime to the family step. Impose $37{,}777{,}740t\equiv a-7292\pmod{q_a}$. CRT supplies arbitrarily large $t$ satisfying all congruences. Then $q_a$ is a proper divisor of every corresponding $E_t-a$. The replayer constructed a single such target and checked all **21,134** divisions, using sources from 510,529 through 793,489. The combined index modulus is 407,915 bits. This rules out relying on the first fixed tile to contain a pair for every member of this progression. The growing child admits new lower addresses at every step. [Construction and replayer](Build_Audits/audit_goldbach_primorial_bisection.py)

### Reproduction

Run from the ExactFlickerTheorem directory using the supplied Python environment. Both programs use integer arithmetic for counts and write complete CSVs only after their assertions pass. The reference option also compares every original whole-ray statistic for the 33 family members.

~~~sh
PY=~/VirtualFiles/venv/bin/python
AUDIT=Tracking/Build_Audits
"$PY" -B "$AUDIT/audit_goldbach_half_root_family.py" --last-t 32 \
  --ledger "$AUDIT/Goldbach_Half_Root_Family_2026-11-21.csv" \
  --traces "$AUDIT/Goldbach_Half_Root_Traces_2026-11-21.csv"
"$PY" -B "$AUDIT/audit_goldbach_primorial_bisection.py" --last-t 32 \
  --reference "$AUDIT/Goldbach_Half_Root_Family_2026-11-21.csv" \
  --summary "$AUDIT/Goldbach_Primorial_Bisection_2026-11-21.csv" \
  --blocks "$AUDIT/Goldbach_Primorial_Blocks_2026-11-21.csv"
lake env lean -DwarningAsError=true Goldbach/Research/ProofPathChecks/PrimorialBisection.lean
~~~

The validation environment used Python 3.12.3 and NumPy 2.5.4. The timed aligned run took 30 seconds and peaked at about 834 MiB. A repeat of both complete runs in a fresh output directory reproduced all four CSVs byte for byte. A separate read of the saved block records checked the physical endpoints, slot counts and quotient borrow counts. Lean 4.36.0 checked the four public theorems with warnings treated as errors, including the implication from the lower head alone to primality. All 131 imported local sources matched the compiled validation checkout. The four axiom reports list only `propext`, `Classical.choice` and `Quot.sound`. [Lower-head theorem](../Goldbach/Research/ProofPathChecks/PrimorialBisection.lean#L108) · [Proof-path scoreboard](Goldbach_Proof_Path_Scoreboard.md)

## 21 November 2026 · Six-rail midpoint and Extremis routing on the FTDM

### Design before the orientation sweep

Reconstruct the October Step 24 experiment using its deterministic selection of 10,000 targets, cutoff 97, probe limit 128, margin one and midpoint tie policy. Then test every $E=2M$ with $hW\le M<(h+2)W$ for $W=11\#=2310$ and $h=32,256,1024$. Each band runs through the full midpoint phase modulo $2W$. The largest band lies beyond the kernel's verified prefix. Compare the two orders on the same odd lower-prime list. Fix all settings before reading the winning ranks. Record diagonal and 3-seed hits separately, and evaluate the old predictor separately on targets left after both tests. Check the strict first-missing-prime shield on the original target. Measure rank in lower-prime trials, including trials later rejected by a rail.

For each probe compute the reflected quotient with borrow, reconstruct the rail from both quotient and slot, and run the upper clocks at the actual reflected address. Compare the first head-safe ranks with a direct divisibility implementation and the first winning ranks with an independent prime sieve. Check the previous 17# early count by placing the bands directly on the physical lower and upper addresses. Include a fixed-slot control one and two primorials farther along to distinguish rail return from higher-power and successor-prime timing. [Historical design](../../PartialResearchData/ForReview/01_Current_Priority_Research/5UP_Step24_Midpoint_Extremis_Preclassification_Checkpoint_2026-10-05.md)

After recording the orientation results, test the handoff to the interior. In each band select the first target on each of the six rails where the diagonal, 3-seed and strict guarded Extremis tests all fail. Use $W=2310$, $H=E-5$, $b=\lfloor\sqrt H/2\rfloor$ and the lower interval $[5,W\lfloor H/(4W)\rfloor)$. Charge every eligible upper semiprime on each signed ray. Compare all raw floors, including any failures, with the placed upper pulses and the independently observed prime pairs. The selection uses the three boundary tests before inspecting any interior margins.

### Which quantities require the physical waveform

For $E=QW+s$ and $a=jW+b$, the upper slot is $(s-b)\bmod W$ and its quotient is $Q-j-\mathbf1_{b>s}$. The paired transmitter emits both spectra at these addresses. On either endpoint $n$, a proper strike from $p$ is equivalent to $p^2\le n$ and a first signed harmonic of $p-1$. Lean now identifies the entire two-ended head on any selected set with these paired band reads. A second theorem takes the actual $P_{n+1}$ struck-copy clock on each of the two addresses, including the reflected quotient. This supplies pointwise entries for a complete block, a clipped window or a single slot. [Paired head and incoming channel](../Goldbach/Research/ProofPathChecks/SixRailWaveSync.lean) · [Native transmission](../Goldbach/Research/FlickerFTDMTransmission.lean#L382) · [FiberSpace physical wave and shear](../../FiberSpace/TrackBC/Capacity_and_Transfer/TrackBC_V58PhysicalWaveShear.lean#L23)

A squarefree primorial $W$ divisible by 6 satisfies $W\equiv6\pmod{12}$. The endpoint rail is $(6(j\bmod2)+b)\bmod12$. One block exchanges $1\leftrightarrow7$ and $5\leftrightarrow11$. Two blocks restore the rail. At width $mW$, the parity contribution is $6(mj\bmod2)$. Higher-power and incoming-source phases keep their own clocks. At $W=30,E=240$, the same slot at $a=49,79,109$ reads the pairs $(49,191),(79,161),(109,131)$. The first has a lower $7^2$ strike, the second an upper $7\cdot23$ strike, and the third two primes. At $a=25$ and $85$, the same mod-12 rail carries different depth-two pulses from 5. The native Lean transmitter reproduced the quotient, slot, both divisor/cofactor reads, R/S/C components, multiplicities, species labels and six signed bands on **84 endpoint records**. [Native trace ledger](Build_Audits/Goldbach_Six_Rail_FTDM_Traces_2026-11-21.csv)

The previous rail-8 supply of 22,275 per complete $17\#$ block was recomputed from the placed first bands and the prime-self correction. The full-ray counts through 17 were 158, 824,333 and 26,373,758 at $t=0,1,32$. The verifier compares the reflected address on every row, including the 1,185 blocks at $t=32$. The CRT product remains a closed-form check of this early total. The separate fixed-tile counterexample uses CRT in the single family index $t$ to assign actual divisors to upper complements. Final winners and later charges use the physical FTDM positions. [Primorial experiment](#what-the-primorial-alignment-counts-exactly) · [Wave replay](Build_Audits/audit_goldbach_six_rail_wave_sync.py)

### Which of the six rails favor each route

For endpoints above 3 on unit rails, $E\bmod4$ fixes the parity of the midpoint and radius. The phase of $M=E/2$ modulo 3 determines which radii avoid a strike from 3. The resulting radius sets are exact. A prime midpoint for $E\ge8$ is equivalent to the target lying on $E_2$ or $E_{10}$ **and** having a singleton odd core. The 3-seed instead tests $E-3$ for primality. On $E_0,E_6$ it is a larger multiple of 3 once $E>6$. The guarded Extremis test uses the greatest prime $g\le E-3$ and requires both $M<g$ and $E-g<q_E^2$, where $q_E$ is the first missing odd prime. [Midpoint, radius and guarded FTDM theorems](../Goldbach/Research/ProofPathChecks/SixRailWaveSync.lean) · [Historical midpoint dichotomy](../../ES_Zeros/Step175_PrimeCompositeMidpointDichotomyAndExplicitK2LowerBoundBridge_v1.lean#L121) · [Six-rail source conversation, pp. 12–15 and 40–44](../_a_NOTES/Conversations/EliminatingEvenSubspecies-AfterCRT-WAveShear-Upgrade.pdf)

Each rail contributed 2,310 targets. The diagonal and 3-seed columns may overlap. The three rightmost columns give the faster search on the **residual targets** left after those two tests. A tie means equal first-winning ranks among ordered lower primes.

| $E\bmod12$ | $M\bmod6$ | Allowed $r\bmod6$ | Diagonal | 3-seed | Residual | Guarded Extremis on residual | Midpoint faster | Extremis faster | Tie |
|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 1, 5 | 0 | 0 | 2,310 | 2,023 | 1,316 | 759 | 235 |
| 2 | 1 | 0 | 537 | 491 | 1,388 | 323 | 746 | 569 | 73 |
| 4 | 2 | 3 | 0 | 518 | 1,792 | 379 | 908 | 748 | 136 |
| 6 | 3 | 2, 4 | 0 | 0 | 2,310 | 2,023 | 1,335 | 741 | 234 |
| 8 | 4 | 3 | 0 | 514 | 1,796 | 422 | 994 | 723 | 79 |
| 10 | 5 | 0 | 544 | 535 | 1,344 | 301 | 679 | 591 | 74 |

Among all **13,860** targets the diagonal or 3-seed settled 2,920 distinct targets. The guarded test covered a further **5,471** of the 10,940 residual targets. On all $E_4$ targets, Extremis won 1,218 searches to the midpoint's 908. After removing the immediate cases the comparison was 748 to 908. On $E_8$ the corresponding comparisons were 1,173 to 994 and 723 to 994. Differences in which targets have already been discharged change the observed preferred order. [Per-target ledger](Build_Audits/Goldbach_Six_Rail_Orientation_2026-11-21.csv)

The continuous bands contain four odd-core types. Eight separate dyadic controls, $2^{16}$ through $2^{23}$, cover `Core_Unit` on $E_4$ and $E_8$. The low cases include $4=2+2$ and $6=3+3$. On $E_6$, a singleton odd core forces $M=3$, so the entire cell consists of $E=6$. The classifier header and its Stage 03 specification now describe 25 bookkeeping categories with the unit spine counted once. [Classifier](../ExactSpecies/SixRail_EvenSpecies.lean#L25) · [Corrected specification](Specsheets/Stage03_ExactSpecies_Specsheet.md#L1220)

### Historical orientation and the interior

The earlier six-rail MUR sweep counted all pairs with both endpoints at least 7 for every even $28\le E\le2{,}097{,}152$. After its endpoint trim, 852 strict lower-envelope targets fell on just four rails, with 324 on $E_2$, 69 on $E_4$, 406 on $E_8$ and 53 on $E_{10}$. This records the total supply across a target. The new orientation test measures where the first pair occurs when the same prime list is read from either end. A target can have an ample supply and still take several probes from the chosen side. [Prior MUR minima report](../../Python/research_mod12_minima_isolation/mod12_minima_isolation_report.md) · [Original selection and endpoint trim](../../Python/research_isolate_mod12_minima.py#L517)

The original Step 24 producer and the primorial FTDM replay matched all nine compared fields on all 10,000 historical targets, including both first-safe ranks, both winning ranks and both witness addresses. The historical mean selected rank was 5.4301. On the new aligned suite the mean ranks were **6.337** from the midpoint, **6.630** from Extremis and **4.752** under the historical policy. On residual targets they were **6.528**, **7.479** and **5.531**. Strong predictions agreed with the faster side on 5,487 of 6,796 residual non-ties. These figures count lower-prime trials to a witness. Screening costs are additional. [Historical producer](../../PartialResearchData/Misc-Python-Library/mur_step24_orientation_audit_v1_0.py#L77) · [Historical physical interpretation](../../PartialResearchData/ForReview/01_Current_Priority_Research/5UP_MUR_Midpoint_Extremis_Semiprime_Witness_Sliding_Windows_2026-10-12.md)

For a controlled comparison, $E=153{,}230$, $1{,}188{,}110$ and $4{,}736{,}270$ all lie on $E_2$. They share $M\bmod4620=2695$, $v_2(E)=1$, a squarefree multiprime odd core and $q_E=3$. All three fail the guarded Extremis test. Their actual (midpoint, Extremis) ranks were **(4,21), (11,11), (7,5)**. The cutoff-97 policy predicted Extremis on the tie. Its historical balanced prediction means the two *head-safe* ranks differ by at most one. [Target records](Build_Audits/Goldbach_Six_Rail_Orientation_2026-11-21.csv)

The old coset construction also proves a statement for every synchronized midpoint phase modulo $2W$ and every prescribed radius $R$, for $6\mid W$ and $W>0$. There are arbitrarily large targets in that phase with a nonempty physical FTDM winner set and **every** winner satisfying $a>R$ and $M-a>R$. Thus a search may need the interior even when both orientations have been fixed in advance. The existing example $740{,}648=67+740{,}581$ has a singleton odd core on $E_8$ and both windows empty through 35. [Original construction and example](../Goldbach/Research/CosetContinuation.lean#L128) · [FTDM statement](../Goldbach/Research/ProofPathChecks/SixRailWaveSync.lean)

On the first **18** targets selected after all three boundary tests failed, the growing aligned child certified a positive floor on all **24** signed rays, including both Threeven directions. The bilateral head left 106,777 rows. Charging all 67,180 eligible upper cofactor products certified **39,597** pairs in total. Only 15,345 of these upper products actually struck a head survivor, giving **91,432** exact pairs. Each row and charge used the original target. The smallest individual certificate was 201 at $E=147{,}842$ and the largest was 6,166 at $E=4{,}730{,}890$. The earlier upper-only floor now has a Lean statement for arbitrary targets and selections contained in this cut. Its positivity on these 18 targets is finite evidence. [Interior charge ledger](Build_Audits/Goldbach_Six_Rail_Interior_2026-11-21.csv) · [General aligned floor](../Goldbach/Research/ProofPathChecks/SixRailWaveSync.lean)

### Six historical mixed-core witnesses mapped to the current classifier

Step 165 fixes an upper prime $p\equiv1\pmod{151200}$. Its six historical subspecies indices encode dyadic depth and odd-core chirality. The lower offsets 89 and 1,709 produce **$E_6$**. The offsets 179, 1,259, 359 and 11,159 produce **$E_0$**. In each case the odd core has 3 to exponent 2 and 5 to exponent 1, forcing `Core_Mixed` in the current classifier. The new Lean result receives all six lower addresses as FTDM winners for every such $p\ge11{,}159$ and proves arbitrarily large examples. All six are residual once $p$ is this large because both $M$ and $E-3$ are composite. The inputs still require $p$ prime in its progression. The numerical cross-check covered 19 such upper primes and 114 pairs. [Step 165 donor](../../ES_Zeros/Step165_EvenSpecies36ClassificationReductionsAndPortfolioDispatch_v1.lean#L522) · [New mixed-core FTDM theorem](../Goldbach/Research/ProofPathChecks/SixRailWaveSync.lean)

### Replaying the six-rail tests

Run from ExactFlickerTheorem. The Lean project argument selects a built checkout of the same sources on the pinned Lean toolchain. The three target bands were $147{,}840\ldots157{,}078$, $1{,}182{,}720\ldots1{,}191{,}958$ and $4{,}730{,}880\ldots4{,}740{,}118$, taking just even targets in each.

~~~sh
PY=~/VirtualFiles/venv/bin/python
AUDIT=Tracking/Build_Audits
"$PY" -B "$AUDIT/audit_goldbach_six_rail_wave_sync.py" \
  --ledger "$AUDIT/Goldbach_Six_Rail_Orientation_2026-11-21.csv" \
  --interior-ledger "$AUDIT/Goldbach_Six_Rail_Interior_2026-11-21.csv" \
  --lean-project . --native-traces "$AUDIT/Goldbach_Six_Rail_FTDM_Traces_2026-11-21.csv"
lake env lean -DwarningAsError=true Goldbach/Research/ProofPathChecks/SixRailWaveSync.lean
~~~

A fresh run reproduced all three saved CSVs byte for byte. An independent read of the ledgers checked each per-rail count, every interior floor and every placed count. For Lean 4.36.0, 132 of the 133 transitive local source files matched the compiled checkout byte for byte. The remaining source was the classifier with its corrected comment. It was recompiled alongside the new module, with warnings treated as errors. Importing the resulting module and printing the axioms for all 17 public theorems reported only `propext`, `Classical.choice` and `Quot.sound`. [Six-rail theorem register](Goldbach_Proof_Path_Scoreboard.md#theorem-register)

## 21 November 2026 · Recovering prescribed progression targets from independent endpoint windows

### Selection before measuring the windows

Use the same $E_t=7292+S t$, $S=37{,}777{,}740=74\cdot17\#$, and set $X=kS$ for $k=1,2,3,4$. Read the lower window $[X,2X)$ and the upper window $[8X,9X)$ at their physical addresses through the square-root prime cutoff. For each $r=0,\ldots,k-1$, keep the sum residue $c=7292+Sr$ modulo $X$. These windows can contribute to exactly two possible target sums, $9X+c$ and $10X+c$. Recover both coefficients from the endpoint counts and the first moment of their physical sum. Independently check them by reflection on each specific target. Keep any zero coefficients. For the coarser, fixed modulus $S$, compare the phase count with the sum of all $2k$ coefficients. Check the placement inside the growing primorial child and test all overlapping indices against the previous child counts.

The existing family ledger also permits a direct test of monotonicity. Read the exact differences between consecutive indices before using a positive predecessor count as an induction invariant. [Previous family ledger](Build_Audits/Goldbach_Primorial_Bisection_2026-11-21.csv)

The first replay gave only 30, 26, 21 and 28 pairs at the four indices $t=9k$. Their supporting interval has fixed offset length 7,292. Before computing a replacement, choose $X=W\lfloor E/(10W)\rfloor$ for each target. Test the same four targets with $W=17\#$ and the 18 earlier boundary misses with $W=11\#$. Use all odd addresses in each window, including every admissible mod-6 direction on the Threeven rails. Record the number of available lower addresses and the coefficient recovered at the original $E$. Check the fixed-edge obstruction separately by divisibility.

For a kernel-checked consecutive test, take every family index from 1 through 128. Use $W=13\#$ at indices 1 and 2 and $W=17\#$ subsequently. These choices put every target above $200W$. Starting with the first odd lower address on the borrowed branch, search the physical primes in order. Retain the offset of the first pair so that the kernel can check it with the square-root indicator and prove the strict moment inequality at that index.

At $W=3\#=6$ the unborrowed branch has fewer than 60 integer offsets. Compare the resulting six rail-specific unit caps with every even target from 1,200 through 7,198 and with the same 22 targets used for the centered windows. Count a strict cap success only when the entire phase mass exceeds the applicable upper bound on the competing coefficient.

### Target coefficients and the square-root receiver

The exact child count fell from family index 21 to 22 by **29,999** pairs and from 24 to 25 by **19,822**. The earlier conservative floor fell on six of the first 32 transitions. These are decreases at consecutive targets on the same progression, even with a growing primorial cut. [Source ledger](Build_Audits/Goldbach_Primorial_Bisection_2026-11-21.csv)

The quotient-slot monomial on p. 11 of *IdeasConvoContinued* retains the block index and the phase separately. Its restrictions on square onsets, odd seeds and disjoint LPF/GPF classifications also matter when a one-sided table is assembled. *ExactExtract* distinguishes the odd-semiprime comparison population from the disjoint species and describes the next-prime GPF count and LPF-first placement. In this experiment the two marginal tables retain physical addresses. Their zeroth moment $F$ and first moment $T$ separate the two compatible **sums**. For lower sum $e$ and next sum $e+X$, their counts inside the selected windows are $((e+X)F-T)/X$ and $(T-eF)/X$. Both numerators are nonnegative integer multiples of $X$. The upper slot in each product is the actual paired-read slot, including the borrow when interpreting it at a specified target. [Original quotient, species and ownership formulas, pp. 1–17](../_a_NOTES/Conversations/IdeasConvoContinued.pdf) · [Exact species and ownership](../../ES_Zeros/Notes/ExactExtract.md#L540) · [Window identities](../Goldbach/Research/ProofPathChecks/ProgressionTargetMoments.lean)

For a native receiver control, all **480** addresses in the two endpoint windows at $X=30,210$ were transmitted at width 30 and compared with independent integer factorizations. The tests checked quotient, slot, LPF, GPF, both cofactors, $R,S^2,C^3$, exact species and pseudo species. For each of the six target residues, each ordered pair of observed labels was counted at the two sums, separately for Exact Species, pseudo species, LPF and GPF. Every recovered coefficient matched physical reflection, including the zero cells. The general Lean theorem permits independent predicates on all the fields of the full received samples. The large prime-only ledgers use the square-onset sieve on the applicable rails, checked against a separate ordinary segmented sieve on every odd interval. [Replayer](Build_Audits/audit_goldbach_progression_moments.py) · [Native FTDM transmission](../Goldbach/Research/FlickerFTDMTransmission.lean#L319)

At $X=kS$ for $k=1,2,3,4$ the independent tables recovered **3,876,749** pairs across 20 distinct prescribed family targets. The four masses at the fixed modulus $S$ were respectively **143,202, 543,494, 1,160,160 and 2,029,893**. Grouping the targets further by $t\bmod k$ gave two sums per group. The first physical moment recovered each coefficient, even when the two differed by four orders of magnitude. At $k=1$ the masses at indices 9 and 10 were 30 and 143,172. Each measured lower address lies in the family's growing primorial child. [Per-target moments and exact counts](Build_Audits/Goldbach_Progression_Moments_2026-11-21.csv)

### A fixed edge obstruction and its recentered test

At $t=9k$, $X=kS$, the low-sum addresses are $X+i,8X+7292-i$ with $0\le i\le7292$. This is **7,293 integer addresses, or 3,646 odd slots**. If $k$ is a positive multiple of $7292!$, every integer from 2 through 7,292 divides $X$. For $i\ge2$ the lower summand has the proper divisor $i$. For $i=0,1$ the upper summand has the proper divisor $7292-i$. Hence this specific coefficient is exactly zero on an unbounded subprogression. Lean proves the obstruction generally for a fixed offset width $c\ge3$. A separate integer check used the smaller common multiple $\operatorname{lcm}(1,\ldots,7292)$, of bit length 10,511. The obstruction concerns these windows at this target. [Fixed-edge theorem](../Goldbach/Research/ProofPathChecks/ProgressionTargetMoments.lean)

For $X=W\lfloor E/(10W)\rfloor$ the branch at the original $E$ uses precisely the slots $c<s<X$, where $c=E-10X$. For even $W,E$ this gives $(X-c)/2$ eligible odd addresses before the other channels fire. At $E\ge200W$ one has $2c<X$. The four previously narrow family counts changed as follows.

| Family index | Original edge count | Recentered count at the same target |
|---:|---:|---:|
| 9 | 30 | 116,948 |
| 18 | 26 | 238,047 |
| 27 | 21 | 337,674 |
| 36 | 28 | 457,293 |

On the 18 previously selected misses of the diagonal, 3-seed and guarded Extremis tests the recentered counts ranged from **40 to 5,877**, totalling 32,581. At six of these smaller targets $E<200W$ for $W=2310$. Their actual measured $c<X$ suffices for the two-target identity. All 22 recentered tests recovered both coefficients independently. [Centered ledger](Build_Audits/Goldbach_Centered_Moments_2026-11-21.csv)

### Six fixed competing caps

At $W=6$ a competing prime pair yields a distinct integer $s\in[0,c]$ with both $s$ and $c-s$ coprime to 6. For all even $c<60$, the exact rail maxima are **16, 9, 8, 18, 10, 9** on $E_0,E_2,E_4,E_6,E_8,E_{10}$. They are attained as unit-slot counts at $c=48,50,52,54,56,58$ respectively. At $c=0$ and $c=4$ the competing count vanishes. These bounds apply to the competing sum within the specified windows at every scale satisfying the theorem. [Independent bound and kernel enumeration](../Goldbach/Research/ProofPathChecks/CenteredCompetingCap.lean)

On every even $1{,}200\le E\le7{,}198$, the strict rail threshold succeeded at **1,935 of 3,000** targets. The exact $c$-specific unit cap succeeded at 2,617. The two-moment count was positive at 2,999. At the single miss $E=1616$, all four compatible rows go to the competing target. The original target is settled by $3+1613$. In the separate set of 22 boundary or edge benchmarks all cleared the rail threshold, with $F-\mathrm{cap}$ from **157 to 465,182**. The factorial LPF batch check on the first 128 consecutive rail-8 indices uses the saved odd-slot offsets and the verified square-root cutoff. The last target is $4{,}835{,}558{,}012=484{,}481{,}353+4{,}351{,}076{,}659$. [Mass and cap ledger](Build_Audits/Goldbach_Six_Rail_Mass_Caps_2026-11-21.csv) · [Consecutive witnesses](Build_Audits/Goldbach_Centered_Witnesses_2026-11-21.csv)

### What the fixed modulus average proves

Fix a continuation class $t\equiv r\pmod m$ with $m\ge1$. Put $D=Sm$ and $h=7292+Sr\pmod D$. Hold $D$ and a primorial anchor $W$ fixed and send the scale $Y$ to infinity. Select lower primes in $[Y+10W,2Y-10W)$ and upper primes in $[8Y,9Y)$. For every selected pair, $a,g$ also belong to the recentered windows with width $W\lfloor(a+g)/(10W)\rfloor$. This follows from the two endpoint inequalities and is proved in Lean. Its sum is in $[9Y,11Y)$ and, when congruent to $h$, is a member of the required progression for all sufficiently large $Y$. [Interior placement and fixed-modulus mass](../Goldbach/Research/ProofPathChecks/ProgressionTargetMoments.lean)

Let $\nu_D(h)$ be the number of $b\bmod D$ with both $b$ and $h-b$ units. For $p^j\Vert D$, the factor is $p^{j-1}(p-1)$ when $p\mid h$ and $p^{j-1}(p-2)$ otherwise. The product is positive for an even target since $2\mid h$. At $Y>D$, every selected prime is a unit. By the prime number theorem in arithmetic progressions at the **fixed** modulus, each one-sided interval contains $(1+o(1))Y/(\varphi(D)\log Y)$ primes in each unit residue. Removing the fixed lower margins does not change this asymptotic. Multiplying separate endpoint counts for each compatible residue gives total mass $(\nu_D(h)/\varphi(D)^2+o(1))Y^2/\log^2Y$. This uses the elementary product formula for the optional aggregate constant. The finite transmitter and the individual target tests read the true addresses. [Kedlaya, *Notes on analytic number theory*, Theorem 4.12](https://kskedlaya.org/ant/chap-primes-in-ap.html)

There are $2Y/D+O(1)$ possible targets in the band. Consequently for every $\epsilon>0$ and every sufficiently large $Y$, at least one index in that prescribed continuation class has a centered count of at least

$$
\left(\frac{D\nu_D(h)}{2\varphi(D)^2}-\epsilon\right)\frac{Y}{\log^2Y}.
$$

For $m=1$, $\varphi(S)=6{,}635{,}520$, $\nu_S(7292)=1{,}559{,}250$ and the coefficient is about **0.66891634**. Even when the index class is chosen to force the old fixed edge empty, the centered count is unbounded on that class. The finite mass, pigeonhole inequality and centered inclusion are kernel-checked. The asymptotic step here is a written deduction from the cited classical theorem. At an individual residual $E$ the required fact is $T>(E-X)F$, or the sufficient bound $F>\mathrm{cap}(E)$ at $W=6$. A fixed-modulus average does not give that inequality at a supplied index.

### Validation and replay of the centered tests

The 128 saved coordinate pairs have both endpoints below $70{,}001^2$. Lean computed the geometry of each pair, multiplied all 256 endpoint values, and verified that their product is coprime to $70{,}000!$ using mathlib's binary factorial. Any composite endpoint would have a least prime divisor at most 70,000 dividing this same gcd. This discharges the square-root test for the batch using kernel arithmetic. The finite theorem proves the strict moment margin at each of the 128 targets, without assuming positivity or calling an external primality oracle. [Checked offsets and batch proof](../Goldbach/Research/ProofPathChecks/CenteredFamilyWitnesses.lean)

Lean 4.36.0 elaborated the three new modules with warnings treated as errors. Of 136 transitive local sources including the three modules, 131 matched the compiled checkout byte for byte. The other five, including the current classifier and the preceding primorial bisection module, were compiled from the working sources. A fresh import reported only `propext`, `Classical.choice` and `Quot.sound` for all 25 new public theorems. A second full Python run, including the native receiver test, reproduced all four CSVs byte for byte. From a built project, the replay commands are

~~~sh
AUDIT=Tracking/Build_Audits
~/VirtualFiles/venv/bin/python -B "$AUDIT/audit_goldbach_progression_moments.py" \
  --lean-project . \
  --reference "$AUDIT/Goldbach_Primorial_Bisection_2026-11-21.csv" \
  --interior-reference "$AUDIT/Goldbach_Six_Rail_Interior_2026-11-21.csv" \
  --ledger "$AUDIT/Goldbach_Progression_Moments_2026-11-21.csv" \
  --centered-ledger "$AUDIT/Goldbach_Centered_Moments_2026-11-21.csv" \
  --witness-ledger "$AUDIT/Goldbach_Centered_Witnesses_2026-11-21.csv" \
  --cap-ledger "$AUDIT/Goldbach_Six_Rail_Mass_Caps_2026-11-21.csv"
lake build +Goldbach.Research.ProofPathChecks.CenteredCompetingCap:olean \
  +Goldbach.Research.ProofPathChecks.CenteredFamilyWitnesses:olean
~~~

## Thirty-target cells and translated upper owners

21 November 2026. The experiment groups $E=60k+c$ simultaneously for all even $0\le c<60$. For even $Y\ge60$, take $Y\le k<4Y/3$ and the common lower interval $[9Y,10Y)$. The two physical endpoints have square-root prime masks. A second upper table records the first proper divisor at or below $\sqrt{g}$, with zero for a prime. Separate counts for an upper head through 19 and for its later LPF strikes reproduced each prime coefficient by subtraction. [Replayer](Build_Audits/audit_goldbach_rail_cells.py) · [Count ledger](Build_Audits/Goldbach_Rail_Cell_Moments_2026-11-21.csv)

The integers in the table are minima over **all thirty offsets** and all block indices in that band. The short selection takes the first $\min(Y,4096)$ physical lower addresses. The last column requires the same lower prime to win at both $E$ and $E+420$ and ranges over cells for which both targets belong to the band.

| $Y$ | Cells | Smallest pair count | Smallest count in short selection | Smallest shared count at shift 420 |
|---:|---:|---:|---:|---:|
| 60 | 20 | 0 | 0 | 0 |
| 240 | 80 | 0 | 0 | 0 |
| 960 | 320 | 5 | 5 | 0 |
| 3,840 | 1,280 | 23 | 23 | 2 |
| 69,900 | 23,300 | 384 | 8 | 79 |
| 90,000 | 30,000 | 488 | 7 | 102 |
| 120,000 | 40,000 | 632 | 6 | 135 |
| 150,000 | 50,000 | 779 | 6 | 161 |

For the five offsets of a rail, write $n_j$ for exact pairs and $h_j$ for head counts. The raw dispersion test uses $w_j=1$. The head-based weights are $\lceil256\max_i\{\max(1,h_i)\}/\max(1,h_j)\rceil$. At $Y=60$, 91 of 120 rail cells had five positive counts. The raw test certified 80 and the weighted test certified all 91. At $Y=240$, 479 of 480 had five positive counts, with 463 raw and 477 weighted certificates. Both tests succeeded in every rail cell at the six larger scales. At $Y=960$ there were 24 rail cells with no shared-row coverage for at least one offset under the fixed 420 shift, even though every individual target had at least five pairs in the interval. A fixed shift succeeding on an unbounded sequence would itself supply unbounded prime pairs at that gap. [Finite dispersion and transfer theorems](../Goldbach/Research/ProofPathChecks/RailCellMoments.lean)

**Independent physical checks.** Each coefficient is a digit of an exact integer product. Lower and upper prime indicators occupy consecutive digits at their physical odd-slot addresses. The radix exceeds the total number of lower slots, so no carries are possible. Three further products use the upper head, its disjoint LPF losses, and the short lower selection. A fifth uses the upper addresses prime at both translations. Direct reflection verified every coefficient at $Y=60,240,960$ and every offset at the first, middle, and last cells of the larger scales wherever the comparison is defined. For primes through 47, enumerating every local residue verified the first and second source factors exactly as rational numbers. The proof of the limiting assertion uses the published linear-forms estimate. [Density argument and quantifiers](Goldbach_Spec_sheet_v02.md#density-one-for-all-thirty-centered-targets)

**Full FTDM at the replay boundary.** The native transmitter and paired receiver emitted 960 endpoint records at wave width $7\#=210$, using every integer $2160\le a<2400$, both complements, and both targets. Independent factorization agreed on address quotient and slot, LPF and GPF with both cofactors, $R,S^2,C^3$, Exact Species 14 and Pseudo Species 9. At 14,606 and 15,026 the head through 7 has the same eight lower addresses. The four later pairs use $a=2203,2269,2287,2389$. Their earlier complements have respective least owners $79,13,97,19$. The second is $12{,}337=13^2\cdot73$, with $S^2=169$, source 13 and greatest prime 73. The reflected wave quotient increases by two and the slot agrees for every head row. The full trace of the sixteen selected records is in the ledger. Lean also checks the two prime counts, zero and four, and equality of the head sets. [Trace](Build_Audits/Goldbach_Rail_Cell_Replay_2026-11-21.csv) · [Checked example](../Goldbach/Research/ProofPathChecks/RailCellMoments.lean#L302)

**Contiguous certificate.** Four separate kernel computations use successive $k$ ranges $[69{,}900,90{,}000)$, $[90{,}000,120{,}000)$, $[120{,}000,150{,}000)$ and $[150{,}000,200{,}000)$. They cover 130,100 distinct cells and 3,903,000 even targets. On every target, at least one prime from the corresponding short lower interval has a prime complement. Combined with the existing prefix, this adds 3,902,847 consecutive even targets to formal coverage. The kernel claim is existence and a strict centered moment throughout the new band. The larger multiplicities in the table come from the Python counts. [Segmented certificate](../Goldbach/Research/ProofPathChecks/SegmentedRailCoverage.lean#L166) · [Forward-shift link](../Goldbach/Research/ProofPathChecks/SegmentedRailCoverage.lean#L215)

From a checkout with the pinned Lean packages available, the replay commands are

~~~sh
lake build +Goldbach.Research.ProofPathChecks.SegmentedRailCoverage:olean
AUDIT=Tracking/Build_Audits
~/VirtualFiles/venv/bin/python -B "$AUDIT/audit_goldbach_rail_cells.py" \
  --lean-project . \
  --ledger "$AUDIT/Goldbach_Rail_Cell_Moments_2026-11-21.csv" \
  --trace "$AUDIT/Goldbach_Rail_Cell_Replay_2026-11-21.csv"
~~~

## Multiple synchronized cells and square-source returns

21 November 2026. The audit kept \(a\) fixed at every translation of \(E=60k+c\). All thirty even offsets were tested at each block. A potential return was counted only after sieving the actual upper integer through its square root. Each donor is identified by \(j>0\), with physical translation \(Wj\). On a block of scale \(Y\) a rich donor must have at least \(\lfloor Y/(2\log^2Y)\rfloor+1\) paired rows at every offset. [Replayer](Build_Audits/audit_goldbach_translated_rows.py) · [360 offset and selection records](Build_Audits/Goldbach_Translated_Banks_2026-11-21.csv)

| \(k\) | \(Y\) | \(W\) | Tested / rich cells | Head rows across 30 offsets | Greedy donors for all rows, unrestricted / rich | First full rich prefix \(j\) | Minimum rich returns per eligible row |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 243 | 240 | 420 | 96 / 0 | 440 | 4 / no coverage | none | 0 |
| 250 | 240 | 420 | 96 / 0 | 440 | 4 / no coverage | none | 0 |
| 4,096 | 3,686 | 420 | 128 / 116 | 4,846 | 9 / 9 | 20 | 29 |
| 200,000 | 180,000 | 60 | 128 / 128 | 200,512 | 27 / 27 | 32 | 15 |
| 200,001 | 180,000 | 420 | 160 / 160 | 172,016 | 22 / 22 | 27 | 29 |
| 629,750 | 566,775 | 4,620 | 160 / 160 | 455,883 | 24 / 24 | 32 | 27 |

An eligible head row is a prime input \(a\) whose original complement is coprime to \(W\). The masked universe used for selecting donors identifies equal upper integers across offsets, since every one has the same future primality bitmap. The per-offset balances restore the original \((c,a)\) labels. The first full prefix is found by scanning \(j\) in order. The greedy selection maximizes newly covered distinct upper addresses over the entire tested list, breaking ties in favor of the earlier donor. It establishes a sufficient bank size. The first two fixtures deliberately extend past the centered scale band to test arbitrary late returns.

- For \(E=14{,}606\), every one of the eight head rows received at least 36 returns in 96 positive shifts. At the original target all eight are composite on the upper side, with six distinct LPFs. At \(E=15{,}026\) every head row received at least 35 returns and four original upper addresses were prime. This isolates the difference between many returns on a stride and square-root clearance at the prescribed target.
- On the rail-8 target \(E=37{,}785{,}032\), the complete bank supplied 10,183 rows, of which 7,340 had a proper upper LPF and 2,843 survived. The losses spanned 661 different LPFs. For every bank, target, row and contributing donor, the audit checked that the proper LPF avoided the shift. It recomputed each final count on the union of addresses. [Bank ledger](Build_Audits/Goldbach_Translated_Banks_2026-11-21.csv)

**Separate square-source steps.** On the sixteen native head records at 14,606 and 15,026 the replayer independently factored both the original upper number and each queried later upper number \(g+420pj\). It checked the original LPF, GPF, \(R,S^2,C^3\), Exact Species and Pseudo Species against the native receiver output. Across 467 row/source combinations with \(p^2\le g\), 451 produced a later prime within 13 positive steps. The remaining 16 had \(p\mid g\), which rules out every positive return on that source stride. The search limit was 128 per source. For \(12{,}337=13^2\cdot73\), both 13 and 73 were absent. For the corresponding lower input 2,269 at the second target, \(12{,}757\) had receipts for every active source within nine steps. The ledger records each first successful \(p/j\) and every absent prime. [Full source list](Build_Audits/Goldbach_Square_Source_Returns_2026-11-21.csv) · [Native reference samples](Build_Audits/Goldbach_Rail_Cell_Replay_2026-11-21.csv)

**Semiprime owners near the two ends of a radius.** At the two blocks \(k=200{,}001\) and \(629{,}750\), all thirty even offsets used 256 slots on one admissible phase at each of the midpoint and Extremis. The widths were 420 and 4,620 respectively. Each clipped interval lay inside its analytic region by an integer tenth-power check. For each target and region the audit removed its three most frequent factors of distinct-prime semiprime complements, counting both the least and greatest factors. It then selected disjoint pairs greedily in physical address order. The two columns below for prime pairs count oriented prime-input rows.

| Region | Windows | Prime-pair rows | Distinct-prime semiprime rows | Prime squares | Semiprime rows after three exclusions | Total disjoint pairs selected | Smallest matching in a window |
|---|---:|---:|---:|---:|---:|---:|---:|
| Extremis | 60 | 1,625 | 2,811 | 0 | 2,262 | 2,088 | 23 |
| Midpoint | 60 | 1,233 | 1,957 | 1 | 1,526 | 1,465 | 18 |

The receipts store every selected lower address and both factors. At \(E=37{,}785{,}032\) the two matching sizes were 34 and 21. The matching is maximal within each filtered list, and the entries give lower bounds on the maximum matching size. Each of these windows also contains a genuine prime pair. [120 window records](Build_Audits/Goldbach_Semiprime_Owner_Matches_2026-11-21.csv) · [Analytic quantifiers](Goldbach_Spec_sheet_v02.md#disjoint-semiprime-owners-at-the-midpoint-and-extremis)

Joint selection across all sixty windows in each block found four disjoint semiprimes per window at width 420 and five at width 4,620. The 240 and 300 selected semiprimes respectively used 480 and 600 different upper factors within their blocks. The two regions and six rails participate in the same selection. The joint witnesses and the separate per-window selections are both recorded.

A fresh native transmission checked twelve endpoint records at widths 420 and 4,620. It read each lower and reflected upper sample on both sides of three translations. At \(E=37{,}785{,}032\), the prime input \(5{,}101{,}573\) paired with the prime \(32{,}683{,}459\). At the 24th translation the same lower input paired with \(32{,}794{,}339\). The Extremis input \(18{,}481\) started with \(4{,}987\cdot7{,}573\) and its upper endpoint became prime after one translation. The third read followed the square-bearing \(12{,}337\) to the prime \(12{,}757\). Address quotient and slot, both divisors and cofactors, all three amplitude components, and both species labels matched independent integer factorization for every record. [Native receiver](../Goldbach/Research/FlickerFTDMTransmission.lean#L400) · [Replay implementation](Build_Audits/audit_goldbach_translated_rows.py)

The local conditional first and second moments were checked by enumerating every excluded residue at each prime from 7 through 79 using rational arithmetic. Two complete runs produced identical bytes in all three CSV files. Reproduce them from ExactFlickerTheorem with

~~~sh
AUDIT=Tracking/Build_Audits
lake env ~/VirtualFiles/venv/bin/python -B "$AUDIT/audit_goldbach_translated_rows.py" --check-native \
  --native-trace "$AUDIT/Goldbach_Rail_Cell_Replay_2026-11-21.csv" \
  --ledger "$AUDIT/Goldbach_Translated_Banks_2026-11-21.csv" \
  --source-returns "$AUDIT/Goldbach_Square_Source_Returns_2026-11-21.csv" \
  --owner-matches "$AUDIT/Goldbach_Semiprime_Owner_Matches_2026-11-21.csv"
~~~

## Semiprime factor transfers on the six rails

**21 November 2026.** On an oriented row \(E=a+qr\) with distinct primes \(a,q,r\) and \(a\nmid E\), reflect each of the two factors \(x=q,r\) at the original target. The first receiver supplies the factors. The second reads \((x,E-x)\) with the physical quotient and borrow. The audit uses \(q\ge\lceil E^{1/8}\rceil\) when selecting its research windows. It counts source 3 separately from the later proper square strikes and checks the full divisors and cofactors. The contiguous-band test has its own prime-factor ranges below. [Python replayer](Build_Audits/audit_goldbach_factor_transfers.py) · [Windows and overlap counts](Build_Audits/Goldbach_Factor_Transfer_Windows_2026-11-21.csv) · [Specification](Goldbach_Spec_sheet_v02.md#reflecting-the-lpf-and-gpf-at-the-same-target)

**Selections.** Enumerated all thirty even offsets at each of four block bases. At \(2\cdot30030\) and \(4\cdot30030\) the test takes the whole oriented interval for each target. At \(400\cdot30030\) and \(16358\cdot2310\) it uses the seam \(C=W\lfloor E/(2W)\rfloor\) and measures \([C-W,C)\), \([C,C+W)\), and their union. The three measurements share addresses. Within each window the greedy matching visits prime inputs in increasing physical order and accepts a triple if all three prime labels are fresh. It uses the original row alone for selection. The replayer separately examines the factors of **all** proper rows, so an empty result from the matching can be checked against the full window. A common factor appearing on both halves counts once in their union.

| Window | Targets | Proper rows | Matched areas | Distinct inputs from those areas, summed by target | Transferred pairs from those inputs | Targets with a transfer |
|---|---:|---:|---:|---:|---:|---:|
| Whole, smaller targets | 60 | 152,133 | 2,678 | 5,356 | 1,037 | 60 |
| Left of seam | 60 | 13,007 | 5,307 | 10,614 | 1,454 | 60 |
| Right of seam | 60 | 13,065 | 5,378 | 10,756 | 1,429 | 58 |
| Both halves, rematched | 60 | 26,072 | 7,739 | 15,478 | 2,053 | 60 |

Across the 60 larger target windows, 3,152 transferred inputs occurred on both halves when all proper rows were used. They included 477 shared winners. The matching selects a different set after pooling. The degree check credits at most one original prime input for label \(p\), then injects each remaining incident row into its other prime factor. The complete smaller windows also checked the signed weighted-sieve row inequality, including the unit, square-bearing and triple branches. These finite checks test its combinatorial deduction. The analytic threshold is given separately in the specification. [Full-window degree and weighted computation](Build_Audits/audit_goldbach_factor_transfers.py) · [Pointwise matching deduction](Goldbach_Spec_sheet_v02.md#how-many-disjoint-areas-a-failed-target-would-require)

**Two right halves with zero factor transfers.** Both use \(C=18{,}893{,}490\), \(W=2310\). At \(E=37{,}786{,}988\), the 19 right-hand semiprime rows gave 35 distinct transferred inputs and zero pairs. The 18 left rows gave three transferred winners with lower summands 7,549, 994,501, and 1,453,477. At \(E=37{,}787{,}012\), 17 right rows gave 31 distinct transferred inputs and zero pairs. The 15 left rows gave a single transferred winner. Its original prime was \(18{,}891{,}559\), with complement \(18{,}895{,}453=103\cdot183{,}451\). Both factors cleared 3. The LPF transfer gave \(103+37{,}786{,}909\), while the GPF transfer reflected to \(37{,}603{,}561=2161\cdot17401\). An independent SymPy factorization and primality enumeration reproduced the two sets of transferred winners. Each right half also had ten direct oriented prime pairs among the original inputs. [Physical counts](Build_Audits/Goldbach_Factor_Transfer_Windows_2026-11-21.csv) · [Kernel-checked rail-8 receipt](../Goldbach/Research/ProofPathChecks/PrimorialFactorTransferBand.lean#L143)

**How early the independent lower bound became positive.** On the source-surviving factor inputs subtract each later square-ray incidence. Multiple later strikes on one input can make this raw lower bound negative. On promoting a source into the head, all later charges on rows first hit by that source leave the tail. A row previously charged \(d\) times contributes \(d-1\) units when removed. For the 60 pooled windows using every factor, 18 had a positive raw floor at the initial head. Crediting intersections among sources through the fourth root alone gave 32. Recomputing the tail as the head advanced gave all 60 a positive floor by source 101. For the disjoint matching alone the corresponding counts were 18 and 32, and all 60 passed by source 103. Every lower bound includes the individual later rays through the actual square-root frontier. At \(37{,}786{,}988\) the all-factor floor became positive at 37 and exact at 83. At \(37{,}787{,}012\) it became positive and exact at 53. The old offset-timing theorem gives exactness at the cube screen followed by the square-root tail on this carrier. [Kernel connection](../Goldbach/Research/ProofPathChecks/SemiprimeFactorTransfers.lean#L145)

**One next-prime step.** For every original product the test held \(q,r\) fixed and transported \(a,E-q,E-r\) by the physical width \(W\). Each branch kept its own prior head clearance. In all 240 measurements the bank covered every child of the incoming source, either 17 after \(30030\) or 13 after \(2310\). The stronger two-seed sufficient condition, with both branches live on both seeds, held on 39 of 60 pooled windows. By rail \(0,2,4,6,8,10\) its counts were \(10,10,0,10,9,0\) out of ten each. The zeros on 4 and 10 agree with their one-branch source-3 law. The two empty right halves above also covered all next-source children. Their later sources account for the observed distinction between one-stage coverage and final primality. Six direct native FTDM triples also checked 36 endpoint records, including both species labels and their RSC data. Across six successive primorial stages, the same examples gave 1,008 native signed band values. [Exact clock law](../Goldbach/Research/ProofPathChecks/FactorTransferClocks.lean#L129)

**Contiguous certificate.** An independent Python prime sieve and the Lean square-onset bitmask found a proper semiprime factor transfer on every even target in \([399\cdot13\#,420\cdot13\#)\). Each new lower prime is at most 907 and its companion factor at most 67. The total band contains 315,315 even targets, including 306,300 above the previous prefix. Each rail contributes exactly 51,050 newly covered targets. The smallest working first factor in the specified search bank reaches 907 at \(11{,}999{,}648\). This statistic concerns the simultaneous seed-and-transfer search. Both selectors also certify all thirty even offsets at \(402\cdot13\#\) with no possible lower summand through 22, and at \(413858\cdot5\#\) through 58. [Band by rail](Build_Audits/Goldbach_Factor_Transfer_Band_2026-11-21.csv) · [Finite and all-even Lean implications](../Goldbach/Research/ProofPathChecks/PrimorialFactorTransferBand.lean#L65)

Two complete runs reproduced both CSV files byte for byte. Reproduce the test from ExactFlickerTheorem in the pinned Lean environment with

~~~sh
AUDIT=Tracking/Build_Audits
lake env ~/VirtualFiles/venv/bin/python -B "$AUDIT/audit_goldbach_factor_transfers.py" --native \
  --windows "$AUDIT/Goldbach_Factor_Transfer_Windows_2026-11-21.csv" \
  --band "$AUDIT/Goldbach_Factor_Transfer_Band_2026-11-21.csv"
~~~

## Fixed-factor replay and large GPF transfers

21 November 2026. The test follows one fixed semiprime product through primorial promotions and reads both possible factor transfers at their original target. The complete-return suite uses the six prime-input templates from the Lean proof, an initial width of 30 and a stride of 60. Each of the \(7\cdot11\cdot13=1001\) translations of each template stays on its own mod-12 rail. At each stage the script checks the native struck-copy phase against absolute-address divisibility, carries the original input, and intersects the clear sources for each factor separately. It independently checks the closed return count using the physical residue counts of the two pairs and their three-address intersection. [Native chain and square-onset correction](../Goldbach/Research/ProofPathChecks/TransferReturnCounts.lean#L166) · [Six-family templates](../Goldbach/Research/ProofPathChecks/SplitOwnerFamilies.lean#L67)

| Frontier | Translations with a choice at each source | Translations with one surviving branch | Extra acceptances from switching |
|---|---:|---:|---:|
| 7 | 5,148 | 4,862 | 286 |
| 11 | 4,680 | 4,173 | 507 |
| 13 | 4,320 | 3,651 | 669 |
| Each endpoint's complete square frontier | 2,198 | 1,068 | 1,130 |

The 6,006 entries are labeled template translations. At the complete frontier the independent check factors the gcd of the two reflections to identify shared proper sources. Their distinct LPFs settle the fixed-branch result. Every starting template admits a single-source choice for every prime although both transfers fail. In four additional complete-return controls at small prime seeds, the raw and restored two-branch counts were \(402\to405\) at \(E=38\), \(352\to354\) at \(E=26\), \(354\to356\) at \(E=22\), and \(354\to355\) at \(E=26\) with a different seed. The native receiver reproduced 108 physical endpoint records, including divisor/cofactor, R/S/C and pseudo species, and 558 signed incoming-band samples. [Stage records](Build_Audits/Goldbach_Coherent_GPF_Stages_2026-11-21.csv)

The physical window suite used the thirty even offsets \(0,2,\ldots,58\) at each of \(2\cdot30030,16\cdot30030,16358\cdot2310\). Its bisection widths were 210, 2310 and 2310 respectively. At each target put \(C=W\lfloor E/(2W)\rfloor\). The two midpoint windows are \([C-W,C)\) and \([C,C+W)\). Extremis uses prime inputs in \([3,W)\). In all four windows the producer selects odd prime inputs \(a\nmid E\) for both the direct-pair and semiprime columns. A prime midpoint \(a=E/2\) is counted by the full FTDM receiver on its diagonal. The lower roughness cutoff for \(a+qr\) is \(\lceil E^{1/8}\rceil\). For the restricted GPF bank the chosen practical rules are \(q^5\le E^2,\ r^2>E\), no proper strike of \(E-r\) above \(\lfloor\sqrt E/2\rfloor\), and no repeated prime power exceeding 121. These cutoffs are experimental. The asymptotic proof has different parameters. [Window and per-witness ledger](Build_Audits/Goldbach_Coherent_GPF_Windows_2026-11-21.csv)

| Window, 90 targets each | Original direct pair rows | Prime-input semiprime rows | Fixed-branch winning rows | Failed rows with disjoint strike sets | Retained distinct GPFs | Winning GPFs | Targets with a winning GPF |
|---|---:|---:|---:|---:|---:|---:|---:|
| Extremis | 3,122 | 4,905 | 1,557 | 2,331 | 3,228 | 643 | 82 |
| Midpoint left | 1,561 | 2,314 | 726 | 1,105 | 1,590 | 286 | 58 |
| Midpoint right | 1,550 | 2,488 | 829 | 1,146 | 1,752 | 350 | 75 |
| Pooled midpoint | 3,111 | 4,802 | 1,555 | 2,251 | 3,339 | 634 | 79 |

Counts in the first four numerical columns are oriented rows. Distinct GPFs are deduplicated within each target and window. The pooled midpoint includes both halves. Across Extremis and the pooled midpoint, 75 targets had a winning restricted GPF in both searches, eleven in exactly one, and four in neither. The four misses were \(60{,}088,60{,}106,60{,}110,60{,}118\). On rail 8 at \(37{,}787{,}012\), 23 restricted midpoint GPFs yielded zero prime reflections. Extremis supplied two. One is \(37{,}787{,}012=1279+193\cdot195781=195781+37{,}591{,}231\). On rail 10 at \(60{,}094\), the pooled midpoint had zero direct pairs with \(a\nmid E\). Its semiprime row gave \(60{,}094=30{,}197+7\cdot4271=4271+55{,}823\). The full receiver also admits the diagonal \(30{,}047+30{,}047\). The upper LPF counts, reciprocal masses, two-owner removals and placed witnesses are recorded for each window. [All 360 physical windows](Build_Audits/Goldbach_Coherent_GPF_Windows_2026-11-21.csv)

The separate contiguous run used \(420\cdot13\#\le E<26\cdot17\#\), \(11\le q\le67\), and all primes \(r>\sqrt{26\cdot17\#}\) in ascending order. An exploratory pass located the last required \(r=5077\). Replaying with that fixed ceiling certified all 330,330 targets. The largest first successful GPFs were \(4159,4957,4733,4093,5077,4751\) on rails \(0,2,4,6,8,10\) respectively. A separate Lean kernel reduction verifies the complete band using the physical prime bitmaps. [Six rail records and explicit paired inputs](Build_Audits/Goldbach_Coherent_GPF_Band_2026-11-21.csv) · [Kernel proof](../Goldbach/Research/ProofPathChecks/GreatestFactorTransferBand.lean#L59)

Eighteen exact rational controls on all six rails, with cofactor progression modulus \(1,7,121\), checked the sieve quadratic form in the written GPF argument. They independently counted the roots for each source, recovered the diagonal main term \(1/G\), and checked the physical prime-pair count against the computed square majorant. The working sieve cutoff was 13 and the truncation 50. The asymptotic inequality and its threshold have the proof status described in the specification. [Derivation](Goldbach_Spec_sheet_v02.md#uniform-upper-count-on-a-physical-cofactor-progression)

Two final runs reproduced all three CSV files byte for byte. From ExactFlickerTheorem in a built, pinned Lean environment, run

~~~sh
AUDIT=Tracking/Build_Audits
lake env ~/VirtualFiles/venv/bin/python -B "$AUDIT/audit_goldbach_coherent_gpf.py" --native \
  --windows "$AUDIT/Goldbach_Coherent_GPF_Windows_2026-11-21.csv" \
  --stages "$AUDIT/Goldbach_Coherent_GPF_Stages_2026-11-21.csv" \
  --band "$AUDIT/Goldbach_Coherent_GPF_Band_2026-11-21.csv"
~~~

### Independent replay and source 3 on the six rails

21 November 2026. A separate Eratosthenes sieve and trial factorization reproduced all 360 window records, including the rational owner masses and the displayed witnesses. For each eligible row \(E=a+qr\), the replay factored \(E-q\) and \(E-r\) at their original addresses. It reproduced all 24 promotion records. At the complete square-root frontier, 2,198 of the 6,006 labeled translations allowed a choice of factor at each source. Exactly 1,068 retained a single factor through all sources. [Window records](Build_Audits/Goldbach_Coherent_GPF_Windows_2026-11-21.csv) · [Promotion records](Build_Audits/Goldbach_Coherent_GPF_Stages_2026-11-21.csv)

For the source-3 count, take Extremis and the pooled midpoint once per target. They are disjoint input windows. For each odd prime \(a\nmid E\) in those windows, factor \(E-a\), keep \(E-a=qr\) with distinct primes \(\lceil E^{1/8}\rceil\le q<r\), then apply \(a,q>3\). Count an original address in \(Q\) when \(3\nmid E-q\) and in \(R\) when \(3\nmid E-r\). Sixteen of the 9,707 semiprime rows have \(a=3\), leaving 9,691 under the theorem's hypotheses. The six-rail identities also held separately in every clipped window. [Finite pool theorem](../Goldbach/Research/ProofPathChecks/GreatestFactorOwnerConcentration.lean#L48)

| \(E\bmod12\) | Eligible rows | Clear via \(q\) | Clear via \(r\) | Clear via both | Clear via neither |
|---:|---:|---:|---:|---:|---:|
| 0 | 2,431 | 2,431 | 2,431 | 2,431 | 0 |
| 2 | 1,215 | 604 | 604 | 604 | 611 |
| 4 | 1,221 | 620 | 601 | 0 | 0 |
| 6 | 2,415 | 2,415 | 2,415 | 2,415 | 0 |
| 8 | 1,220 | 631 | 631 | 631 | 589 |
| 10 | 1,189 | 588 | 601 | 0 | 0 |

For the contiguous band, the independent replay packed odd prime indicators into a bit vector. For each prime \(r\) in ascending order it intersected the shifts for \(E-r\) and \(E-qr\), taking the union over the allowed prime \(q\). All 330,330 targets were covered. Each rail reproduced its archived largest first \(r\) and the complete example \((E,a,q,r,E-r)\). The fixed upper limit 5,077 was chosen in the original exploratory run. [Band records](Build_Audits/Goldbach_Coherent_GPF_Band_2026-11-21.csv) · [Run change log](Goldbach_Fixed_GPF_Run_Change_Log_2026-11-21.md)

To reproduce this independent review from `ExactFlickerTheorem`, run `python3 -B Tracking/Build_Audits/review_goldbach_fixed_gpf.py`. It reads the three archived CSVs, checks each field, and prints the source-3 table using the Python standard library. On a temporary copy, replacing the 134 fixed-branch survivors on rail 4 at the full frontier with the 366 source-by-source choices caused the verifier to reject that field. The producer command above also exercises the native Lean receiver. [Independent replay script](Build_Audits/review_goldbach_fixed_gpf.py)

## 21 November 2026 · Threeven Peano steps and the factorial separator

The independent sieve compares both upper partners $E-a$ and $E-6-a$ at the *same* lower prime $a$. The band $[26\cdot510510,27\cdot510510)$ starts at the previous binary prefix boundary and has exactly one primorial width. On the first pass through the two Threeven rails the largest least retained lower was 3,011. Testing the other four rails determined the combined bound 8,597. These are observed sharp cutoffs for this comparison in this band. Lean separately verifies the sufficiency of each chosen cutoff for its stated rail set. [Reproduction script](Build_Audits/audit_goldbach_threeven_peano.py) · [Physical FTDM proof](../Goldbach/Research/TernaryContinuance/ThreevenMURBand.lean#L75)

| $E\bmod12$ | Targets | Largest least retained lower $a$ | Target attaining it |
| ---: | ---: | ---: | ---: |
| 0 | 42,543 | 3,011 | 13,757,844 |
| 2 | 42,543 | 6,883 | 13,718,162 |
| 4 | 42,543 | 7,673 | 13,684,432 |
| 6 | 42,542 | 2,551 | 13,653,834 |
| 8 | 42,542 | 6,379 | 13,510,808 |
| 10 | 42,542 | 8,597 | 13,682,254 |

For every target the script reconstructed the predecessor prime anchor $P$, the shift $s$, and both MUR addresses $3+2(s+j),P-2j$. Across the 85,085 Threevens, 7,179 passed all three composite screens $3+2s,E-5,E-7$ and still needed the MUR comparison. The largest backward index for their least retained lower prime was 1,493, at $E=13{,}757{,}844$. Direct integer factorials independently verified the top-band separator on every rough input for $p=5,k=3,\ldots,7$ and $p=7,k=3,\ldots,5$, totalling 30,501 input/band observations. The attachment's intermediate ceiling $K(n)\le n/p$ fails below the cube at $p=5,n=25$. The corrected separator passes there. Run `python3 -B Tracking/Build_Audits/audit_goldbach_threeven_peano.py` from the theorem root.

### Continuous-circle controls and discrete grid replay

The separate replay used the project Python environment and the saved FTDM arrays. It reproduced all 50 archived maxima, enumerated all 3,073 cubic coefficients at $X=1024$ directly as integers, and widened the target selection on every saved grid. The sharp prime indicator passed all 152,372 target/configuration comparisons. The smoothed and von Mangoldt signals missed 63 and 24 respectively. Both attained their largest ratio at $X=131{,}072,N=215{,}985$ on the primorial mask. The direct prime witness there is $3+23+215{,}959$. Run `~/VirtualFiles/venv/bin/python Tracking/Build_Audits/audit_goldbach_ternary_continuance.py` from the theorem root. [Ratios, masks and proof scope](Goldbach_Real_Space_Ternary_Review_2026-11-21.md#replay-of-the-numerical-evidence)

### Earlier two-row incidence sample

The smaller-pair, clock and overlap calculation recovered the same 110 previously missed donor offsets with at most six tested physical tiles per offset. Keeping only the marginal counts resolved 109 in that replay. The worked tile at $13{,}286{,}660$ now has an independent Lean proof and is also inside the later six-rail prefix. [Numerical design and worked clip](Goldbach_Spec_sheet_v03.md#physical-checks-of-the-two-row-budget) · [Worked tile in Lean](../Goldbach/Research/PairedContinuation/WorkedTile.lean)

## 21 November 2026 · ES_Zeros turnover, copy phases and bisection

The standard-library replay matched 13 fields on each of ten K2 transition records, including the five witness populations, the change in rough rows and old-owner releases. It compared the quadratic Cayley reading with direct primality at 124,750 physical rows over every even target from 4 through 1,000. At 164 winning rows an endpoint equalled the current source prime and required the proper-source exception. [Replay code](Build_Audits/audit_goldbach_peano_owner_band.py) · [Archived data](../../ES_Zeros/Python/research_caterpillar_chain/caterpillar_peano_turnover_summary.csv)

On the 255,255 even targets from 13,783,770 through 14,294,278, one of three partitions supplies eleven distinct lower primes through 7,401 after screening upper endpoints at sources below 3,701. The three partition widths 673, 313 and 149 left 421, 11 and zero cumulative misses. An independent full sieve reproduced the complete set of 94 remaining upper products, including eight squares. On the physical donor window the counts of targets with zero through five possible products were 59,649, 98,123, 57,175, 32,796, 6,908 and 604. The minimum earlier population and the minimum final pair count both equalled 49 at 13,802,632. The maximum actual loss was five, first at 14,286,828. The primorial bisection replay used 42 disjoint target leaves, with widths 210 to 30,030 and maximum depth 12. [Full output](Build_Audits/Goldbach_Peano_Bisection_Replay_2026-11-21.txt) · [Leaf rule and source bounds](Goldbach_ES_Zeros_Peano_Bisection_2026-11-21.md)

## 21 November 2026 · Primorial steps, prime subspecies and twin roles

**Population.** Scanned all 84 native primorial copies from \(5\#\) through \(19\#\). On each copy counted primes, clip-entering resets, phase-protected offsets, direct prime offsets and contributions from the preceding boundary. Independent enumerations by trial division checked all 15,000 targets in the first 28 copies through \(11\#\). The clipped prime-offset sum also agrees with scanning \(E-3\) in all 84 copies. On \(19\#\) the direct anchor covers 72,750,391 of 106,696,590 targets, with 48,988,723 certified by the phase square floor. Adding the first eight boundary primes gives 93,214,708. The full boundary bank covers the stage at physical depth 4,003. The maxima across its copies were 194 donors for the boundary bank alone and 182 with the direct anchor. [Physical counts and commands](Build_Audits/audit_goldbach_primorial_wave_steps.py) · [84-copy CSV](Build_Audits/Goldbach_Primorial_Wave_Steps_2026-11-21.csv)

**Held-out copy.** Froze the preceding stage's physical depth and tested all 111,546,435 even phases in the first 23# copy. Nine missed. Seven had a prime direct offset or a prime midpoint. Increasing depth to 4,621 covered all phases with 229 preceding primes. The two remaining \(E_4\) cases after the direct and midpoint tests are 317,395,192 and 361,497,412. The first moving-bank pair has opposite donor/partner orientation in the two examples. An additional search from the small prime end found two genuine twin starts on each target. [Nine misses with exact donors, distance and orientation](Build_Audits/Goldbach_Held_Out_Subspecies_2026-11-21.csv) · [Verified examples](Goldbach_Prime_Subspecies_Wave_Review_2026-11-21.md)

**Species controls.** Replayed the three supplied packages and matched first-incidence rows against the exact five prime subfamilies. All 101 distinct archived gaps have certified endpoints and composite interiors. On the supplied 94-width sample all 376 interior-count midranks agree after conditioning on the physical start and end rails, while 22 of 94 left-boundary distance ranks change at \(W=210\). At the owner cutoff 71 both addresses carrying duplicate future strikes lie on \(R_5\). The 305 primes split \(80,76,74,75\). A second matched-control run additionally fixed the actual twin roles at both endpoints. Complete factorization resolved all 47 previously unresolved greatest factors in the bounded locator export. The two published larger candidate starts and their proposed right endpoints each have a proper divisor. [Completed locator ledger](Build_Audits/Goldbach_Locator_Subspecies_2026-11-21.csv) [Gap and role controls](Build_Audits/audit_goldbach_gap_subspecies.py) · [Per-rail owner results](Build_Audits/Goldbach_Owner_Window_Subspecies_2026-11-21.csv)

**Paired FTDM replay.** For every copy recorded distinct targets reached by each ordered donor/partner subfamily and assigned a unique first donor by increasing distance. The companion test independently checks \(p-2,p+2\). Trial division separately reproduced all role counts in the first 16 copies. All 106,696,590 evens in the \(19\#\) stage admit active pairs. The fixed bank gives 106,367,107 of them an active pair with at least one true twin member. The remaining 329,483 have an ordinary active pair in the same bank. [All ordered branches](Build_Audits/Goldbach_Boundary_Subspecies_2026-11-21.csv) · [Six even rails by actual twin role](Build_Audits/Goldbach_Boundary_Twin_Roles_2026-11-21.csv)

From the ExactFlickerTheorem project directory, use the research virtual environment and pass an existing output directory. The replay commands for the three ledgers and the kernel build receipt are recorded together. [Reproduction receipt](Build_Audits/Goldbach_Primorial_Wave_Replay_2026-11-21.txt)

## 21 November 2026 · Historical B116 fibers, physical folds and Catalan controls

For the seven archived positive-margin targets, the clipped odd multiplier progression matched the original B116 weight on all 3,432 coordinates surviving the designated $v$. As a separate oracle on every unpaid candidate, iterated each odd $r$ without the new geometric cut and factored $E-qr$ to recover its admissible $s$. At $56{,}000{,}002$ the new clip reduced four candidate $q$ to three. Their weights 93, 43 and 14 folded to 82, 40 and 13 distinct addresses, respectively. The other six test targets were the first six evens starting at $23\#$, one per rail. All twelve-to-eight support reductions agreed with the direct oracle there. [Replay results](Build_Audits/Goldbach_B116_Weight_Replay_2026-11-21.csv) · [150 labelled rows](Build_Audits/Goldbach_B116_Physical_Rows_2026-11-21.csv) · [Program](Build_Audits/audit_goldbach_historical_placements.py)

Replayed the incoming Catalan v2.1 seven-check suite and the v2.1a five-check suite. The v2.1 run reproduced all four files in `wave_catalan_subfamily_v2_1`. Another bundled spectrum copy has 32 differences in the input basename only. The v2.1a full run reproduced both outputs byte for byte at scan limit 2,000,000, with 25 controls, minimum five matches and 6,000 bootstrap replicates. Its 232 rows match on width and starting active prime subfamily. Every signed-difference and incremental interval contains zero. [Project records](../research/5UP_Primorial_Wave_Mod4_SameRail_v2_1a_Package) · [Interpretation for reflected targets](Goldbach_Historical_FTDM_Cardinality_2026-11-21.md)

To reproduce the B116 ledgers from the ExactFlickerTheorem root, pass an existing output directory as the final argument.

```bash
~/VirtualFiles/venv/bin/python -B Tracking/Build_Audits/audit_goldbach_historical_placements.py ../PartialResearchData/MathReview/MR-PR-91_B116_Independent_Replay_2026-10-24_v1.zip /tmp
```

## Cayley census and adaptive primorial windows

**21 November 2026.** Enumerated all 2,735,097 unordered physical pairs at 605 distinct targets. The sample combines every even from 4 through 840, the six tracks \(E=420k+d\) for \(1\le k\le32\), \(d\in\{0,66,148,214,296,362\}\), and the historical \(E=3{,}933{,}720\). The folded count used 766,014 primitive off-diagonal rows. At each target the sum of prime endpoint counts and distinct double-composite credits reproduced the direct prime-pair count. The 209-row export for 420 includes the even, imprimitive and diagonal rows. At both endpoints the native FTDM receiver reproduced the ten exported address, divisor, cofactor, exact species, pseudospecies and prime-subfamily fields, totalling 4,180 field comparisons. [Target census](Build_Audits/Goldbach_Cayley_Shield_Summary_2026-11-21.csv) · [All rows at 420](Build_Audits/Goldbach_Cayley_Shield_420_Pairs_2026-11-21.csv)

For a partial lower bound, placed each different proper prime-owner pair through 19 on the actual clipped CRT rows. The mixed run added products \(tq\) on either arm, with \(q=\operatorname{GPF}(tq)\) prime, \(2\le t\le121\), and a proper owner through 19 on the opposite arm. The set of physical addresses removes duplicate witnesses. Independent least/greatest factor tables checked the placed union row by row. These cutoffs were chosen for testing. Across the 192 six-track targets the smaller prefix certified 62, and the mixed bank certified all 192. [Placement implementation](Build_Audits/audit_goldbach_cayley_shield_census.py)

| Target rail modulo 12 | 0 | 2 | 4 | 6 | 8 | 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Targets on the sampled track | 32 | 32 | 32 | 32 | 32 | 32 |
| Two proper owners through 19 suffice | 32 | 3 | 5 | 14 | 4 | 4 |
| With the GPF/cofactor placements | 32 | 32 | 32 | 32 | 32 | 32 |
| Largest least sufficient LPF prefix in that sample | 0 | 67 | 61 | 41 | 61 | 67 |

At 420 the 47 primitive rows split into 30 double-prime, 12 prime/composite, four composite/prime and one double-composite. The last is \(121+299=11^2+13\cdot23\) at \(r=89\) in Cayley sector two. On \(E=3{,}933{,}720\) the full count is 41,855 pairs from 447,551 primitive rows, 278,827 prime endpoints and 210,579 doubly composite rows. At the low fixed cutoffs the mixed bank placed 63,395 such rows, too few for this certificate. Two independent CRT runs with the cofactor bank disabled gave 168,576 credits at prime 509 and 169,129 at the next prime 521. The 553 new addresses change the signed lower bound from \(-148\) to \(405\). The independent LPF buckets confirm 521 is the first sufficient prefix for this particular rule. [All-pairs identity](../Goldbach/Research/PairedContinuation/CayleyShieldCensus.lean#L191) · [Exact promotion law](../Goldbach/Research/PairedContinuation/CayleyShieldPromotion.lean#L92)

**One and two physical wavelengths.** At each target chose the largest primorial \(W\le M=E/2\). A window of \(c\) waves includes \(0\le r<cW\). Clip the lower endpoint at 1 for the raw count and at 2 for a prime pair. The complete-wave calculation includes every prefix phase, adds the actual partial edge, restores prime seeds, and charges the next prime and the later owners separately. In 613 target comparisons per width, every raw count matched the Gate 1 product on its complete waves and direct primality matched the final count. At 420 one wave gives 48 raw phase rows, 47 legal proper-head rows and 30 pairs. At 840 each full wave still gives 48 raw rows. The centered wave has 23 pairs and the two waves together have 51. At 3,933,720 the centered 510,510-wide wave has 71,280 raw rows and 10,335 pairs. The two-wave window has 20,788 pairs. [Detailed window ledger](Build_Audits/Goldbach_Cayley_Shield_Wave_Windows_2026-11-21.csv)

The separate nearest-radius sweep tested **every one of the 510,510 evens from 4 through 1,021,022**. One wave missed exactly 44, 50, 56 and 292. Their first winning radii were 9, 6, 9 and 33, respectively. Two waves reached a pair on every tested target, including the 477,908 for which at least one legal lower endpoint was outside that window. The largest first winning radius across the sweep was 1,281 at \(E=742{,}856\). An independent Eratosthenes sieve searched descending lower primes at each midpoint and reproduced the two miss lists and all stage maxima with their target addresses. This run measures localization inside the established binary prefix. [Results by primorial stage](Build_Audits/Goldbach_Cayley_Shield_Adaptive_Range_2026-11-21.csv) · [Pointwise two-wave criterion](../Goldbach/Research/PairedContinuation/CayleyShieldWaveWindow.lean#L179)

On the historical range \(1\le k\le31{,}602\), a fixed 210-radius window missed 315 targets and a fixed 420-radius window missed three. The first misses were \(E=506{,}100\) and \(E=9{,}353{,}820\), with first winning radii 223 and 449. Independent integer trial division checked all smaller radii in both cases. At the second target the closest pair is 4,676,461 + 4,677,359. Both adaptive choices reached a pair at every tested multiplier. [Fixed versus fitting widths](Build_Audits/Goldbach_Cayley_Shield_420_Widths_2026-11-21.csv) · [Unbounded fixed-width obstruction](../Goldbach/Research/PairedContinuation/CayleyShieldWaveWindow.lean#L198)

Run from the ExactFlickerTheorem directory. Each command writes its CSV to standard output.

```bash
python3 -B Tracking/Build_Audits/audit_goldbach_cayley_shield_census.py
python3 -B Tracking/Build_Audits/audit_goldbach_cayley_shield_census.py --rows 420
python3 -B Tracking/Build_Audits/audit_goldbach_cayley_shield_census.py --wave-windows
python3 -B Tracking/Build_Audits/audit_goldbach_cayley_shield_census.py --window-range 1021022
python3 -B Tracking/Build_Audits/audit_goldbach_cayley_shield_census.py --track-420 31602
python3 -B Tracking/Build_Audits/audit_goldbach_cayley_shield_census.py --owner-limit 509 --cofactor-limit 0 3933720
python3 -B Tracking/Build_Audits/audit_goldbach_cayley_shield_census.py --owner-limit 521 --cofactor-limit 0 3933720
```
