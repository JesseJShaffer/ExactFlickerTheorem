# From gap VOIDs to Legendre square shells

**21 November 2026.** The v2.3 ordered VOID deposits transfer to a prescribed open square shell. The transfer gives an exact gap criterion, removes an entire band of semiprime owners on a selected rail, and certifies individual shells by screening only the smaller cofactor computation. Universal survival on every shell remains open. [Gap equivalence](../Goldbach/Research/PairedContinuation/LegendreGapPhase.lean#L18) · [Cofactor certificate](../Goldbach/Research/PairedContinuation/LegendreVoidRails.lean#L130)

## What the gap archive contributes

For a physical interval \(I\), let \(V_b(I)\) be its odd addresses \(n>1\) with no proper prime divisor through \(b\). Passing a prime \(q\) deposits exactly the addresses whose least prime factor is \(q\). A prime survives its own birth. In \(I_s=(s^2,(s+1)^2)\) the completed horizon is exactly \(s\). At \(s=1\) the full shell also contains the even seed 2. An address can disappear at the first new source and still have a deep prime power. At \(1331=11^3\), the 11-wave closes an address immediately after the 210 prefix. [v2.3 definitions, fixtures and implementation](../research/5UP_ShallowVoid_Sequence_v2_3_Package/5UP_ShallowVoid_Sequence_Findings_v2_3.md) · [Historical VOID definitions](../_a_NOTES/5UP_Voids_and_Shadows_Early_Source_Review_2026-11-05_v1.md#L299)

In the open gap \((1327,1361)\), six 210-prefix VOIDs all close. The last has owner \(31\) at \(1333=31\cdot43\). The enclosing shell \(I_{36}=(1296,1369)\) has **nine** primes. On its selected rail \(11\bmod12\), the cube cutoff 11 leaves \(1307,1319,1343,1367\). The sole later deposit is \(1343=17\cdot79\), from frame \(96=2(36+12)\). The three survivors are prime. For the much larger width-1854 fixture, cap 1000 leaves 141 unresolved 210-prefix addresses. The package's eight test families passed and all three exported histories matched both distributed copies byte for byte. [Packaged histories](../research/5UP_ShallowVoid_Sequence_v2_3_Package/5up_void_sequence_v2_3/void_sequence_summary.json) · [Full-shell replay](Build_Audits/Legendre_Void_Rails_2026-11-21.csv)

The earlier v2.1a same-rail controls report eight signed-score intervals containing zero. The v2.2 ranking uses three independent first widths. The useful fields for a proof are the physical strike bit, owner, quotient, sign and first closure. A ranking can prioritize a search. Its score supplies no lower bound on the surviving population. [Same-rail controls](../research/5UP_Primorial_Wave_Mod4_SameRail_Findings_v2_1a.md) · [Pseudo-offset ranking](../research/5UP_Primorial_Squariorial_PseudoOffset_v2_2_Package/5UP_Primorial_Squariorial_PseudoOffset_Ranking_v2_2_Findings.md)

## The exact gap criterion

For successive primes \(p<q\), put \(a=\lfloor\sqrt p\rfloor\) and \(d=p-a^2\). Legendre's conjecture is equivalent to **every such gap** satisfying

\[
q<(a+2)^2
\quad\Longleftrightarrow\quad
\lfloor\sqrt q\rfloor\le a+1
\quad\Longleftrightarrow\quad
(q-p)+d<4a+4.
\]

Legendre supplies a prime in the shell immediately after the shell containing \(p\). Conversely, for \(s\ge2\) take the last prime at or below \(s^2\). Its successor exceeds \(s^2\), and the phase bound places it below \((s+1)^2\). Lean also identifies the measured gap with the native Stage 2 pulse generator on an anchor-complete source list under the existing adjacency and Bertrand hypotheses. The phase \(d\) keeps the part of the shell already traversed. On the 94 v08 first-width rows, 84 gaps cross zero square boundaries and 10 cross one. All eight archived high-scale examples cross zero. These calculations use the reported endpoints. [Equivalence and native generator](../Goldbach/Research/PairedContinuation/LegendreGapPhase.lean) · [First-width archive](../research/5UP_Primorial_Wave_FirstIncidence_Research_v1_Package/v08_gate1_w210_all_gaps.csv)

## Earlier FTDM frames that can close a VOID

Let \(H<(z+1)^3\) be the inclusive upper clip inside \(I_s\), after removing prime divisors through \(z\ge3\). Every remaining composite has exactly two prime factors \(q\le s<r\) and a unique LPF owner \(q>z\). Write \(j=s-q\). Its physical coordinate is \(n=q(q+2j+2m)\), and the earlier FTDM frame is \(q+r=2(s+m)\), with

\[
j^2<2qm\le j^2+2s.
\]

The coordinate retains its quotient and both physical endpoints. An open square shell contains no pure square. Repeated powers and mixed species ruled out by the cube threshold were already accounted for in the earlier deposits. For the native raw-divisibility head use a prefix whose prime factors are at most \(z\), with shell addresses above all seed primes of that prefix. This identifies it with the proper-divisor VOID head there. The small prime births can also be retained explicitly. [Native owner and quotient theorem](../LegendreClosure/LegendreSingleSquareShellCapstone.lean#L218) · [Earlier-frame placement](../Goldbach/Research/PairedContinuation/LegendreShellReturns.lean#L159)

For odd factors coprime to 3, the half-sum determines the product rail.

| \((q+r)/2\bmod6\) | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| \(qr\bmod12\) | 11 | 1 | 7 | 5 | 7 | 1 |

Select rail 11 when \(s\bmod6<3\), and rail 5 otherwise. Put \(m_0=6-(s\bmod3)\). Exactly one residue of possible frames reaches that rail, \(m=m_0+6k\) for \(k\ge0\). In particular \(m_0\in\{4,5,6\}\). Such an owner must satisfy

\[
2q\,m_0\le(s-q)^2+2s,\qquad
(s-q+m_0)^2\ge 2s(m_0-1)+m_0^2.
\]

Thus even a genuine earlier prime pair cannot strike this rail when its smaller factor exceeds the cutoff. For \(6q\ge s\), two admissible offsets are at least six apart and the half-open product interval has length \(2s\). Each such owner has **at most one** physical strike. The code proves the first cutoff; the second is its completed-square form for \(q\le s\). [Rail rule, cutoff and uniqueness](../Goldbach/Research/PairedContinuation/LegendreVoidRails.lean#L20)

For each remaining \(q\), count the admitted offsets whose cofactor \(r=2(s+m)-q\) has no proper divisor through an independently chosen \(v\). The count uses only smaller coordinates. It upper-bounds that owner's actual deposits even before checking \(r\) for primality. If their sum \(U_v\) is strictly below the cube-rough rail count \(R\), at least \(R-U_v\) addresses survive. Lean proves both existence and the lower bound on the number of primes. The unfiltered owner fibers count every late composite exactly. [Finite cofactor bound](../Goldbach/Research/PairedContinuation/LegendreVoidRails.lean#L123) · [Exact subset cardinality](../LegendreClosure/LegendreSingleSquareShellCapstone.lean#L301)

## What continues on a primorial shell-index step

For an even primorial \(W\ge6\), advancing from index \(s\) to \(s+W\) translates the first \(s\) odd addresses by \(W(2s+W)\). This is divisible by \(W\) and 12. The next \(W\) odd addresses exhaust the odd residues modulo \(2W\). If \(s^2\) is at least the largest wheel prime, a prefix VOID is exactly a unit modulo \(W\). The extra addresses therefore add \(2\varphi(W)\) VOIDs. Since \(12\mid2W\), reduction of units modulo \(2W\) onto units modulo 12 has equal fibers. The gain is \(\varphi(W)/2\) on each of \(1,5,7,11\bmod12\). This paragraph is an elementary counting argument with a physical replay on 509 starting indices per wheel. [Transport audit](Build_Audits/audit_legendre_void_rails.py)

For \(W=210\), the selected rail gains exactly 24 baseline VOIDs. If \(C_s\) denotes its late deposits after that prefix and \(P_s\) its true primes, then \(P_{s+210}-P_s=24-(C_{s+210}-C_s)\). In the contiguous replay there are 688 steps with a decrease in \(P_s\), starting with \(211\to421\) where \(14\to13\). At \(3315\to3525\) the extra deposit count is 48 and \(115\to91\). A continuation argument can spend previously proven surplus. A pointwise upper bound of 24 on the extra deposits is false. [Per-shell counts](Build_Audits/Legendre_Void_Rails_2026-11-21.csv)

## Tests of the cofactor cutoff

The address-level replay compared the project's \(P_{n+1}\) source, physical first-strike rays and earlier-frame products against an independent least-factor sieve for every \(1\le s\le4096\). On the selected rails, 448,331 cube-rough addresses split into 178,131 late composites and 270,200 primes. The geometric cutoff eliminated 61,939 of 1,095,306 eligible shell/owner incidences before reading cofactor primality. The chosen rail is empty of primes at exactly \(s=1,2,3,14\) in this run. At \(s=14\) its two addresses are \(203=7\cdot29\) and \(215=5\cdot43\); \(197,199,211,223\) survive on other rails. The native Lean prefix already covers \(1\le s\le32\). [Contiguous data](Build_Audits/Legendre_Void_Rails_2026-11-21.csv) · [Native prefix](../LegendreClosure/LegendreSingleSquareShellCapstone.lean#L449)

With \(v=13\) the strict cofactor bound passed at every \(15\le s\le4096\). With \(v=11\) it missed at \(s=266,3427\) in that interval. A separate segmented replay tested six specified indices through one million. It sieves the physical rail by exact divisor phases through \(s\) and independently trial-divides the first retained prime. Positive differences below certify local lower bounds.

| Shell index \(s\) | Rough \(R\) | Cofactor screen | Upper bound \(U_v\) | \(R-U_v\) | Actual selected primes |
|---:|---:|---:|---:|---:|---:|
| 50,000 | 1,928 | 13 | 1,927 | 1 | 1,134 |
| 100,000 | 3,645 | 13 | 3,849 | −204 | 2,169 |
| 100,000 | 3,645 | 17 | 3,630 | 15 | 2,169 |
| 1,000,000 | 30,636 | 31 | 30,895 | −259 | 18,150 |
| 1,000,000 | 30,636 | 47 | 28,026 | 2,610 | 18,150 |

At index one million the first selected prime is \(1{,}000{,}000{,}000{,}061\). In these runs the growing cutoff is solely for testing the cofactor. The original physical endpoint still uses the full square-root criterion for a final prime label. [Distant-shell counts](Build_Audits/Legendre_Void_Distant_Shells_2026-11-21.csv) · [Reproduction and Lean audit](Build_Audits/Legendre_Void_and_Goldbach_Fold_Replay_2026-11-21.txt)

## Why the cofactor cutoff must grow for this raw count

There is a pointwise obstruction to extending the fixed-13 observation by induction. **For every fixed \(v\), the raw upper bound \(U_v(s)\) eventually exceeds the entire selected cube-rough population \(R(s)\) at every sufficiently large \(s\).** This is a paper deduction for the full-shell count defined above, with \(H=(s+1)^2-1\), \(z=\lfloor H^{1/3}\rfloor\). It concerns the sum before requiring the cofactors to be prime or their endpoints to belong to the physical rough set.

1. Put \(D=\prod_{5\le p\le v}p\) over primes. For a source \(2s^{2/3}<q\le s^{3/4}\) the offset interval has length \(s/q\). For large \(s\) these prime sources exceed \(z\) and satisfy the rail cutoff. Every block of \(6D\) consecutive offsets contains \(D\) with \(m\equiv m_0\bmod6\). Their cofactors are already coprime to 6 and step by 12, a unit modulo \(D\). Exactly \(\varphi(D)\) of them pass the \(v\)-screen. All these cofactors exceed \(v\). The row therefore contributes at least \(\varphi(D)\lfloor s/(6Dq)\rfloor\).
2. Uniformly on that source range \(s/q\ge s^{1/4}\). For sufficiently large \(s\) the preceding floor is at least \(s/(12Dq)\). The sum of \(1/q\) over these primes tends to \(\log(9/8)>0\). Consequently \(U_v(s)\ge c_v s\) with \(c_v>0\) for all sufficiently large \(s\). [Rosser and Schoenfeld, Theorem 5](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf)
3. For any fixed \(t\), eventually \(z\ge t\). The selected physical rail steps by 12 and has \(s/6+O(1)\) addresses. Counting full periods of the primes \(5\le p\le t\) gives \(R(s)\le (s/6)\prod_{5\le p\le t}(1-1/p)+O_t(1)\). Taking first the limit superior in \(s\), then \(t\to\infty\), gives \(R(s)=o(s)\). Together these bounds give \(U_v(s)>R(s)\) eventually. [Rosser and Schoenfeld, Theorem 7](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf)

The adaptive receiver permits a separate cutoff \(v_q\) for each LPF. A complete choice is \(v_q=\lfloor\sqrt{\lfloor H/q\rfloor}\rfloor\), since a composite cofactor \(r\le H/q\) has a proper prime divisor at most \(v_q\). At this level a surviving cofactor is prime. On the whole selected rough rail with the prefix factors at or below \(z\), the surviving offsets therefore enumerate the exact later deposits. Smaller levels can terminate early as soon as the certified surplus is positive. The pointwise population needed from at least one rail remains the goal. [Owner-dependent population bound and quotient cutoff](../Goldbach/Research/PairedContinuation/LegendreVoidRails.lean#L160)

## Consequences for proof work

Counting actual difference-of-squares addresses gives a second exclusion bound. On each active rail the depth now grows linearly with the shell index for period 420. The projection of the remaining GPF columns onto the two sides of the physical midpoint also measures exactly how many radius losses overlap. [Factor-frame bounds and the folded FTDM count](Legendre_Shell_Factor_Geometry_2026-11-21.md)

### Bisection on the FTDM clock

Use one integer address as the basic tick. A fixed residue modulo \(d>0\) has frequency \(1/d\) per tick. If a block of \(W\) ticks is chosen as one time unit, that channel completes \(W/d\) cycles per unit. For \(d\mid W\), each of the adjacent half-open blocks \([a,a+W)\) and \([a+W,a+2W)\) contains exactly \(W/d\) hits of that residue, with corresponding hits at the same offset. For an arbitrary \(d\), advancing one block advances the endpoint residue by \(W\bmod d\). It returns after \(d/\gcd(W,d)\) blocks. On a clipped block, the initial phase enters the exact floor count. A Goldbach reflection about \(M\) sends residue \(u\) to \(2M-u\bmod d\). [Full-block cardinalities](../Goldbach/Research/PairedContinuation/LegendrePrimorialFrameShield.lean#L217) · [FTDM clock and exact clipped count](../FlickerWaveform/PrimeFlicker_Definitions.lean#L328)

At \(W=7\#=210\), the 7-channel strikes 30 times per half and the incoming 11-channel advances one phase per half. The two halves exchange \(1\leftrightarrow7\) and \(5\leftrightarrow11\bmod12\). Use 420 as the period when a phase record includes its mod-12 label. The \(7^2\) channel advances 14 modulo 49 per 210 and returns after seven blocks. A factorial baseline works by the same divisibility test. For example \(6!=720\) synchronizes 16 and 9. In general the least common multiple of the chosen moduli gives the shortest common reset for their full residue records. [Prime and prime-power bisection replay](Build_Audits/audit_legendre_primorial_frame_shield.py)

An exact species depth uses two such clocks. The FTDM selector for \(v_p(n)=e\) is the depth-\(e\) pulse minus the depth-\(e+1\) pulse. When \(p^{e+1}\mid W\), each block has exactly \(W/p^e-W/p^{e+1}\) addresses of that depth, for positive integer addresses. Keeping the incoming prime-power phase permits the exact clipped count when the common reset is longer than the chosen block. [FTDM exact-valuation selector](../FlickerWaveform/PrimeFlicker_Definitions.lean#L40)

### A lower bound for four rails on the same physical wave

Fix the shell \(s^2<n<(s+1)^2\) and an earlier factor frame with half-sum \(t=s+m\). Its factorization gives \(n=(t-u)(t+u)\). At an odd prefix prime \(p\ge5\), a head phase \(a\ne0\) can belong to this frame only if \(t^2-a\) is a square modulo \(p\). As \(a\) ranges over the nonzero phases, this expression ranges over every field element except \(t^2\). Removing this single square leaves exactly \((p-1)/2\) square values, for every \(t\), including \(p\mid t\). For a set \(P\) of \(k\ge2\) such primes, each frame therefore passes exactly \(2^{-k}\) of the unit phases on a fixed rail over \(L=12\prod_{p\in P}p\) physical addresses. The phase test is necessary for an actual product. A phase that fails it at any included prime rules out that frame at every occurrence of that address modulo \(L\). [Local square count and physical CRT cardinality](../Goldbach/Research/PairedContinuation/LegendrePrimorialFrameShield.lean#L25)

Put \(B=6\cdot2^{k-2}\). In each six consecutive half-sums, two frames can reach each of rails 1 and 7, and one can reach each of rails 5 and 11. Summing the individual frame capacities over \(1\le m\le B\) leaves at least **one half** of the unit phases on each of 1 and 7 and **three quarters** on each of 5 and 11 clear of all these earlier frames. The four rails have equal head size, so the combined lower bound is **five eighths**. It applies to every complete \(L\)-slot block for the same \(s\), starting anywhere. The open square shell has \(2s\) integer addresses and supplies \(\lfloor2s/L\rfloor\) disjoint complete blocks. For a consecutive prime prefix ending at \(p\), \(L=2p\#\). At \(s=1\), the seed 2 is counted separately. [Four-rail theorem and eligible frames](../Goldbach/Research/PairedContinuation/LegendrePrimorialFrameShield.lean#L278) · [Square-shell width](../LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean#L24)

On the protected cube-rough subset, a composite has an exact smaller prime owner \(q\le s\) and larger prime cofactor \(r\). The guard for this step is \(n<(z+1)^3\) together with clearance of all prime factors through \(z\ge3\). Its FTDM frame must satisfy

\[
m>B,\qquad r=q+2(s-q)+2m,\qquad 2q(B+1)\le(s-q)^2+2s.
\]

In particular \(q\le s+B+1-\sqrt{2sB+(B+1)^2}\) and \(r-q\ge2\sqrt{2sB+(B+1)^2}\). The last inequality follows from \(r-q=2(s-q+m)\), \(m\ge B+1\), and the preceding bound on \(q\). Lean proves that the physical protected cube-rough population equals its prime population plus the sum of the remaining owner counts. Pointwise prime existence requires that those later owners leave a protected cube-rough address free. For a prescribed Goldbach even, the same count on the reflections of known prime summands returns an FTDM prime pair. [Owner cutoff](../Goldbach/Research/PairedContinuation/LegendrePrimorialFrameShield.lean#L344) · [Exact partition](../Goldbach/Research/PairedContinuation/LegendrePrimorialFrameShield.lean#L388) · [Goldbach receiver](../Goldbach/Research/PairedContinuation/LegendrePrimorialFrameShield.lean#L425)

At \(s=210\) the full shell has 96 head units. The theorem protects at least 60 from the first six frames and the physical masks protect 61. Of these, 35 survive the cube-root screen, 14 have later semiprime owners, and 21 are prime. At \(s=510{,}510\) the period is 1,021,020 and the first 48 frames are excluded on 123,231 protected addresses. Of those, 43,901 are cube-rough, 17,963 have later owners and 25,938 are prime. [Four-rail physical ledger](Build_Audits/Legendre_Primorial_Frame_Shield_2026-11-21.csv) · [Replay receipt](Build_Audits/Legendre_Primorial_Frame_Shield_Replay_2026-11-21.txt)

### What the protected phases imply for almost all shells

Theorem 1.3 of Koukoulopoulos also gives actual primes on these particular protected phase sets for almost all shells. On paper, fix \(D,A>0\) and one consecutive prefix for each dyadic scale \(S\), with \(L=2p\#\le(\log S)^D\) and \(p\ge7\). Put \(x=5S^2\), \(h=\lfloor S/2\rfloor\), and \(Q=L\). The theorem's size condition holds for sufficiently large \(S\) with any fixed \(0<\epsilon<1/2-1/15\). Applied with logarithmic exponent \(A+D+1\), it bounds the number of exceptional starts for this specific modulus by \(O_{A,D}(S^2/(\log S)^A)\). Each shell with \(S\le s\le2S\) supplies \(h\) distinct starts from \(s^2\) through \(s^2+h-1\), with all the corresponding prime windows inside the open shell. These sets of starts are disjoint across shells. All but \(O_{A,D}(S/(\log S)^A)\) shells thus have a start good for every reduced phase simultaneously. [Koukoulopoulos, Theorem 1.3](https://arxiv.org/pdf/1405.6592#page=3)

At such a start, each reduced phase supplies \(\gg S/(\varphi(L)\log S)\) primes. Each rail has \(\varphi(L)/4\) head phases and at least half of them protected. Summing gives \(\gg S/\log S\) primes **on the protected phases of each of the four rails**. Choosing the largest prefix within the polylogarithmic period bound lets \(B\) tend to infinity. The analytic argument allows exceptional square shells. It is a paper consequence of the cited theorem and the four-rail bound. [Four-rail population theorem](../Goldbach/Research/PairedContinuation/LegendrePrimorialFrameShield.lean#L313)

### Earlier single-rail results

Use the full square shell as the carrier and keep all four active prime rails and the low seeds. Among rails 5 and 11, the selected one has the larger first possible offset. The next pointwise target is a bound on the surviving cofactor rows across the rails, or a direct excluded-owner coordinate when the selected rail runs empty. The data rule out relying on a fixed cofactor cutoff of 13 or monotone prime population along the 210 step. A transfer back to a prescribed Goldbach even uses the corresponding reflected prime-complement subset of that shell. [Stage 11 subset receiver](../LegendreClosure/LegendreSingleSquareShellCapstone.lean#L385)

As an external benchmark, Koukoulopoulos's Theorem 1.3 implies that all but \(O_A(S/\log^A S)\) shells with \(S\le s\le2S\) have \(\gg S/\log S\) primes **on each active rail**. To see the specialization, fix modulus 12, \(x=5S^2\), \(h=\lfloor S/2\rfloor\). The first \(h\) integer starts above \(s^2\) give intervals contained in the shell. A failing shell consumes \(h\) distinct exceptional starts, and these sets of starts are disjoint across shells. The paper bounds their total by \(O_A(S^2/\log^A S)\). This is a density statement with an exceptional set. Sorenson and Webster separately verified both halves of every shell through index \(7.05\cdot10^{13}\). Campbell's all-shell theorem supplies an integer with at most three prime factors counted with multiplicity. It leaves the species and physical address of the witness unspecified. These published results are external to the Lean audit. [Koukoulopoulos, Theorem 1.3](https://arxiv.org/pdf/1405.6592#page=3) · [Sorenson and Webster](https://link.springer.com/article/10.1007/s40993-024-00589-4) · [Campbell](https://arxiv.org/abs/2603.10356)
