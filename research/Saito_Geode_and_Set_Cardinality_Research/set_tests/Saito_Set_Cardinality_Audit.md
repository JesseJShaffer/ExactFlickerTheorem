# Saito · Set-cardinality audit of the GAP-L1, GAP-R2 and V13 tests

**5UP research handoff · 5 December 2026**

Several apparent limits in the v2 implementation came from the code. A shared prime list could wrongly count a square as prime outside its original wave. A fixed search allowance could omit all three requested Goldbach rows. A C++ period field put the next primorial outside the supported integer range. The original frozen cases still replay. Replacing the affected scans with set-cardinality computations also improved the zero-prime-number-theorem block certificates to **1.005 direct prime mass** and **1.010 full native species surplus** at \(53\#\).

## Audit of the source limits

| Original location | How the limit entered | Replacement and regression |
|---|---|---|
| `shell/cube_windows.py` imported `PS` from `shell/common_phase.py` | A generally named counting function used the prime basis of the fixture \(N=10{,}000,\ j=31,\ldots,60\), with square-root cutoff 1,796 | On \([1801^2,1801^2]\) v2 returned **one prime**. The replacement computes the basis from the endpoint, returns **zero**, and detects an undersized supplied horizon. |
| Three Goldbach drivers used \(\lfloor\sqrt{\max M}\rfloor+200\) and a three-element list slice | A short slice could silently return fewer than three upper prime owners | At \(M=433{,}944{,}017{,}930{,}330\) the old allowance includes zero owners. The first three are \(20{,}831{,}533,\ 20{,}831{,}557,\ 20{,}831{,}593\). Generate successive primes until the requested count is obtained. The large example tests acquisition only. |
| `shell/benchmark.py` computed \(\varphi(g)\) from a global list through 257 | A later group containing 263 lost its factor \(263-1\) | Carry each group’s prime product and totient together. At \(N=(263\#)^{500}\) the true group totient is **262 times** the old value. The new full-period signed mass is exactly zero. |
| The reset helper floor-divided every jump on a scale of 20 | A general rational jump need not be a multiple of \(1/20\) | Keep exact rational jumps. In an explicit three-group stress test the required value \(-1/3\) became \(-7/20\) under the old rule. This is a generic-input example; the published frozen banks retain their values. |
| `shell/quotient_scan.cpp` asserted \(1000\le N\le250000\) and \(T\ge2N\) | The diagnostic built a register of length \(2N\) and visited physical marks. The asserted range described the executable. | Quotient-rank differences reconstruct the entire shell, with signed log and geometric enclosures. The new run reaches \(N=10^6\). Eligibility of a unique late GPF in the theoretical reduction still has its own cutoff hypothesis. |
| `blocks/replay/extrema.cpp` read \(W\) into a signed C++ `int` and visited every address | \(29\#=6{,}469{,}693{,}230\) is already outside that input type | Bound the crest on conditional CRT fibers. The \(53\#\) run uses 7,369,200 residue cells for a period exceeding \(2^{64}\). |
| `erh/character_checks.py` made an LPF array through \(D^8\) for its rough census and a segmented prime-address list for its dyadic character test | Memory or runtime depended on physical addresses | Count signed prime sets by quotient endpoints, then count ordered factor fibers. The \(D=11\) census reaches \(214{,}358{,}881\) with a prime basis through 14,641. |
| 47, 97, \(19\#\), \(23\#\), and 53,760 appeared as constants | Some specify a head, a signed bank or a proof resolution. Changing them changes the experiment. | Wave head and stage, bank prime head and tested block ratios can be supplied explicitly. The table below uses the specified 53,760-slot grid. A different grid or bank needs its own certificate. |

The audited v2 prime generators were local sieves or trial division. No external prime catalog supplied a global terminal prime. The optional SciPy fit proposed multipliers; the arithmetic sign checks used rational or integer bounds. The new default tests require Python’s standard library and a C++17 compiler. The main full-shell counter also has an arbitrary-integer Python backend.

## 1. How the full-shell rank test works

For a physical endpoint \(x\), form the distinct floor quotients \(v=\lfloor x/j\rfloor\) and the integers through \(\lfloor\sqrt{x}\rfloor\). There are at most \(2\lfloor\sqrt x\rfloor\) distinct positive quotient values. Start with the set \(\{2,\ldots,v\}\). At a prime \(p\), remove precisely the composites whose least prime owner is \(p\), retaining the prime seed \(p\). Multiplication by \(p\) is a bijection from the previously surviving cofactors \(k\ge p\) through \(v/p\) onto this debit. With the current counts \(C\) and \(v\ge p^2\), the update is
\[
 C_{\rm new}(v)=C(v)-\bigl(C(\lfloor v/p\rfloor)-C(p-1)\bigr).
\]
Below the square onset there is no debit. Descending updates preserve the previous stage for every right-hand operand. After the last necessary owner, \(C(v)=\pi(v)\). No candidate prime in the target shell is supplied to this calculation.

For \(X<Y\) one pronic half and \(T=\lfloor N^\beta\rfloor\), the count in cofactor \(j\) is
\[
 \big[\pi(\lfloor Y/j\rfloor)-\pi(\max(T,\lfloor X/j\rfloor))\big]_+.
\]
The separate lower and upper counts for every cofactor were checked against fresh v2 physical-mark output at all six archived indices. All six per-shell digests match. Weighted low and high logs at the actual integer window endpoints enclose the prime sum. Outward fixed-point bounds also enclose the continuous geometric term \(\sum a_j|J_j|\), including its fractional cutoff. A count alone need not reconstruct the exact weighted log.

At **\(N=1{,}000{,}000,\ \beta=9/8\)** the new calculation returned 1,119,960 late physical marks across 142,949 occupied cofactor windows. The following are directed enclosures for \(D(N)/N\).

| Bank | Lower | Upper |
|---|---:|---:|
| Canonical 30 | −0.001094 | −0.001093 |
| Minimum-jump 30 | −0.002843 | −0.002842 |
| Sharp one-group 30 | −0.019000 | −0.018999 |
| Frozen two-group 210 | 0.003074 | 0.003075 |

The admissible growing conductor \(W\le N^{1/500}\) has empty prime head at this \(N\). The four rows are frozen-bank results. Separately, the schedule builder compares \(W^{500}\le N<(Wp_{\rm next})^{500}\) in exact integers. Both sides of the \(263\#\) transition were tested. The source schedule is specified for \(k\ge2\); the implementation explicitly represents the empty head and uses the centered one-group reset for the one-prime boundary case.

For the named 30-window wave, the finer verifier uses clipped arithmetic progressions, exact head complements, owner intersections and threshold sets for \(\lfloor256\log_2 q\rfloor\). It reproduces every original signed field for five banks on the full wave and both pronic halves. An independent extension at \(N=250{,}001\) uses primes above the previous basis. Another test folds \(10^{100}\) complete wheel periods with one complete-period mass and a bounded remainder. See `shell/SHELL_SET_TESTS.md`.

## 2. How a block with more than \(2^{64}\) addresses was verified

Factor the period as \(W=HT\) with \(H=30\), and condition on \(j\bmod H\). Every support divisor has a unique form \(ab\) with \(a\mid H\), \(b\mid T\). For fixed \(b\), \(j\bmod H\) and \((j\bmod b)\bmod H\), the corresponding signed height contribution is affine in \(j\bmod b\). Its extrema occur at the two accessible endpoints of that residue class. Summing the component lower and upper bounds covers every physical address. Some combinations of component extrema are incompatible, so the resulting enclosure can be wider than a complete physical scan. It takes at most \(H^2\tau(T)\) residue cells.

The exact coefficients were obtained by contracting the Schur Gram sum over the squarefree divisors above \(\mathrm{lcm}(d,e)\). At \(53\#\) this generated 65,536 signed weights. An independent Boolean divisor transform checked the first-order condition on all 65,500 unpinned directions. The price checker then used the broader CRT bounds, starting again from the elementary \([1,6/5]\) prefix bounds. The included receiver retains the directed Exact Species debit \(R_N+2F_N+Q_N\).

| Bank | Conditional CRT cells | Direct prime ratio | Full net ratio |
|---|---:|---:|---:|
| \(23\#\) | 54,030 | 1.009 | 1.017 |
| \(29\#\) | 111,600 | 1.008 | 1.016 |
| \(31\#\) | 226,800 | 1.007 | 1.014 |
| \(37\#\) | 457,200 | 1.006 | 1.013 |
| \(53\#\) | 7,369,200 | **1.005** | **1.010** |

For \(x=X^2\), the direct objective is \((\psi(c^2 x)-\psi(x))/(A_{30}x)\). The full net objective is the block sum of \(P_N-R_N-2F_N-Q_N\) times \(\log(x)/(A_{30}x)\). At \(53\#=32{,}589{,}158{,}477{,}190{,}044{,}730\), the direct lower margin is **12,269,647 ticks at 1.005**. At 1.010, prime lower and upper ticks are 111,090,099 and 325,254,211; the directed native debit leaves **11,318,369 net ticks**. A tick is \(10^{-10}\) in its corresponding normalization. These are fixed-bank statements about every sufficiently large block. The earlier independent-envelope obstruction concerned five specific banks, through \(23\#\). The new banks add constraints outside that result. See `blocks/BLOCK_SETS.md` and the bundled receiver proof.

## 3. V13 Goldbach and character fibers

For each upper prime row, the new V13 evaluator works on clipped congruence sets on the cofactor and complementary axes. A least owner is charged only at its proper square onset. CRT intersection compatibility is tested before inversion, including noncoprime cases, and the prime seed is removed on the lower rail. The upper cofactor and lower reflected endpoint each keep their own cube-root head. All twelve rows reproduce the original four counts, each individual residual-owner debit, and the retained, released, entered and boundary counts under frame transport. The combined quota is again
\[
 6687+831-2482-276=4760.
\]
On an independently checked new row \(M=1{,}000{,}000{,}007,\ \ell=31{,}627\), the result is \(1848+195-690-68=\mathbf{1285}\). The \(+200\) counterexample tested upper-owner acquisition separately. A fixed-clock CRT test evaluates \(10^{35}\) complete periods and 47 residual slots as exactly \(99\cdot10^{35}+5\). Ordered hashes of individual physical addresses and the historical width-12 and width-30 moment receipts remain separate reference tests. The new scalar computation determines cardinality, per-owner debits and transport. See `goldbach/Goldbach_sets.md`.

For GAP-R2, count four multiplicative classes on the units modulo \(\mathrm{lcm}(12,D)\): the quadratic-character sign and the two reversal-even mod-12 classes. Multiplication by \(p\) permutes them, so the same least-owner recursion applies componentwise. With \(Y=D^2,\ Z=D^8\), the strict roughness condition gives at most three factors. For rank two sum over the least factor \(p\); count \(q>p\) from signed prime ranks at \(p\) and \(Z/p\), with a separate diagonal \(q=p\). For rank three only the first two ordered factors are enumerated; the last prime is counted by the rank difference at \(q\) and \(Z/(pq)\). This preserves SQ-A and all repeated-factor cases.

The complete split-species counts and all four Q3 counts match the old full-address census for \(D=4,7\). At \(D=11\) the strict square subwindow has 1,685 rough addresses, 841 split primes, and zero Q3 addresses. On the four earlier dyadic tests, every prime-channel count agrees exactly. Sixteen reciprocal-weight strata give certified relative contraction lower bounds of 0.954602823, 0.971614204, 0.976074915 and 0.976313163 for \(D=163,907,2683,5923\), respectively. These bounds have less precision than the address-by-address reciprocal sums. The new computation encloses each old harmonic measurement. The historical formal-log-coefficient and full rough PrimeEX harmonic diagnostics remain separate tests. The present run establishes no uniform split mass in \(D\).

## Replay and remaining limits

From the extracted ZIP run `python3 verify.py`. It checks every manifest entry, reruns the count fixtures, compares the named wave fields, reconstructs the prefix bounds from the elementary start and recomputes the block price receipts through \(53\#\). Use `python3 verify.py --counts-only` for the shell, reset, Goldbach and character portion. The ordinary full replay requires Python 3 and C++17. Examples for new inputs follow.

~~~sh
python3 fullshell/full_shell.py 1000000 --bank canonical_30
python3 shell/set_wave.py --N 250001 --j 10000 10001
python3 goldbach/quotas.py --midpoint 1000000007 --owners 1
python3 character/character_sets.py rough 11
python3 blocks/large_periods.py --prime-head 41 --ratios 1006,1013 --replay blocks/receiver --prefix blocks/block_set_receipt.json --output head41.json
~~~

Physical cardinality, period length and prime-source coverage have different roles. A complete residue period can have an exact mass at arbitrarily large multiplicity. A partial interval still needs its original phase. The whole-shell rank engine uses \(O(N)\) auxiliary entries for endpoints of size \(N^2\); the C++ backend tests representability and a Python arbitrary-integer backend is available. Goldbach clipping may require many sparse intersections. The block engine stores \(\tau(W)\) coefficients and prices finitely many quotient cells. There is no mathematical implication from these resource costs to the sign of a future shell.

The remaining single-shell target is a uniform saving in the signed combination of the physical quotient-window counts. The remaining Goldbach target is strict donor surplus on every required row. This package provides exact arithmetic certificates and mathematical derivations; the research changes have not been compiled as Lean theorems.
