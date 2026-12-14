# V13 obstruction and consecutive-frame intersection by cardinality

The previous bilateral evaluator used head-filter integers with one bit per physical cofactor address. Its cube-root identities were mathematical, but its representation had memory proportional to the interval width. The old row sampler also sieved only to \(\lfloor\sqrt{\max M}\rfloor+200\) and took a three-element slice. If fewer than three upper primes were available, that slice silently shortened the audit.

There is an exact counterexample to the sampling assumption. At \(M=433{,}944{,}017{,}930{,}330\), \(\lfloor\sqrt{M-1}\rfloor=20{,}831{,}323\). The next three primes are 20,831,533, 20,831,557 and 20,831,593. Using that midpoint as the maximum, the old slice would supply **zero of three rows**. This fixture tests prime acquisition exclusively. No quota on that enormous row is asserted.

In the replacement, the prime row sampler advances until it has the requested number of primes, using complete exact trial division for each candidate. Given an eligible row, the actual axes determine the small prime basis through \(\max(3,\lfloor\sqrt{M-1}\rfloor,\lfloor\sqrt U\rfloor)\). That finite basis is generated in segments. The segment length only controls memory allocation. Neither a primorial nor a highest eligible prime is supplied as a fitted cutoff.

## Counting clipped sets

Let \(A=\{a+d j:0\le j<L\}\) and let \(F_p\subseteq\mathbb Z/p\mathbb Z\) be forbidden residues at distinct prime clocks. Allowed addresses are
\[
 C(A;F)=A\setminus\bigcup_p\{k:k\bmod p\in F_p\}.
\]
When \(p\mid d\), \(a\bmod p\in F_p\) makes the count zero, and otherwise that clock is redundant. For each remaining \(p\), substitution into the progression gives \(|F_p|\) distinct forbidden residues on its \(j\)-axis. With \(P\) the product of those primes and \(v=\prod_{p\mid P}(p-|F_p|)\), CRT gives exactly \(v\) survivors per complete period. The first \(\lfloor L/P\rfloor\) periods therefore cost a single multiplication. The remainder starts at the original phase transported by exactly \(\lfloor L/P\rfloor P\) steps.

For the remainder, the program expands only allowed small wheel residues through 7. Their period is at most 210 for any input. Prefix ranks on that wheel give the count on a clipped progression without visiting its addresses. Each additional forbidden residue is intersected with the progression using the common-modulus compatibility test and a modular inverse on the reduced index. Write \(C_i(A)\) for the wheel-cleared cardinality after applying the first \(i\) residual heads. The disjoint earliest-head decomposition gives
\[
 C_m(A)=C_0(A)-\sum_{i=1}^m\sum_{f\in F_{p_i}}
        C_{i-1}(A\cap\{k:k\equiv f\bmod p_i\}).
\]
An empty intersection terminates immediately. If exactly one wheel-cleared element exists, it is selected directly by its residue-class prefix rank and tested against the remaining heads. Increasing the fixed wheel cutoff changes engineering cost only; every remaining required prime still enters the intersection formula. The disjoint first failing *test* in this recurrence is a counting device and does not redefine the native LPF of a reflected endpoint.

The evaluator retains the two physical cube-root heads. For \(E=2M\), prime \(\ell>\sqrt{M-1}\), \(A_0=\max(\ell,\lfloor M/\ell\rfloor+1)\), \(U=\lfloor(E-3)/\ell\rfloor\), set \(x=E-\ell k\). On the \((x,6)=1\) carrier, a head-clear composite \(x\le M-1\) is a P-2 or SQ-A. Its proper residual strike \(p\mid x,\ p^2\le x\) identifies its smaller factor exactly once. The upper cofactor uses the analogous partition. Restoring the prime seeds \(x=p\) ensures that a prime is never charged as its own proper composite. For a residual cofactor \(k=rs\), the owner is fixed by \(r^2\le k\), and the reflected clock is on \(E-\ell r s\). Each count retains its independent reciprocal and square clip. Coincident tail and cofactor primes are handled by the compatibility test, including \(p=r\mid E\).

## Consecutive-frame intersection

Use the shared reciprocal interval and prime cofactor carrier and let \(x_i=2(M+i)-\ell k\) for \(i=0,1\), with both endpoints clearing 2 and 3. On the range \(x_i>h_i=\lfloor\sqrt{M+i-1}\rfloor\), primality of \(x_i\) is equivalent to absence of all divisors \(p\le h_i\). If \(R_T\) denotes the cardinality imposing these primality screens on just the endpoints in \(T\), then
\[
 \left|\{k:x_0,x_1\text{ both composite}\}\right|
   = R_\varnothing-R_{\{0\}}-R_{\{1\}}+R_{\{0,1\}} .
\]
All four quantities use the same physical \(k\). A small-prime seed at the far end of the common interval is checked separately. This tail contains at most one address because \(\ell>h_i\). The reflected endpoints are odd and differ by two, so a retained address changes lower owner. If \(M\equiv1\bmod3\) and \(\ell,k>3\), simultaneous clearance is impossible, and the two-frame intersection evaluates to zero before any composite-owner search. The two single-frame counts still determine released and entered addresses in that phase.

## Reproduction and limits

All twelve historical rows agree in their four counts, each separate large-cofactor-owner debit, the lower prime-seed removal, and each retained, released, entered and boundary count. The sum is \(6{,}687+831-2{,}482-276=4{,}760\). On \(M=2{,}097{,}153,\ \ell=1451\), the result is 60 retained, 92 released and 15 entered. The new arithmetic also matched 477 small row and 472 small turnover calculations using an independent literal enumeration.

A new full row at \(M=1{,}000{,}000{,}007,\ \ell=31{,}627\) gives \(1{,}848+195-690-68=1{,}285\) on \(31{,}627\le k\le63{,}237\). Independent trial-primality enumeration matched that total. A separate fixed-head progression fixture folds \(10^{35}\) whole periods of length 858, with 99 survivors per period and 5 survivors in the 47-position tail. This proves feasibility for arbitrary repetitions of a fixed set of residue constraints. As \(M\) grows, the square-root owner basis, the reflected tail prime list and the complexity of the leftover residue intersections can also grow. The method supplies exact projected occupancy. A uniform donor surplus requires another argument.

The old width-4 moment diagnostic has a mathematical shortcut. At most two integers in any four consecutive addresses clear 2 and 3. With the V13 cube-head and tail events on prime cofactors, the moment certificate exceeds the union, before flooring, by one third the number of addresses of event multiplicity two. Thus flooring is exact on every width-four block, or on every block of width at most six. This gives its width-four sum immediately from the exact row quotas. The separate historical width-12 and width-30 moment receipts and ordered address digests are not reevaluated by this scalar test.

Use standard Python from this directory.

~~~sh
python -B check_goldbach.py
python -B quotas.py --midpoint 1000000007 --owners 1
python -B transport.py --midpoint 2097153 --owners 1
~~~

Production quota and transport routines contain no array indexed by the physical cofactor interval and no loop through that interval. Small-wheel residue tables, primes through the computed horizons, and sparse CRT intersection branches remain explicit. The reference file contains frozen scalar values and digests of per-owner debit slices. Direct enumeration appears only in the independent regression oracle. These are research calculations and proofs in mathematical notation.
