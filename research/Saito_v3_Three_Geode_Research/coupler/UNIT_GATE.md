# The kFlexp shifted character after the physical unit gate

Let $D>3$ be odd, squarefree and $3$ modulo 4. Write $U=(\mathbb Z/D\mathbb Z)^\times$, $\chi(n)=(n/D)$ and $s(x)=\chi(x^2-1)$. Every address of $V_{D^2}((D^2,D^8])$ is a unit modulo $D$. This elementary restriction changes the proposed complete character sum.

For each odd prime $p$, count solutions to $z^2=x^2-1$ by $(x-z)(x+z)=1$. There are $p-1$ solutions, since each nonzero value of the first factor determines the second and 2 is invertible. Counting instead by $x$ gives $p+\sum_x ( (x^2-1)/p)$. Thus the full local sum is $-1$. Restriction to nonzero $x$ subtracts $((-1)/p)$. Taking products over $p\mid D$ proves
\[
 \sum_{x\bmod D}\chi(x^2)=\varphi(D),\qquad
 \sum_{x\bmod D}s(x)=\mu(D),\qquad
 \sum_{x\in U}s(x)=\prod_{p\mid D}\big[-1-((-1)/p)\big]=0 .
\]
At least one prime factor is 3 modulo 4. Using all odd lifts of a complete residue register gives the same results because the step 2 is invertible modulo $D$. Restricting to the odd representatives inside an arbitrary half-length interval need not do so.

## Identical split and inert histograms

$\chi(-1)=-1$ and $s(-x)=s(x)$. Thus $x\mapsto-x$ pairs each split unit with one inert unit having exactly the same square and shifted-square observations. There are $C=\prod_{p\mid D}(p-3)$ units with $s(x)\ne0$. The zero unit trace and the pairing show that the counts of shifted values $(-1,0,+1)$ **within each sign class** are
\[
 (C/4,\ (\varphi(D)-C)/2,\ C/4).
\]
This identifies a class of observations which can distinguish a Dirichlet character from Liouville but cannot establish split-prime supply from complete-register cancellation. Transfer the entire mass at each split residue to its paired inert residue. The complete histogram of every even function of the residue is preserved, while the mass on split residues vanishes. This is an obstruction to inference from those marginals. The two measures in this construction are models of residue data, not assertions about actual primes.

| $D$ | Full square and shifted sums | Counts $(-,0,+)$ on split units | Counts on inert units | Liouville shift sign changes among $D$ equal-residue lifts |
|---:|---|---|---|---:|
| 163 | 162, −1 | 40, 1, 40 | 40, 1, 40 | 81 |
| 427 | 360, +1 | 58, 64, 58 | 58, 64, 58 | 199 |
| 907 | 906, −1 | 226, 1, 226 | 226, 1, 226 | 447 |
| 1483 | 1482, −1 | 370, 1, 370 | 370, 1, 370 | 723 |
| 2683 | 2682, −1 | 670, 1, 670 | 670, 1, 670 | 1311 |
| 5923 | 5922, −1 | 1480, 1, 1480 | 1480, 1, 1480 | 2909 |

The Liouville column evaluates $\lambda((x-1)(x+1))$ at the first $D$ odd integers starting at $2D+1$ and again after adding $2D$. Its actual signs change. The character never changes on those paired lifts. The column measures this particular finite failure of periodicity, without assuming independence of Liouville signs.

There is a whole family of conductors where the signed shifted observable disappears pointwise. If $3\mid D$, every rough unit satisfies $x^2-1\equiv0\pmod3$, hence $s(x)=0$. At $D=15$ and $39$ the full-register shifted sums are both $+1$, yet all rough addresses have shifted value zero. Multiplying this observable by an FLog offset cannot revive it. Other parts of the right Geode may still carry information.

## The required weight imbalance

For a physical mass $m(r)$ over residues (harmonic mass, a species count, or one tagged face) and any even scalar test $F$ on $U$, there is an exact identity
\[
 \sum_{r\in U}\chi(r)F(r)m(r)
 =\sum_{r:\chi(r)=+1} F(r)[m(r)-m(-r)].
\]
More generally use the difference $m(r)F(r)-m(-r)F(-r)$ on each pair. This leaves room for ordered LPF/GPF labels, phase-dependent prime incidence and genuine cross-band FLog offsets. The complete square/shift trace does not bound their signed physical imbalance. An LPF-to-GPF FLog offset vanishes on every prime, square and prime cube, so its nonzero contributions must be transported from mixed factors before they can pay for a split prime. Choosing the ordered neighboring pair $(x-1,x+1)$ instead creates a different observable and must be indicated.

For a specific diagonal test, take $D_+=I$ on the complete unit register and $R_+=\mathrm{diag}(s(r))$. The constant-vector ratio is zero for every conductor in the table. The maximum absolute Rayleigh quotient is exactly one on all six because a coordinate vector can select an active residue. This checks explicitly why a signed trace cannot certify the upper edge of a spectrum. This test form is defined here and has no claimed equivalence to the native Weil form.

A quantitative route out of this obstruction is available if an arithmetic inequality is supplied. On a positive matched channel define two masses $L,R$ using the actual common address and upper clip, with $0\le L\le T_{PX}$. If the symmetric relative margin $m=1-|L-R|/(L+R)$ is bounded below by $m_0>0$ and the right mass by $R\ge r_0>0$, then $T_{PX}\ge L\ge m_0r_0/(2-m_0)$. The native rank-three upper sandwich now forces $h$ bounded away from zero along the same family. If a reported number bounds the *ratio* $|L-R|/(L+R)$ from above by $\rho$, the corresponding multiplier is $(1-\rho)/(1+\rho)$. Operators and test vectors need a stated normalization before either comparison is meaningful. Raw unit traces and the convergence radius $4/27$ furnish neither uniform hypothesis.

## A complete prime-only face at each requested conductor

A second test takes the entire square shell $(D^2,D^2+2D]$ inside the square-cutoff subwindow. Every rough address on this face is prime. At the physical address $p$ it computes the character correlation $\sum_p\chi(p)\chi(p^2-1)/p$ divided by $\sum_p1/p$, and the identical expression with Liouville. Each harmonic sum uses exact fractions before outward publication. The two functions take different values on the same addresses. The signs and sizes vary with the conductor.

| $D$ | Rough primes | Character correlation (approx.) | Liouville correlation (approx.) |
|---:|---:|---:|---:|
| 163 | 36 | 0.027603 | 0.278097 |
| 427 | 72 | 0.041413 | 0.027914 |
| 907 | 139 | 0.050387 | 0.021495 |
| 1483 | 192 | −0.036437 | −0.010422 |
| 2683 | 350 | 0.017149 | 0.057154 |
| 5923 | 688 | −0.000006 | −0.061047 |

The LPF/GPF FLog offset vanishes at every prime on these faces. For the neighboring-input convention, $\log_2((p+1)/(p-1))\le 3/(p-1)$ using $\log 2\ge2/3$; its weighted upper bound is stored separately. These observed correlations measure signed prime incidence. They do not measure a generalized eigenvalue.
