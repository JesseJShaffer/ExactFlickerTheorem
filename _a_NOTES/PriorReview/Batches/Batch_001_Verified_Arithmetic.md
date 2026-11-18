# Batch 001 — Verified Arithmetic and Identities

**Project:** 5UP ProjectReview  
**Batch ID:** 001  
**Source scope:** LedgerLog root indexes and the first ten September 9, 2026 prime-sieve research records  
**Source count:** 12  
**Source size:** 65,042 bytes  
**Result classification:** Exact universal arithmetic, exact finite example, and general conditional arithmetic implications

## Source register

1. [5UP_LedgerLog_INDEX.json](https://drive.google.com/file/d/1arkg9RCVPlq5UoAELQ0sdtqTzVteiIeZ/view?usp=drivesdk) — `LedgerLog root/` — JSON, 1190 bytes
2. [5UP_LedgerLog_INDEX.md](https://drive.google.com/file/d/1z6x9wz22JruIIvsamWyDax7WmTS0L4v7/view?usp=drivesdk) — `LedgerLog root/` — MD, 1937 bytes
3. [2026-09-09__Formalizing prime sieves in LEAN (8)__lib-b61b5c14.md](https://drive.google.com/file/d/14IKKIeG28oUYtr2WRGuzbzIyUww1eiZP/view?usp=drivesdk) — `2026-09-09/` — MD, 4784 bytes
4. [2026-09-09__Formalizing prime sieves in LEAN (9)__lib-74b86567.md](https://drive.google.com/file/d/1Ajox-D7cl3uJcYOY86lJF9FRtGaf7ZZx/view?usp=drivesdk) — `2026-09-09/` — MD, 6951 bytes
5. [2026-09-09__Formalizing prime sieves in LEAN (4)__lib-564b2f03.md](https://drive.google.com/file/d/1F_0AivgdHS1IJWT11yCdAwBB9yer5G_A/view?usp=drivesdk) — `2026-09-09/` — MD, 6918 bytes
6. [2026-09-09__Formalizing prime sieves in LEAN (2)__lib-77a1099e.md](https://drive.google.com/file/d/1LpIfJq-zYt8JAEDuwPaWbS6mtrx52O55/view?usp=drivesdk) — `2026-09-09/` — MD, 6464 bytes
7. [2026-09-09__Formalizing prime sieves in LEAN (5)__lib-37699c50.md](https://drive.google.com/file/d/19USUrCHeA6JSxMinNr-Y5ZEqSGC1gj9p/view?usp=drivesdk) — `2026-09-09/` — MD, 6239 bytes
8. [2026-09-09__Formalizing prime sieves in LEAN (6)__lib-298d022a.md](https://drive.google.com/file/d/1rjzWkQsDvNtNZeBuDqyYyI-GvUAqsfl0/view?usp=drivesdk) — `2026-09-09/` — MD, 5075 bytes
9. [2026-09-09__Formalizing prime sieves in LEAN (3)__lib-fcdd3d04.md](https://drive.google.com/file/d/1fN1Fre4MltvP1I_Nee_VuQn4eXrl9L3D/view?usp=drivesdk) — `2026-09-09/` — MD, 4166 bytes
10. [2026-09-09__Formalizing prime sieves in LEAN__lib-51644d09.md](https://drive.google.com/file/d/11EheEuLYxMn-5kD-9IjlkdpXCviApmG7/view?usp=drivesdk) — `2026-09-09/` — MD, 8435 bytes
11. [2026-09-09__Formalizing prime sieves in LEAN (1)__lib-81300a8f.md](https://drive.google.com/file/d/1LAT4jF-3gax0cprvcmQwRo3MMnCKHgAF/view?usp=drivesdk) — `2026-09-09/` — MD, 7621 bytes
12. [2026-09-09__Formalizing prime sieves in LEAN (7)__lib-64f99d58.md](https://drive.google.com/file/d/1iqVjXCJFzAT2NF4hNdSX9WdTHH1yEVbB/view?usp=drivesdk) — `2026-09-09/` — MD, 5262 bytes

## PR-001-001 — Consecutive-square shell cardinality

**Classification:** Universal exact arithmetic identity

**Statement.** For each integer \(k\ge 1\), define
\[
S_k=\{n\in\mathbb N:k^2\le n<(k+1)^2\}.
\]
Then
\[
\boxed{|S_k|=(k+1)^2-k^2=2k+1.}
\]

**Proof.** The shell consists of the consecutive integers from \(k^2\) through \((k+1)^2-1\). Its count is the difference between its upper exclusive endpoint and its lower inclusive endpoint. Expanding the square gives \(2k+1\).

**Scope:** Every integer \(k\ge1\).

**Sources:** 3–12; the square-shell formulation is explicit in sources 9, 10 and 12.

## PR-001-002 — Least-prime-factor square-root bound

**Classification:** Universal exact arithmetic theorem

**Statement.** For every composite integer \(n\ge4\), its least prime factor \(p=\operatorname{LPF}(n)\) satisfies
\[
\boxed{p^2\le n,\qquad p\le\lfloor\sqrt n\rfloor.}
\]

**Proof.** Write \(n=pa\), where \(p\) is prime and \(a\ge2\). Every prime divisor of \(a\) is at least \(p\), since \(p\) is the smallest prime divisor of \(n\). Thus \(a\ge p\), giving \(n=pa\ge p^2\).

**Scope:** Every composite natural number \(n\ge4\).

**Sources:** 10–12.

## PR-001-003 — Complete least-prime-factor horizon of a square shell

**Classification:** Universal exact arithmetic theorem

**Statement.** If \(k\ge2\) and \(n\in S_k\) is composite, then
\[
\boxed{\operatorname{LPF}(n)\le k.}
\]

**Proof.** By PR-001-002, \(\operatorname{LPF}(n)^2\le n<(k+1)^2\). Taking nonnegative integer square roots gives \(\operatorname{LPF}(n)<k+1\), hence \(\operatorname{LPF}(n)\le k\).

**Scope:** Every integer \(k\ge2\) and every composite integer in its consecutive-square shell.

**Sources:** 10–12.

## PR-001-004 — Exact LPF-owner partition of the composite shell

**Classification:** Universal exact finite-set identity

For \(k\ge2\) and prime \(p\le k\), define
\[
C_{k,p}=\{n\in S_k:n\text{ composite and }\operatorname{LPF}(n)=p\}.
\]
Let \(C_k\) be the set of composite integers in \(S_k\). Then
\[
\boxed{C_k=\bigsqcup_{\substack{p\le k\\p\ \mathrm{prime}}}C_{k,p}}
\]
and
\[
\boxed{|C_k|=\sum_{\substack{p\le k\\p\ \mathrm{prime}}}|C_{k,p}|.}
\]

**Proof.** Every composite \(n\in S_k\) has a least prime divisor \(p\le k\) by PR-001-003. The least prime divisor is uniquely determined by \(n\). Thus every composite occupies exactly one \(C_{k,p}\), and distinct prime-indexed classes are pairwise disjoint. Finite disjoint-union cardinality gives the sum.

**Scope:** Every \(k\ge2\) and all prime owner stages \(p\le k\).

**Sources:** 10–12.

## PR-001-005 — Exact LPF/cofactor coordinate representation

**Classification:** Universal exact arithmetic bijection

For every composite \(n\ge4\), put
\[
p=\operatorname{LPF}(n),\qquad z=n/p.
\]
Then
\[
\boxed{n=pz,\quad p\text{ prime},\quad z\ge p,\quad\operatorname{LPF}(z)\ge p.}
\]

Conversely, if \(p\) is prime, \(z\ge p\), and \(\operatorname{LPF}(z)\ge p\), then \(n=pz\) is composite and
\[
\boxed{\operatorname{LPF}(n)=p.}
\]

**Proof.** PR-001-002 gives \(z=n/p\ge p\). Every prime factor of \(z\) is a prime factor of \(n\), hence at least \(p\). For the converse, the prime factors of \(pz\) consist of \(p\) and the prime factors of \(z\), all of which are at least \(p\). Thus \(p\) is the least prime factor.

For the shell \(S_k\), the mapping \(n\mapsto(p,z)\) is therefore a bijection from \(C_k\) to the pairs satisfying the displayed factor conditions and \(k^2\le pz<(k+1)^2\).

**Scope:** All composite positive integers, with an exact restriction to any square shell.

**Sources:** 3, 10–12.

## PR-001-006 — Exact count of raw multiples in a shell

**Classification:** Universal exact floor-function identity

For integers \(k\ge1\) and \(p\ge1\), let
\[
A_{k,p}=\{n\in S_k:p\mid n\}.
\]
Then
\[
\boxed{
|A_{k,p}|=
\left\lfloor\frac{(k+1)^2-1}{p}\right\rfloor-
\left\lfloor\frac{k^2-1}{p}\right\rfloor.
}
\]

**Proof.** The number of positive multiples of \(p\) at most \(t\) equals \(\lfloor t/p\rfloor\). Subtract the count at most \(k^2-1\) from the count at most \((k+1)^2-1\).

For each prime \(p\le k\),
\[
\boxed{|C_{k,p}|\le |A_{k,p}|.}
\]
This follows from \(C_{k,p}\subseteq A_{k,p}\). Summing over all prime stages gives
\[
\boxed{
|C_k|\le\sum_{\substack{p\le k\\p\ \mathrm{prime}}}
\left(
\left\lfloor\frac{(k+1)^2-1}{p}\right\rfloor-
\left\lfloor\frac{k^2-1}{p}\right\rfloor
\right).
}
\]

**Scope:** Every \(k\ge2\), with all primes \(p\le k\).

**Sources:** 3, 10–12.

## PR-001-007 — Exact composite/prime shell balance and occupancy density

**Classification:** Universal exact finite-set identity

Define \(P_k=\{n\in S_k:n\text{ prime}\}\) for \(k\ge2\). Then
\[
\boxed{S_k=C_k\sqcup P_k,\quad |P_k|+|C_k|=2k+1.}
\]

Define the composite occupancy ratio
\[
\rho(k)=\frac{|C_k|}{2k+1}.
\]
Then
\[
\boxed{
\rho(k)=
\frac{\sum_{p\le k,\ p\ \mathrm{prime}}|C_{k,p}|}{2k+1},
\qquad
\frac{|P_k|}{2k+1}=1-\rho(k).
}
\]

**Proof.** Every \(n\in S_k\) satisfies \(n\ge k^2\ge4\) and is either prime or composite. Apply the disjoint partition of PR-001-004 and the shell cardinality of PR-001-001.

**Scope:** Every \(k\ge2\).

**Sources:** 3, 9–12.

## PR-001-008 — Exact conditional square-shell prime certificate

**Classification:** General conditional arithmetic theorem

For any \(k\ge2\), each of the following exact conditions guarantees a prime in \(S_k\):
\[
\boxed{|C_k|<2k+1}
\]
or the stronger independently countable sufficient condition
\[
\boxed{
\sum_{\substack{p\le k\\p\ \mathrm{prime}}}
\left(
\left\lfloor\frac{(k+1)^2-1}{p}\right\rfloor-
\left\lfloor\frac{k^2-1}{p}\right\rfloor
\right)<2k+1.
}
\]

**Proof.** Under the first hypothesis, PR-001-007 gives
\[
|P_k|=2k+1-|C_k|>0.
\]
Under the second hypothesis, PR-001-006 bounds \(|C_k|\) by the stated sum, so the first condition follows.

**Scope:** Every \(k\ge2\) satisfying either displayed strict arithmetic inequality.

**Sources:** 3, 10–12.

## PR-001-009 — Finite LPF partition of the interval from 2 through 10

**Classification:** Exact finite arithmetic identity

Within the carrier \(I=\{2,3,\ldots,10\}\), the composite integers are
\[
C=\{4,6,8,9,10\}.
\]
Their LPF-owner classes are
\[
\boxed{C_2=\{4,6,8,10\},\qquad C_3=\{9\}.}
\]
Therefore
\[
\boxed{C=C_2\sqcup C_3,\qquad |C|=4+1=5.}
\]

**Proof.** Direct integer factorization gives \(\operatorname{LPF}(4)=2\), \(\operatorname{LPF}(6)=2\), \(\operatorname{LPF}(8)=2\), \(\operatorname{LPF}(9)=3\), and \(\operatorname{LPF}(10)=2\).

**Scope:** The explicitly enumerated finite interval \(2\le n\le10\).

**Source:** 10.

## Batch result summary

**Recorded exact mathematical results:** PR-001-001 through PR-001-009.

**Domains covered:** All natural square-shell indices \(k\ge2\), all composite integers \(n\ge4\), all associated prime-owner stages, and the explicitly enumerated integer interval \(2\le n\le10\).

**Mathematical structures:** Square-shell cardinality; square-root factor horizon; canonical LPF partition; LPF/cofactor bijection; exact floor counts; prime/composite conservation; strict arithmetic certificate; finite LPF example.
