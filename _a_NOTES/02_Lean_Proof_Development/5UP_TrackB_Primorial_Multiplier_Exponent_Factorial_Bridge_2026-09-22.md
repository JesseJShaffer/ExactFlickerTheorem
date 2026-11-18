# 5UP / MUR — Primorial-Multiple Resets, Exponent Depth, and the Factorial Bridge

**Ledger date:** 2026-09-22 (user-local date)  
**Status:** Research / exact identities / proposed experiments; not a Goldbach proof  
**Project:** 5UP-MUR-Space / 5UP-Mod-Space / Track B  
**Associated idea record:** `5UP_TrackB_Primorial_Multiplier_Exponent_Factorial_Bridge_Idea_2026-09-22.json`

## 1. Research prompt and notation

Let `p_i` be the *i*th prime and define the indexed primorial

\[
A_n=P_n^\#:=\prod_{i=1}^n p_i.
\]

Thus `P_10 = 29`, `A_10 = 6,469,693,230`; `P_100 = 541`, and `P_1000 = 7919`. The proposed high-scale tests concern `A_100` and `A_1000` and multiples of them, not `100#` (product of primes **at most** 100). A bounded candidate-window experiment at such anchors must not be misrepresented as an exhaustive Goldbach search.

User observation to preserve: the zeros for each primorial-factor modulus reset at *every integer multiple* of the primorial: `A_10`, `2*A_10`, `4*A_10`, etc. Multiplying by a base prime increases its exponent depth. Investigate how the resulting quotient/residual and power-divisibility layers might constrain the Goldbach complement obstructions, beyond ordinary `mod p` coverage.

## 2. Exact first-order reset at all primorial multiples

For an integer `m >= 1`, a shift `Delta`, and any base prime `q | A_n`, set

\[
E_{n,m,\Delta}=mA_n+\Delta.
\]

Then

\[
E_{n,m,\Delta}\equiv\Delta\pmod q,\qquad
q\mid(E_{n,m,\Delta}-p)\iff p\equiv\Delta\pmod q.
\]

In particular, at every unshifted multiple (`Delta = 0`), for a prime candidate `p`,

\[
q\mid(mA_n-p)\iff q\mid p\iff p=q.
\]

For sufficiently large `E` (`E>2q`), `p=q` has composite complement; every different prime candidate is **protected against this q**, not proven to have a prime complement. This is the repeated zero-spine/first-order primorial shield. Its base-prime *residue pattern* repeats for each `m` and each fixed `Delta`, but `G(E)`, the candidate interval, quotient coordinates, and obstruction primes above `P_n` need not repeat.

For any multiplier `m`, the exact target prime-divisor support is

\[
\{q\text{ prime}:q\mid mA_n\}
=\{p_1,\ldots,p_n\}\cup\{q\text{ prime}:q\mid m\}.
\]

A multiplier introducing a prime `r>P_n` adds a **new first-order shield prime**. A multiplier supported only on existing base primes changes exponents but not the set of prime divisors. Do not interpret an extra factor of `2` or `4` as extra *distinct* prime-candidate eliminations at the anchor.

## 3. Exponent depth: where the new coordinate does and does not act

Because `A_n` is square-free,

\[
v_q(mA_n)=1+v_q(m)\quad(q\in\{p_1,\ldots,p_n\}).
\]

For `A=A_10`, the user's exact examples are

\[
2A=(A/2)2^2,\qquad4A=(A/2)2^3.
\]

More generally, `qA=(A/q)q^2` **if q already divides A**. If `r` is a new prime not dividing `A`, then `rA` contains `r^1`, not `r^2`. Arbitrary multipliers factor as `m=\prod_q q^{e_q}`, and the scale depth at each prime follows the valuation law above.

A useful qualification for Goldbach: if `q|E` and the candidate `p != q` is prime, then `v_q(E-p)=0`, regardless of how large `v_q(E)` becomes. If `p=q` and `v_q(E)>=2`, then

\[
E-q=q(E/q-1),\quad E/q\equiv0\pmod q,
\quad\boxed{v_q(E-q)=1}.
\]

Thus extra zero-depth at `q^2,q^3,...` on the **target** does not automatically produce higher `q`-power divisibility on its complement. Power depth is a promising *phase/quotient/placement coordinate*, not an independently established Goldbach eliminator.

For shifted multiples, if `q^j|mA_n`, then

\[
E-p\equiv\Delta-p\pmod{q^j}.
\]

But `q|A_n` alone does **not** imply a reset modulo `q^2`. For `a=v_q(A_n)=1`, the residue of `mA_n` modulo `q^j` repeats as a function of `m` with period dividing `q^{\max(0,j-a)}`; full zero at `q^j` occurs precisely when `q^{j-1}|m`. Record first-order zero recurrence and higher-power zero recurrence separately.

## 4. Factorial MD review and relevance

**Reviewed source:** [`5UP_Factorial_Anchor_Primorial_Bridge_Research_Path_2026-09-22.md`](https://drive.google.com/file/d/18sftGJias8CR0E6x0ENeL4XqHFi49gz8/view), in today's LedgerLog folder. Also reviewed [`5UP_Exponential_Modular_Space_Lean_Outline_2026-09-22.md`](https://drive.google.com/file/d/18gTpmTYMGFcUEpOW1au5J-yVhlBKtVG0/view) and the accompanying Factorial idea JSON.

The Factorial MD proposes a **prime-free universal common reset** `F_N=N!` for all integer moduli `d<=N`, reverse signatures `(N!-k) mod d`, zero-support preservation `d|(N!-k) iff d|k` when `k<=N`, singular terminal zero (`STZ`) to derive the prime-generator set, and a proved reconstruction of the primorial from those generators. It distinguishes common-reset lemmas from minimal-period, CRT-coprimality, and weighted-density dependencies. This is relevant because prime-power reset is precisely where factorial and primorial anchors differ.

**Index translation:** to compare with indexed `A_100 = \prod_{i=1}^{100}p_i`, use factorial `541!`, not `100!`; for indexed `A_1000`, use `7919!`. The Factorial document's notation `n#` means the product of primes **at most n**, unlike indexed `P_n#`. The exact bridge is

\[
\operatorname{rad}(P_n!)=A_n,
\]

where `P_n!` is factorial of the *nth prime*, and `rad` is the product of distinct prime divisors. This radical identity is a mathematical interpretation; the Factorial MD prioritizes recovery from arithmetic STZ signatures rather than assuming radical factorization in the constructive layer.

The factorial has many powers of base primes, so it resets modulo **every d<=P_n**, unlike `A_n`, which need not reset prime powers or arbitrary composite moduli. For any `q<=P_n`,

\[
v_q(P_n!)=\sum_{j\ge1}\left\lfloor\frac{P_n}{q^j}\right\rfloor.
\]

This gives a natural test chain: square-free primorial anchor → controlled powered-primorial multiples → full factorial common-reset anchor → reduced derived prime-generator/LPF projection. Composite moduli can duplicate divisibility obstruction incidence; do not insert them as independent sieve factors or assume they are pairwise coprime. For some theorems, `lcm(1,...,P_n)` may be the less redundant intermediate common-reset anchor, as proposed in the Factorial MD.

The Exponential Modular Space outline supports the connection via the *derived* scale/quotient coordinate, not a new primitive arithmetic source. Its canonical affine carrier is `X=N-C=MB^e`; exact depth is a **cumulative zero-residual prefix** equivalent to `B^e|X`, not a single isolated zero in a quotient tower. It separates base-locked, core-locked, and genuine exponent-orbit prime regimes, and proposes integration at affine coset/LPF first-owner intersections. A direct primorial-multiple implementation should respect that distinction and preserve the existing proof spine.

## 5. Specific proof-design / experimental questions

1. **Primewise periodicity:** For each base `q`, verify exact `mod q` reset and shift-phase invariance under `m`; separately derive `mod q^j` multiplier periods and zero-prefix depth.
2. **Exponent mechanism:** Compare `A_n`, `2A_n`, `4A_n`, `qA_n`, `q^t A_n` for base q, and `rA_n` for a new prime r. Distinguish unchanged radical from newly added prime support; log `v_q(E)`, `v_q(E-p)` for candidate `p=q`, and ordinary candidate cases.
3. **Goldbach stage:** At exact multiples, base primes eliminate only the self-factor candidates; shifted multiples activate residue classes `p ≡ Delta (mod q)`. Preserve exact LPF first ownership and signed-overlap identities if computed; never use raw hit multiplicity as distinct eliminated candidates.
4. **Factorial bridge:** For moderate N, compare `rad(N!)`, primorial of primes <=N, `lcm(1,...,N)`, and N!; compare `mod q`, `mod q^j`, and full moduli `d<=N` while projecting duplicate composite divisibility supports onto prime first owners.
5. **Scale to P_100# and P_1000#:** Represent the anchors by big integers; do not allocate a sieve to `E` or attempt to iterate all `p<=E/2`. Use explicitly bounded candidate windows, segmented/reproducible prime discovery for manageable candidate sizes, trustworthy primality certification for reported enormous witnesses, and manifest/logging. These sample windows do not establish universal coverage.
6. **Independent inequality:** Investigate a structural bound `T(E)<=B(E,Delta,m)<K_base(E)` from residue/CRT/placement and first-owner constraints. An exact recount of T or a finite all-positive scan is not an independent proof bound.

## 6. Candidate Lean theorem interfaces (proposed, not reported compiled)

- `basePrime_dvd_multiple_iff` and `multiple_shift_mod_basePrime`
- `multiple_anchor_complement_dvd_iff_candidate_eq`
- `valuation_mul_primorial_of_base_prime`
- `prime_power_zero_reset_iff_multiplier_divisible`
- `reverse_common_anchor_zero_support`
- `factorial_primeGenerator_primorial_bridge`
- `scale_zeroPrefix_iff_pow_dvd` and `affineCarrier_depth`
- `baseLocked_complement_factor_exclusion`

Formal statements must make Nat subtraction and positivity hypotheses explicit. No `sorry`, added axioms, `decide`, or `native_decide` as proof substitutes. Existing Factorial and exponential outlines are *planning documents*, not evidence that these modules have compiled.

## 7. Claim-status ledger

**Exact identities:** modular reset at `mA_n`; base-prime complement condition; valuation of `mA_n`; radical support of `mA_n`; factorial common reset and derived-prime bridge in elementary arithmetic.

**Interpretive research links:** quotient-depth/exponent coordinates; factorial as a higher-redundancy anchor; lcm as intermediate anchor; base/tail conditional capacity.

**Open:** a strict independent upper bound on later-prime eliminations for all target classes; how prime-power depth can sharpen physical first-owner/CRT overlap bounds; practical certified witnesses at indexed primorials 100 and 1000.

**Explicit nonclaims:** prime-power exponent growth does not itself eliminate additional distinct prime candidates at unshifted multiples; first-order modular signatures repeat but entire Goldbach counts do not necessarily repeat; no result here proves Goldbach or predicts a counterexample.
