# Modular signature arithmetic — operation clarification and kernel path

Version 1 · 2026-09-24 UTC · source review and additive Lean implementation;
local compilation pending.

## M01. Proposal reviewed

I read the current LedgerLog-root files:

- [ModularSignatureDirectArithmetic_v3.lean](https://drive.google.com/file/d/1oZnU1st-4bkkbvCnOd_4vSrHly9FAU8y/view)
- [ModularSignatureCrossFieldArithmetic.lean](https://drive.google.com/file/d/18eR0xOrHacvO5xN47NP1GTWLkZmCB-Xb/view)

Their main arithmetic interpretation is correct: **a complete quotient–remainder
coordinate at a known modulus represents the entire natural number**. It can
therefore support exact arithmetic and exact change of modulus.

The same-modulus arithmetic has decode-preservation proofs in v3. The cross-
modulus proposal also claims equality of resulting coordinate pairs. That last
step needs canonical normalization, or a dedicated encoded-operation equality.
The supplied v3 text does not contain those addition/multiplication coordinate-
equality lemmas. Batch 2 adds them and changes the cross-modulus file's import
to the completion module. This is a source-level finding; no local compile of
either proposal was available here.

## M02. Objects and their types

For modulus d>0:

\[
C_d(n)=(Q_d(n),R_d(n))=(\lfloor n/d\rfloor,n\bmod d),
\qquad n=dQ_d(n)+R_d(n),\quad0\le R_d(n)<d.
\]

| Object | Data retained | Permitted inference |
|---|---|---|
| Complete coordinate | Known d and pair (q,r) | Decode n=dq+r exactly. |
| Canonical complete coordinate | Complete coordinate with 0≤r<d | Unique normalized encoding at this d. |
| Residue alone | d and r | Congruence class; quotient and size remain unknown. |
| Full modular signature | Ordered/indexed coordinates, e.g. d=2,…,n | Multiple exact views of the same n; cross-coordinate consistency must hold. |
| Prime-indexed complete signature | Quotient and residual at prime indices | Still exact once one complete coordinate is known. |
| Prime-residue-only signature | Residues at selected primes | Only CRT phase modulo their product, unless an additional size range fixes the integer. |

The modulus must travel with a stored pair or be supplied unambiguously by its
index. The pair (2,1) means 5 at d=2 and 7 at d=3.

“Cross-field” in the proposal's filename means changing coordinate moduli. The
complete natural-valued pairs are not finite fields. Residue rings ZMod d are
fields only under the relevant primality condition. The complete-coordinate
operations do not require prime moduli.

## M03. Addition and multiplication at one modulus

For a=(q₁,r₁), b=(q₂,r₂), with the same known modulus d:

\[
\operatorname{Add}_d(a,b)=
\left(q_1+q_2+\left\lfloor\frac{r_1+r_2}{d}\right\rfloor,
 (r_1+r_2)\bmod d\right).
\]

\[
\operatorname{Mul}_d(a,b)=
\left(dq_1q_2+q_1r_2+q_2r_1+
 \left\lfloor\frac{r_1r_2}{d}\right\rfloor,
 (r_1r_2)\bmod d\right).
\]

Both decode to the exact sum/product, including for noncanonical natural input
pairs. For positive d their outputs are canonical. For encoded inputs they
equal C_d(x+y) and C_d(xy), respectively. Batch 2's `qrAdd_encoded` and
`qrMul_encoded` supply these final pair equalities.

Example: at d=5, 13=(2,3) and 8=(1,3). Multiplication gives (20,4), representing
104. Multiplying the coordinates componentwise would give (2,9), representing
19, and is not the defined operation.

## M04. Subtraction and the borrow

For canonical coordinates and **decoded b≤decoded a**, let
β=1 if r₁<r₂ and β=0 otherwise. Then:

\[
\operatorname{Sub}_d(a,b)=(q_1-q_2-\beta,\ r_1-r_2+\beta d).
\]

The displayed formula is ordinary integer arithmetic; the hypotheses make its
components nonnegative. Lean's implementation writes the residual as
`r₁ + d - r₂` in the borrow branch to avoid an early truncated subtraction.

Example: 14=(2,0) at d=7 and 5=(0,5). The difference is (1,2), representing 9.

Batch 2 defines `qrSubBorrow` and proves its semantics both for encoded inputs
and for canonical input pairs. Its theorem requires the decoded inequality.
Without that inequality the formula must not be advertised as a total
subtraction operation on naturals. For unrestricted signed transport use ℤ
and then project to ZMod; that is the factorial phase module's convention.

## M05. Changing modulus

Rebasing preserves the integer and changes only its coordinates:

\[
\operatorname{Rebase}_{d\to m}(q,r)
 =C_m(dq+r).
\]

The proposal's direct form first splits dq by m, then carries the old residual:

\[
u=\lfloor dq/m\rfloor,\quad v=dq\bmod m,\quad
\operatorname{RebaseDirect}=(u+\lfloor(v+r)/m\rfloor,(v+r)\bmod m).
\]

The new `qrRebaseDirect_eq_rebase` proves equality of these pairs for m>0, not
merely equal decoded values. The carry cannot be omitted: (4,1) at d=2 is 9,
which rebases to (3,0) at m=3.

Cross-modulus operations are therefore:

\[
\operatorname{CrossMul}_{d_1,d_2\to m}(a,b)
 =C_m((d_1q_1+r_1)(d_2q_2+r_2)),
\]

and similarly for addition. Translate-first and decode–operate–encode agree.
The proposal's 13 at modulus 2 times 10 at modulus 3 correctly gives (26,0) at
modulus 5 and (18,4) at modulus 7. These are two coordinates of the same 130.

Do not confuse rebasing with physical scaling: replacing n by Bn changes the
integer; replacing C_d(n) by C_m(n) does not.

## M06. Powers, inverse operations, and zero modulus

The proposal's square and cube formulas correctly retain their mixed terms
and low-residue carry. `qrPow` is defined semantically as decode–power–encode.
This establishes exactness, not a speed advantage over integer exponentiation.

Natural quotient division, rational division, and modular inversion are
different operations. A modular inverse requires an invertible residue
(equivalently the appropriate coprimality), and does not recover an ordinary
integer quotient by itself. Root extraction is also not specified by the
addition/multiplication API.

Lean makes `Nat.div` and `Nat.mod` total at d=0. Some decode identities in the
proposal therefore hold even at zero modulus. Nevertheless `QRCanonical 0 c`
is impossible for natural c. The intended signature semantics should use d≥2;
positive-modulus theorems state that requirement. The new encoded-add/multiply
lemmas handle d=0 separately only to match the proposal's total function API.

## M07. Growing signatures and aligned operations

Native full signatures may have different lengths: C_d(x) is normally stored
for d=2,…,x, while C_d(y) is stored for d=2,…,y. Arithmetic must compare the
**same modulus**, either on a common index set or by extending the shorter
signature through `qrEncode`. This extension is exact even when d exceeds an
operand. It is not evidence that an omitted coordinate was stored previously.

Full quotient–remainder coordinates already encode n. If a storage plan keeps
only residues, reconstructing composite-modulus residues needs the relevant
prime-power data, not just one residue at each prime. These two representation
choices should not be mixed in memory or complexity claims.

## M08. Connection to the current proof task

The new bridge identifies `qrEncode n d` with the kernel's existing
`coordinate n d` by definitional equality. For p≤E:

\[
R_d(E)=R_d(p)\iff d\mid E-p.
\]

Restricting the first collision to 2≤d≤√(E−p), and excluding earlier collisions,
recovers the existing first owner of a composite complement. A prime complement
has its terminal self-zero but no such proper collision. That is the point at
which the operation API connects to the physical obstruction ledger.

For E=2M, the source restriction is explicitly the existing physical offsets
whose lower endpoint M−R has Unit Z=1. It retains the diagonal and has the same
successful offsets as the physical survivor set after the upper Unit Z test.
This does not identify its bad-row count with all physical bad rows.

If q|E, a prime source p≠q cannot have q|(E−p). Batch 2 formalizes this local
Shield exclusion and the distinct-target-factor incompatibility. It is a
usable structural restriction on a hypothetical saturated owner configuration.
The arithmetic operations make those configurations precise; they do not by
themselves prove uniform non-saturation.

## M09. Factorial and exponential operations stay distinct

At an actual reset A with d|A:

\[
(A+\delta-p)\bmod d=(\delta-p)\bmod d,
\qquad (A-\delta-p)\bmod d=(-\delta-p)\bmod d.
\]

A=k·n! supplies this reset for 1≤d≤n. Merely lying between n! and (n+1)!
does not. The forward and reverse descriptions of one complement do not
represent independent obstructions.

For an exponential affine procession n=A·Bᵉ+C, residue projection is
\((A B^e+C)\bmod d\). This changes the represented number as e changes. The
Omega-MUR workflow must retain the distinct horizontal residues, vertical
order congruences, and an explicit coverage bridge before pruning physical
candidate counts. Refer to R05 of the pending-work register.

## M10. Next acceptance gate

Run the delivered local build and return its `.tar.gz`. Once the canonical
normalization and borrow bridges compile, use this API as the common language
for signature operations. The next structural task can then state an owner
placement constraint in these coordinates and test it against the exact
physical population, with no ambiguity about discarded quotient information,
underflow, or duplicate forward/reverse descriptions.
