# SpeciesBounds Stage F — Exact Theorem Interfaces and Open Obligations

## A. Exact arithmetic interfaces (candidates for adapters to existing native Lean definitions)

1. **First owner / species:** `Composite n -> q = LPF(n) -> n=q*Q and Q>=q`; canonical owner cells partition all composites. For multiplicity depth k, n>=q^k, with first q^k.
2. **Depth/support first birth:** For m>=k>=1, the minimum n with Ω(n)=m and ω(n)=k is `2^(m-k)*∏_{i=1}^k p_i`. Formal proof must account for support ordering and exponents, not enumerate m.
3. **Prime-power Wave and Shear:** For n=qQ+r, r<q, retain correct residue and quotient. `v_q(n)=a <-> q^a|n and ¬q^(a+1)|n`. For nested anchor A|B and m|A, equality of residuals and exact quotient shift.
4. **Mirror support:** `gcd(A-r,A)=gcd(A+r,A)=gcd(r,A)` where integer subtraction or appropriate Nat hypotheses avoid truncation.
5. **Pair geometry:** For E=2M, odd L=M-R, U=M+R with L,U>=3; `L+U=E`, `L*U+R²=M²`, and `card(radiusCarrier)=floor((M-1)/2)`.
6. **Prime witness:** With L,U>=3, `Prime L ∧ Prime U <-> Ω(L*U)=2`. Separately prove equivalence to absence of proper derived prime obstructions using horizon `B>=floor(sqrt(E-3))`.
7. **Source step:** For retained a, `C_(E+2)(a)-C_E(a)=2*a`. Signed set bijections/partitions yield `G_(t+1)+Loss_t=G_t+Gain_t`, with new sources included exactly.

## B. Main open obligation for unconditional continuation

For every even E>=6, show `blockedRadii(E) ⊊ physicalRadii(E)`, equivalently `0 < witnessCount(E)`. Classification completeness at the square-root horizon is a prerequisite for interpreting an opening as a prime–prime witness, not a positivity proof.

Two research interfaces are preserved as alternatives rather than new adopted methods:

- **Occupation-surplus:** obtain a uniform strict upper bound on the disjoint union of canonical owner-occupation cells against the actual physical radius cardinality, accounting for double-endpoint overlaps.
- **Signed-credit:** derive independently justified bounds on gains, losses, and intermediate witness reserve sufficient for positivity at *every* target step; terminal telescoping alone is insufficient.

Neither inequality was established universally in Stage A–E. The validated finite observations provide regression targets, not an induction step.

## C. Provenance and scope

Stages A–E are accepted research runs, not compiled Lean proofs. Stage F reads their hashes and summaries, checks core arithmetic, and records exact finite boundaries without modifying the kernel. Any later formalization must reuse verified native interfaces and explicitly state bridging hypotheses and quantifiers.
