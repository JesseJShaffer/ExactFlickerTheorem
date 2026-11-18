# Modular Signature Full-Text Audit

**Project:** 5UP-MUR-Space  
**Date:** 2026-09-25  
**Version:** v1  
**Source reviewed:** `Pasted text(2).txt` (740-line transcript, “Properties of Prime Numbers”)

## Outcome

The full transcript confirms that the intended modular signature is the evolving **quotient–residue field**

\[
QR_p(n)=\left(\left\lfloor\frac np\right\rfloor,\ n\bmod p\right),
\]

not the divisor-set signature initially substituted in the source discussion.

The quotient–residue construction contains exact arithmetic identities suitable for testing and Lean formalization. However, the complete vector's uniqueness is automatic because any single labelled coordinate reconstructs the integer. The research question is therefore not whether the full signature identifies an integer, but whether its evolving state yields a non-tautological restriction on the next prime or a uniform positive-survival result for Goldbach complements.

## Mathematically exact statements

### 1. Modular shadow definition

For an integer \(k\ge 2\), define its forward shadow by

\[
S_k=\{kt:t\ge2\}.
\]

Then, for \(N>1\),

\[
N\text{ is prime}\iff
N\notin\bigcup_{2\le k<N}S_k.
\]

This is an exact restatement of primality: membership in a preceding shadow is equivalent to possessing a proper divisor.

### 2. Successor evolution

If \(QR_p(n)=(q,r)\), then

\[
QR_p(n+1)=
\begin{cases}
(q,r+1),&r<p-1,\\
(q+1,0),&r=p-1.
\end{cases}
\]

This is the precise continuous modular procession. Each coordinate advances by one residue step, with the quotient incrementing at rollover.

### 3. Addition with rollover

For

\[
a=pq_a+r_a
\quad\text{and}\quad
b=pq_b+r_b,
\]

the coordinate of their sum is

\[
QR_p(a+b)=
\left(q_a+q_b+c,\ (r_a+r_b)\bmod p\right),
\]

where \(c=1\) exactly when \(r_a+r_b\ge p\).

This identity applies to all integer pairs, not only prime pairs.

### 4. Prime-vector shape

For a prime \(P\):

- Coordinates indexed by smaller primes have nonzero residues.
- The coordinate indexed by \(P\) is \((1,0)\).
- Coordinates indexed by larger primes are \((0,P)\).

This is an exact characterization of the displayed vector shape. Its use as a predictor must exclude information introduced only after \(P\) is already known to be prime.

## Corrections required in the source discussion

1. The fact that \(n\) and \(n+1\) are coprime means they share no prime factors. It does not mean that \(n+1\) avoids every previously known prime shadow.

2. Composite shadows add ownership, multiplicity, overlap, and factorization information, but add no new prime/composite coverage beyond the shadows of their prime factors.

3. The proper-divisor signature gives every prime the same empty signature. It is therefore not globally unique.

4. A labelled quotient–residue coordinate already reconstructs its input through \(n=pq+r\). Consequently, uniqueness of the complete \(QR\) vector is automatic and cannot, by itself, establish predictive information, a prime-gap bound, or Goldbach coverage.

5. Coordinatewise rollover works for every pair of integers. Observing it in the example \(3+47=50\) verifies arithmetic compatibility, but does not prove that a suitable prime pair exists for every even target.

6. A prime gap of size \(g\), defined as the difference between consecutive primes, contains \(g-1\) intervening composite integers.

7. The factorial construction establishes arbitrarily long consecutive composite runs, but it does not directly identify or construct the exact bounding consecutive primes.

8. The explanation of the proven gap of 1,113,106 as assigning one distinct prime modulus to every offset is an oversimplification of the actual primorial/sieving construction.

9. Passing one Miller–Rabin round does not mean that a candidate has a “75% chance of being prime.” The one-quarter bound concerns the maximum proportion of strong-liar bases for an odd composite input.

10. The transcript's CPU timings are unverified, hardware-dependent estimates. Its claimed count of 334 primes through \(\lfloor\sqrt{5{,}000{,}000}\rfloor=2236\) is also incorrect; the correct count is 331.

## Record-gap status used for context

- The proven prime gap of 1,113,106 has proven 18,662-digit endpoints.
- The maximal record gap of 1,854 following \(101412319996363309069\) is confirmed.
- A larger gap of 1,858 is listed as a candidate but is not currently confirmed as the next maximal record.

These external record examples should be treated as validation targets and metadata sources, not as substitutes for the project's own reproducible evidence.

## Revised modular-signature testing track

### Stage 1 — Exact identity audit

Test:

- forward-shadow membership;
- prime iff preceding-shadow nonmembership;
- quotient and residue reconstruction;
- successor transitions;
- rollover addition;
- prime-vector shape;
- boundary behavior for \(1\), \(2\), and \(3\);
- positive-domain and indexing conditions.

These tests establish the arithmetic kernel and identify off-by-one or domain errors before empirical analysis.

### Stage 2 — Information and redundancy audit

Compare the following representations:

- residues only;
- residues plus phase/rollover events;
- full quotient–residue coordinates;
- fixed Mod 6 and Mod 24 projections;
- the continuously expanding prime-indexed signature;
- local gap/phase histories.

Required measurements:

- collision classes and first collision witnesses;
- repeated states followed by different prime gaps;
- information retained or lost under each projection;
- whether a feature adds information beyond the already-known integer \(n\);
- fixed-wheel periodicity versus the expanding labelled field.

Because quotient coordinates re-encode \(n\), they must be evaluated against an \(n\)-only baseline rather than credited as independent predictive information.

### Stage 3 — Prime-gap state audit

At each current prime \(P_n\), construct only the state available from primes at or below the permitted causal boundary. Then compare that state with the observed next-prime gap.

Log:

- the complete causal state definition;
- phase and rollover history;
- repeated state classes;
- conflicting next-gap outcomes;
- smallest-prime-factor ownership for covered offsets;
- the exact first surviving offset;
- comparison with an ordinary sieve baseline.

The decisive test is whether any compressed or local signature class uniquely determines the next gap. A changing, fully labelled signature may remain injective while still providing no reusable next-gap rule.

### Stage 4 — Goldbach complementary-signature audit

For even \(E\) and candidate \(a\), study the paired state

\[
\bigl(QR_p(a),QR_p(E-a)\bigr).
\]

For each prime \(p\), the local obstruction classes are

\[
a\equiv0\pmod p
\quad\text{or}\quad
a\equiv E\pmod p.
\]

When \(p\mid E\), these forbidden classes coincide; otherwise they are distinct.

Measure:

- raw modular obstruction counts;
- pair, triple, and higher CRT overlaps;
- placement-sensitive coverage;
- locally admissible survivors;
- composite false survivors;
- actual prime-pair witnesses;
- diagonal cases, especially \(E=2P_n\);
- smallest or densest complementary-noncoverage windows;
- correspondence with PP/SS and unique-LPF ownership ledgers.

Endpoint exceptions must be explicit: divisibility by itself does not make a prime endpoint composite.

### Stage 5 — Adversarial CRT stress tests

Construct residue configurations and target intervals designed to maximize obstruction coverage, overlap, and placement sensitivity. These cases should test the proposed proof bridge under its hardest modular configurations.

The stress tests must distinguish:

- a restricted candidate-set failure;
- a modular-survivor failure under a truncated prime set;
- a fully verified absence of a Goldbach pair.

Only the last category could constitute a Goldbach counterexample.

## Proposed implementation sequence

1. `step3_qr_signature_audit.py`
2. `validate_step3_qr_signature.py`
3. `step4_gap_state_collision.py`
4. `step5_goldbach_complement_signatures.py`
5. `step6_crt_obstruction_stress.py`

## Reproducibility requirements

Every substantive run remains on the user's workstation and must record:

- UTC run ID;
- command line and configuration;
- source-file and generator hashes;
- input data identities and hashes;
- range, moduli, causal boundary, and signature definition;
- random seed where applicable;
- progress checkpoints and restart state;
- completion versus time-limit termination;
- JSONL or CSV witness records;
- summary JSON;
- primary and independent secondary validation results;
- peak memory, with the working budget kept below 8 GB.

## Proof boundary and decision rule

The evolving quotient–residue field is an exact arithmetic object and a valid foundation for diagnostics and formalization. It advances the Goldbach proof program only if it yields at least one of the following:

1. a reusable, non-tautological restriction on the next-prime location;
2. a proven compression theorem retaining the necessary obstruction information;
3. a uniform positive-survival or owner-capacity theorem connecting the exact PP/SS incidence ledgers to \(PP>0\);
4. a fully verified counterexample.

Otherwise, modular signatures remain a precise coordinate system for the sieve and the 5UP/MUR geometry, rather than the missing existence theorem themselves.

## Immediate next action

Implement `step3_qr_signature_audit.py` and its independent validator as the first bounded audit. The first run should establish exact identities, collision behavior, and causal-state definitions before any large-scale gap or Goldbach scan.
