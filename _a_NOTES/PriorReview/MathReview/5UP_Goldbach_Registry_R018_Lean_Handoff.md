# R018 — Native paired-safe wheel, square-tail capacity, and fixed-cutoff obstruction

## Target and strict source/host boundary

E=2M≥6, x odd in [3,M], y=E−x. R017 parent SHA-256 `5c979d346e4dce94c8c4aa02e43bd582576d8904408cfefe39e3b2fa10d666cd`. The new Lean file `5UP_R018_Wheel_SquareTail_Capacity_Adapter_Draft.lean` is an isolated Mathlib-first draft; it was **not host compiled** and must not be represented as installed. No existing Drive/kernel source was edited.

## Mathematical structure to formalize

Take primes p≤z (z≥2) and W=∏p. Define A_z(E) as x odd in [3,M] for which p∤x and p∤(E−x) for every p≤z. It is a *conservative subset* of genuine base survivors: endpoints equal to a small prime p are deliberately excluded rather than silently rescued. For each p the allowable residue count is 1 at p=2, p−1 when p|E, and p−2 otherwise. The complete period has Φ_z(E)=∏ allowed counts. Every clipped physical interval is counted by exact residue floor differences.

For q>z prime, q²≤E−3, define S_q = {x∈A_z(E) : (q|x AND q²≤x) OR (q|(E−x) AND q²≤E−x)}. A composite endpoint has a least prime factor q satisfying the guard; hence removing the union of these *potential* strikes leaves exclusively Goldbach witnesses. Charge a disjoint owner-label matching P through paired intersections S_q∩S_r; the signed certificate

B18(E,z,P) = |A_z| − Σ_q |S_q| + Σ_(q,r)∈P |S_q∩S_r|

is ≤ the Goldbach witness count, independent of any known prime pair. It dominates the corresponding raw-wheel matching certificate because S_q is a subset of the raw q strike set. DO NOT infer that B18 dominates the *different-carrier* R017 B17 without a typed proof.

CRT counting: each wheel residue r∈[0,W) and a tail branch x≡t (mod q) has x=r+W(k0+qj), where k0≡(t−r)W^{-1} (mod q). The branches are **clipped by square condition**, lower x≥q² and upper x≤E−q². If q|E, lower/upper residue conditions coincide and, on x≤M≤y, the upper square condition dominates: there is one class x≡0 (mod q) clipped at x≤E−q². Distinct q,r intersections are counted by local CRT modulo Wqr, clipping to the intersection of the two branch intervals; this supports disjoint owner-label matching without duplicate credit.

## Fixed-cutoff no-go theorem for this particular method

Let N=M−2, Q=⌊√(E−3)⌋, C=Φ_z(E)≥1 and H_z(√M)=Σ_{z<q≤√M,prime q}1/q. For any disjoint q-label matching, the full square-ray certificate obeys

B18(E,z,P) ≤ C [ (N/W)(1−H_z(√M)+4/z) + 1+3Q ].

Proof: |A_z|≤C(N/W+1). The upper-endpoint q strike is full for every q²≤M, so |S_q|≥C(N/(Wq)−1) for q in the harmonic sum. A q/r intersection has at most four residue classes per wheel residue in a Wqr-block, hence ≤4C(N/(Wqr)+1). Use Σ_matched 1/(qr)≤Σ_{n>z}1/n²≤1/z and number of matched pairs≤Q/2. Because Σ_{prime q≤√M}1/q diverges and W is fixed for fixed z while Q/N→0, B18(E,z,P)<0 for all sufficiently large even E, independently of the residues E mod W. The divergent prime-reciprocal theorem and this bound need Lean proofs; the math is not a Goldbach counterexample.

Thus proving all-even positivity requires a **growing cutoff and/or richer cancellation**. Large-period W_z creates a competing terminal-phase/clipping problem; this is the new R019 analytic focus.

## Native interfaces

- Track B S02-09B `AntiShieldBaseTailLedger` and `AntiShieldConditionalTailOwner`: base survivors and first-tail-owner partition. The strict physical inclusion A_z⊆native base must be typed under its offset/parity/cutoff hypotheses. Do not equate raw q strikes with first-tail-owner sets.
- Track B S02-09C `AntiShieldCapacityGate`: independently bounded tail charges below the actual base cardinality imply Goldbach. The new wheel certificate instead proves positivity directly on a **smaller** paired-safe carrier; an adapter can transport the witness, or separately establish a charge injection to native slots. Existing source capacity certificates assume a strict inequality.
- H5 `slidingStartCoverageMultiplicity_eq_min_four` if extending R018's L=1 certificates to weighted windows; preserve all clipped weights. H6/H7 CRT raw residues and signed reindex, H8 owner partition, all remain source-reviewed interfaces, not new compiled imports.
- S02-09A `PairedPrimorialSafeResidue`: paired avoidance of 0 and E mod p. R018's x≤M physical phase clipping is an additional guard.

## Test results and acceptance

Primary: 310 even targets, 1240 (E,z) policies with z∈{3,5,7,11}; all signed certificates bounded by independently tested Goldbach witness count, 121 raw-nonpositive→square-positive changes. Exact fixed-cutoff envelope checked with rational arithmetic in all 1240 cases. Secondary independently enumerates physical x and trial-divides endpoints for 836 configurations on 209 even targets, without CRT inversion.

Staging order: isolated `import Mathlib` build; explicit no-axiom `#print axioms` on accepted lemmas; native source lookup and typed bridge to B09B/B09C; independent semantic tests; only then apply the strict base-tail capacity consumer. Never use source review as host acceptance. No universal margin proof yet.

## Final live native update: S02-09D1

The read-only S02-09D1 `AntiShieldCountercaseRayInjection`, `AntiShieldCountercaseRayOwnerStructure`, and `AntiShieldCountercaseImpossible` sources report canonical paired-safe CRT ray physical placement in native base, necessary strict first-tail owner structure under the all-blocked countercase, and a tagged injective slot map. Their strict tail-slot versus physically available canonical-ray-cardinality comparison is an **additional unproved inequality** in this R018 package. Static review now covers 326/541 paths; no host build or unconditional closure. Source: https://drive.google.com/file/d/1LPwdPKxnyPJuF4UF7S8WuBk0nlndDx-b/view.
