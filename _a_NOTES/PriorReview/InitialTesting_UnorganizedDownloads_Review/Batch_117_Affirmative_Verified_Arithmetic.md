# Batch 117 — Uniform Prime-Owner Factor-Depth Bounds and Native Carrier-Floor Integration

**Project:** 5UP-MUR-Space · Strong Goldbach capacity · Tracks A/B/C/BC/F · Batch sequence 101–117.  
**Date / source checkpoint:** 2026-10-16 America/Phoenix; latest reviewed 2026-10-17 UTC postings in the October 16 daily LedgerLog.  
**Evidence classes:** UNIVERSAL—TO INFINITY; UNIVERSAL CONDITIONAL—TO INFINITY; FINITE CERTIFICATE; SOURCE CUSTODY; LEAN HANDOFF.  
**Integrity:** predecessors read-only, new versioned files. Host Lean compilation of Batch 117 was not performed.

## I. Principal discovery

For even E≥6 put z=ceil(E^(1/3)), H=floor(sqrt(E−3)), Q={primes s:z<s≤H}, and P_v=∏_(p≤v, prime) p. Each integer short-owner candidate z<q≤H has exact nonnegative generic CRT placement weight W_E(q), with the inherited long-cofactor and odd multiplier restrictions preserved. The preceding Batch 116 defines U115=Σ_(gcd(q,P_v)=1) W_E(q), and the disjoint composite credits for squares and distinct-prime semiprimes.

Define ell(v) as the first prime strictly greater than v. If ell(v)^4>H, every surviving q≤H has at most three prime factors **counted with multiplicity**. This includes (p,p,p), (p,p,r), (p,r,r) and three distinct prime factors: no exponent pattern is omitted.

For the unique sorted factors p1≤p2≤p3 of a three-factor q, credit its weight whenever p1≤b and p2≤c. Write this population T(E;v,b,c). Then

\[
\boxed{U_{117}(E;v,b,c)=U_{115}(E;v)-S_v(E)-M_{v,b}(E)-T_{v,b,c}(E).}
\]

By disjoint prime-factor species, for every even E≥6 and valid cutoffs,

\[
\boxed{N_{\mathrm{gen}}^{\mathrm{raw}}(E)\le U_{117}(E;v,b,c)\le U_{116}(E;v,b)\le U_{115}(E;v).}
\]

The difference U117−N_gen^raw is **exactly the weighted population of uncredited composites**; all three cutoffs v,b,c can be raised without increasing this upper capacity envelope.

At b≥floor(sqrt H), c≥floor(sqrt(H/ell(v))) and ell(v)^4>H, the envelope is exact. This is a universal constructive reduction of the remaining arithmetic to a bounded factor-depth spectrum, not a claimed unconditional Goldbach proof.

## II. Constructive geometric upper envelope for the uncredited tail

For each q, an external long owner s has s>z and s(H+1)+q(q+1)≤E, hence

\[
s\le s_{max}(q)=\left\lfloor\frac{E-q(q+1)}{H+1}\right\rfloor.
\]

Each eligible s imposes one odd CRT root class modulo 2s among q<r≤H. Therefore

\[
W_E(q)\le\sum_{s\in Q,\ s\nmid E,\ s\le s_{max}(q)}
\left\lceil\frac{H-q}{2s}\right\rceil
\le (\pi(\min(H,s_{max}(q)))-\pi(z))_+
\left\lceil\frac{H-q}{2(z+1)}\right\rceil.
\]

When s_max(q)<z use an empty sum and zero. An uncredited composite has q≥Λ, with

\[
\Lambda=\min\bigl((b+1)^2,(b+1)^3,\ell(v)(c+1)^2,\ell(v)^4\bigr).
\]

Summing these pointwise ceilings for v-rough q∈[Λ,H] provides a fully explicit, generally coarse **universal residual upper bound**. A phase-sensitive improvement will be needed if that coarse upper bound fails to supply the intended all-target strict margin.

## III. Universal conditional Goldbach certificate

Retaining precisely the inherited B112/B114/B116 physical small-prime cutoff u≥u_dagger, compensation K, source removals F, exceptional placements R, and external collision credits C_ext,

\[
\boxed{L_2(E)-K(E)-U_{117}(E;v,b,c)+F(E)-R(E)+C_{\mathrm{ext}}(E)>0\implies G(E)>0.}
\]

All variables retain their inherited definitions and restrictions. This follows from the exact finite-set accounting and the new upper bound on the generic population. An explicit E0 and an independently established all-target strict-margin estimate remain the intended closure theorem.

## IV. Independent finite audit

The new census includes **8,232** target/frontier records across seven selected large even targets and **13,915** weighted q-owner rows. Separate trial division verifies **98** inherited cutoff certificates, including **98** monotonicity checks and **1,559** literal odd-CRT phase comparisons.

A separate direct algorithm checked every even E=6,8,…,2000: **998 targets, 14,970 cutoff cases and 37,460 integer CRT phase comparisons**, with exact factorization classes and signed-floor identities matched.

### First successful frontier at fixed b=73,c=29

| E | u | first successful v (b=73,c=29) | certified margin | uncredited tail | triple credit |
|---:|---:|---:|---:|---:|---:|
| 10,000 | 4 | 0 | +12 | 76 | 81 |
| 100,000 | 5 | 2 | +377 | 95 | 355 |
| 1,000,000 | 9 | 3 | +1850 | 53 | 1752 |
| 2,000,000 | 11 | 3 | +3031 | 237 | 3948 |
| 5,000,000 | 12 | 3 | +4477 | 967 | 12366 |
| 10,000,000 | 14 | 3 | +7464 | 2696 | 28559 |
| 56,000,002 | 29 | 7 | +272 | 107 | 24765 |

### The 56-million stress case: positive capacity using a non-phase tail bound

For E=56,000,002, H=7,483, u=29, v=7, b=73, c=29, ell(v)=11. Since 11^4=14,641>H, four-factor composites are absent. The square, mixed-semiprime and three-factor credits leave only possible mixed-semiprime values **6,557=79·83**, **7,031=79·89**, and **7,387=83·89**, after excluding squares and the credited least-factor range. These are the only *candidate q values* for the uncredited tail.

| Candidate q | Number of eligible s phases | Phase-free geometric ceiling | Exact CRT weight |
|---:|---:|---:|---:|
| 6,557 | 193 | 206 | 93 |
| 7,031 | 73 | 73 | 14 |
| 7,387 | 0 | 0 | 0 |
| **Total** | **266** | **279** | **107** |

The inherited exact external-only arithmetic margin is 379. Consequently a certificate using **only the phase-free geometric ceilings** gives margin at least **379−279=+100**, independently of the exact phases of those residual q. Their exact CRT weights instead provide the stronger **379−107=+272** finite margin.

These selected-target margins do not establish an unconditional asymptotic estimate. The explicit bound has been proved universally but a sufficient global quantitative lower gap has not yet been derived.

## V. Recent LedgerLog, kernel, and parallel research reconciliation

### Host-accepted Lean work

- **V71 C10 ProofFix1 — staged host accepted:** 15 source hashes, 15 compiled core modules, 168/168 core axiom reports and 4/4 consumer reports, 19 successful stages, peak PSS 6.732 GiB, protected parent unchanged, installed=false. [Current acceptance/C11 plan](https://drive.google.com/file/d/1oJdAbjIMPkRcTCnuljQRynEDUfh-Ded6/view). This supersedes the archived C10 v1 interval-proof failure and repaired-source-awaiting-host checkpoint. Those records remain historical, not rewritten. [Earlier proof repair](https://drive.google.com/file/d/1wmBF6wiFIQVjhpbZfktagIb2WHJnu4cm/view).
- **Track F ESR6 — registered kernel accepted:** accepted signed gain/loss accounting, transported witness populations and guarded continuation, with 29/29 new ESR6 axiom checks. [ESR6 registered acceptance](https://drive.google.com/file/d/1prcN5N0Sc3C1p4FSvZ1mNpFqO_XvExVh/view). This is separate from the C10 isolated stage.

### Newly surfaced Track A research, verified as source rather than new compilation

- **S02-08C1 exact prefix/flicker:** source-byte-verified V67/V69/V70; independent prefix reserve and residual-owner mass identity. Distinguish exact cardinal identities from their separate strict tail-capacity hypotheses. [Handoff](https://drive.google.com/file/d/1IBsZh6yS82AeobKu3l0lMlX-Swd6AFax/view).
- **S02-08C2 secant/inverse placement:** source-byte-verified V67/V69/V70, perfect-square inverse placement and guarded advance/shear relations with q|2k for upper phase transport. The review did **not** rerun Lean. [Handoff](https://drive.google.com/file/d/10KmaEnGEcU2O0pjrTwLMNCe4pdpDkRJK/view).
- **S02-08C3 MUR product witness:** source-byte-verified V67/V69/V70, physical product M²−R² and conditional product-owner capacity. The review did **not** rerun Lean. [Handoff](https://drive.google.com/file/d/1VOKc9pvNMhPtIjOpnyI9ebuPip097Y6q/view).
- **V67 FIX5:** earlier exact countercase proof repair described but remains independently receipt-gated. Do not conflate its proposal with the verified V71 C10 host acceptance. [Handoff](https://drive.google.com/file/d/138WkpUecZsJCW75BqCkIxSlaajAQrZln/view).
- **LedgerLog2 October 13 V49–V60 handoff:** preserves staged Track C/BC side-resonance and incidence layers, historical status and original definitions; not evidence that the present B117 theorem has compiled.

### Contributions still being generated / pending, not prematurely treated as complete

- **V71 C11 A6.11a:** a raw-carrier lower floor, a dedicated resonant SS remainder cap and a native credit lower floor. These require actual receiving-host source and acceptance receipts; the plan includes a common period, injection into native Raw/J and disjoint credit labels. [C11 planned construction](https://drive.google.com/file/d/1oJdAbjIMPkRcTCnuljQRynEDUfh-Ded6/view).
- **Batch 117 host Lean integration:** staged theorem specifications, exact native bridges to C10/C11, explicit carrier and overlap guards; not built in this research environment.
- **Uniform positive gap:** independent lower carrier and credit estimates, globally useful residual/tail upper bounds, an explicit E0 and a finite-complement verification. No strict all-even inequality is inserted as an axiom.

**Research review scope:** recent October 13–16 `LedgerLog` dates, current October 16 daily folder, `KernelReview` S02-08C1/C2/C3, the October 13 `LedgerLog2` staged handoff, and selected V67/Track F registered records. The full project archive was not reread exhaustively. Files that may still be in the process of being generated are tracked as pending until a corresponding source/receipt is visible.

## VI. Operational continuation — Batch 118 and V71 bridge

1. Keep new `LedgerLog` receipts authoritative. Stage C11 carrier/credit floor results only when received; do not assume completion from a plan or partial draft.
2. Derive a **uniform numerical upper estimate** for the uncredited factorized tail using phase-sensitive residue classes, rather than replacing interval floors by average density.
3. Construct and prove the exact bridge between the Batch 117 short-prime CRT carrier and the accepted native V70/V71 Raw, Q*, J and placed-residue sets, respecting prime-self boundaries, diagonal cases and midpoint M=E/2.
4. Find independent lower floors L_min(E) for the candidate carrier and credit, as well as an upper U_max(E) for all residual losses; prove L_min(E)>U_max(E) above an explicit E0.
5. Independently certify 4≤E<E0 (including 4=2+2), then compile the final all-even theorem in the authorized host kernel and audit its actual axiom roster.

## VII. Fifty numbered findings

See `Batch_117_Universal_Theorem_Register.md` and the matching `Batch_117_Numbered_Findings.json`: **36 universally quantified exact arithmetic statements, 2 universal conditional certificates, 10 finite certifications and 2 custody/formalization records.** Every entry retains the quantified domain, proof sketch or bounded audit scope.

## VIII. Source lineage

- [B116 predecessor](https://drive.google.com/file/d/13rAiQcm5MwwJjdlRCFkcoS7tsINS5s9d/view); [B116 hash-audited ZIP](https://drive.google.com/file/d/1L4Lsn-5u0Y7e3XEpNYwbZ_78fFukmDgr/view); [B115 predecessor](https://drive.google.com/file/d/1_i6xthumWdW86gJKAfj5yx0l7lAOb9tL/view); [B114 signed-phase predecessor](https://drive.google.com/file/d/10RlFew_YwXO_-tQgLgWcylk3uYO-CvdW/view).
- Independent audit scripts in the B117 reproducibility package: `b117_species_frontier.py`, `b117_independent_oracle.py`, `b117_small_direct.py`.
- Generated evidence: frontier census; independent trial-factor and literal CRT oracle; factor-species table; exhaustive small-range checks; three-candidate phase-free residual ceiling; SHA-256 source manifest.
- File custody: all earlier Drive objects left unchanged. The B117 package and checkpoint are additive versioned artifacts.
