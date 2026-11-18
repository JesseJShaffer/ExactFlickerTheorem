# R006 — Lean proof/developer handoff: physical source/upper-owner Wave–Shear

**Preservation:** all R001–R005 registry records and all project kernels remain read-only. New additive draft: `5UP_R006_SourcePrime_WaveShear_Adapter_Draft.lean`, namespace `FiveUP.RegistryR006`. Not compiled, not staged host accepted, not installed. Pin R005 source SHA256 `a0959d48da0a030ae7b6a67e77c8d0bcf5d2da3da922ee52ef7ba4ff6bc74a45` and check R006 registry hash in its validation file.

## Native dependencies to reuse

- KernelReview F1: `LPFArbitraryCandidateLedger.lean` first-owner and candidate signed count, `LPFAnchoredOddStage.lean`; F2 native raw/strict/resonance/paired-ray phase; F3 `LPFPairedPartition.lean`, `LPFPhysicalOwnerUnion.lean`.
- KernelReview D2 source `goldbachZeroMultiplicitySet_card_eq_goldbachSet_card`; D3 incidence-surplus finite identity; F4 `PairedFirstOwnerBridge.lean` and source-prime equality guards.
- V71 C9 accepted midpoint/even countercase Set bridge, C12 accepted restored carrier floors; C13 current ProofFix1 is **source prepared only**, not host accepted.
- Track A G2/G3 have the exact unshifted physical telescope `physical_telescope_eq_goldbach_card` and strict discrepancy iff. These are existing static source-reviewed declarations, not new host-compiled R006 work. Track A G1 translated telescope retains a fixed-target `h_bridge`. Never import a full Goldbach conclusion by assuming that bridge.

## Ordered actual theorem work

1. Prove `sourcePrimes M` exactly matches prime lower endpoint restriction of the R005 odd-offset native carrier for M≥3. Keep the even `2+2` target separately.
2. Prove `upperOwnerPrimes M` complete for composite upper endpoints and **strict** prime divisor: for odd t=2M−p with p prime in [3,M], every t composite has prime q≤sqrt(t)≤sqrt(2M−3)<M≤t.
3. Prove `upperSourceHit` has source-prime resonance singleton when q|2M, and distinct resonant hit sets are disjoint; do not transfer to composite lower candidate rows.
4. Prove `sourcePairWitnesses = sourceStage M (upperOwnerPrimes M)`. Prove `sourcePairWitnesses.card = (UnitProgression.goldbachSet M).card` from the native witness API without duplicating predicate definitions.
5. Prove q-first owner sets form a disjoint decomposition of the source-conditioned upper-bad population, reusing F1/F3 native first-owner machinery.
6. Prove `upperSourceHit` subset `rawOddUpperSlots`; prove `card upperSourceHit≤sourceUpperCap`, including the special resonant branch. Use a physical odd-β residue modulo 2q with Euclidean integer floor and boundary bit to certify raw odd cap.
7. For J⊆Q prove an `Int` cardinal lower bound `hybridReserve M J ≤ sourcePairWitnesses.card`. Prove its stage increment `cap(q)−card(freshHit)` is nonnegative and full frontier equality.
8. Prove the conditional consumer `HasPositiveHybridCertificate M → (UnitProgression.goldbachSet M).Nonempty`. Test a second independent C9 consumer. **Do not define a witness-count-based cap or assert ∀M HasPositiveHybridCertificate M**.
9. Only after typed carrier injections, study combination with V71 C12 `Raw/Q*/K/J` and possible C13 disjoint credit. Same M, z, ownership catalog, first-owner, source-prime masks and resonance.

## Compiling / host gate

Compile Mathlib-only adapter first in the intended project; then source-name/namespace-safe integrated adaptors. Use 2 threads, ≤570s per stage, ≤7.5 GiB process-group PSS, ≥1 GiB host reserve. Print axioms of each **theorem** and run an importing consumer; only `propext`, `Classical.choice`, and `Quot.sound` permitted in accepted roster. Do not install during staging. This work environment has no `lean` or `lake` executable: **no new Lean host acceptance is claimed**.

## Mathematical closure gate

The independent all-target theorem remains: for every M≥3 produce a pre-specified or independently bounded J(M) with `hybridReserve M J(M)>0`, or an equivalent native C12/C13 strict envelope on the exact same physical carrier. A finite first-positive stage may be the complete owner frontier; proving such a stage exists without witness-dependent choices for all E would resolve the hard problem. Do not mistake the exact stage identity for a strict margin proof.

### Safe host draft-replay runner

`r006_work/host_replay_r006.py` is a **separate, isolated typecheck-only runner**. It requires the user's explicit invocation, creates a new immutable run directory, checks Linux `/proc` process-group PSS and host `MemAvailable`, enforces 570 seconds / 7.5 GiB / 1 GiB, and writes source, stdout/stderr log, run manifest and SHA256 records. It does not install a module and it does not claim a downstream native consumer or axiom replay. Example (do not run unless host is ready):

```bash
python3 host_replay_r006.py --project ~/Fork/FiberSpaceCombined \
  --file ./5UP_R006_SourcePrime_WaveShear_Adapter_Draft.lean \
  --run-dir ~/Fork/FiberSpaceCombined/r006_host_runs/r006-stage-v1
```
