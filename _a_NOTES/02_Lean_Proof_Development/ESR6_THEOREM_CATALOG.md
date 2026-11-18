# ESR6 — Signed Physical Species Continuation

**Version:** 0.6.0 (receiving-host proof review)
**Kernel snapshot:** `FiberSpace-Oct13_v64_ESR5`
**Base:** accepted ESR1–ESR5 and consolidated Track A L3/L4

## Exact arithmetic framework

For `3 ≤ M` and `k : ℕ`, L3 transports a radius `R` by `(M,R) ↦ (M+k,R+k)`, retaining `L=M−R` and advancing `U=M+R` by `2k`. For arbitrary finite physical subpopulations `A` at `M` and `B` at `M+k`, write `T(A)=image (R ↦ R+k) A`, `C=B∩carriedRadii(M,k)`, `E=B∩entrantRadii(M,k)`, `Loss=T(A)\C`, and `Gain=C\T(A)`. The exact finite identity is:

$$|B|+|Loss|=|A|+|Gain|+|E|.$$

This identity is a theorem target for all finite `A` and `B` satisfying `B ⊆ physicalRadii (M+k)`. The witness and product-species instances select accepted native radius sets.

## Theorem inventory (new ESR6 targets)

Each declaration below is parameterized over all values satisfying its Lean hypotheses. The receiving host will produce ordered `#print axioms` evidence for the proof acceptance gate.

### ESR3 physical species placement

- **21. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.transportedPairRadii_subset_new`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **22. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.transportedPairRadii_card`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **23. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.transportedPairRadii_card_le_new`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.

### ESR5 receiving interface

- **28. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.advanced_refined_capacity_le_old`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **29. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.advanced_refined_credit_balance`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.

### Finite carrier arithmetic

- **01. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.card_sdiff_inter`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **02. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.card_exchange`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.

### Goldbach witness carrier

- **09. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.witness_subset_physical`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **10. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.witness_signed_balance`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **11. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.witnessed_source_carried`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **12. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.witness_loss_bound`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **13. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.witness_gain_bound`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **14. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.next_witness_positive_of_signed_certificate`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.

### L3 endpoint and proper-support transport

- **15. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.retained_lower_endpoint`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **16. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.advanced_upper_endpoint`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **17. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.carried_product_shear`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **18. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.proper_lower_support_preserved`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **19. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.proper_upper_support_aligned`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **20. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.aligned_stage_incidence_transport`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.

### Native coupled transport

- **03. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.transportedPopulation_card`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **04. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.transportedPopulation_subset_carried`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.

### Signed carried/entrant partition

- **05. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.carriedPart_disjoint_entrantPart`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **06. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.population_partition`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **07. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.population_card_split`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **08. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.population_signed_balance`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.

### Species/profile-filtered witness transport

- **24. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.mem_witnessSpecies_iff`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **25. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.species_subset_physical`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **26. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.species_signed_balance`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.
- **27. `FiveUP.TrackF.ExactSpecies.SignedPhysicalESR6.species_source_product_shear`** — see the exact Lean declaration and proof in `TrackF_ES_SignedPhysicalContinuance.lean`.

## Receiving-host acceptance

The source package has undergone syntax-preserving manifest verification, 29-name theorem inventory checks, and exact bounded arithmetic tests. Kernel proof verification is performed by `RUN_ESR6.sh` on `~/Fork/FiberSpaceCombined`; report `ESR6_EXIT_STATUS=0` and an approved 29-name ordered foundation audit upon acceptance.

The downstream quantitative receiving gate requires separately certified carried/entrant gains and loss upper bounds. The witness-positive theorem records those explicit certificate hypotheses.

## Controls and source custody

- New ESR6 module SHA-256: `fae3dfb829f7ad5ae8f1915de63b6a1f71ff111a9e2061e83ec19ce20e614b59`
- Exact pinned receiving modules: 7 (ESR1–ESR5 plus consolidated L4).
- Bounded midpoint census: `3 ≤ M ≤ 250`; seven named advance increments, with independent species and generic population controls.
- Maximum host CPU: 6; memory panic threshold: 15 GB PSS; elapsed bound: 20 minutes.
- Receiving source/configuration and entrypoint bytes are read-only throughout staged execution.
- Accepted ESR1–ESR5 historical theorem inventory: 1,273 ordered reports. ESR6 is an independent 29-report candidate inventory.
