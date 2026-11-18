# R016 — Native H5/H8 higher-order CRT tail handoff

**Status:** Source-prepared, **not** Lean-host-compiled or installed. No `sorry`/`axiom` introduced in the draft. No existing Drive or FiberSpace source edited.

## Mathematics and order of formal proofs

1. Import the native, source-reviewed `LPFSlidingCoverageWeights` and `LPFWindowMultiplicityBridge` and preserve their actual definitions `slidingStartCoverageMultiplicity`, `slidingWindowCandidateSet`, `slidingGoldbachWindow`, `obstructionMultiplicity_eq_goldbachObstructionMultiplicity`. Confirm that these imports resolve in the pinned host checkout; they are not present in this isolated runtime.
2. Prove **weighted finite-family odd Bonferroni**, pointwise on an arbitrary finite carrier. For multiplicity `m > 0`, `Σ_{j=1,3,5} choose(m,j) − Σ_{j=2,4} choose(m,j) = 1 + choose(m−1,5)`. For the third-order bound, `S1−S2+S3 = union + Σ_sites choose(m−1,3)*weight`.
3. Prove the **disjoint-quadruple event-label credit**. For each site, a matching of disjoint four-label groups satisfied by that site uses at most `floor(m/4)` groups; for `m ≥ 4`, `floor(m/4) ≤ choose(m−1,3)`. Sum with nonnegative weights and use the sitewise excess identity.
4. Prove CRT intersection over the existing R014 `n=(x−3)/2` coordinate, including same-prime opposite-side resonance (`r ∣ E`), earlier-owner labels and square guards. Use the H3/H5 exact clipped weight, not a uniform `L` multiplier.
5. With the two independently valid new uppers `U5` and `U3−Q4`, minimize against **R015's** `U15` and derive phasewise `D15≤D16≤actual first-owner cell`; preserve the positive part *phasewise*. Sum only disjoint proper-first-owner pairs after proving the native owner-label membership injection.
6. Transport to the genuine native H8 offset carrier using `x=M−R` and existing H8 multiplicity equivalence. Do not identify `LPFWindowPriorOverlapReindex` or V71 C13 J with R016 raw CRT owner pairs without a typed proof of the intervening correction and guards.
7. Reproduce the exact **nonvanishing third-order residual** family with `P=111546435`, `E_n=646680+2nP`, `x_t=323323+2tP` for `0≤t≤⌊n/2⌋`. Prove each is a raw `(p,q)=(19,23)` screened candidate with lower events `7,11,13,17` and no 3/5 earlier violation. The *third-order Bonferroni overcharge*, not the Goldbach witness count, is ≥ `⌊n/2⌋+1`.
8. Run pinned `lake env lean` on the isolated staged module and inspect `#print axioms` of **actual compiled** R016 theorem names. Do not install into the main kernel before successful host receipt.

## Analytic status

`U16=min(U15,U5,U3−Q4)` improves the R015 floor and never worsens it; the primary/independent finite audits are arithmetic, not Lean acceptance. Asymptotic exactness of fixed third-order truncation is **disproved** for an explicit family of screened raw cells. This does **not** disprove an asymptotic strict Goldbach margin with a controlled remainder, growing cutoff or alternative sieve. The all-even strict-margin obligation remains OPEN.

## Reproducibility and data limits

`r016_work/r016_math.py` uses exact CRT arithmetic and no Goldbach-success lookup inside the certificate. `audit_r016.py` uses physical first-owner and witness counts **only as independent checks**; `independent_r016.py` enumerates physical odd coordinates directly and does not call the CRT solver. Bounded tested policy failure is not a universal impossibility theorem.

Sources: R015 pinned theorem registry; original source-reconciled H3/H5/H8 host module identities; `R016_Primary_Audit.json`, `R016_Independent_Audit.json`.
