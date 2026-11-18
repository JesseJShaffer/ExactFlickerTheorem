# ES_Zeros / November 5 — Square-root QR, OMC/MUR, Absorbers and Compute Source Audit

**Audit date:** 2026-11-04 (America/Phoenix)  
**Authoritative source:** `Working/NewKernel/ES_Zeros` (Google Drive folder ID `140lqAHJ4sKmFetsCGIEFEmDQ9WJqJosI`).  
**Primary checkpoint:** `ES_Zeros_Nov5_Step160_173_Complete_Bundle.tar.gz` (110,562 bytes; extracted and inspected read-only).  
**Additional read-only sources:** `compute/` folder, `fiveup_reciprocal_zero_lab/`, November 5 audit summary and historical Step 160–165 compute files.  
**Method:** direct source and manifest inspection; local exact-integer regression for 661,750 QR reciprocal cells with `1 ≤ N ≤ 10,000` and `1 ≤ d ≤ floor(sqrt N)`; targeted counterexamples to check comments and C preconditions. No Lean compiler is installed in the audit environment. No source files in the connected Drive were modified.

## Executive verdict

The core square-root QR/OMC/MUR functionality is **implemented** and has been **extended**: the existing `compute/FiveUP_SquareRootOMC_And_KernelWeld_v1.lean` retains the earlier 5UP QR/absorber structures and adds four direct bridge theorems to native ES_Zeros Step 160/165/166. The master `FiveUPComputeLibrary.lean` imports that module; `FiberSpaceESRHLibrary.lean` imports native Steps 160–173, including Step 173's new QR cube tower. The `lakefile.toml` registers both libraries. A fresh `lake build FiberSpaceESRHLibrary FiveUPComputeLibrary` is required to test both sides; the default target list includes `FiberSpaceESRHLibrary` but does not explicitly include `FiveUPComputeLibrary`.

The new source contains no active `sorry`, `admit`, `decide`, `native_decide`, or custom `axiom` declarations in the extracted bundle; accompanying audit marks all files free of forbidden tokens. This static condition is independent of kernel acceptance and axiom audit. The project's November 5 finite audit reports 130 active-cell witness certificates across 26 active classes with scans of even `E` to 40,000. The 36-cell master is conditional on `SpeciesWitnessCertificate M` and specified Fibonacci assumptions, as reflected in Step169's signature.

## Implemented functionality and evidence

| Function | Code | Status / exact scope |
|---|---|---|
| Full QR grid, universal `(0,0)` absorber, `0!=1` unit row | `compute/FiveUP_SquareRootOMC_And_KernelWeld_v1.lean`, `Step160_ReciprocalBitsetShearAndExactSpecies_v1.lean` (compute) | Direct definitions and reconstruction proofs, including zero-modulus conventions |
| Square-root quotient reciprocity | `compute/FiveUP_SquareRootOMC_And_KernelWeld_v1.lean` (`sqrt_quotient_reciprocity`, `qr_reflection`) | Complete remainder-preserving swap for `d>0` and `d²≤N` |
| Semiprime reciprocal zero cells and LPF horizon | Same module (`SemiprimeCertificate`, `semiprime_reciprocal_cells`, `semiprime_lower_owner_horizon`) | Exact certificates given ordered prime factors; not itself a factor-finding algorithm |
| MUR carry and parabola | Same module; compute Step160–163 (`secondSquareDisc`, lazy cascade, reciprocal shears) | Exact arithmetic identities and separately implemented computational search design |
| PseudoPrime / square absorption models A,B | Same module (`squareAbsorbedExponent`, `SquareShellWitness`, `PseudoPrimeA/B`) | Individual exponent split and species predicates; canonical global shell-rank equivalence needs stronger interface |
| Squareorial/cubeorial phase locks | Same module (`gradedHorizon`) and native Step145/170 | Divisibility-based modular period preservation and native powerful-core application |
| PrimeEX recursive factor/square/cube QR tests | Native `Step173_PrimeEXQuotientTowerExactSpeciesSquareCubeDecomposition_v1.lean` | Constructive `PEXCubeTower` and exact QR depth tests for a supplied base `q` |
| LPF, species and MUR welds | `FiveUP_SquareRootOMC_And_KernelWeld_v1.lean` | Explicit bridge theorems to native Steps 160,165,166 |
| 36-cell taxonomy / 26 active classes | Native Steps 165,169–172 | Finite certification and conditional witness dispatch; active cells partitioned as 10+4+6+6 |
| Semiprime factor search | compute Step160–163 and `fiveup_crystal_v13_kernel.c` | 27-prime masked staged search, square-discriminant filter, exact square-root/product check |
| Word-parallel Goldbach sieve, G4 mirror, W420 fold | `fiveup_reciprocal_zero_lab/murhpc_v15_kernel.c` + Python driver | Real C/OpenMP executable paths, with bounded benchmark logs |

## Priority corrections and extensions — edit existing files in place

### P0 — Generalize / guard G4 C reciprocal carry

**Source:** `fiveup_reciprocal_zero_lab/murhpc_v15_kernel.c`, also embedded in `compute/run_murhpc_v15_sieve_and_w420_benchmark.py` and alias `compute/Step165_MURHPCPrimorialLockG4MirrorAndW420Fold_v1.py`.

`bench_g4_reciprocal_carry_mirror(E,d,count)` uses `Q_E−Q_x−[r_x≠0]`, `r_y=(r_x=0?0:d−r_x)`. This specialized identity requires `E % d == 0`, `d>0`, `0≤x≤E`. The source's native Lean theorem `Step165_MURHPCPrimorialLockG4MirrorAndW420Fold_v1.g4_exact_reciprocal_carry_mirror_law` correctly assumes `E=d*K`.

**Specific regression:** `E=30,d=7,x=1` gives true `divmod(29,7)=(4,1)` while the specialized C shortcut gives `(3,6)`. Existing benchmark `E=420000000,d=420` satisfies the divisibility condition and is valid for that case.

**General algorithm, all valid residues:** Write `E=d*Q_E+r_E`, `x=d*Q_x+r_x`. If `r_x≤r_E`, then `Q_y=Q_E−Q_x`, `r_y=r_E−r_x`; otherwise `Q_y=Q_E−Q_x−1`, `r_y=d−(r_x−r_E)`. Carry subtraction requires range guards and overflow-safe unsigned arithmetic. Add independent per-cell comparisons instead of relying on an aggregate XOR checksum.

### P0 — Fix Step170 narrow-window commentary

**Source:** `Step170_SquareorialSecondFibonacciGearSQAUniquenessAndPowerfulCoreReduction_v1.lean` around lines 164–175.

The theorem correctly assumes `b−a < 2*q_min+1`. The preceding comment claims this follows from `b−a < 6*q_min`, which is a weaker window constraint. Counterexample: `q_min=3`, `a=9`, `b=25` gives width `16<18=6*q_min`, yet the window contains distinct prime squares `9` and `25`. Preserve the correct formal hypothesis, repair the comment, and carry the narrower window explicitly in consumers, or prove an additional placement restriction for a wider bound.

### P1 — Rename Step173's `SquarefreeThreePlus` rail

**Source:** `Step173_PrimeEXQuotientTowerExactSpeciesSquareCubeDecomposition_v1.lean` around lines 249–310.

`U_SquarefreeThreePlus` means `((N / minFac(N)) % minFac(N) != 0)` and the cofactor is composite. This certifies **LPF exponent exactly one**, while the cofactor can have squares at other primes. Example `N=75=3·5²`, `minFac(N)=3`, cofactor `25`, and `25%3=1`; this enters the rail although the cofactor is not squarefree. Suggested neutral identifier: `U_SingleLPFCompositeCofactor`, with a separate true squarefree sub-rail when required by species analysis. The current partition identity remains exact.

### P1 — Canonicalize Model B square shells

**Source:** `compute/FiveUP_SquareRootOMC_And_KernelWeld_v1.lean` around lines 261–298.

`SquareShellWitness N` presently records `N=core*shell²` alone. Add positive and squarefree-core invariants and exact uniqueness, and connect to native PrimeEX `v_p` and Step173 QR depth. Add a theorem expressing Model A rank as `sum_{p|N} ceil(v_p(N)/2)` and Model B rank as `omega(core)+1_{shell>1}` with canonical meaning. Keep `PseudoPrimeA` distinct from `PseudoPrimeB`.

### P1 — Connect QR factor search to a proved result contract

**Source:** compute Step160–163, `fiveup_crystal_v13_kernel.c`, `FiveUP_SquareRootOMC_And_KernelWeld_v1.lean`, native Step173.

The masked C cascade applies 7 register-resident small-prime masks, 20 lazy-stage masks, a square-discriminant filter, integer sqrt, and exact `P*Q=N` verification. For arbitrary `N`, a product witness only verifies factors; canonical semiprime factors additionally require either an input semiprime certificate or primality certificates for `P,Q`. Add a native end-to-end predicate: returned factors are >1 and multiply to N; if the input is semiprime, their sorted values coincide with LPF/GPF. Benchmarked runs should compare against trial LPF, Fermat, and Pollard rho at the same N and hardware configuration.

### P1 — Separate partial sieve survivors from fully certified Goldbach pairs

**Source:** `fiveup_reciprocal_zero_lab/murhpc_v15_kernel.c`, Python driver and `murhpc_v15_metrics.json`.

The v15 sieve holds a fixed `u128 pat128[17]` and 17 odd primes from 3 to 61. Its 1-billion-target result is accurately named `survivors_after_p61` in metrics: 15,287,329 survivors on 500M midpoint positions. Those survivors are **p≤61 wheel survivors**, not a primality-certified census at E=1e9. The small test examples through E=3720 have a sufficient square-root horizon for the chosen 17-prime set. Generalizing requires a resizable prime table and a final complete prime horizon or independent primality checks. Guard `num_primes<=17` until resized; respect configured CPU cap (≤6 threads where applicable).

### P1 — Remove OpenMP shared-variable races and check arithmetic domains

**Source:** `fiveup_crystal_v13_kernel.c` and `fiveup_crystal_opt_kernel.c`.

`volatile found` / `best_s` are inspected outside the critical section while threads update them inside it. C/OpenMP needs atomic/reduction or correctly synchronized shared reads and writes. Check `f*M0+tau`, `(A0+s)^2`, `4*N`, and `uint64` output casts against the stated 64-/128-bit bounds. Validate determinism and factor reconstruction in randomized repeated runs.

### P2 — Separate mathematical operation count from measured runtime

**Source:** `murhpc_v15_metrics.json`.

Historical v15 timing: G4 mirror 593.26ms vs 280.94ms (2.11× reported improvement) for the guarded aligned case. The W420 fold reduces arithmetic multiplications 256→15 per superblock but runs 43.25ms (direct) vs 596.09ms (folded) in the recorded fixture: approximately 13.8× slower in wall-clock time. Optimize aggregation/caching or retain direct mode on CPU, choosing by a measured crossover.

### P2 — Distinguish numeric identities from complete codec roundtrips

**Source:** compute Step161's `fiveupm_4096_witness_bit_compression` and compute codec catalogs.

The Step161 theorem proves numeric bit-budget equalities; the witness-recovery theorem assumes a valid cut-line record. A full 4096-bit input's 20-bit witness representation requires an explicit shared-context contract, encoder, decoder, and reconstruction theorem. The codec catalog has many useful abstract roundtrip contracts but should be paired with the actual file-format implementation and golden fixtures.

## Recommended local certification commands

From the **full `ES_Zeros` checkout**, preserving its current `lean-toolchain`, `lake-manifest.json`, and Mathlib cache:

```bash
lake build FiberSpaceESRHLibrary FiveUPComputeLibrary
lake env lean compute/FiveUP_SquareRootOMC_And_KernelWeld_v1.lean
lake env lean Step173_PrimeEXQuotientTowerExactSpeciesSquareCubeDecomposition_v1.lean
lake env lean Step170_SquareorialSecondFibonacciGearSQAUniquenessAndPowerfulCoreReduction_v1.lean
```

The files contain `#print axioms` for principal declarations; capture stdout and check for only the permitted imported classical axioms/constructs. For compute, compile/run C tests with `E%d=0` and `E%d!=0` fixtures, prime-square/semiprime/powerful composites and randomized factor certificates. The read-only bundle lacked the complete Mathlib environment, so no compile result is asserted in this report.

## Source/checkpoint observations

- A direct declaration comparison between the earlier `FiveUP_SquareRootReciprocity_SquareAbsorber_OMC_v1.lean` and newer compute weld identified all original symbols still represented (with `prime_square_shell` implemented as a `def` in the new version) and **four additional direct bridge theorems**.
- The November 5 audit SHA prefixes match the extracted Step170 (`0ba7bae...`), Step173 (`93c5e3f...`), and compute weld (`642b1c...`) bytes checked locally.
- The empirical Step160–172 report scans even `E` through 40,000 and displays 130 selected active-cell midpoint certificates across 26 cells. A finite corpus of certificates is separate from a universal `∀ M` proof of the required strict witness bound; Step169's master explicitly accepts `SpeciesWitnessCertificate M`.
- The independent arithmetic QR regression checked **661,750** valid square-root reciprocal cells for `N≤10,000`, with zero mismatches.

**Recommended path:** patch and strengthen the existing modules in place, preserving their theorem interfaces and native integration. Prioritize the C residue precondition, Step170 window description, Step173 species naming, Model B canonicality, and end-to-end factor-search certificates before adding more wrappers.
