# MURHPC Native API v0.3.0 — data contracts

**Status:** candidate until host `install_native_api.py --install --build` passes and a fresh `MURHPCNativeAPIReceipt.json` (version 0.3.0, `PASS`) is recorded. Run-time data are computed by Lean, not by the Python client.

## Compatibility

* Full v0.2.0 public operation inventory remains valid; the protocol envelope remains `murhpc-native-api-v1`.
* `health` advertises 25 operations and `version="0.3.0"`; `kernel_checkpoint` stays `FiberSpace-Oct8_Combined_v3_C4_ES12A`.
* `ownership_checked=false` stays unchanged. This release does not import standalone ES12C proofs or declare any unproved inequality.
* Requests and response numerical fields are canonical decimal strings on the wire. The `NativeLeanHPC` high-level client converts numeric strings to Python integers.

## `inverse_phase`

**Call:** `api.inverse_phase(q, j, Gamma, W, a, rho, u, v)` with signed integers and `q>0`, `0<=rho<q`, exact certificate `W*u+q*v=1`.

**Lean sources:** `MURHPC.ShearWave.inversePhase`, `inverseQuotient`, `coordinate`. No independent Python inverse.

**Result:** `q`, `rho`, `u`, `v`, `bezout_identity`, `phase`, `inverse_quotient`, `coordinate` (standard forward Wave `value,quotient,residual,t`), `phase_is_canonical`, `reconstruction_verified`, `canonical_surface`.

**Rejections:** invalid modulus, invalid residual, invalid certificate, noncanonical integer serialization. A valid wave can have no inverse certificate when `gcd(W,q) != 1`; use v0.2.0's general bounded `wave_fiber` in that situation.

## `primeex_qr_projection`

**Call:** `api.primeex_qr_projection(n, d)` with `n` natural and `d>0` natural.

**Lean source:** `FiveUP.UnitModular.qrEncode` / `qrDecode` twice.

**Result:** `n, modulus, Q, r, eQ, er, er_zero, decoded, primeex_full_available=false, canonical_surface`.

The two native QR layers are `(Q,r) = qrEncode(n,d)` and `(eQ,er) = qrEncode(Q,d)`. The `er_zero` flag states arithmetic divisibility of the quotient only. **It is not an installed PrimeEX prime-power/exponent certification**, and `eQ` is not automatically the `Nat.factorization` exponent. A full PrimeEX taxonomy requires separately accepted kernel definitions.

## `semiprime_witness`

**Call:** `api.semiprime_witness(M, N, p)` with `M,N` in `readTarget` domain and `2<=p<=M`.

**Lean sources:** native `Nat.minFac`, `Nat.Prime` and `MURHPC.NativeAPI.prefixSources`, reporting the geometric reflected endpoint `y=2*M-p`. No Python factorization.

**Result:** `M,N,p,E,complement,q,r,lower_source_prime,in_source_prefix,q_prime,r_prime,ordered_factors,factorization_exact,semiprime,square_case,above_prefix_cutoff,fresh_tail_membership_checked=false,ownership_checked=false,canonical_surface`.

The test `semiprime=true` means `q` and `r` are both prime, ordered, and multiply to `y`, including `q=r`. The endpoint **does not check membership in the canonical `freshTailBlocked` set** and does not claim the Track C first-owner theorem's hypotheses; it exposes the native arithmetic witness data.

## `source_pair_page`

**Call:** `api.source_pair_page(M,N,offset=0,limit=128)` under `readTarget` domain. `1<=limit<=128`, and offset must not exceed the finite source population.

**Lean sources:** `MURHPC.NativeAPI.prefixSources`, `TrackF.ES12A.NamedSpeciesOf` on *both* endpoints, and `Nat.Prime`.

**Result:** `M,N,E,population,total,offset,limit,rows,next_offset,canonical_surface`. Each row has `lower,upper,lower_prime,upper_prime,lower_species,upper_species` (species arrays of names from the accepted ES12A enumeration). `next_offset` is `null` at completion.

These are finite source/complement data for the existing prefix-safe population, not a Goldbach count, not an owner-multiplicity theorem, and not a relation between `capacity` and the pair classes.

## Resource and range limits

* 6 CPUs, aggregate RSS ≤12,000,000,000 bytes, ≤14,400 seconds.
* Lean toolchain locked to 4.35.0-rc3, installed source/import/dependency fingerprints preserved.
* `readTarget`: `3<=M<=4096`, `2<=N<=1024`, `2*M < (N+1)^3`. This is a strict cube cutoff for these endpoints.
* 128 decimal-digit signed Wave inputs; frame size ≤4096 bytes; API finite span limits retained.
* Full million-midpoint sweeps and proof-connected accelerated source counting are not in this version.

## Host acceptance to report

1. Any installer preflight error or a new `build-results/<timestamp>` directory.
2. 21 standard-foundation axiom reports, zero compilation errors and a PASS live-smoke run covering 25 operations.
3. A fresh version 0.3.0 `MURHPCNativeAPIReceipt.json` under the working project.
4. A successful `example_v03.py` and `smoke_native.py` after installing the v0.3.0 wheel.

Please return the build-results folder if compilation or testing fails. Do not substitute a Python mathematical fallback for missing Lean endpoints.
