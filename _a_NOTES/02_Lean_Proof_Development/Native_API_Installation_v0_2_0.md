# Native testing API 0.2.0

This additive service exposes the installed C3b/C4, Track C, and Track F ES12A arithmetic to Python. It installs three Lean files and a separate Python distribution, `murhpc-native-api`. It preserves the existing `murhpc_api.LeanHPC`, its service, the kernel source files, the Lake configuration, and default targets.

The baseline pins 417 accepted C4 sources, installed ES12A/ES12B sources, and the exact routing/toolchain/manifest from `FiberSpace-Oct8_Combined_v3`. The newer `FiberSpace-Oct8_Ref` has matching control files and all 20 currently reviewed API, C3b/C4, Track C, and Track F surfaces. The installer checks all 419 source pins on your machine. Additional research files are allowed because they are not imported by this service.

## Install and validate

Run these commands in the same Python environment used for your research scripts:

```bash
cd ~/Downloads
unzip MURHPC_Native_Testing_API_v0_2_0.zip
cd MURHPC_Native_Testing_API_v0_2_0
python3 install_native_api.py ~/Fork/FiberSpaceCombined --install --build --cpus 6
python3 -m pip install --no-deps dist/murhpc_native_api-0.2.0-py3-none-any.whl
python3 example_native_api.py ~/Fork/FiberSpaceCombined
python3 smoke_native.py ~/Fork/FiberSpaceCombined
python3 run_native_pilot.py ~/Fork/FiberSpaceCombined --midpoints 14,25,28,42,49,71,127 --output native-pilot-results.json
```

Successful acceptance creates `MURHPCNativeAPIReceipt.json` in the project and prints a build-results folder. Return that folder as one ZIP for the checkpoint record. The public client refuses to start without a PASS receipt and checks source, compiled project artifact, dependency and control-file fingerprints.

Both the client and acceptance runner allow **12,000,000,000 bytes of aggregate RSS per owned process group**, at most **6 CPUs**, and a **four-hour** wall-clock limit. This 12-GB allowance is the user's explicit update to the audit. It is decimal GB, not GiB. The client uses up to six available CPUs. Build scheduling defaults to one Lean worker to keep cold dependency rebuilds inside the RSS cap; this does not lower the six-CPU affinity ceiling. `--lean-threads 2` through `6` enables more build concurrency within the same enforced memory limit.

The installer builds only the required prerequisite modules and the additive service. It audits 21 relevant equality/kernel declarations and performs live protocol comparisons. It does not issue a new whole-kernel checkpoint or promote the external cumulative ES12C3 research proof into the kernel.

Local validation passed: the 231-module canonical import closure and new proof bodies were compiled in a single validation module, with zero errors or recovery placeholders; all 21 audited declarations used only permitted standard axioms. The actual Lean service then passed 1,047 live comparisons, seven Python guard tests passed, and the pilot runner passed for M=14,25,49. See `validation.json` and `validation/` for evidence. Normal separate-module Lake acceptance on your machine remains pending: the installer must pass before the public client starts. No host PASS receipt or compiled validation fixture is shipped.

## Python usage

```python
from murhpc_native_api import NativeLeanHPC

with NativeLeanHPC("~/Fork/FiberSpaceCombined", timeout=300) as api:
    print(api.health()["operations"])
    H = api.source_prefix_card(M=25, N=3)
    species = api.source_species_counts(M=25, N=3)
    U = api.trackc_capacity(M=25, N=3, S=(2,3,5,7,11,13))
    transfer = api.signed_owner_spectrum(25,3,28,3)
    print(H["card"], species["L"], U["capacity"])
    print(transfer["rise"], transfer["fall"], transfer["net"])
```

Each call executes Lean in a persistent process. Python converts exact integer strings to Python integers for the high-level methods. `api.request(op, **args)` exposes the raw JSON protocol and expects canonical decimal strings for integers. The only Python arithmetic implementations are explicitly labeled test oracles in `smoke_native.py`; the runtime client has no mathematical fallback.

`run_native_pilot.py` records H, L, species corrections, capacity, owner diagnostics, and signed transfers in one JSON file. It selects the smallest allowed strict cube cutoff for each midpoint. Use `--divisors 2,3,5,7,11,13` to specify proper-factor witnesses; this list is the actual set S passed to Lean. Counts come from the API. The pilot does not evaluate Goldbach status or certify first ownership.

Check `health.operations` before choosing operations. The client rejects unadvertised names. The original eight paired-arithmetic operations are also available through this new client, with their original `ownership_checked=false` semantics.

## New operations and canonical surfaces

| Operation | Lean surface / result |
|---|---|
| `signed_qr(n,d)` | `MURHPC.SignedQR.encode/decode`; signed Euclidean quotient and residual |
| `natural_qr(n,d)` | `FiveUP.UnitModular.qrEncode/qrDecode` |
| `wave_coordinate(q,j,Gamma,W,a,t)` | `MURHPC.ShearWave.coordinate` and canonical Wave value |
| `shear_transport(...,t,h)` | Coordinate-preserving `(j+h,t-h*Gamma)` |
| `wave_ray(...,t,k)` | Canonical `q`-step ray, with quotient change `k*W` |
| `wave_fiber(...,rho,lo,hi)` | Every canonical residual hit in the bounded signed interval; exact C3b PrefixMask count |
| `prefix_wave_mask(E,r,lo,hi,D, start=0,length=4096,segments=())` | C3b `query/segmentCount` over individual-prime affine divisibility tests; equality exceptions retained |
| `source_prefix_card(M,N)` | Exact finite lower-source projection of canonical `TrackC.sourceSmallPrimeClear` on both endpoints |
| `source_species_counts(M,N)` | Same source population partitioned using canonical ES12A `NamedSpeciesOf`; equality proof to `namedSpecies5UP` |
| `trackc_stage_cost(M,N,r,D=None,S=())` | Executable refinement proved equal to `factorCappedStageCost` |
| `trackc_capacity(M,N,D=None,S=())` | Executable refinement proved equal to `factorCappedCapacity` |
| `signed_owner_spectrum(M,N,M_next,N_next)` | Exact `ownerSpectrumCount/Rise/Fall`, zero-extended over the union of GPF stage supports |
| `arithmetic_signature(n)` | Canonical `omega5UP`, `bigOmega5UP`, support and exponent extraction |

`source_prefix_card.card` is the research `H` count. `source_species_counts.L` counts prime lower sources surviving the prefix on both endpoints. It also returns the separate mixed-semiprime and prime-square corrections. It is not a Goldbach count: composite complements can remain.

Capacity responses give the physical cofactor interval, raw/retained/excluded entries, resonance flag, capped cost, effective credit, actual owner count, and equality coordinates. Proper-factor tests preserve `n=s`. Exclusions are sets, so multiple witnesses remove an entry once. Resonance is capped after exclusion. Spectrum counts use **GPF**, not the separate LPF source classes; rise and fall are both retained, and net is a signed integer.

The PrefixMask window is the explicitly requested affine interval, not an automatically imposed physical domain. Query bounds clip to that stored interval. For physical Track C data use the stage/capacity endpoints, which impose the canonical physical inequalities.

## Initial testing bounds

- Source/capacity/spectrum targets: `3 <= M <= 4096`, `2 <= N <= 1024`, and strict `2*M < (N+1)^3`.
- Capacity cutoff: `0 <= D <= N`; divisor set at most 128 integers, each in `0..4096`.
- Finite fibers and PrefixMasks: at most 4096 stored positions; fiber modulus `1..4096`; PrefixMask cutoff at most 1024.
- Arithmetic signature: `0..8192`. Signed QR/Wave values allow 128-digit input integers.
- Page size retains the original maximum of 4096. JSON request frames are at most 4096 bytes.

These are deliberately bounded pilot operations. The existing research run through `M=1,000,000` cannot be sent unchanged to this version. A later gate can provide optimized, proof-connected counting for larger targets.

General signed Wave fiber queries accept noncoprime and zero steps and enumerate the exact bounded canonical residual predicate. The returned gcd/period/phase metadata is computed in Lean; the C4 symbolic inverse-fiber theorem retained in the audit has its original coprime hypothesis. PrimeEX is not exposed or claimed compiled; `arithmetic_signature` is the installed ES12A arithmetic projection.

## Module integration

The three additive files are:

```text
API/Lean/MURHPCNativeAPIArithmetic.lean
API/Lean/MURHPCNativeAPIService.lean
Verification/API/MURHPCNativeAPIAudit.lean
```

The installer emits their compiled arithmetic/service modules into the project's existing `.lake/build/lib/lean`. Other Lean modules can `import MURHPCNativeAPIArithmetic` after acceptance using the normal Lake environment. The sidecar does not edit Lake targets; rerun its installer after a cache clean. Do not import the executable service into another executable with its own `main`.

If a pin check fails, return the printed mismatch for review. The installer will not overwrite a changed kernel or silently weaken the baseline checks.
