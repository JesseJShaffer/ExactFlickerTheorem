# 5UP / FiberSpace Native Lean API Guide — v0.3.0

**Release status:** HOST ACCEPTED — PASS  
**Updated:** October 9, 2026  
**Python distribution:** `murhpc-native-api==0.3.0` / `murhpc_native_api.NativeLeanHPC`  
**Lean service:** `MURHPCNativeAPIService.lean` / protocol `murhpc-native-api-v1`  
**Kernel checkpoint reported by the service:** `FiberSpace-Oct8_Combined_v3_C4_ES12A`  
**Primary scope:** bounded, read-only native kernel arithmetic for research. This is a **data-access interface**, not a mathematical research report.

## 1. Acceptance and compatibility

The host acceptance receipt in `20261009T084626Z.zip` records a **PASS** on Lean **4.35.0-rc3**, completed **2026-10-09 08:53:40 UTC**, with **1,421 live checks**, **25 advertised operations**, **21 audited axiom reports**, and **12 successful build/validation stages** (zero reported compiler errors). A fresh `MURHPCNativeAPIReceipt.json` is required by the installed client. The 21 theorem reports use only `propext`, `Classical.choice`, and `Quot.sound`.

v0.3.0 upgrades the native-testing service from v0.2.0, preserving all **21 previous operations** and adding exactly four. The original `murhpc_api.LeanHPC` distribution/service is preserved separately; the new client lives under `murhpc_native_api`. The v0.3 package did **not** modify the existing canonical number-theory definitions, Lake configuration or dependency revisions.

The API reports `ownership_checked=false`, including for the original paired-family geometry. An exposed arithmetic witness does not automatically certify a first-owner theorem, fresh-tail membership, a universal capacity inequality or Goldbach/Twin-prime results.

## 2. Install and verify on the accepted Linux checkout

Use the same Python virtual environment as your research scripts:

```bash
cd ~/Downloads
unzip -o MURHPC_Native_Testing_API_v0_3_0.zip
cd MURHPC_Native_Testing_API_v0_3_0

python3 install_native_api.py ~/Fork/FiberSpaceCombined --install --build --cpus 6
python3 -m pip install --upgrade --force-reinstall --no-deps \
  dist/murhpc_native_api-0.3.0-py3-none-any.whl

python3 example_v03.py ~/Fork/FiberSpaceCombined
python3 smoke_native.py ~/Fork/FiberSpaceCombined
```

For an already accepted installation, do not reinstall just to read data. Start a guarded process with `NativeLeanHPC`; it validates its receipt, pinned sources, dependencies, and compiled artifact fingerprints on startup. The installer supports up to six CPUs and defaults to **one build worker**; increase build concurrency with `--lean-threads 2`–`6` only while respecting the overall 12-GB cap. The current client supports **`backend="interpreter"` only**.

**Upgrade/rollback:** the installer requires an accepted v0.2.0 or v0.3.0 receipt. The initial upgrade backs up the previous additive API files, receipt and compiled service to `upgrade-backups/<timestamp>`. Use `rollback_native_api.py` with the actual printed backup path if rollback is needed; do not reset canonical kernel sources or patched dependencies casually.

## 3. Python quick start

```python
from murhpc_native_api import NativeLeanHPC

with NativeLeanHPC("~/Fork/FiberSpaceCombined", timeout=300) as api:
    print(api.health()["version"])
    print(api.health()["operations"])
    H = api.source_prefix_card(M=25, N=3)
    species = api.source_species_counts(M=25, N=3)
    capacity = api.trackc_capacity(M=25, N=3)
    print(H["card"], species["L"], capacity["capacity"])
```

The following four calls exercise the v0.3.0 additions:

```python
with NativeLeanHPC("~/Fork/FiberSpaceCombined", timeout=300) as api:
    inverse = api.inverse_phase(5, 0, 2, 2, 3, 0, 3, -1)
    qr = api.primeex_qr_projection(36, 3)
    witness = api.semiprime_witness(42, 4, 35)
    page = api.source_pair_page(42, 4, offset=0, limit=3)
```

The high-level `NativeLeanHPC` methods call **Lean**; no Python arithmetic fallback is used to produce research results. `api.request(op, **args)` exposes the raw JSON protocol and requires decimal-string integer arguments. Legacy methods return frozen dataclasses (`Bezout`, `Bounds`, `Family`, `Point`, `Page`); native methods return dictionaries recursively decoded to Python integer values. `health()` returns a dictionary including numeric policy values as **strings**.

## 4. Public operation inventory

| Operation | Introduced | Category | Description |
|---|---|---|---|
| `health` | 0.1.0 | service | Runtime status, 25-operation capability discovery and resource-contract handshake. |
| `bezout` | 0.1.0 | paired geometry | Compute a native Bézout certificate for positive integers. |
| `affine_bounds` | 0.1.0 | paired geometry | Native finite affine interval bounds. |
| `paired_family` | 0.1.0 | paired geometry | Return a native paired affine-family descriptor. |
| `family_point` | 0.1.0 | paired geometry | Evaluate one parameter of the paired family. |
| `family_page` | 0.1.0 | paired geometry | Page through a complete or odd-only paired family. |
| `parameter_at` | 0.1.0 | paired geometry | Map an index into an affine parameter k. |
| `parameter_index` | 0.1.0 | paired geometry | Map an affine parameter into its index. |
| `signed_qr` | 0.2.0 | modular | Signed Euclidean quotient and canonical nonnegative remainder. |
| `natural_qr` | 0.2.0 | modular | Natural-number quotient, remainder and exact reconstruction. |
| `wave_coordinate` | 0.2.0 | wave shear | Native modular Wave coordinate and represented value. |
| `shear_transport` | 0.2.0 | wave shear | Native signed coordinate-preserving Shear transport. |
| `wave_ray` | 0.2.0 | wave shear | Native q-step ray (t -> t+k*q). |
| `wave_fiber` | 0.2.0 | wave shear | Enumerate and count every residual hit in a bounded signed parameter interval. |
| `prefix_wave_mask` | 0.2.0 | prefix | C3b native finite PrefixMask on a caller-chosen signed affine window. |
| `source_prefix_card` | 0.2.0 | source species | Count and enumerate canonical prefix-safe physical lower sources on both endpoints. |
| `source_species_counts` | 0.2.0 | source species | Partition canonical lower-source population by exact ES12A arithmetic species. |
| `trackc_stage_cost` | 0.2.0 | trackc | Native factor-capped Track C stage cost and owner diagnostics. |
| `trackc_capacity` | 0.2.0 | trackc | Native summed factor-capped capacity over canonical GPF stage support. |
| `signed_owner_spectrum` | 0.2.0 | trackc | Native signed GPF owner-spectrum changes between two targets. |
| `arithmetic_signature` | 0.2.0 | source species | Native prime support and exponent profile with ES12A named arithmetic species. |
| `inverse_phase` | 0.3.0 | wave shear | Native inverse phase and inverse quotient from an explicit Bézout certificate. |
| `primeex_qr_projection` | 0.3.0 | modular | Native two-stage quotient/remainder projection of n using the same modulus d. |
| `semiprime_witness` | 0.3.0 | witness | Expose a native semiprime factorization witness for the physical reflected complement 2*M-p. |
| `source_pair_page` | 0.3.0 | source species | Page canonical prefix-safe lower sources with reflected complement primality and ES12A named species. |

### Exact public names

`health()['operations']` is authoritative. The guide's JSON companion includes the same ordered inventory, full signatures, required and optional arguments, return field lists, and canonical Lean surfaces.

## 5. Resource and request policy

| Limit | Enforced value |
|---|---|
| CPU affinity | At most 6 CPUs |
| Aggregate Lean process-group RSS | 12,000,000,000 bytes (decimal 12 GB) |
| Session wall time | 14,400 seconds (4 hours) |
| Per-request timeout | Default 120 seconds; valid `0 < timeout <= 14400` |
| Platform | Linux with `/proc`, `sched_setaffinity`, `taskset`, and `lake` |
| Request JSON-line frame | At most 4,096 bytes |
| Maximum signed integer input | 128 decimal digits |
| Maximum response JSON line | 8 MiB |
| readTarget | `3 <= M <= 4096`, `2 <= N <= 1024`, `2*M < (N+1)^3` |
| Finite Wave/PrefixMask position span | At most 4,096 |
| Wave fiber modulus | `1 <= q <= 4096` |
| PrefixMask cutoff | `D <= 1024` |
| Track C cutoff | `0 <= D <= N` |
| Stage factor `r` | `2 <= r <= 8192` |
| Source-complement page size | 1 to 128 |
| Arithmetic signature input | `0 <= n <= 8192` |

All integers on the JSON wire are **canonical decimal strings**. The high-level Python client rejects `bool` and `float` where an integer is expected. Empty signed intervals return empty finite populations when supported. Oversized intervals and malformed inputs are rejected rather than silently truncated.

### Protocol contract

Request, on one line:

```json
{"protocol":"murhpc-native-api-v1","id":"1","op":"source_prefix_card","args":{"M":"25","N":"3"}}
```

Successful response, on one line:

```json
{"protocol":"murhpc-native-api-v1","id":"1","ok":true,"result":{"M":"25","N":"3","E":"50","card":"5","physical_lower":"2","physical_upper":"25","sources":["3","7","13","19","25"],"equality_sources":["3"],"canonical_surface":"TrackC.sourceSmallPrimeClear; paired finite lower-source projection"}}
```

A rejected request returns `ok:false` and `error:{"code":"invalid_request","message":"..."}`. The client distinguishes `LeanAPIError` (rejected input), `ProtocolError` (malformed/unexpected service response), and `BackendError` (startup, receipt/fingerprint, timeout, RSS or process failure). The interface uses **stdin/stdout**, not an HTTP server or network port.

## 6. Endpoint reference

All positional signatures below are Python signatures. In raw JSON requests, optional parameters handled by the Python wrapper must be supplied explicitly where the service expects them.

### `health` — Runtime status, 25-operation capability discovery and resource-contract handshake.

**Call:** `api.health()`  
**Added:** v0.1.0  
**Arguments:** none  
**Returns:** dict — `backend`, `version`, `kernel_checkpoint`, `scope`, `rss_limit_bytes`, `cpu_limit`, `max_session_seconds`, `ownership_checked`, `operations`.  
**Lean surface(s):** `MURHPC.NativeAPI.Service.dispatch`.  
**Contract notes:** health returns the raw result dictionary. Its numeric policy strings are not automatically decoded. Use health()['operations'] as the authoritative operation inventory.

### `bezout` — Compute a native Bézout certificate for positive integers.

**Call:** `api.bezout(q, s)`  
**Added:** v0.1.0  
**Arguments:** `q` (nonnegative integer / Python int; >0); `s` (nonnegative integer / Python int; >0)  
**Returns:** Bezout dataclass — `q`, `s`, `gcd`, `u`, `v`, `identity`.  
**Lean surface(s):** `MURHPC.PairedOwnerBezout.bezoutLeft`, `MURHPC.PairedOwnerBezout.bezoutRight`.  
**Contract notes:** identity = q*u + s*v = gcd(q,s).

### `affine_bounds` — Native finite affine interval bounds.

**Call:** `api.affine_bounds(lower, upper, c, d)`  
**Added:** v0.1.0  
**Arguments:** `lower` (signed decimal integer / Python int); `upper` (signed decimal integer / Python int); `c` (signed decimal integer / Python int); `d` (signed decimal integer / Python int; >0)  
**Returns:** Bounds dataclass — `lower`, `upper`, `count`.  
**Lean surface(s):** `MURHPC.PythonAPI.interval`.  

### `paired_family` — Return a native paired affine-family descriptor.

**Call:** `api.paired_family(E, q, s, *, a0=None, b0=None)`  
**Added:** v0.1.0  
**Arguments:** `E` (signed decimal integer / Python int; even and >=6); `q` (nonnegative integer / Python int; odd and >=3); `s` (nonnegative integer / Python int; odd and >=3); `a0` (optional signed decimal integer / Python int; must accompany b0; q*a0+s*b0=E); `b0` (optional signed decimal integer / Python int; must accompany a0)  
**Returns:** Family dataclass — `branch`, `E`, `M`, `q`, `s`, `a0`, `b0`, `endpoint_step`, `lower`, `upper`, `count`, `k_parity`, `index_parity`, `first_odd_k`, `odd_count`, `ownership_checked`.  
**Lean surface(s):** `MURHPC.PairedOwnerBezout.baseLeft/baseRight`, `MURHPC.PythonAPI.interval`.  
**Contract notes:** When q=s, q must divide E; when distinct, gcd(q,s)=1. q and s are not primality tested. ownership_checked is false.

### `family_point` — Evaluate one parameter of the paired family.

**Call:** `api.family_point(E, q, s, k, *, a0=None, b0=None)`  
**Added:** v0.1.0  
**Arguments:** `E` (signed decimal integer / Python int; even and >=6); `q` (nonnegative integer / Python int; odd and >=3); `s` (nonnegative integer / Python int; odd and >=3); `k` (signed decimal integer / Python int); `a0` (optional signed decimal integer / Python int; must accompany b0; q*a0+s*b0=E); `b0` (optional signed decimal integer / Python int; must accompany a0)  
**Returns:** Point dataclass — `k`, `a`, `b`, `left`, `right`, `radius`, `index`, `physical`, `odd`, `odd_physical`.  
**Lean surface(s):** `MURHPC.PairedOwnerBezout.samePoint/distinctPoint`.  
**Contract notes:** A point may be nonphysical and index may be null; it does not certify first ownership.

### `family_page` — Page through a complete or odd-only paired family.

**Call:** `api.family_page(E, q, s, *, offset=0, limit=256, odd_only=True, a0=None, b0=None)`  
**Added:** v0.1.0  
**Arguments:** `E` (signed decimal integer / Python int; even and >=6); `q` (nonnegative integer / Python int; odd and >=3); `s` (nonnegative integer / Python int; odd and >=3); `a0` (optional signed decimal integer / Python int; must accompany b0; q*a0+s*b0=E); `b0` (optional signed decimal integer / Python int; must accompany a0); `offset` (nonnegative integer / Python int; default 0; <= selected count); `limit` (nonnegative integer / Python int; default 256; 1..4096); `odd_only` (boolean; default true)  
**Returns:** Page dataclass — `family`, `offset`, `total`, `points`, `next_offset`.  
**Lean surface(s):** `MURHPC.PythonAPI.oddAt/parameterAt`, `MURHPC.PairedOwnerBezout.samePoint/distinctPoint`.  
**Contract notes:** Result family is a Family object, points are Point objects, next_offset=None when complete. iter_family(...) is a Python convenience generator, not a separate service operation.

### `parameter_at` — Map an index into an affine parameter k.

**Call:** `api.parameter_at(lower, n)`  
**Added:** v0.1.0  
**Arguments:** `lower` (signed decimal integer / Python int); `n` (nonnegative integer / Python int)  
**Returns:** int (k) — `k`.  
**Lean surface(s):** `MURHPC.PythonAPI.parameterAt`.  

### `parameter_index` — Map an affine parameter into its index.

**Call:** `api.parameter_index(lower, k)`  
**Added:** v0.1.0  
**Arguments:** `lower` (signed decimal integer / Python int); `k` (signed decimal integer / Python int; k>=lower)  
**Returns:** int (index) — `index`.  
**Lean surface(s):** `MURHPC.PythonAPI.parameterIndex`.  

### `signed_qr` — Signed Euclidean quotient and canonical nonnegative remainder.

**Call:** `api.signed_qr(n, d)`  
**Added:** v0.2.0  
**Arguments:** `n` (signed decimal integer / Python int); `d` (signed decimal integer / Python int; >0)  
**Returns:** dict — `n`, `d`, `quotient`, `residual`, `decoded`.  
**Lean surface(s):** `MURHPC.SignedQR.encode/decode`.  
**Contract notes:** The decoded value equals n even for negative n.

### `natural_qr` — Natural-number quotient, remainder and exact reconstruction.

**Call:** `api.natural_qr(n, d)`  
**Added:** v0.2.0  
**Arguments:** `n` (nonnegative integer / Python int); `d` (nonnegative integer / Python int; >0)  
**Returns:** dict — `n`, `d`, `quotient`, `residual`, `decoded`.  
**Lean surface(s):** `FiveUP.UnitModular.qrEncode/qrDecode`.  

### `wave_coordinate` — Native modular Wave coordinate and represented value.

**Call:** `api.wave_coordinate(q, j, Gamma, W, a, t)`  
**Added:** v0.2.0  
**Arguments:** `q` (signed decimal integer / Python int; positive modulus); `j` (signed decimal integer / Python int); `Gamma` (signed decimal integer / Python int); `W` (signed decimal integer / Python int); `a` (signed decimal integer / Python int); `t` (signed decimal integer / Python int)  
**Returns:** dict — `value`, `quotient`, `residual`, `t`.  
**Lean surface(s):** `MURHPC.ShearWave.coordinate`, `MURHPC.PairedOwnerCoordinates.waveValue`.  

### `shear_transport` — Native signed coordinate-preserving Shear transport.

**Call:** `api.shear_transport(q, j, Gamma, W, a, t, h)`  
**Added:** v0.2.0  
**Arguments:** `q` (signed decimal integer / Python int; positive modulus); `j` (signed decimal integer / Python int); `Gamma` (signed decimal integer / Python int); `W` (signed decimal integer / Python int); `a` (signed decimal integer / Python int); `t` (signed decimal integer / Python int); `h` (signed decimal integer / Python int)  
**Returns:** dict — `before`, `after`, `j`, `t`, `coordinate_preserved`.  
**Lean surface(s):** `MURHPC.ShearWave.segment_transport (verified identity)`, `MURHPC.ShearWave.coordinate`.  
**Contract notes:** The transport (j,t)->(j+h,t-h*Gamma) preserves represented value; it is not physical endpoint translation.

### `wave_ray` — Native q-step ray (t -> t+k*q).

**Call:** `api.wave_ray(q, j, Gamma, W, a, t, k)`  
**Added:** v0.2.0  
**Arguments:** `q` (signed decimal integer / Python int; positive modulus); `j` (signed decimal integer / Python int); `Gamma` (signed decimal integer / Python int); `W` (signed decimal integer / Python int); `a` (signed decimal integer / Python int); `t` (signed decimal integer / Python int); `k` (signed decimal integer / Python int)  
**Returns:** dict — `before`, `after`, `quotient_delta`, `phase_step`, `ray_kind`.  
**Lean surface(s):** `MURHPC.ShearWave.coordinate_ray`, `MURHPC.ShearWave.coordinate`.  
**Contract notes:** quotient_delta is k*W; ray_kind is q_step.

### `wave_fiber` — Enumerate and count every residual hit in a bounded signed parameter interval.

**Call:** `api.wave_fiber(q, j, Gamma, W, a, rho, lo, hi)`  
**Added:** v0.2.0  
**Arguments:** `q` (signed decimal integer / Python int; positive modulus); `j` (signed decimal integer / Python int); `Gamma` (signed decimal integer / Python int); `W` (signed decimal integer / Python int); `a` (signed decimal integer / Python int); `rho` (signed decimal integer / Python int; 0<=rho<q); `lo` (signed decimal integer / Python int); `hi` (signed decimal integer / Python int)  
**Returns:** dict — `lo`, `hi`, `span`, `gcd`, `period`, `phase`, `solvable`, `count`, `points`.  
**Lean surface(s):** `MURHPC.NativeAPI.waveFiberCount`, `MURHPC.ShearWave.residual`, `MURHPC.FiniteOwnerPrefix (bounded count refinement)`.  
**Contract notes:** q<=4096 and max(hi-lo+1,0)<=4096. phase is the first matching phase in the native period (or null); all requested hits appear in points. Allows noncoprime or zero-step Wave configurations; inverse_phase has a separate gcd-one certificate requirement.

### `prefix_wave_mask` — C3b native finite PrefixMask on a caller-chosen signed affine window.

**Call:** `api.prefix_wave_mask(E, r, lo, hi, D, *, start=0, length=4096, segments=())`  
**Added:** v0.2.0  
**Arguments:** `E` (signed decimal integer / Python int); `r` (signed decimal integer / Python int; >0); `lo` (signed decimal integer / Python int); `hi` (signed decimal integer / Python int); `D` (nonnegative integer / Python int; <=1024); `start` (nonnegative integer / Python int; default 0; <=4096); `length` (nonnegative integer / Python int; default 4096; <=4096); `segments` (list or tuple of up to 128 natural lengths each <=4096; default empty)  
**Returns:** dict — `lo`, `hi`, `span`, `query`, `segment_count`, `segment_sum`, `cutoff`, `primes`, `bits`, `equality_indices`.  
**Lean surface(s):** `MURHPC.FiniteOwnerPrefix.buildWindow/query/segmentCount`, `FiveUP.UnitModular.TrackC.sourceWheelPrimes`, `MURHPC.NativeAPI.prefixWaveBits`.  
**Contract notes:** max(hi-lo+1,0)<=4096; counts clip against stored mask. This is a native finite mask of the specified affine divisibility predicate, not automatic first-owner certification. segment_sum is the sum of lengths supplied by the caller; do not confuse it with the counted bit total.

### `source_prefix_card` — Count and enumerate canonical prefix-safe physical lower sources on both endpoints.

**Call:** `api.source_prefix_card(M, N)`  
**Added:** v0.2.0  
**Arguments:** `M` (nonnegative integer / Python int; 3..4096); `N` (nonnegative integer / Python int; 2..1024; requires 2*M < (N+1)^3)  
**Returns:** dict — `M`, `N`, `E`, `card`, `physical_lower`, `physical_upper`, `sources`, `equality_sources`, `canonical_surface`.  
**Lean surface(s):** `MURHPC.NativeAPI.prefixSources`, `FiveUP.UnitModular.TrackC.sourceSmallPrimeClear`.  
**Contract notes:** Defines H in the pilot; physical lower window 2..M; not a prime-pair count.

### `source_species_counts` — Partition canonical lower-source population by exact ES12A arithmetic species.

**Call:** `api.source_species_counts(M, N)`  
**Added:** v0.2.0  
**Arguments:** `M` (nonnegative integer / Python int; 3..4096); `N` (nonnegative integer / Python int; 2..1024; requires 2*M < (N+1)^3)  
**Returns:** dict — `M`, `N`, `H`, `L`, `composite`, `mixed_semiprime`, `prime_square`, `counts`, `equality_sources`, `canonical_surface`, `external_es12c_imported`.  
**Lean surface(s):** `MURHPC.NativeAPI.speciesSources`, `FiveUP.TrackF.ExactSpecies.NamedSpeciesOf`.  
**Contract notes:** L is prime lower-source count within H; counts contains all nine named species. external_es12c_imported=false; this does not import standalone ES12C results.

### `trackc_stage_cost` — Native factor-capped Track C stage cost and owner diagnostics.

**Call:** `api.trackc_stage_cost(M, N, r, *, D=None, S=())`  
**Added:** v0.2.0  
**Arguments:** `M` (nonnegative integer / Python int; 3..4096); `N` (nonnegative integer / Python int; 2..1024; requires 2*M < (N+1)^3); `r` (nonnegative integer / Python int; 2..8192); `D` (nonnegative integer / Python int; default N; 0<=D<=N); `S` (list or tuple of up to 128 naturals each <=4096; default empty)  
**Returns:** dict — `r`, `physical_lower`, `physical_upper`, `physical_count`, `in_owner_support`, `resonant`, `raw`, `excluded`, `retained`, `raw_capped`, `cost`, `effective_credit`, `actual_owner`, `retained_multipliers`, `equality_multipliers`.  
**Lean surface(s):** `FiveUP.UnitModular.TrackC.factorCappedStageCost`, `MURHPC.NativeAPI.stageCost (proved equal to canonical)`, `MURHPC.NativeAPI.spectrumCount`.  
**Contract notes:** S is de-duplicated as a finite set; r need not be in the owner support; check in_owner_support. Cost includes resonance capping: cost need not equal len(retained_multipliers). effective_credit=raw_capped-cost; actual_owner follows GPF owner convention.

### `trackc_capacity` — Native summed factor-capped capacity over canonical GPF stage support.

**Call:** `api.trackc_capacity(M, N, *, D=None, S=())`  
**Added:** v0.2.0  
**Arguments:** `M` (nonnegative integer / Python int; 3..4096); `N` (nonnegative integer / Python int; 2..1024; requires 2*M < (N+1)^3); `D` (nonnegative integer / Python int; default N; 0<=D<=N); `S` (list or tuple of up to 128 naturals each <=4096; default empty)  
**Returns:** dict — `M`, `N`, `D`, `S`, `capacity`, `stages`, `canonical_surface`, `owner_convention`, `strict_capacity_proved`.  
**Lean surface(s):** `FiveUP.UnitModular.TrackC.factorCappedCapacity`, `MURHPC.NativeAPI.capacity (proved equal to canonical)`.  
**Contract notes:** stages contains stage-cost objects; owner_convention=GPF. strict_capacity_proved=false; capacity need not equal counts of composite complements or retained multipliers.

### `signed_owner_spectrum` — Native signed GPF owner-spectrum changes between two targets.

**Call:** `api.signed_owner_spectrum(M, N, M_next, N_next)`  
**Added:** v0.2.0  
**Arguments:** `M` (nonnegative integer / Python int; 3..4096); `N` (nonnegative integer / Python int; 2..1024; requires 2*M < (N+1)^3); `M_next` (nonnegative integer / Python int; 3..4096); `N_next` (nonnegative integer / Python int; 2..1024; requires 2*M_next < (N_next+1)^3)  
**Returns:** dict — `M`, `N`, `M_next`, `N_next`, `rise`, `fall`, `distance`, `net`, `stages`, `owner_convention`, `canonical_surface`.  
**Lean surface(s):** `FiveUP.UnitModular.TrackC.ownerSpectrumCount/Rise/Fall`, `MURHPC.NativeAPI.spectrumRise/spectrumFall`.  
**Contract notes:** Stages range over the union of old and next GPF stage supports. net=rise-fall and distance=rise+fall; stage deltas are signed.

### `arithmetic_signature` — Native prime support and exponent profile with ES12A named arithmetic species.

**Call:** `api.arithmetic_signature(n)`  
**Added:** v0.2.0  
**Arguments:** `n` (nonnegative integer / Python int; 0..8192)  
**Returns:** dict — `n`, `omega`, `big_omega`, `species`, `exponent_profile`, `primeex_available`.  
**Lean surface(s):** `FiveUP.TrackF.ExactSpecies.omega5UP/bigOmega5UP`, `nativePrimeSupport/nativeExponentValue`, `NamedSpeciesOf`.  
**Contract notes:** exponent_profile rows carry prime and exponent. primeex_available=false: not the full proposed PrimeEX signature.

### `inverse_phase` — Native inverse phase and inverse quotient from an explicit Bézout certificate.

**Call:** `api.inverse_phase(q, j, Gamma, W, a, rho, u, v)`  
**Added:** v0.3.0  
**Arguments:** `q` (signed decimal integer / Python int; positive modulus); `j` (signed decimal integer / Python int); `Gamma` (signed decimal integer / Python int); `W` (signed decimal integer / Python int); `a` (signed decimal integer / Python int); `rho` (signed decimal integer / Python int; 0<=rho<q); `u` (signed decimal integer / Python int); `v` (signed decimal integer / Python int)  
**Returns:** dict — `q`, `rho`, `u`, `v`, `bezout_identity`, `phase`, `inverse_quotient`, `coordinate`, `phase_is_canonical`, `reconstruction_verified`, `canonical_surface`.  
**Lean surface(s):** `MURHPC.ShearWave.inversePhase/inverseQuotient`, `MURHPC.ShearWave.coordinate`.  
**Contract notes:** Requires W*u+q*v=1; callers supply u,v, the service does not search for a certificate. If gcd(W,q) != 1 an identity of 1 does not exist; use bounded wave_fiber. coordinate is native value, quotient, residual, phase t.

### `primeex_qr_projection` — Native two-stage quotient/remainder projection of n using the same modulus d.

**Call:** `api.primeex_qr_projection(n, d)`  
**Added:** v0.3.0  
**Arguments:** `n` (nonnegative integer / Python int); `d` (nonnegative integer / Python int; >0)  
**Returns:** dict — `n`, `modulus`, `Q`, `r`, `eQ`, `er`, `er_zero`, `decoded`, `primeex_full_available`, `canonical_surface`.  
**Lean surface(s):** `FiveUP.UnitModular.qrEncode/qrDecode applied twice`.  
**Contract notes:** (Q,r)=qrEncode(n,d); (eQ,er)=qrEncode(Q,d). er_zero means d divides Q; eQ is not automatically a verified prime-exponent depth. primeex_full_available=false; this is not a complete PrimeEX prime-power certification.

### `semiprime_witness` — Expose a native semiprime factorization witness for the physical reflected complement 2*M-p.

**Call:** `api.semiprime_witness(M, N, p)`  
**Added:** v0.3.0  
**Arguments:** `M` (nonnegative integer / Python int; 3..4096); `N` (nonnegative integer / Python int; 2..1024; requires 2*M < (N+1)^3); `p` (nonnegative integer / Python int; 2<=p<=M)  
**Returns:** dict — `M`, `N`, `p`, `E`, `complement`, `q`, `r`, `lower_source_prime`, `in_source_prefix`, `q_prime`, `r_prime`, `ordered_factors`, `factorization_exact`, `semiprime`, `square_case`, `above_prefix_cutoff`, `fresh_tail_membership_checked`, `ownership_checked`, `canonical_surface`.  
**Lean surface(s):** `Lean Nat.minFac`, `Lean Nat.Prime`, `MURHPC.NativeAPI.prefixSources`.  
**Contract notes:** semiprime means both factors q,r are prime, q<=r, and q*r=complement; diagonal prime squares count as semiprime. fresh_tail_membership_checked=false and ownership_checked=false. In-source-prefix is reported, not assumed; a physical lower p need not belong to H.

### `source_pair_page` — Page canonical prefix-safe lower sources with reflected complement primality and ES12A named species.

**Call:** `api.source_pair_page(M, N, *, offset=0, limit=128)`  
**Added:** v0.3.0  
**Arguments:** `M` (nonnegative integer / Python int; 3..4096); `N` (nonnegative integer / Python int; 2..1024; requires 2*M < (N+1)^3); `offset` (nonnegative integer / Python int; default 0; <=4096 and <= total); `limit` (nonnegative integer / Python int; default 128; 1..128)  
**Returns:** dict — `M`, `N`, `E`, `population`, `total`, `offset`, `limit`, `rows`, `next_offset`, `canonical_surface`.  
**Lean surface(s):** `MURHPC.NativeAPI.prefixSources`, `FiveUP.TrackF.ExactSpecies.NamedSpeciesOf`, `Lean Nat.Prime`.  
**Contract notes:** Each row has lower,upper,lower_prime,upper_prime,lower_species,upper_species. next_offset is null after final page. It does not assert Goldbach success, owner multiplicity, or a relationship between capacity and pair classes.

## 7. Detailed v0.3.0 additions and limitations

**`inverse_phase`:** callers supply a canonical residual and a verified Bézout certificate `W*u + q*v = 1`; the native service evaluates `ShearWave.inversePhase` and `inverseQuotient` and returns `phase`, `inverse_quotient`, the native forward coordinate, `phase_is_canonical` and `reconstruction_verified`. For general noncoprime Wave configurations use bounded `wave_fiber` rather than assuming a certificate exists.

**`primeex_qr_projection`:** the exact computation is

```text
(Q, r)   = qrEncode(n, d)
(eQ, er) = qrEncode(Q, d)
```

Thus `er_zero` indicates **divisibility of Q by d**, not automatically the exponent of a prime factor in n. `primeex_full_available=false` is deliberate and correct.

**`semiprime_witness`:** accepts a physical lower source `p`, computes `y=2*M-p`, and reports `q=minFac(y)`, `r=y/q` with primality, ordering and reconstruction flags. `semiprime=true` means `q` and `r` are both prime and multiply to `y`, including square `q=r`. `in_source_prefix` is checked; `fresh_tail_membership_checked=false` and `ownership_checked=false` mean **no canonical first-ownership or fresh-tail membership certificate** is delivered.

**`source_pair_page`:** page records are drawn only from the kernel's prefix-safe lower-source set, each with `lower`, `upper`, `lower_prime`, `upper_prime`, and two arrays `lower_species`, `upper_species`. The nine allowed species tags are:

`below_two`, `prime`, `mixed_semiprime`, `prime_square`, `three_factor_squarefree`, `squarelike_three`, `prime_cube`, `higher_squarefree_complex`, `higher_repeated_prime_complex`.

The page is not the full unrestricted midpoint space and does not make Goldbach or capacity/owner assertions. Use the next-offset protocol to finish the domain:

```python
from murhpc_native_api import NativeLeanHPC
with NativeLeanHPC("~/Fork/FiberSpaceCombined") as api:
    offset = 0
    while True:
        result = api.source_pair_page(42, 4, offset=offset, limit=128)
        for row in result["rows"]:
            print(row)
        if result["next_offset"] is None:
            break
        offset = result["next_offset"]
```

## 8. Exactness and interpretation rules for researchers

1. `H` in `source_prefix_card` counts the canonical **paired prefix-safe** lower sources; `L` in `source_species_counts` counts the prime members of that same lower population. The source list may contain composites. `source_pair_page` additionally classifies the *upper* endpoint.
2. `trackc_stage_cost` and `trackc_capacity` use **factor-capped** Track C definitions. Resonance and proper-factor exclusions can make `cost` differ from `retained`, and a capacity figure is **not** a count of actual owner points by definition. `strict_capacity_proved=false` is material.
3. `signed_owner_spectrum` uses **GPF owner stages**, the union of old and new supports, and signed deltas. Do not substitute LPF classes for these owner counts.
4. `prefix_wave_mask` is the stated finite affine mask, not a certified first-owner mask unless the canonical underlying predicate matches that contract. The reported `equality_indices` are retained.
5. `paired_family`/`family_point` may include nonphysical parameters and do not automatically perform primality checks or first-owner certification.
6. The API has **no** runtime mathematical fallback outside Lean, but the Python test suite may use independent comparison oracles. A separate exploratory script's `FAIL` on a proposed identity is **not** an API error absent disagreement with the documented native definition.

## 9. Installation integrity and validation evidence

- **Acceptance receipt:** `~/Fork/FiberSpaceCombined/MURHPCNativeAPIReceipt.json` must have v0.3.0 `PASS` and the reviewed baseline hash.
- **Fingerprint gates:** pinned canonical source and control files, three additive API Lean files, nine dependency revisions (including reviewed tracked changes), and compiled project artifacts.
- **Acceptance workflow:** seven prerequisite modules, arithmetic adapter, service, 21 theorem axiom reports, live Lean smoke tests, fresh receipt.
- **Host archive:** `20261009T084626Z.zip` contains `acceptance.json`, `live_checks.json`, `stages.json`, 12 stage logs. The receipt status is `PASS`; all 12 stages exited 0; the live suite reports 1,421 comparisons and 25 operations.
- **Warnings:** local tracked changes in `mathlib` and `batteries` were present and accepted against the reviewed fingerprint state. These warnings were not Lean compilation failures; changing the checkout can invalidate the current receipt.

Recommended periodic verification:

```bash
cd ~/Downloads/MURHPC_Native_Testing_API_v0_3_0
python3 example_v03.py ~/Fork/FiberSpaceCombined
python3 smoke_native.py ~/Fork/FiberSpaceCombined
```

Do **not** treat a future rebuild of other kernel targets or a changed dependency tree as the same accepted receipt without rerunning the pinned gate.

## 10. What is not exposed

- Full canonical PrimeEX prime-exponent classifier, including a theorem-backed interpretation of the proposed signature beyond the native QR projection.
- Certified `freshTailBlocked` membership or first-owner proof from `semiprime_witness`.
- An unbounded/million-midpoint optimized counting endpoint; the service is intentionally bounded.
- A proof of the strict capacity inequality or Goldbach/Twin-prime conjectures.
- HTTP/network access or a compiled native executable backend.

## 11. References and provenance

This guide reconciles the accepted v0.3.0 **source package**, its `API_v0_3_0_DATA_CONTRACT.md`, the Python client/service definitions, the prior accepted **C4 Fix2** guide and the actual **October 9 host PASS archive**. Source-package README language calling v0.3.0 a pre-acceptance candidate is superseded by the independently recorded host PASS receipt, not by conjecture. Names and endpoint signatures follow the public Python client and Lean service as accepted, not the experimental research scripts.

The companion JSON (`5UP_FiberSpace_Native_API_Guide_v0_3_0_2026-10-09.json`) provides structured versions of the endpoint inventory, argument/return fields, source declarations, limits, safety contracts, validation results and examples.

## 12. Host-verified v0.3.0 example values

The accepted host run printed these representative outputs (high-level Python integer/boolean values):

- `api.inverse_phase(5,0,2,2,3,0,3,-1)` returned `phase=1`, `inverse_quotient=1`, `bezout_identity=1`, `phase_is_canonical=True`, and `reconstruction_verified=True`.
- `api.primeex_qr_projection(36,3)` returned `Q=12`, `r=0`, `eQ=4`, `er=0`, `er_zero=True`, and `primeex_full_available=False`.
- `api.semiprime_witness(42,4,35)` returned `complement=49`, factors `q=r=7`, `semiprime=True`, `square_case=True`, `in_source_prefix=True`, and both ownership/membership-check flags `False`.
- `api.source_pair_page(42,4,offset=0,limit=3)` returned `total=13`, `next_offset=3`; sample lower/upper pairs `(5,79)`, `(7,77)`, `(11,73)` with native species labels.

The complete example structures are also retained in the JSON companion's `examples.observed_v030_results`.
