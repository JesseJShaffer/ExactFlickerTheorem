# 5UP / MUR / FiberSpace — Native Lean API Usage Guide v0.4.6

**Shareable reference | October 9, 2026 | Accepted host checkpoint: v0.4.6**  
**Python module:** `murhpc_native_api` | **Client:** `NativeLeanHPC` | **Protocol:** `murhpc-native-api-v1`  
**Lean service:** `API/Lean/MURHPCNativeAPIService.lean` | **Kernel checkpoint named by service:** `FiberSpace-Oct8_Combined_v3_C4_ES12A`  
**Status:** 31 operations; user host acceptance: 27 axiom reports, 1,883 live checks; wheel installed and smoke test PASS. **Research-only, not proof of Goldbach or Twin Primes.**

This guide is grounded in the accepted v0.4.6 release's `client.py`, Lean `MURHPCNativeAPIService.lean`, and its data contract. Existing API endpoints are retained from earlier accepted versions. This is an instruction/reference document, **not** an API code update.

## 1. Quick installation check and safe start

Your existing accepted project and v0.4.6 wheel are sufficient: **do not reinstall or rebuild just to use the guide.** In the environment containing the installed wheel and Lean/Lake toolchain:

```bash
python3 -m pip show murhpc-native-api
python3 -c "from murhpc_native_api import __version__; print(__version__)"
```

A minimal script (save as `my_native_test.py`):

```python
from pathlib import Path
from murhpc_native_api import NativeLeanHPC

project = Path.home() / "Fork" / "FiberSpaceCombined"
with NativeLeanHPC(project, timeout=300) as api:
    info = api.health()
    assert info["version"] == "0.4.6"
    assert len(info["operations"]) == 31
    print(info["backend"], info["version"], len(info["operations"]))
    print(api.natural_qr(38, 7))
    print(api.arithmetic_signature(36))
```

```bash
python3 my_native_test.py
```

**Python environment:** Python `int` arguments (not floats or bools). A session is a persistent serialized Lean process; reuse one `with NativeLeanHPC(...) as api` for a sequence of calls. The Python client is only transport and data validation: it is **not an independent primality or modular-math fallback**. There is no HTTP service, socket, web URL, GPU backend or CRT requirement.

## 2. Canonical Prefix / Wave / Flicker definitions (clarified October 9)

### 2.1 Prefix capacity

For `N>=2`, let

\[
A=N!,\quad W=N\#,\quad \Gamma=A/W,\quad u=cW+a\in[0,A).
\]

The **Prefix Set** consists of the admissible slots `u` with `gcd(u,W)=1`. The Prefix is the fixed *spatial support*: each slot is projected from `[0,A)` into each Wave segment `[X*A,(X+1)*A)` using `x_X(u)=X*A+u`.

The Prefix is **not** itself the first Flicker reading. It determines acceptable states before the external-prime obstruction layers are applied. Inside a positive Wave, `0` from a **proper divisor** certifies composite, but `1` signifies an acceptable *candidate*—not necessarily prime. When full divisibility through the square-root frontier is established, the surviving candidates can be certified prime.

### 2.2 The correct adjacent-wave comparison

For each segment `X`, construct a realized bitmap `S_X(u)` over the *same full* Prefix slots `u`, using native residual zero fibers for the selected higher-prime support. Measure **Flicker from one realized Wave segment to the next**:

\[
\boxed{F_X=|S_X\triangle S_{X+1}|=\mathrm{loss}_X+\mathrm{recovery}_X}.
\]

Net cardinality drift is a **different** statistic:

\[
D_X=|S_{X+1}|-|S_X|=\mathrm{recovery}_X-\mathrm{loss}_X.
\]

**Wrong baseline:** `|Prefix XOR Wave_1|` describes the initial pruning, **not Flicker**.  
**Right baseline:** `|Wave_X XOR Wave_(X+1)|` on identical full-slot coordinates.  
**Return audit:** compare `Wave_X` vs `Wave_(X+p)` for next-prime cycle periodicity, separately from adjacent Flicker.

Keep **realized candidate Flicker**, **first-owner Flicker**, and **certified-prime occupancy Flicker** separately labeled. A fixed external-prime cutoff controls one kind of mask; a changing square-root cutoff introduces new square-frontier owner layers. Refer to `FLICKER_CANONICAL_DEFINITION_2026-10-09.md` for the complete corrected definition.

### 2.3 Next-prime and weighting

For `p=P_next(N)` and `u=cW+a`, `p` does not divide `A`, so the exact native-inverse phase law is

\[
p\mid (XA+u)\iff X\equiv-uA^{-1}\pmod p.
\]

The raw `p` strike, and its **proper first-owner** form on Prefix-safe states, returns after `p` segments. The first two external primes return simultaneously at `H_2=p_1p_2`; higher-prime layers can still change. For weighting always retain full `u=cW+a`, never collapse distinct factorial copies to `a mod W`. Weights are *historical finite occupancy counts*, not exclusion certificates. V4 held-out tests did **not** establish a benefit over the simple next-prime-mask baseline.

## 3. Main API call patterns

### Native quotient/remainder and PrimeEX projection

```python
with NativeLeanHPC(project, timeout=300) as api:
    signed = api.signed_qr(-17, 5)
    natural = api.natural_qr(38, 7)
    projection = api.primeex_qr_projection(36, 3)
    print(signed)      # fields: n, d, quotient, residual, decoded
    print(natural)     # same general fields for naturals
    print(projection)  # Q, r, eQ, er, er_zero, decoded, ...
```

`primeex_qr_projection` performs **two quotient/remainder layers**: `(Q,r)=qrEncode(n,d)` then `(eQ,er)=qrEncode(Q,d)`. Its `er_zero` is an arithmetic quotient-residue condition—not installed certification of a prime-power exponent. The response explicitly says `primeex_full_available=false`.

### Native Wave / Shear / Zero-Fiber

For the coordinate `x=(j*Gamma+t)*W+a`:

```python
with NativeLeanHPC(project, timeout=300) as api:
    coord = api.wave_coordinate(q=7, j=1, Gamma=4, W=30, a=11, t=1)
    shifted = api.shear_transport(q=7, j=1, Gamma=4, W=30, a=11, t=1, h=2)
    fiber = api.wave_fiber(q=7, j=1, Gamma=4, W=30, a=11,
                           rho=0, lo=0, hi=3)
    print(coord)        # value, quotient, residual, t
    print(shifted)      # before, after, coordinate_preserved
    print(fiber)        # solvable, phase, period, count, points
```

**Important:** `shear_transport` adjusts `t` by `-h*Gamma` so it **preserves the represented physical coordinate**. That is *not* the same operation as projecting one fixed Prefix slot `u` into the next physical Wave; for Flicker **hold `t` fixed and change `j`**, then compare the new residual-zero fibers. `wave_fiber` accepts **inclusive** `lo..hi`, maximum span 4096 and `q<=4096`.

`wave_ray(q,j,Gamma,W,a,t,k)` advances `t` by `k*q`; `inverse_phase(...)` requires a supplied valid Bézout certificate `W*u+q*v=1` and returns the native inverse phase.

### Full-slot adjacent Flicker: runnable example

The bundle includes `flicker_adjacent_native_v046.py`, a **read-only** demonstration using the 32 full admissible slots for `N=5` (`A=120`, `W=30`, `Gamma=4`) and consecutive Wave segments `X=1,2,3`.

```bash
python3 flicker_adjacent_native_v046.py \
  ~/Fork/FiberSpaceCombined \
  --output adjacent-flicker-native-v046.json
```

It obtains zero-divisor hits entirely from **native `wave_fiber`**, not Python primality tests; validates survivors against native `arithmetic_signature`; and emits `loss`, `recovery`, `turnover` and `net_drift` separately for **1→2** and **2→3**. The chosen external primes `7,11,13,17,19` are square-root complete through the maximum represented number (479), below `23²=529`, so this *bounded demonstration* can also verify exact prime realization. General bigger waves **cannot** be declared prime from a truncated filter.

### Native PrefixMask versus physical paired sources

```python
with NativeLeanHPC(project, timeout=300) as api:
    # Track C finite owner prefix window (not an automatic factorial Flicker endpoint):
    mask = api.prefix_wave_mask(E=28, r=5, lo=3, hi=5, D=3,
                                segments=(1, 2))
    count = api.prefix_wave_window_count(E=28, r=5, lo=3, hi=5, D=3)
    # Source complements p + (2*M-p) = 2*M:
    page = api.source_window_page(M=42, N=4, lo=2, hi=15, limit=3)
    summary = api.source_window_summary(M=42, N=4, lo=2, hi=15)
    fast_count = api.source_window_count_cached(M=42, N=4, lo=2, hi=15)
    assert summary['H'] == fast_count['H'] == page['total']
```

`prefix_wave_mask` operates on the **Track C affine factor `E-r*k`** as well as `k`; it is *not* by itself the full factorial PrefixSet→WaveSet Flicker operation. Its bits include the established **prime-equality exceptions**. `source_window_page` uses the formally related v0.4.6 paired phase wheel; `summary` and `count_cached` retain separate v0.4.5 paths for native consistency checks. Physical windows are **half-open** `[lo,hi)` and at most 4,096 positions each; `source_window_page` takes at most 128 rows per page. Use `next_offset` for pagination.

### Arithmetic species / semiprime witness

```python
with NativeLeanHPC(project, timeout=300) as api:
    species = api.arithmetic_signature(36)
    witness = api.semiprime_witness(M=42, N=4, p=35)
    source_rows = api.source_pair_page(M=42, N=4, offset=0, limit=3)
    print(species['omega'], species['big_omega'], species['exponent_profile'])
    print(witness['complement'], witness['semiprime'], witness['square_case'])
```

`arithmetic_signature` gives prime-support size `omega=ω(n)`, multiplicity sum `big_omega=Ω(n)`, species, and each prime exponent. Internally v0.4.5+ reuses the theorem-connected Zero-Fiber support; this does not mean every value is reconstructed by the public PrimeEX projection. Input `n<=8192`. The semiprime witness is exact factor arithmetic for `2M-p`, but **does not** establish `freshTailBlocked` membership or first-owner assertions (`ownership_checked=false`).

### Track C capacity / owner spectrum

```python
with NativeLeanHPC(project, timeout=300) as api:
    stage = api.trackc_stage_cost(M=25, N=3, r=7, S=(2,3,5,7,11,13))
    budget = api.trackc_capacity_summary(M=42, N=4)
    transfer = api.signed_owner_spectrum_summary(M=42, N=4,
                                                   M_next=49, N_next=4)
    print(stage['cost'], budget['capacity'], transfer['net'])
```

**Owner convention matters:** these Track C spectrum endpoints expose canonical **GPF-stage** accounting, which is not interchangeable with **LPF / first proper obstruction owner** used for the sequential Flicker owner mask. A capacity value is not automatically a Goldbach positivity certificate (`strict_capacity_proved=false` on the detailed capacity response).

## 4. Exact public method inventory — all 31 operations

The inventory below uses the **actual v0.4.6 Python wrapper**; `health()['operations']` is authoritative for the running service.

| API method | Primary usage / response |
|---|---|
| `health()` | Backend version, kernel checkpoint, limits, 31 advertised ops |
| `bezout(q,s)` | Bézout coefficients, gcd and identity; returns a typed dataclass |
| `affine_bounds(lower,upper,c,d)` | Bounded affine parameter interval; typed dataclass |
| `paired_family(E,q,s,a0=None,b0=None)` | Paired affine family; typed dataclass; factors not required to be prime |
| `family_point(E,q,s,k,a0=None,b0=None)` | One physical point; typed dataclass |
| `family_page(E,q,s,offset=0,limit=256,odd_only=True,a0=None,b0=None)` | Paginate candidate family; typed Page; backend limit max 4096 |
| `parameter_at(lower,n)` | Parameter at index |
| `parameter_index(lower,k)` | Index of parameter |
| `signed_qr(n,d)` | Signed quotient, canonical residual, reconstruction |
| `natural_qr(n,d)` | Natural quotient, residual, reconstruction |
| `wave_coordinate(q,j,Gamma,W,a,t)` | Value and quotient/residual for native Shear/Wave coordinate |
| `shear_transport(q,j,Gamma,W,a,t,h)` | Signed coordinate-preserving transport |
| `wave_ray(q,j,Gamma,W,a,t,k)` | Native `q`-step phase/ray transport |
| `wave_fiber(q,j,Gamma,W,a,rho,lo,hi)` | Enumerate canonical residual-fiber hits, inclusive interval |
| `prefix_wave_mask(E,r,lo,hi,D,start=0,length=4096,segments=())` | Track C finite PrefixMask and segment query; **not** factorial Flicker |
| `source_prefix_card(M,N)` | Enumerate paired-source Prefix-safe physical candidates (small targets) |
| `source_species_counts(M,N)` | ES12A named species counts for lower source population |
| `trackc_stage_cost(M,N,r,D=None,S=())` | Stage cost and GPF owner diagnostics |
| `trackc_capacity(M,N,D=None,S=())` | Detailed Track C capacity and stages |
| `signed_owner_spectrum(M,N,M_next,N_next)` | Signed GPF-stage owner transfer |
| `arithmetic_signature(n)` | Zero-Fiber ω/Ω, species and exponent profile |
| `inverse_phase(q,j,Gamma,W,a,rho,u,v)` | Native inverse phase with Bézout identity verification |
| `primeex_qr_projection(n,d)` | Second quotient/remainder layer `Q,r,eQ,er` (not full PrimeEX theorem) |
| `semiprime_witness(M,N,p)` | Native reflected semiprime factor witness |
| `source_pair_page(M,N,offset=0,limit=128)` | Paired source population with both endpoint species |
| `source_window_summary(M,N,lo,hi)` | Bounded physical `[lo,hi)`: H, L, composite and species counts |
| `source_window_page(M,N,lo,hi,offset=0,limit=128)` | v0.4.6 paired-phase page with both endpoint classifications |
| `prefix_wave_window_count(E,r,lo,hi,D)` | Count only for inclusive Track C prefix query |
| `trackc_capacity_summary(M,N,D=None,S=())` | Smaller high-range capacity summary, no stage details |
| `signed_owner_spectrum_summary(M,N,M_next,N_next)` | High-range GPF transfer summary, no stage details |
| `source_window_count_cached(M,N,lo,hi)` | Cached wheel `H` only; no species |

**Convenience method (not an extra advertised operation):** `api.scan_source_summary(M,N,chunk_size=4096)` aggregates disjoint Lean-returned physical windows, with `H=L+composite` checked. `api.iter_family(...)` similarly pages native family rows. `api.request(op, **args)` is the low-level transport method (must supply canonical decimal-string integer arguments).

## 5. Bounds, paging and resource policy

| Parameter / method family | Accepted v0.4.6 bound |
|---|---|
| Host | Linux, Lake/Lean, `taskset`, `/proc` and `sched_setaffinity` |
| CPU limit | Up to 6 CPUs |
| Aggregate Lean process-group RSS | 12,000,000,000 bytes (decimal 12 GB) |
| Session elapsed limit | 14,400 seconds (4 hours) |
| Client request timeout | Default 120 s; `0<timeout<=14400` |
| Max serialized request | 4096 bytes |
| Max returned response line | 8 MiB |
| Input integer | Python `int`, at most 128 decimal digits |
| Small `readTarget` | `3<=M<=4096`, `2<=N<=1024`, strict `2*M<(N+1)^3` |
| High physical source-window family | `3<=M<=1,000,000`, same N and strict cube cutoff |
| Physical window | `2<=lo<=hi<=M+1`, `hi` **exclusive**, width `<=4096` |
| `source_window_page`, `source_pair_page` | `limit` from 1 to 128; page offset bounded by native rules |
| `source_window_page` offset | `offset<=4096`; cannot exceed survivor population |
| `scan_source_summary` chunk | 1 to 4096 |
| `trackc_capacity_summary`, `signed_owner_spectrum_summary` | `M<=65536`, same strict cube cutoff |
| `arithmetic_signature` | `0<=n<=8192` |
| `wave_fiber` | `0<q<=4096`, residual `0<=rho<q`, **inclusive** interval span `<=4096` |
| `prefix_wave_mask`, `prefix_wave_window_count` | **inclusive** window span `<=4096`, `D<=1024` |
| `prefix_wave_mask` segments | 128 max entries; native item cap applies |
| `trackc_capacity` / `trackc_stage_cost` | Small targets, `D<=N`, `S` at most 128 entries; stage `r<=8192` |

**Cutoff example:** `M=1,000,000, N=125` satisfies `2*M<(N+1)^3`: 2,000,000 < 126³ = 2,000,376. `M=1,000,000, N=50` does **not** satisfy the native cube condition.

### Wire protocol and typed returns

The native service consumes one JSON request per line. Numbers on the wire are **strings**, even though high-level Python methods accept integers and decode numeric results:

```json
{"protocol":"murhpc-native-api-v1","id":"1","op":"natural_qr","args":{"n":"38","d":"7"}}
```

The result includes `"protocol"`, matching `"id"`, `"ok":true`, and an operation-specific `"result"` object. Rejections contain `"ok":false` and an `"error"` object. Prefer the Python wrapper for framing and validation.

Error categories: `LeanAPIError` = rejected arithmetic/domain input; `ProtocolError` = malformed response, version or format mismatch; `BackendError` = receipt/integrity failure, Linux/toolchain problems, resource cap, timeout, process error. **Do not silently substitute Python arithmetic or a probabilistic oracle after any error.**

## 6. v0.4.6 architecture, evidence and boundaries

- **Original numerical engine:** Lean kernel and installed C4/Track C/ES12A modules; Python communicates via serialized local JSON lines.
- **v0.4.4:** exact Zero-Fiber prime support using Mathlib `Nat.primeFactors`, connected by Lean equivalence to the native species support. This is not the same as an installed quotient/residue-only PrimeEX factorization engine.
- **v0.4.5:** faster arithmetic signatures and Zero-Fiber species on both source endpoints; `source_window_summary` uses native species statistics.
- **v0.4.6:** cached paired physical phase used by `source_window_page`, proved extensionally equivalent to accepted source selection in the host kernel. The unchanged summary and count endpoints are native reference controls.
- **Axiom audits:** host reported 27 checks using established Lean foundations (`propext`, `Classical.choice`, `Quot.sound`), no custom mathematical axioms or `sorry` in the accepted build.
- **Finite measurements:** the Flicker, Next-Prime, weighting and OMC gates test native behavior on selected finite samples. They do not establish a universal prime density, a twin-prime theorem or Goldbach proof.
- **Global health field** `ownership_checked=false`: reflects scope of general service; it does not claim a universal first-owner certificate for any arbitrary API operation. Where needed, the research scripts explicitly verify disjoint proper first owners.

## 7. Safe sharing and suggested citation

For another developer using the same accepted kernel, provide this Markdown guide, the JSON operation manifest, `flicker_adjacent_native_v046.py`, and the corrected Flicker definition. Their checkout must have an **individually accepted matching v0.4.6 receipt and installed wheel**; sharing the guide or script alone does not install or authenticate the native service.

**Source of truth:** `NativeLeanHPC.health()` on the accepted host, followed by `client.py` signatures and `MURHPCNativeAPIService.lean` validation paths. **No independent Python primality replacement.**

---

**One-sentence research definition:** *The Prefix Set tells us which full factorial slots can host acceptable states. Flicker measures how the actual projected survival states at those same slots change from Wave segment `X` to Wave segment `X+1`; the Prefix-to-first-Wave loss is initialization/pruning, not Flicker.*
