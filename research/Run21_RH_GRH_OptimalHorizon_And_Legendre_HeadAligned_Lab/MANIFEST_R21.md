# Run 21 reproduction manifest

Tier (C) NFF-LAW-2c+ research lab, December 4, 2026. Relative commands below start at the ExactFlickerTheorem repository root. Code, numerical results and research records for this run occupy these four files.

| File | Contents |
| --- | --- |
| [Probe](probe_r21_rh_horizon_legendre_head_aligned.py) | Deterministic native producer, forecasts, physical replay, odd and even-lift matching, rational quintic isolation |
| [Receipt](receipt_r21_rh_horizon_legendre_head_aligned.json) | Complete signed inputs, per-source counts, per-block imbalance ledgers, per-horizon rational budgets and brackets |
| [Findings](findings_r21_rh_horizon_legendre_head_aligned.md) | Summary, assumptions, all prescribed shell and frontier tables, root brackets and scientific gates |
| [Manifest](MANIFEST_R21.md) | Input fingerprints, commands, seals, timing and validation |

## Execution

```bash
cd /home/nothideokuze/NewMagik/ExactFlickerTheorem
lab=research/Run21_RH_GRH_OptimalHorizon_And_Legendre_HeadAligned_Lab
for replay in 1 2; do
  OPENBLAS_NUM_THREADS=1 /usr/bin/time -f "%e s, %M KiB" /home/nothideokuze/VirtualFiles/venv/bin/python3 -B "$lab/probe_r21_rh_horizon_legendre_head_aligned.py" || exit 1
  sha256sum "$lab/receipt_r21_rh_horizon_legendre_head_aligned.json"
done
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B Tracking/Build_Audits/audit_nff_research_lab.py "$lab/" --mode eft --json
```

| Fresh execution | Seconds | Peak RSS (KiB) | Canonical results SHA-256 | Full-file SHA-256 |
| --- | ---: | ---: | --- | --- |
| 1 | 79.04 | 671384 | `1c3397ce5796939a960a59b4c26cd77dc2895b9698d4b2508e9177d1e57a1eaf` | `654f4643cf4679d1fc2ba8d7929e09b3031b8879c2a491683b89660fe9e1442e` |
| 2 | 78.09 | 671272 | `1c3397ce5796939a960a59b4c26cd77dc2895b9698d4b2508e9177d1e57a1eaf` | `654f4643cf4679d1fc2ba8d7929e09b3031b8879c2a491683b89660fe9e1442e` |

The two runs each produced 9,512,145 bytes including the final LF. The optional m=96 frontier is included. Printed wall timings remain outside the hashed results. The official EFT audit returned `passed: true` and `violation_count: 0`.

## Follow-up limit audit

From the same repository root, run the following after generating the standard receipt.

```bash
lab=research/Run21_RH_GRH_OptimalHorizon_And_Legendre_HeadAligned_Lab
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B "$lab/probe_r21_rh_horizon_legendre_head_aligned.py" --audit-limits
```

This read-only mode checks both receipt hashes, recomputes the χ₋₄ waveform enclosures, replays the published W=32..256 bounds on all 12 relevant schedules, and extends them to a single block. It verifies reassigned costs by address rank, cross-checks the full-carrier cost against the signed prefix identity, rebuilds the extremal Legendre shells as incidence sets, and exercises the exact u comparator and the width and prime-head extensions. Results are reported in the follow-up section of the findings. Standard mode retains the original research gates and input grid.

After removing the precondition on u and deriving the width and head tables from the inputs, two fresh standard executions took 78.74 s and 78.50 s. Both produced the original 9,512,145-byte receipt and both hashes in the table above. The separate `--audit-limits` execution passed, including the extra shell at N=161,604. The EFT audit reported zero violations.

## Canonical inputs

Lean declarations are read from the six specified blobs at `971b2f96fe67ce58cfeb149c79ec7396445279a7`. Run 20 loads its read-only Run 19 and Run 18 producers. Only the six specified Lean files and four historical numerical receipts are fingerprinted as external inputs. All experimental writes target this directory.

| Input | SHA-256 of blob or file | Archived results SHA-256 |
| --- | --- | --- |
| `Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean` | `bf7672d35ec70af4b68a49cd89bce79ed3d171d52e4c4acbbf5f28a49bc537e6` | — |
| `LegendreClosure/LegendreSingleSquareShellCapstone.lean` | `28a321edff2092568b0d4ab9cd83b94eaee5aa86061949dde499d9905eaef81c` | — |
| `LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean` | `d755afe67dc9cc49b3724bec8586f28045e55800e91c52cf2bc944e2591273dc` | — |
| `LimitsAndBounds/LPFownershipRules.lean` | `647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf` | — |
| `RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean` | `e528df06629fe7314de802caefedced62704b4bff40a113cda5a38d87676316b` | — |
| `Topologies/Domains/PvenDomains.lean` | `7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941` | — |
| `research/Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab/receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json` | `6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add` | 1f6a81d3559888928a8f6856a6be27afef4b0f65a37a85939e95498324fff4c0 |
| `research/Run18_ChiralCatalan_FactorialReflection_Lab/receipt_r18_chiral_catalan_reflection.json` | `3a4789dec950b160ebcbee21105097bf3e859b0b343ef057f3bc9e0000fe7b6d` | eb6a9bf4f8cef9c8c7950550d629b613f6dacbb5c1d70ff5aaccf7d78fbca8cc |
| `research/Run19_RH_GRH_ERH_FullBarrage_Lab/receipt_r19_rh_grh_erh_full_barrage.json` | `af0ba370ee10e025ac607424231f78065c489b79659159923c801273ab8e413b` | 16b84c56f99a5bdd5a337ba0bf4ade670fd21352b61ab7eadb5735a59b4a97a7 |
| `research/Run20_Legendre_Prospective_And_RH_DisjointPven_Lab/receipt_r20_legendre_prospective_rh_pven.json` | `09af88ad3d6a36d67b169f6d1c12e86ce036232dc9407d1ca397144cd6479997` | 626b3e20dac8287efc7463ac19763eb771a84455e4a9e64425ad6a95245de864 |

## Prospective seal and machine-readable tables

The SHA-256 of the B_pre object is `20a16f218e34d61c2f180b9b97074f67a045bd8bdfb68268f5222b7085974f24`. The producer hashes all six B1 forecasts, the B2 discrepancy and model tables, and the B3 telescopes before opening any target W3 physical raster or numerical archive. It checks the seal after all audits. Sorted compact ASCII JSON with finite values is used at every hashing boundary.

B_pre.prime_sources supplies the source indices. Each forecast stores a half-open q_slice and a matrix of nonnegative cofactor counts (rows θ=.50,.45,.40,.38), encoded as explicit little-endian integers, zlib and base85. B_pre.discrepancy stores the exact finite Mertens products, E_T, signed/absolute error enclosures, and all hybrid components. An exact per-q signed discrepancy is recovered as count minus (2N/q) times the stored rational product. The 2⁻²⁴ bounds enclose sums of these exact values; leading linear-sieve model totals have 2⁻⁴⁴ units. A model leading term omits its unknown finite sieve remainder.

A_odd contains 108 physical odd-support chart/mode combinations. A_primitive3 contains 36 full conductor-three combinations, each with separate odd and lifted-even finite budgets, physical and cofactor pair classes, and one common tail. Each level stores the rational bound endpoints. A_waveforms records signed physical atom and remainder enclosures over all support. For χ₋₄ at m=64,80 the losslessly compressed PA blocks contain integer sums per physical block; r19.a19_unpack decodes these tables. In A_quintics endpoints and residual numerators use the reported integer denominators D and R.

```bash
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B - <<'CHECK'
import base64, hashlib, json, zlib
from pathlib import Path
import numpy as np
p = next(Path("research/Run21_RH_GRH_OptimalHorizon_And_Legendre_HeadAligned_Lab").glob("receipt*.json"))
d = json.loads(p.read_bytes())
r = d["results"]
def digest(x):
    raw = json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    return hashlib.sha256(raw).hexdigest()
assert digest(r) == d["results_sha256"]
assert digest(r["B_pre"]) == r["B_seal_sha256"]
for row in r["B_pre"]["rows"]:
    mat = row["counts_order_50_45_40_38"]
    raw = zlib.decompress(base64.b85decode(mat["zlib85"]))
    values = np.frombuffer(raw, dtype=mat["dtype"]).reshape(mat["shape"])
    assert values.sum(axis=1).tolist() == [row["D"][k] for k in ("50","45","40","38")]
CHECK
```

## Validation

Independent checks used separate controls and exact arithmetic.

- Source folds on a seven-shell control around N=1430 matched direct factorization, including repeated factors, the three-factor excess and the disjoint owner partition. Every one of the 372 target rasters matched all aligned q counts. The 164 overlapping Run 20 shells matched their exact prime counts.
- Independent earlier-cofactor enumeration at N=1301,6443,11417 checked all four head choices and exact rational signed, absolute and relative discrepancy enclosures.
- A 252-address control at m=6 enclosed all three signed physical waveforms and their Taylor remainders by independent 31/32-term binomial bounds. All full production remainder enclosures lie below their finite certified budgets.
- Small physical pairing controls checked 448 nearest-neighbor profiles including ties, odd/even primitive conductor-three signs, exact single visits and tail accounting. A distinct m=11 control found 1,729 supported odd addresses and 864 supported even addresses. The small W cuts were rerun independently so that earlier edges can change when a tier is stopped. At W=32 the four available A=900 historical calibrations agree as exact rational intervals.
- Every quintic uses exact Sturm counts and rational interval sign enclosures. A separate multiplicity control and 231 archived lower-degree brackets were checked. The 33 requested Jensen rows all use moments available within the Run 16B cache.
- The source syntax audit also checked the Run 21 probe for forbidden exponentiation, complex arithmetic and disallowed artifact types. all_checks_ok concerns soundness and reproduction; negative scientific outcomes are retained in results.gates.
