# Run 20 reproducibility manifest

Tier (C) empirical EFT lab, December 4, 2026. The experiment tests three prescribed contiguous Legendre blocks and six μχ₋₄ frontiers. Its scientific gates, including the failed hypotheses, appear in `results.gates`. The top-level `all_checks_ok` reports execution, reconstruction, inequality soundness and exact reference replays.

| Deliverable | Contents |
| --- | --- |
| [Probe](probe_r20_legendre_prospective_rh_pven.py) | Source-only A1, fixed A2 formulas, A3 block identities and covariance, B pair hierarchy and directed budgets |
| [Receipt](receipt_r20_legendre_prospective_rh_pven.json) | All shell, source, chart and dyadic tables, rational endpoints, seals, operator counts, scientific gates |
| [Findings](findings_r20_legendre_prospective_rh_pven.md) | All 228 shell certificates, all 36 budgets, 216 dyadic cells, model comparisons and limits |
| [Manifest](MANIFEST_R20.md) | Reproduction commands, provenance, timings and independent validation |

## Exact reproduction

Run the following from the EFT repository. The two commands in the loop invoke fresh, sequential Python processes. Machine timings are kept outside the deterministic receipt.

```bash
cd /home/nothideokuze/NewMagik/ExactFlickerTheorem
lab=research/Run20_Legendre_Prospective_And_RH_DisjointPven_Lab
for replay in 1 2; do
  OPENBLAS_NUM_THREADS=1 /usr/bin/time -f '%e s' /home/nothideokuze/VirtualFiles/venv/bin/python3 -B "$lab/probe_r20_legendre_prospective_rh_pven.py" || exit 1
  sha256sum "$lab/receipt_r20_legendre_prospective_rh_pven.json"
done
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B Tracking/Build_Audits/audit_nff_research_lab.py "$lab/" --mode eft --json
```

| Execution | Wall time | Peak RSS | Canonical results SHA-256 | Full-file SHA-256 |
| --- | --- | --- | --- | --- |
| 1 | 22.19 s | 673576 KiB | `626b3e20dac8287efc7463ac19763eb771a84455e4a9e64425ad6a95245de864` | `09af88ad3d6a36d67b169f6d1c12e86ce036232dc9407d1ca397144cd6479997` |
| 2 | 22.13 s | 673560 KiB | `626b3e20dac8287efc7463ac19763eb771a84455e4a9e64425ad6a95245de864` | `09af88ad3d6a36d67b169f6d1c12e86ce036232dc9407d1ca397144cd6479997` |

The receipt is 9,504,376 bytes. Canonical JSON uses sorted keys, compact comma and colon separators, ASCII escaping, finite numeric values and UTF-8 encoding. The full file ends with one LF. The EFT audit reported `passed: true` and `violation_count: 0`. A separate source check verified zero exponentiation expressions or calls and zero complex arithmetic in the Run 20 probe.

## Sources and seals

The six Lean inputs are Git blobs at `971b2f96fe67ce58cfeb149c79ec7396445279a7` (v2.2.0). Run 19 supplies the physical ExactSpecies14 and lemniscate owner generator and imports its Run 18 producer under that producer's existing archived-code equality check. Run 20 fingerprints the six specified Lean blobs and four immutable numerical receipts. The program reads those historical receipts after sealing prospective results. It writes only its own numerical receipt. The four Run 20 deliverables are isolated under this directory.

| Input | SHA-256 of file/blob | Recorded results SHA-256 |
| --- | --- | --- |
| `Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean` | `bf7672d35ec70af4b68a49cd89bce79ed3d171d52e4c4acbbf5f28a49bc537e6` | — |
| `LegendreClosure/LegendreSingleSquareShellCapstone.lean` | `28a321edff2092568b0d4ab9cd83b94eaee5aa86061949dde499d9905eaef81c` | — |
| `LegendreClosure/LegendreWaveSumAndPvenFreeWindow.lean` | `d755afe67dc9cc49b3724bec8586f28045e55800e91c52cf2bc944e2591273dc` | — |
| `LimitsAndBounds/LPFownershipRules.lean` | `647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf` | — |
| `RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean` | `e528df06629fe7314de802caefedced62704b4bff40a113cda5a38d87676316b` | — |
| `Topologies/Domains/PvenDomains.lean` | `7d882195ce5149306684f750aa79c2404799015e65dbebca05a9300ce997d941` | — |
| `research/Legendre_Prime_Newton_Shift/receipt_prime_newton_shift.json` | `059a9b0b786c42defede94687fa3f5236619831ae3d2d6e58ab63c2a8268d003` | 767d1f4b406c3fc30265d089a4b5abdc79d04b127d95a7b029d35c5efa8f3191 |
| `research/Run17A_LegendreShortBlockVariance_SubHermiteC2_Lab/receipt_r17a_legendre_shortblock_variance_subhermite_c2.json` | `43584128f2358a25372f51ae9426e927aa5d81c983e67f9534b7d6697b0af560` | 229de129c24eb643eae0b551efa4ea22fcb9c32cfb553201851579ffe4dbaf9e |
| `research/Run18_ChiralCatalan_FactorialReflection_Lab/receipt_r18_chiral_catalan_reflection.json` | `3a4789dec950b160ebcbee21105097bf3e859b0b343ef057f3bc9e0000fe7b6d` | eb6a9bf4f8cef9c8c7950550d629b613f6dacbb5c1d70ff5aaccf7d78fbca8cc |
| `research/Run19_RH_GRH_ERH_FullBarrage_Lab/receipt_r19_rh_grh_erh_full_barrage.json` | `af0ba370ee10e025ac607424231f78065c489b79659159923c801273ab8e413b` | 16b84c56f99a5bdd5a337ba0bf4ade670fd21352b61ab7eadb5735a59b4a97a7 |

| Pre-audit payload | Reconstructible SHA-256 |
| --- | --- |
| A1 | `891cf09c8cb0bd27e17246e4e785e7413db5883154fe6deb633265152a87996c` |
| A2 | `8d2ffb8f0a36b83944baf0a1b17bc97c0dc4fb0fec2dacbecffd76bc59cd8d07` |
| A3 | `7116c7deceb9a85fd725e1b946768a850a8232bb1aeb2e2798f787efe390dd83` |

The program constructs source-only predictions on all three blocks, constructs the three joined telescopes, prints these seals, then begins independent physical enumeration. Later observations are attached to A1_W3, A2_validation and A3_after. Recompute the three seals directly from the published receipt with the following check.

```bash
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B - <<'CHECK'
import hashlib, json
from pathlib import Path
d = json.loads(next(Path('research/Run20_Legendre_Prospective_And_RH_DisjointPven_Lab').glob('receipt*.json')).read_bytes())
def digest(x):
    data = json.dumps(x, sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
    return hashlib.sha256(data).hexdigest()
r = d['results']
assert digest(r) == d['results_sha256']
for tag, key in [('A1','A1'), ('A2','A2'), ('A3','A3_before')]:
    assert digest(r[key]) == r['seal'][tag]
CHECK
```

## Independent review and interpretation

- A1/A2 were independently replayed with scalar pulse controls at N=3799..3804 and N=4488..4490. These cover a new source, a head promotion, a multi-offer composite, exact owner counts, and upper-bound orientation outside the study set. A separate small W3 control used N=120..137.
- A3 was cross-multiplied against all 16 archived raw and 16 centered matrix cells, all three scale bands, and both variance components on the primary block. Per-owner numerators use exact integers. The unit rails are ordered 1, 5, 7, 11.
- B was separately checked on 715 synthetic address pairs against rational distance costs. The production run verified single coverage of every supported physical address in every chart, signed physical tick conservation, cofactor-step transport and all 18 archived matched-distance/singleton baselines.
- Review hardened prospective custody by moving observed band counts to a separate payload and rehashing all published forecast tables. The A2 source list is physically truncated at N before each call. The finite cofactor filters 47 and 61, the four split values, the three anchors and the owner thresholds are identical across study blocks. The clipped union comparator documents the direction of the Weierstrass inequality.
- `A1.a12_by_q` uses the first proposed source of an offer. `n2_by_q` and `n3_by_q` count actual LPF owners. Every narrow Weierstrass row stores its number of sources, the lower endpoint rounded downward and the product rounded upward in units of 2⁻⁴⁸. The ordering is first verified with a common integer denominator.
- On the B carrier the stages partition opposite-sign pairs and terminal singletons. Debt and tail enclosures use rational arithmetic, and the normalized display values are supplemented with exact fourth powers. A finite certificate on this grid leaves the all-scale question open.
