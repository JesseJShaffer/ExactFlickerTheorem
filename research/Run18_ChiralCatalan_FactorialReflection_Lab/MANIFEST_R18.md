# Run 18 manifest

Tier C empirical and exact-arithmetic lab on the v2.2.0 research baseline. Sections A and B are complete. Section C is reserved for a later run. The existing Lean declarations and the sealed Run 17B receipt supply the reference mathematics.

| Artifact | Contents | SHA-256 |
|---|---|---|
| [probe_r18_chiral_catalan_reflection.py](probe_r18_chiral_catalan_reflection.py) | Native physical probe and rational certificates | 83a8e274ea79665dc746c5284c96f774929ae70c61801a75973bc510ca1f1e48 |
| [receipt_r18_chiral_catalan_reflection.json](receipt_r18_chiral_catalan_reflection.json) | Complete numeric tables, source fingerprints and scientific gates | 3a4789dec950b160ebcbee21105097bf3e859b0b343ef057f3bc9e0000fe7b6d |
| [findings_r18_chiral_catalan_reflection.md](findings_r18_chiral_catalan_reflection.md) | Interpretation, derivations and tabulated results | 9ce52f54ef736799b0fcc9b4cde7f27b72b0b9dc20d01377d160bb41da6d1ba6 |

## Reproduction

Run from the ExactFlickerTheorem root with CPython 3.12.3 and NumPy 2.5.4. The check below launches two fresh interpreters sequentially, compares the actual receipt bytes in memory, and checks the canonical results digest.

~~~bash
cd /home/nothideokuze/NewMagik/ExactFlickerTheorem
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B - <<'PY'
import hashlib, json, pathlib, subprocess, sys, time
p = pathlib.Path("research/Run18_ChiralCatalan_FactorialReflection_Lab/probe_r18_chiral_catalan_reflection.py")
out = p.with_name("receipt_r18_chiral_catalan_reflection.json")
first = None
for _ in range(2):
    start = time.monotonic()
    subprocess.run([sys.executable, "-B", str(p)], check=True)
    duration = time.monotonic() - start
    blob = out.read_bytes()
    assert duration < 180 and (first is None or first == blob)
    first = blob
    obj = json.loads(blob)
    stable = json.dumps(obj["results"], sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    assert hashlib.sha256(stable).hexdigest() == obj["results_sha256"]
    print(duration, hashlib.sha256(blob).hexdigest())
PY
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run18_ChiralCatalan_FactorialReflection_Lab/ --mode eft --json
~~~

| Execution | Wall time | Bytes | Full receipt SHA-256 |
|---|---:|---:|---|
| 1 | 14.098 s | 9657377 | 3a4789dec950b160ebcbee21105097bf3e859b0b343ef057f3bc9e0000fe7b6d |
| 2 | 13.921 s | 9657377 | 3a4789dec950b160ebcbee21105097bf3e859b0b343ef057f3bc9e0000fe7b6d |

Canonical results SHA-256 is eb6a9bf4f8cef9c8c7950550d629b613f6dacbb5c1d70ff5aaccf7d78fbca8cc. The canonical payload uses sorted compact UTF-8 JSON. The full file includes the outer execution fields and ends with one LF. The EFT audit returned passed=true with zero violations. Direct equality of the two byte strings passed.

## Scope of the numerical certificates

The A1 intervals use a 62-bit directed accumulator for the repeated centered K-orial and a per-track integer denominator for the final address weights. Exact sign-selected rows give zero-width intervals when the descendant support is empty. The B certificates bound the actual infinite remainder. B1 and B3 bound the physical finite part with explicit rational rounding allowances and retain the infinite integral outside the resolved window. B2 folds every complete future wave analytically. In the JSON the execution status is independent of the Boolean scientific gates.

Formula sources include #013 wave shear, division-difference source pulses, ordered prime and cofactor ownership, the canonical χ₄ Catalan weight, mod-12 sign and factorial reflection, and sHat/korial. The cube-root floor in A3 labels a Gaussian direction band. The two comparison scales and the distinction between nonunit endpoints and owner-prime rails are documented in the findings.

## Input fingerprints

| Read-only project input | SHA-256 |
|---|---|
| [ExactSpecies/Catalan/CatalanWeightingFunctions.lean](../../ExactSpecies/Catalan/CatalanWeightingFunctions.lean) | fe15896381e2da613cb75c7b750cbdf6314fbcc45b9ffd1169ba3aa70d7c3e91 |
| [FlickerWaveform/PrefixCoset_Definition.lean](../../FlickerWaveform/PrefixCoset_Definition.lean) | 721c52e197ca55783a311c50b3486a8a9842fc924ff6b4a2a19cd098fe1bea7d |
| [Goldbach/Research/PairedContinuation/ExactFlickerInfinitePnPlusOneClosure.lean](../../Goldbach/Research/PairedContinuation/ExactFlickerInfinitePnPlusOneClosure.lean) | ba7a81fde030c918335426b8265060532593164e3195d38e01932cc932aee015 |
| [Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean](../../Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean) | bf7672d35ec70af4b68a49cd89bce79ed3d171d52e4c4acbbf5f28a49bc537e6 |
| [Goldbach/Research/PairedContinuation/OperationalWaveSumCommRingAndWalkBridge.lean](../../Goldbach/Research/PairedContinuation/OperationalWaveSumCommRingAndWalkBridge.lean) | 2288fff60ad97530fe5eea2f785b1b66340f284237ce2c1b7812714c504d2945 |
| [Goldbach/Research/PairedContinuation/ZeroOracleShadowWeaveAndKorialCalculusBridge.lean](../../Goldbach/Research/PairedContinuation/ZeroOracleShadowWeaveAndKorialCalculusBridge.lean) | 4c7db61ce7a181f8ddf9702879997fdbfa4991dc0b848d3776d8a50c87837e4e |
| [Goldbach/Research/SemiprimeDifference.lean](../../Goldbach/Research/SemiprimeDifference.lean) | 45e823c626fb0374365f1b4d07a4d51947fe719844938dac5a81ab5400c54544 |
| [RiemannHypothesis/Research/EFTWeilLcmAnchorAndMultipoleBridge.lean](../../RiemannHypothesis/Research/EFTWeilLcmAnchorAndMultipoleBridge.lean) | eebe8827ade45a70b32681aa68419fcc2952a3eaf62831b3db453c5c5e78efa5 |
| [RiemannHypothesis/Research/GaussianSpeciesRSCAndHNFBridge.lean](../../RiemannHypothesis/Research/GaussianSpeciesRSCAndHNFBridge.lean) | cd763925710e6bf4a69851f33aca3421fc8b28cb67b3f0ef066abe319fe0898d |
| [Topologies/CoordinateGridTopology.lean](../../Topologies/CoordinateGridTopology.lean) | 2881fb813caa50661b57a4bcfd518dacd7d202833b5ea229f9b14632d6eea171 |
| [research/Run17B_BisectedMajorArc_SquarorialCuborial_WaveSum_Lab/receipt_r17b_bisected_majorarc_sqcub_wavesum.json](../../research/Run17B_BisectedMajorArc_SquarorialCuborial_WaveSum_Lab/receipt_r17b_bisected_majorarc_sqcub_wavesum.json) | 5897de22d1bdd3b5700f77ab173f485d60419eee21dee34804a383e06a9c62b9 |
| [research/SGCounter/factorial_owner_balance.md](../../research/SGCounter/factorial_owner_balance.md) | 7a46f7a2ab5b50d8f50e62df780107f195cc1e856b9071a70f3ca030e1ddb1e1 |
| [research/SGCounter/gaussian_species_owner_bridge.md](../../research/SGCounter/gaussian_species_owner_bridge.md) | 11e0e174acbef6a78c7931950a74b6fdedec60c8b84ba9977d205fa05e85eba3 |
| [research/SGCounter/reciprocal_prime_step.md](../../research/SGCounter/reciprocal_prime_step.md) | 7be420ea70adce81aa49a072195edba78ce02714f8b457a5c4939e925d8f0ef3 |
