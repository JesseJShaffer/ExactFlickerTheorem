# Run 19 manifest

Tier C. Sections A, B and C completed in the Run 19 directory. The v2.2.0 Lean inputs come from immutable commit 971b2f96fe67ce58cfeb149c79ec7396445279a7. The Run 18 arithmetic producer and SGCounter specifications come from research checkpoint d7b3192bfbf4ad4587a270f00d461cd5e3bdec77. The probe uses the working copy of the Run 18 producer only after checking it byte for byte against that checkpoint. The three numerical input receipts are verified against pinned SHA-256 digests.

| File | Purpose | Bytes | Full SHA-256 |
|---|---|---:|---|
| [probe_r19_rh_grh_erh_full_barrage.py](probe_r19_rh_grh_erh_full_barrage.py) | Single executable and lossless table decoder | 63831 | 422a317f7eed1c72334da31072d7693f39c1044ec87eec5e060a1883159f9879 |
| [receipt_r19_rh_grh_erh_full_barrage.json](receipt_r19_rh_grh_erh_full_barrage.json) | Full numeric results, certificates, operator counts and input fingerprints | 168685222 | af0ba370ee10e025ac607424231f78065c489b79659159923c801273ab8e413b |
| [findings_r19_rh_grh_erh_full_barrage.md](findings_r19_rh_grh_erh_full_barrage.md) | Interpretation, independent checks and tabulated bounds | 968550 | 46fb0b1cf50c0f0288a386b7abada2cc20625e91bd8adf69d4d35506afa5c02c |

## Reproduce both runs and compare their bytes

CPython 3.12.3, NumPy 2.5.4, one OpenBLAS thread, bytecode disabled. The sealed Git objects are required. The program reads the committed Lean sources without a Lean build.

~~~bash
cd /home/nothideokuze/NewMagik/ExactFlickerTheorem
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B - <<'PY'
import hashlib, json, pathlib, subprocess, sys, time
folder = pathlib.Path('research/Run19_RH_GRH_ERH_FullBarrage_Lab')
probe = folder / 'probe_r19_rh_grh_erh_full_barrage.py'
path = folder / 'receipt_r19_rh_grh_erh_full_barrage.json'
first = None
for run in (1, 2):
    start = time.monotonic()
    subprocess.run([sys.executable, '-B', str(probe)], check=True)
    elapsed = time.monotonic() - start
    blob = path.read_bytes()
    assert elapsed < 180 and (first is None or first == blob)
    first = blob
    print(run, elapsed, hashlib.sha256(blob).hexdigest())
obj = json.loads(blob)
canonical = json.dumps(obj['results'], sort_keys=True, separators=(',', ':'), allow_nan=False).encode()
assert hashlib.sha256(canonical).hexdigest() == obj['results_sha256']
PY
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run19_RH_GRH_ERH_FullBarrage_Lab/ --mode eft --json
~~~

| Run | Wall seconds | Bytes | Full receipt SHA-256 |
|---|---:|---:|---|
| 1 | 28.778 | 168685222 | af0ba370ee10e025ac607424231f78065c489b79659159923c801273ab8e413b |
| 2 | 28.880 | 168685222 | af0ba370ee10e025ac607424231f78065c489b79659159923c801273ab8e413b |

Canonical results SHA-256 is 16b84c56f99a5bdd5a337ba0bf4ade670fd21352b61ab7eadb5735a59b4a97a7. The full file includes the outer execution fields and ends with one LF. Direct byte equality passed. The EFT audit reported passed=true and violation_count=0.

## Validation and interpretation

Three independent reviewers checked physical arithmetic and species, cross-wave pairing, and cubic/quartic certification. Their coverage and independent numerical bounds appear in the findings. All 198 signed charts retain true physical clipping; the 144 quartic charts received separate wave-count and owner-count checks. Separate 62-bit derivative comparisons verified each of the six flagship target bounds. A different three-limb fixed-point composition checked all eight high-m raw and discrepancy enclosures. Stage 2 uses the outer-lobe witness to label each surviving composite. The A1 prime sentinel and B2 true prime norm owner have separate, documented conventions.

The additive waveform constructs the upper and folded interval sums in unsigned 64-bit arithmetic through the inclusive endpoint T=2,097,152, where the exact summed volume is 2⁶³. Final signed weighted counts use bounded signed integers and explicit rational enclosures. The root solver evaluates the ring extension of sHat on dyadic arguments, and obtains the physical trial coefficients from both historical input families. Each original-variable bracket is accompanied by an outward residual. Failed empirical criteria remain in results.gates.

## Reading the tables

Use the probe’s --table option with the indexed paths shown in the findings. The A1 compressed records store lossless byte-shuffled signed 64-bit columns. B1/B2 records store signed little-endian column differences, followed by zlib and base64 encoding. The reader reconstructs the integers before printing. physical.I reconstructs the individual surviving rows of chart I; blocks.I.W expands the actual signed and unsigned remainder columns for every occupied global block. Zero-occupancy bins contribute exactly zero. A2 includes separate rail tables for the large source p and the physical address n. All exact Fraction strings can be read with fractions.Fraction.

## Pinned inputs

| Input | SHA-256 |
|---|---|
| [ExactSpecies/Catalan/CatalanWeightingFunctions.lean](../../ExactSpecies/Catalan/CatalanWeightingFunctions.lean) | fe15896381e2da613cb75c7b750cbdf6314fbcc45b9ffd1169ba3aa70d7c3e91 |
| [ExactSpecies/ExactSpecies_canonicalDefinitions.lean](../../ExactSpecies/ExactSpecies_canonicalDefinitions.lean) | a92ee9175e9e06ef3e07b109fc810ce936c272cfdbb2c677740951a1f1c59474 |
| [ExactSpecies/PrimeEX/PrimeExDefinitions.lean](../../ExactSpecies/PrimeEX/PrimeExDefinitions.lean) | 763930bdfc8c87be58e7bf81c06b6adff746a85b357d18f13f3b61c03e8fe395 |
| [ExactSpecies/RSC_canonicalDefinitions.lean](../../ExactSpecies/RSC_canonicalDefinitions.lean) | 08bc1e7246baaf57896adfd32316a5dc2bf2222e7c989340283625d2fd106333 |
| [FlickerWaveform/ExactFlicker.lean](../../FlickerWaveform/ExactFlicker.lean) | b70c0e415f86ef9a32562c83a3ca9604070fb3c43342d9d102b474355edce922 |
| [FlickerWaveform/ExactSpeciesBridge.lean](../../FlickerWaveform/ExactSpeciesBridge.lean) | 9331a9fcb4c1de846b40203c293791507a538746c3cf5feb9793395143084b15 |
| [FlickerWaveform/PrefixCoset_Definition.lean](../../FlickerWaveform/PrefixCoset_Definition.lean) | 721c52e197ca55783a311c50b3486a8a9842fc924ff6b4a2a19cd098fe1bea7d |
| [Goldbach/Research/PairedContinuation/ExactFlickerInfinitePnPlusOneClosure.lean](../../Goldbach/Research/PairedContinuation/ExactFlickerInfinitePnPlusOneClosure.lean) | ba7a81fde030c918335426b8265060532593164e3195d38e01932cc932aee015 |
| [Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean](../../Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean) | bf7672d35ec70af4b68a49cd89bce79ed3d171d52e4c4acbbf5f28a49bc537e6 |
| [Goldbach/Research/PairedContinuation/OperationalWaveSumCommRingAndWalkBridge.lean](../../Goldbach/Research/PairedContinuation/OperationalWaveSumCommRingAndWalkBridge.lean) | 2288fff60ad97530fe5eea2f785b1b66340f284237ce2c1b7812714c504d2945 |
| [Goldbach/Research/PairedContinuation/ZeroOracleShadowWeaveAndKorialCalculusBridge.lean](../../Goldbach/Research/PairedContinuation/ZeroOracleShadowWeaveAndKorialCalculusBridge.lean) | 4c7db61ce7a181f8ddf9702879997fdbfa4991dc0b848d3776d8a50c87837e4e |
| [LimitsAndBounds/LPFownershipRules.lean](../../LimitsAndBounds/LPFownershipRules.lean) | 647ca2aa7896477ea2f86e6d1c37e27b3f9e02d7d49adf21116db45217c50caf |
| [RiemannHypothesis/Research/AlgebraicCompletionQAMAndLemniscateSwitchBridge.lean](../../RiemannHypothesis/Research/AlgebraicCompletionQAMAndLemniscateSwitchBridge.lean) | 08b9470f969a3f6af0e7a127b0a5630d126f54d4593c7f354054e87fdfd91a9f |
| [RiemannHypothesis/Research/EFTWeilLcmAnchorAndMultipoleBridge.lean](../../RiemannHypothesis/Research/EFTWeilLcmAnchorAndMultipoleBridge.lean) | eebe8827ade45a70b32681aa68419fcc2952a3eaf62831b3db453c5c5e78efa5 |
| [RiemannHypothesis/Research/GaussianSpeciesRSCAndHNFBridge.lean](../../RiemannHypothesis/Research/GaussianSpeciesRSCAndHNFBridge.lean) | cd763925710e6bf4a69851f33aca3421fc8b28cb67b3f0ef066abe319fe0898d |
| [RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean](../../RiemannHypothesis/Research/LemniscateSpineUnificationAndPrimeOuterVoidBridge.lean) | e528df06629fe7314de802caefedced62704b4bff40a113cda5a38d87676316b |
| [RiemannHypothesis/Research/ProjectiveCircleLemniscateAndCatalanBridge.lean](../../RiemannHypothesis/Research/ProjectiveCircleLemniscateAndCatalanBridge.lean) | f1ff9f5045cee07217089ebd63dc796068212f50c2737484a2ec0ef91145c4d8 |
| [Topologies/CoordinateGridTopology.lean](../../Topologies/CoordinateGridTopology.lean) | 2881fb813caa50661b57a4bcfd518dacd7d202833b5ea229f9b14632d6eea171 |
| [Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean](../../Topologies/FiveUP_WaveShear_Quotient_CRT_BridgeGuard.lean) | 40d38177cce97b94db80105738ad2d867b9fc95f9132188a3fee8ce22b252c9c |
| [research/Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab/receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json](../../research/Run16B_C2Flexp_ScaleInvRMHB_DiscreteFrontier_Lab/receipt_r16b_c2flexp_scaleinv_rmhb_discrete.json) | 6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add |
| [research/Run17B_BisectedMajorArc_SquarorialCuborial_WaveSum_Lab/receipt_r17b_bisected_majorarc_sqcub_wavesum.json](../../research/Run17B_BisectedMajorArc_SquarorialCuborial_WaveSum_Lab/receipt_r17b_bisected_majorarc_sqcub_wavesum.json) | 5897de22d1bdd3b5700f77ab173f485d60419eee21dee34804a383e06a9c62b9 |
| [research/Run18_ChiralCatalan_FactorialReflection_Lab/receipt_r18_chiral_catalan_reflection.json](../../research/Run18_ChiralCatalan_FactorialReflection_Lab/receipt_r18_chiral_catalan_reflection.json) | 3a4789dec950b160ebcbee21105097bf3e859b0b343ef057f3bc9e0000fe7b6d |
| [research/SGCounter/gaussian_species_owner_bridge.md](../../research/SGCounter/gaussian_species_owner_bridge.md) | 11e0e174acbef6a78c7931950a74b6fdedec60c8b84ba9977d205fa05e85eba3 |
| [research/SGCounter/quartic_squarefree_prime_floor.md](../../research/SGCounter/quartic_squarefree_prime_floor.md) | 8b307b8e903c1086452205a5edcca4dc5120e9720b9fe4fcad28226c067e2023 |
| [research/SGCounter/reciprocal_prime_step.md](../../research/SGCounter/reciprocal_prime_step.md) | 7be420ea70adce81aa49a072195edba78ce02714f8b457a5c4939e925d8f0ef3 |
