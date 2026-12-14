# Run 17B manifest

Isolated Tier C research on Sections A, B and C with the factorial-coordinate and summation KFlexp replay. The findings include the spectral, physical and exact arithmetic tables, the source-interval certificates and the distinct positive and boundary finding IDs.

| File | SHA-256 |
| --- | --- |
| [probe_r17b_bisected_majorarc_sqcub_wavesum.py](probe_r17b_bisected_majorarc_sqcub_wavesum.py) | da0fbffb36ab581a8080caed4915b2661548e61402340720d47c2e5451ca9c5b |
| [receipt_r17b_bisected_majorarc_sqcub_wavesum.json](receipt_r17b_bisected_majorarc_sqcub_wavesum.json) | 5897de22d1bdd3b5700f77ab173f485d60419eee21dee34804a383e06a9c62b9 |
| [findings_r17b_bisected_majorarc_sqcub_wavesum.md](findings_r17b_bisected_majorarc_sqcub_wavesum.md) | a17da94a350e0e2a04cf5ad6d4d565a6b67effe4dbbffe57d68d2c80ef75ff14 |

The fourth file is this manifest.

## Reproduction

Two fresh sequential interpreters completed in **115.218 s** and **120.161 s**, each within 180 seconds. The 89,143,195-byte files were identical. Canonical results SHA-256 was `1da05551d74856dfa9f6bb76f669ec21bdb9bcf43293083f4f538c79b8877695`. The complete receipt SHA-256 was `5897de22d1bdd3b5700f77ab173f485d60419eee21dee34804a383e06a9c62b9`. The directory audit returned `passed: true` and zero violations.

~~~~bash
cd /home/nothideokuze/NewMagik/ExactFlickerTheorem/research/Run17B_BisectedMajorArc_SquarorialCuborial_WaveSum_Lab
OPENBLAS_NUM_THREADS=1 /home/nothideokuze/VirtualFiles/venv/bin/python3 -B - <<'PY'
import hashlib,json,subprocess,sys,time
from pathlib import Path
probe=next(Path('.').glob('probe*.py'))
previous=None
for i in (1,2):
    start=time.monotonic()
    subprocess.run([sys.executable,'-B',str(probe)],check=True,timeout=180)
    elapsed=time.monotonic()-start
    raw=next(Path('.').glob('receipt*.json')).read_bytes()
    value=json.loads(raw)
    digest=hashlib.sha256(json.dumps(value['results'],allow_nan=False,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    assert digest==value['results_sha256'] and value['all_checks_ok'] and elapsed<180
    assert previous is None or raw==previous
    print(i,round(elapsed,3),digest,hashlib.sha256(raw).hexdigest(),len(raw),flush=True)
    previous=raw
    del value
PY
cd ../..
python3 -B Tracking/Build_Audits/audit_nff_research_lab.py research/Run17B_BisectedMajorArc_SquarorialCuborial_WaveSum_Lab/ --mode eft --json
~~~~

## Read-only inputs

| Source | SHA-256 |
| --- | --- |
| FlickerWaveform/SquariorialCuborial_Anchor_Lighthouse.lean | 69e6414f201c3bc0aea461263dd81781595697f80731df3541f88b7eb14e15bf |
| Goldbach/Research/PairedContinuation/GCircuitDiodeAndRationalWeierstrassBridge.lean | bf7672d35ec70af4b68a49cd89bce79ed3d171d52e4c4acbbf5f28a49bc537e6 |
| Goldbach/Research/PairedContinuation/OperationalWaveSumCommRingAndWalkBridge.lean | 2288fff60ad97530fe5eea2f785b1b66340f284237ce2c1b7812714c504d2945 |
| research/SGCounter/check_reciprocal_prime_step.py | eec3dc920cc1b63da664aeb336bfac3c4cccbb0d90705f89574bf5ac88c33a66 |
| research/SGCounter/check_split_window.py | aa52c5743b3090e45e29d0a646bde38dae5d2582b2372c91948905dccb23af84 |
| research/SGCounter/check_squarefree_owners.py | db3ae2336a9c70e210cb89d1b89b16650e60b437ac6bcb5e8c52f06761658b4e |
| research/SGCounter/complex_gamma_anchor.md | babb455cbd0a36515e6bf2b03f55fbbfb1be1863c9fa31915842acd7e95aa78b |
| research/SGCounter/factorial_owner_balance.md | 7a46f7a2ab5b50d8f50e62df780107f195cc1e856b9071a70f3ca030e1ddb1e1 |
| research/SGCounter/quartic_squarefree_prime_floor.md | 8b307b8e903c1086452205a5edcca4dc5120e9720b9fe4fcad28226c067e2023 |
| research/SGCounter/reciprocal_prime_step.md | 7be420ea70adce81aa49a072195edba78ce02714f8b457a5c4939e925d8f0ef3 |
| research/SGCounter/two_window_prime_floor.md | 0236d2ec954da96718fa30fe96f382058990059ec678b4ade61aba610215a009 |
| ExactSpecies/Catalan/CatalanWeightingFunctions.lean | fe15896381e2da613cb75c7b750cbdf6314fbcc45b9ffd1169ba3aa70d7c3e91 |
| ExactSpecies/ExactSpecies_canonicalDefinitions.lean | a92ee9175e9e06ef3e07b109fc810ce936c272cfdbb2c677740951a1f1c59474 |
| ExactSpecies/PrimeEX/PrimeExDefinitions.lean | 763930bdfc8c87be58e7bf81c06b6adff746a85b357d18f13f3b61c03e8fe395 |
| ExactSpecies/RSC_canonicalDefinitions.lean | 08bc1e7246baaf57896adfd32316a5dc2bf2222e7c989340283625d2fd106333 |
| FlickerWaveform/PrefixCoset_Definition.lean | 721c52e197ca55783a311c50b3486a8a9842fc924ff6b4a2a19cd098fe1bea7d |
| Goldbach/Research/PairedContinuation/ExactFlickerInfinitePnPlusOneClosure.lean | ba7a81fde030c918335426b8265060532593164e3195d38e01932cc932aee015 |
| Goldbach/Research/PairedContinuation/ZeroOracleShadowWeaveAndKorialCalculusBridge.lean | 4c7db61ce7a181f8ddf9702879997fdbfa4991dc0b848d3776d8a50c87837e4e |
| Goldbach/Research/SemiprimeDifference.lean | 45e823c626fb0374365f1b4d07a4d51947fe719844938dac5a81ab5400c54544 |
| RiemannHypothesis/Research/EFTWeilLcmAnchorAndMultipoleBridge.lean | eebe8827ade45a70b32681aa68419fcc2952a3eaf62831b3db453c5c5e78efa5 |
| RiemannHypothesis/Research/ERHComplexTrivialZerosQAMAndIntegralB4Bridge.lean | e2b4226291b370beee3fd5551675a8289d8aee312bce355a195786cb1628b40d |
| Topologies/ModularSignatures.lean | 734f7d3e392788a8a5930d7eb90eb2436083ac934ec832b408ad1733b4e893be |
| Topologies/SignedCoordinateGridTopology.lean | 78c31ce2e04e4feb5cb120d1727d1297be5394fb925a87e26bd60a1571817e08 |

Additional upstream sources are the archived baseline stdout (hash 6b0b7903848cbcf552ececf35bc597d0b5b433e0009c6b8f95bd0e741de757d1) and the certified Run 16B raw-moment receipt (hash 6e456d5222dc70a2b6c80e46ddd2434565b2099c16cb84c13080b82ceb1f8add).

