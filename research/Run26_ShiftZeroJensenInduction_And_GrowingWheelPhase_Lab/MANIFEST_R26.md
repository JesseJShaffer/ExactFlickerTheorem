# Run 26 reproduction manifest

This directory contains the Tier C experiment on shift-zero Jensen induction and prime counts between consecutive squares. The producer writes the findings and numerical receipt. The receipt stores interval endpoints, signed counts, input fingerprints and a separate register of scientific outcomes. [Producer](probe_r26_shift_zero_jensen_induction_growing_wheel_phase.py) · [Findings](findings_r26_shift_zero_jensen_induction_growing_wheel_phase.md) · [Receipt](receipt_r26_shift_zero_jensen_induction_growing_wheel_phase.json)

## Reproduction

From the ExactFlickerTheorem checkout, run the following commands. The recorded environment uses CPython 3.12.3, NumPy 2.5.4 and mpmath 1.3.0 on x86-64.

```bash
lab=research/Run26_ShiftZeroJensenInduction_And_GrowingWheelPhase_Lab
py=/home/nothideokuze/VirtualFiles/venv/bin/python3
for trial in 1 2; do
  OPENBLAS_NUM_THREADS=1 /usr/bin/time -f '%e seconds, %M KiB peak RSS' "$py" -B "$lab/probe_r26_shift_zero_jensen_induction_growing_wheel_phase.py" || exit 1
  sha256sum "$lab/receipt_r26_shift_zero_jensen_induction_growing_wheel_phase.json" "$lab/findings_r26_shift_zero_jensen_induction_growing_wheel_phase.md"
done
OPENBLAS_NUM_THREADS=1 "$py" -B Tracking/Build_Audits/audit_nff_research_lab.py "$lab/" --mode eft --json
```

## Input and address conventions

- The producer checks the six frozen Lean files listed in `results.inputs` on entry and exit. Its numerical inputs are the sealed Run 16B, 23, 24 and 25 receipts. The older Python producers supply factorial coordinates, disjoint Pven carriers, the square-cutoff shell generator, the additive KFlexp evaluator and Exact Species ownership. The four archived receipts and destination shells are first opened after the source forecast has been sealed in memory. The tracked verification script is invoked read-only as prescribed.
- The 388 archived shell indices and 392 written indices overlap in 356 places. Their union contains 424 distinct targets. The independent control at 14,400 brings the prospective population to 425. Every comparison uses the same open square shell of length 2N. A cofactor interval is left-open, right-closed. Zero narrow-band width includes every prime source from just above the head cutoff through N.
- The receipt labels floor and ceiling prime cutoffs separately. A requested core that exceeds the nominal growing threshold has two explicit interpretations. The main series clips the core to the nominal threshold. The `literal_` series keeps every prime of the requested core and records the resulting change in the physical count. The numerical estimates of the continuum model are stored separately from the per-shell certificates.
- In the Jensen tables, root indices start at one and run from the most negative root toward zero. Raw signed values, term-normalized amplitudes and distances to the two coefficient thresholds answer different questions. Exact bounds and individually indexed root brackets are recoverable from `A1` and `next_moment`. The three complete coefficient banks are field-specific. All Hermite integral and heat-deformation checks use the ξ bank.
- In the macro-wave tables, `mu` denotes the odd-supported walk and `bare_mu` the full Möbius walk. All five walks share physical block endpoints for a given anchor and frontier. At the new anchor the odd-supported walk also retains its owner-locked and joint-rough increments and their cross term. The variance uses complete waves. Gross cost includes the clipped edge addresses.

## Independent checks

Polynomial endpoint signs are replayed with a second rational monomial evaluator. The Hermite recurrence integrates the two shifts independently of the archived moment-polynomial evaluation. The bare Möbius identity is replayed at every address of the small frontier and compared against the sealed larger-frontier controls. Physical cofactor pulses on all wide clips of three shells independently recover the three signed Bonferroni layers. A separate floor and remainder computation reconstructs their centered sum.

The exact shell forecasts have one source-vector digest and a factorial quotient/shear digest for each target. The three control targets additionally retain the compressed vectors themselves. The findings give the proof of the fixed-core overcharge and the hypotheses needed to transfer the full growing-wheel mean to an individual shell.

## Execution record

Two successive fresh interpreters produced byte-identical findings and receipts. The outer driver held the first copies in memory through the second run. It also independently serialized the results and the prospective forecast and verified their SHA-256 digests.

| Execution | Wall time | Peak resident memory |
|---|---:|---:|
| First | 87.31 s | 1,660,752 KiB |
| Second | 87.13 s | 1,660,424 KiB |

| Artifact or canonical object | SHA-256 |
|---|---|
| Producer | `384862c7b6772acb9d56d2966dc5c2c8f892fc2812af17d81984b7cefef993f1` |
| Results | `37bf56d72e8110d427320761c4a862e2cf7a74ae40d4c15a9366003a9fc68b35` |
| Complete receipt, 12,160,088 bytes | `99e3873717d53c9522ad9f9a3b35c010b84f60e1045686a50af783db26779ea1` |
| Findings, 135,913 bytes | `ead534b9d539d9443ae5d4584f56d276d394c1b452431b23aec1281fdfe4bdf0` |
| Prospective forecast | `e506e309437ef2d72bb7c4fb5b4d1bc1fb1075e1e039ffd48d399fd1be2ae317` |

The EFT audit returned `status=PASS`, `passed=true` and `violation_count=0`. A separate AST walk also returned zero occurrences of exponentiation, complex literals, complex arithmetic constructors or GCD calls in the producer. All implementation checks passed. The 27 scientific outcomes comprise 17 positive results and 10 hypotheses that failed their specified tests.

A separate rational calculation reproduced all 737 next-coefficient threshold signs at the corresponding root-bracket midpoints. It also verified both credited lower bounds and their exact relation to the centered errors for all 17,032 combinations of chart, band and target. The main controls cover 1,528,374 prospective prime-source rows. At the three replay targets, 25,924 distinct wide-source clips contain 377,177 physical cofactor addresses and produce 105,352 comparisons across the tail charts. The 1,474 independent Jensen root-bracket replays cover both shifts.

The checkout's existing `research/Run*/receipt_*.json` ignore rule covers the numerical receipt. The producer recreates it locally using the commands above.
