5UP EXACT PA–PA THREE-TYPE RADIUS SURVEY — v1, 2026-11-22

Run types:
 A. Full exact first-witness census: 499,953 even targets E=96..1,000,000;
    one file PA_PA_fullrange_firsthit.csv.gz. This file holds the actual
    earliest midpoint and Extremis prime-source positions / ranks, not
    all Goldbach pairs. The bytearray-sieve audit is standard Python.

 B. Balanced detailed census: 4,578 sampled targets; complete PA–PA pairs
    and radius lists: PA_PA_target_survey.csv and PA_PA_full_radius_lists.csv.gz.
    All targets in 4! regime, 240 targets per even family in each later
    factorial regime, and specified original-research checkpoints. Requires
    numpy. The full radius catalog holds semicolon-separated increasing radii.

Sources: six supplied 2026-11-22 PDFs (not redistributed in this package).
  OMC-PA-PA-Corrected.pdf; two-step-law-version1.pdf;
  Raster-Clipping-MURWindow.pdf; COSET-Generator.pdf;
  TwoP-Rule.pdf; Flicker Multistrike.pdf.

This is a finite research survey and independently executable PA–PA reference;
it neither creates nor claims a kernel-checked Goldbach proof. The exact prime
bitmap is computed directly via sieve for comparison ground truth, not produced
via the Lean wave transform. Every counted PA–PA hit is prime+prime, never
prime+P2 or coprime-only chord. G2 stages overlap. G3 E-X is auxiliary.

Reproduce in Python 3 with numpy:
  python3 5UP_PA_PA_Three_Type_Survey_v1.py --max-even 1000000 \
    --samples-per-family-regime 240 --seed 20261122 \
    --out-dir ./survey_reproduced --emit-radius-catalog
  python3 5UP_PA_PA_FullRange_FirstHit_Audit_v1.py --max-even 1000000 \
    --out-dir ./survey_reproduced

The optional --emit-radius-catalog writes plain CSV. gzip it after generation
for size comparable to PA_PA_full_radius_lists.csv.gz.

Recommended entry point: 5UP_PA_PA_Three_Type_Radius_Survey_Report_v1_2026-11-22.md
