# GAP-L1 research handoff

Start with **Research_report.md** for the conclusions, the correction to quotient geometry, the exact first-owner transfer, and the open all-shell inequality. The accompanying mathematical notes are source and proof records. Each JSON contains verification data for the neighboring script.

| Files | Purpose |
|---|---|
| crest.md, crest_schur.py, crest_schur_results.json | Exact 13#, 17#, 19# coefficients, suppression and physical variance |
| coupled_crest_sweep.py and three sweep receipts | Coupled block inequalities at 840, 3,360 and 6,720 slots |
| check_block_prices.py, block_prices_1018.json | Direct evaluation of rational Abel duals for every prefix tightening and the final 1.018 step |
| reset.md, medium.md, weight_algebra.md | Distributed primorial reset, analytic error budget, exact GPF weights and physical harmonic comparison |
| exception.md, kernel.md | Published exceptional-set input, native sources and evidence levels |
| wave_prefix.md, wave_prefix.py, wave_prefix.json | 18 finite signed-wave configurations, proper-onset count suppliers, certificates and limitations |
| period30.py, period30_results.json | Exact log enclosures, native anchors, 1,985 consecutive shells, six-vertex physical minimax test |
| goldbach.md, goldbach scripts and JSONs | Twelve V12 native row comparisons, one row's price certificate and the low-owner clearance correction |
| v12_inputs | The native V12 diagnostic script and its reference JSON, byte-for-byte from the earlier handoff, for reproducible keyed checks |

From this directory, the following commands reproduce the calculations. Only the period-30 minimax search requires NumPy, SciPy and SymPy. All mathematical comparisons that certify a sign, margin, or optimality bound use integer or rational arithmetic. These commands produce some of the included receipts again.

~~~sh
python crest_schur.py --output crest_schur_results.json
python coupled_crest_sweep.py --crests crest_schur_results.json --output coupled_crest_sweep_results.json
python coupled_crest_sweep.py --slots 3360 --ratios 1010,1015,1017,1018,1019,1020 --crests crest_schur_results.json --output coupled_crest_sweep_3360.json
python coupled_crest_sweep.py --slots 6720 --ratios 1016,1017,1018,1019 --crests crest_schur_results.json --output coupled_crest_sweep_6720.json
python check_block_prices.py
python period30.py
python wave_prefix.py
python goldbach_clock_dual.py --archive v12_inputs/native_species_owner_quota.json
python goldbach_v12_cells.py v12_inputs
python goldbach_v12_all.py v12_inputs
~~~

The written and computed results are research evidence. The source inventory identifies the earlier Lean declarations and receipts. The live kernel build was not modified.
