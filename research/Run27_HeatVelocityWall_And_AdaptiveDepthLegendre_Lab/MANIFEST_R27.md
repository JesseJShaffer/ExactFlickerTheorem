# Run 27 reproduction manifest

This isolated Tier C lab investigates Jensen root speeds and prime counts on open square shells. The producer writes the numerical receipt and the findings. It keeps exact rational and directed interval endpoints, source commitments, physical replay counts and separate scientific outcomes. [Findings](findings_r27_heat_velocity_wall_adaptive_depth_legendre.md) · [Producer](probe_r27_heat_velocity_wall_adaptive_depth_legendre.py) · [Receipt](receipt_r27_heat_velocity_wall_adaptive_depth_legendre.json)

## Reproduce the run

Run from the ExactFlickerTheorem checkout. The lab uses CPython 3.12.3 and NumPy 2.5.4 in the project virtual environment on x86-64. The recorded runs use one OpenBLAS thread and disable bytecode output.

```bash
lab=research/Run27_HeatVelocityWall_And_AdaptiveDepthLegendre_Lab
py=/home/nothideokuze/VirtualFiles/venv/bin/python3
for trial in 1 2; do
  OPENBLAS_NUM_THREADS=1 /usr/bin/time -f '%e seconds, %M KiB peak RSS' "$py" -B "$lab/probe_r27_heat_velocity_wall_adaptive_depth_legendre.py" || exit 1
  sha256sum "$lab/receipt_r27_heat_velocity_wall_adaptive_depth_legendre.json" "$lab/findings_r27_heat_velocity_wall_adaptive_depth_legendre.md"
done
OPENBLAS_NUM_THREADS=1 "$py" -B Tracking/Build_Audits/audit_nff_research_lab.py "$lab/" --mode eft --json
```

The existing Git ignore entry `research/Run*/receipt_*.json` applies to the generated receipt. The receipt can be recreated from the producer and its four archived numerical inputs.

## Input custody and conventions

- Six specified Lean files are fingerprinted before and after the calculations. `results.inputs` also records the file and canonical-result digests of Run 16B, 24, 25 and 26. The main producer seals its forecasts, including the separately constructed off-grid witness, before opening these four receipts or any destination shell. The older Python implementations supply the disjoint Pven generators, factorial wave and quotient coordinates, source ownership, theta quadrature and interval arithmetic.
- The shell run uses 440 target indices and the auxiliary 14,400 control. There are 48 targets in the four upper blocks. The separate calculation at 407,537 concerns one deliberately constructed source clip. The corner case that fourth order counts once too many is included in the sealed forecast and has an independent post-seal divisor calculation.
- For each shell, `B_pre.rows` gives the physical factorial anchor, the wave indices and slots of both endpoints, the source quotient/remainder digest, the exact overlap credit, and the LPF rail-by-species counts. The five species columns are semiprime, prime cube, repeat at the smaller prime, repeat at the larger prime, and squarefree triprime. The physical shell and first-owner replay after the seal recovers the prime count and total overlap credit. Each external source prime satisfies q≤N=⌊√(N²+2N)⌋. The earlier cofactor endpoints retain their own physical bounds.
- `B_pre.stages` records individual KFlexp Euler steps and both tables of contributor births. A birth is the quotient of two primorials. Its factorial lift includes the corresponding integer Γ ratio. Both calculations recover the exact inclusive boundary. The source cap derived from this quotient is checked independently against the incremental product at every cofactor endpoint.
- Each pair of tail orders has a physical signed count and an exact rational density. The adaptive centered error includes the density of the orders that are physically empty. Direct cofactor pulses and a separately built signed-divisor rank table replay every order on all wide clips of three control shells. The receipt retains the exact centered result in each of the two band conventions. The signed endpoint numerator for each active divisor was checked before aggregation.
- The heat calculation reports original-variable negative root brackets, heat speeds, ratios, speed gaps and the sensitivity at zero. The all-degree recurrence and the identity giving speed barrier 4 are algebraic. The finite continuum certificate uses fixed nodes, Taylor bounds, and reciprocal and ordinary differentiation. Its covered heat interval and polynomial degrees are explicit in `A_velocity.continuum`.
- `A_Hermite` independently integrates the theta function and its first two derivatives on two meshes. It checks the twice-integrated identity, the signed operator integral, its factored form, and positive tail onsets. `A_multiplier` covers every shifted degree in the specified range for which the stored moments suffice. It distinguishes the unweighted multiplier from its factorially weighted positive-moment sequence. `A_transport` checks the pole residues and their exact trace on all three families. The mean trace and the minimum individual residue are recorded separately.

## Execution and validation

Two fresh sequential processes produced byte-identical findings and receipts. The outer driver held the first two artifacts in memory and compared all bytes after the second run. On each pass it independently reserialized the results and forecast, verified both content hashes, and checked the producer fingerprint.

| Fresh execution | Wall time | Peak resident memory |
|---|---:|---:|
| First | 32.84 s | 304,968 KiB |
| Second | 32.77 s | 305,012 KiB |

| Artifact or canonical object | SHA-256 |
|---|---|
| Producer | `f78a481fe5d49ba9385c524255932f3e543c5369ecc869a57a5cbacbc51ff5b5` |
| Results | `da6c901f819e475a43cf141419c2767e64a8bf259b8016aed0917b38b94e3208` |
| Complete receipt, 5,033,660 bytes | `01eb0782db5829dd0c2389d8f8b8cfa5f9d9af9b49cb63677c63f49552a00463` |
| Findings, 68,864 bytes | `25b0945f95d110353977704ddcb9df3b6dd32563f4c6d3f7bea30176e101e89b` |
| Prospective shell forecast including the first fifth-hit witness | `2a9376488c73bdb996f7f5415e7990eedf2545e1da61ef0f26798ab497d43c43` |

The EFT-mode audit returned `status=PASS`, `passed=true` and `violation_count=0`. The independent AST walk found zero prohibited power operators, complex constructors or literals, and GCD calls. All implementation checks passed. Of the 44 scientific claims tested, 30 passed and 14 received guard identifiers.

The square-cutoff forecasts cover 2,035,263 source clips, with 4,070,526 comparisons of the two primorial caps. On the three independent replay shells, 57,808 wide-source clips contain 928,098 individual cofactor addresses. The signed-divisor calculation checks 47,121,498 active divisor/source combinations. Across the 440 primary targets, 288 clips could contain five outer contributors by size. None contained an actual fifth hit on a 37#-clear cofactor. The separate, constructively selected clip at N=407,537 contained exactly one.

A separate read of the receipt recomputed 3,528 exact phase and prime-budget identities, both cap histograms per band, and the sum of the root gaps in all 72 degree/family cases. A second implementation also replayed both ordinary and factorially weighted Hankel matrices in both shifts through order nine. Its 36 directed pivot intervals intersected the corresponding producer intervals. The tests at the highest order, 23, use the unit-triangular preconditioning documented in the findings.
