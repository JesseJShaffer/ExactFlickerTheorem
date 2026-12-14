# Run 25 reproduction manifest

The [producer](probe_r25_rh_grh_r1859_barrage_legendre_phase.py) writes the [receipt](receipt_r25_rh_grh_r1859_barrage_legendre_phase.json) and [scientific findings](findings_r25_rh_grh_r1859_barrage_legendre_phase.md). This manifest records the execution and independent checks for the isolated Tier C lab.

## Reproduction

Run from the ExactFlickerTheorem checkout. The two invocations use fresh Python interpreters, one BLAS thread and disabled bytecode output.

```bash
lab=research/Run25_RH_GRH_R1859_Barrage_And_LegendrePhase_Lab
py=/home/nothideokuze/VirtualFiles/venv/bin/python3
for trial in 1 2; do
  OPENBLAS_NUM_THREADS=1 /usr/bin/time -f '%e seconds, %M KiB peak RSS' "$py" -B "$lab/probe_r25_rh_grh_r1859_barrage_legendre_phase.py" || exit 1
  sha256sum "$lab/receipt_r25_rh_grh_r1859_barrage_legendre_phase.json" "$lab/findings_r25_rh_grh_r1859_barrage_legendre_phase.md"
done
"$py" -B Tracking/Build_Audits/audit_nff_research_lab.py "$lab/" --mode eft --json
```

The environment used CPython 3.12.3, NumPy 2.5.4 and mpmath 1.3.0. Wall times are measured outside the numerical receipt. The checkout’s existing `research/Run*/receipt_*.json` Git ignore rule applies to the numerical receipt on disk.

| Final producer execution | Wall time | Peak RSS |
|---|---:|---:|
| First fresh process | 93.41 s | 1,581,160 KiB |
| Second fresh process | 91.22 s | 1,581,080 KiB |

An outer driver retained the first receipt and findings in memory and compared every byte after the second execution. Both matched. The driver independently reserialized the scientific results and the nested shell forecast, verified both SHA-256 seals on each pass, and checked that the producer itself retained the same digest. The final EFT audit reported `status=PASS`, `passed=true` and `violation_count=0`. The receipt records 19 positive scientific outcomes and three failed hypotheses. Its separate implementation checks all passed.

| Artifact or canonical object | SHA-256 |
|---|---|
| Producer | `eaf43fc39f221f2bf85e8ca3c86023924b22c88dee69586411be63c5ee427dbb` |
| Results | `cd73fffb23a88f3e1e6a1c1ba14511fa468986fc58f0fb83b46705d513bd3092` |
| Complete receipt, 3,466,606 bytes | `92cd482dfd3c15964791b100277767231fbf8eb8f8c6aa74af68b1c41d4138c3` |
| Findings | `564401b0353f888b081126213bca246f9ee2ffb43973bb177550565c567187e0` |
| Prospective shell forecast | `f261bc46004e77b3a24f503f406fbe7cbb3830540c8c6c4b019e828d58d18680` |

## Input custody

The producer checks the prescribed six immutable Lean digests before the forecast and after the calculations. The receipt lists all paths and hashes under `results.inputs`. After sealing the prospective shell rows, it reads the sealed Run 16B, 23 and 24 numerical receipts and verifies each file and its canonical results digest. Methods come from the read-only Run 18–24 Python producer chain. All run output goes into this directory.

The forecast uses factorial charts and exact quotient/remainder placement. For a source q, the cofactor address u satisfies n=qu+rem and the physical coordinate is n=t·A+r. Distinct Pven source and character lanes, source depth, chirality, overlap credit, suffix clipping and the square cutoff are preserved on their respective carriers. The macro computation regenerates all fourteen integer Exact Species and binds squarefree composites to their canonical lemniscate outer-lobe witnesses. At m=128 the exact (k,V,U) is (112742891520,671545,16777216). The producer checks both limb overflow bounds before extending the inherited summation KFlexp evaluator. Its syntax tree was independently scanned for exponentiation, power calls, complex literals or constructors, and gcd calls.

## Independent controls

- The 277-digit ξ trapezoids intersect on two grids. All 18 required normalized moment boxes lie strictly inside the archive. All 43 archived raw ξ boxes contain their new counterparts strictly. Exact rational Horner checks independently recover all 43, 58 and 56 alternating signs of the archived top polynomials. The new LDLᵀ tables measure actual normalized pivots at every requested degree and shift.
- A second calculation differentiated the log of the original two-exponential expression numerically at 251 nodes. It agrees with the directed curvature enclosures to within 2.1×10⁻²³ after Richardson extrapolation. The analytic majorant in the findings extends strict log-concavity to every real argument. For the continuous heat certificate, independent rational monomial evaluation at 66 witnesses covered both endpoint shifts and centers −0.10, 0 and +0.10. The producer verifies all 1,584 sign witnesses over their entire parameter cells.
- The real Weil calculation evaluates every one of 78,734 prime-power addresses per filter through one million. An address-first census and independent 384-bit integer evaluation cover all 1,262 depth-one, two and three terms through 10,000 per filter. The spectral packets have a real squared-amplitude representation. The arithmetic answer includes the archimedean, conductor, pole and infinite-tail terms. The principal formula uses ζ with conductor one. The source primes 2 and 3 are retained with their true character values.
- A dense m=11 address replay and all 12 m=112 charts and three locked/rough splits recover Run 24. At m=128 all 12 macro peaks are below one. The largest is √(143641/250200), approximately 0.757697. Ten of the 12 fast/slow ratios fell from m=112. The odd Möbius lag-one sign is positive at A=900 and negative at the other two anchors.
- Shell predictions were sealed before the physical target replay and before opening the three archived receipts. All 32 shells agree. Independent physical cofactor scans covered 1,118 wide-source clips at N=14,400 and 161,615 through every requested small-prime stage. The separate divisor-sum replay below checks all 25,912 clips on the 32 targets and the auxiliary shell.

## A candidate uniform phase inequality

For a chosen primorial W let ρ=φ(W)/W, a=⌊N²/q⌋ and b=⌊(N²+2N)/q⌋. The centered count in each source clip depends on both endpoint remainders.

\[
U_{\rm phase}(q)-\rho(b-a)
=\sum_{d\mid W}\mu(d)
   \left(\left\{\frac{a}{d}\right\}-\left\{\frac{b}{d}\right\}\right).
\]

The identity follows by counting the multiples of each divisor in (a,b] and expanding the two floors. Independent post-seal evaluation of the 256 signed divisor contributions at W=19# reproduced every stored count and centered sum. The producer replays this calculation in `B_post.divisor_replay`. At N=161,615 the signed sum is 15,228,316/323,323, while the permitted bound is 1,090,277,291/323,323. Their exact difference is 3,325.

For this specific band and debit, holding W fixed makes the bound per N tend to −2ρ log(3/2). The phase formula gives a bounded error per source, and the reciprocal-prime sum on the wide band tends to log(3/2). Head occupancy is o(N). The fourth-power cutoff bounds the repeated-incidence credit by 2T and the narrow debit by 3T. An independent mathematical review checked the limit, including perfect-square endpoints. A scale-uniform continuation therefore needs a growing primorial, a sharper cofactor debit or a different band. The exact centered sum gives a target for the growing-wheel path. [Reciprocal-prime estimate, Theorem 15](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/)

## Finite Hermite scaling and full-transform scope

For the common moment-fitted comparison, the finite slope below is Δlog(relative coefficient discrepancy)/Δ(n/d²), from the first to the last available shift. Values are rounded to five decimal places. The positive slopes at d=10 show why a monotone finite-scale extrapolation would fail.

| Degree | ξ | Gaussian field | Eisenstein field |
|---:|---:|---:|---:|
| 2 | −0.09785 | −0.17572 | −0.13508 |
| 6 | −0.77245 | −0.84218 | −1.13941 |
| 10 | +2.02131 | +4.78248 | +4.92305 |
| 16 | −3.66785 | +1.17105 | +2.33418 |

The findings include the separate published ξ scaling where equation (18) has a positive real scale. For the heat experiment the finite polynomials retain strict negative roots even at negative heat times. The Rodgers–Tao theorem implies the entire heat transform has a nonreal zero at each negative time. Together these facts identify precisely why the measured degree-and-shift rectangle cannot locate the full transition. [Jensen scaling](https://arxiv.org/pdf/1902.07321) · [de Bruijn–Newman theorem](https://arxiv.org/abs/1801.05914)
