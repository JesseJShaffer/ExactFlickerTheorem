# 5UP primorial-wave first-incidence research — v2.1

**Scope:** Extend `5UP_Exact_Primorial_Wave_Collision_Spectrum_v2.py` without replacing its unsigned OMC interpretation. Python 3.10+, standard library only. Research reference; not a Lean proof, world-record certification, or scalable all-owner sieve.

## New components

* Exact \(\chi_4(n)\) over odd physical positions, including the genuine Dirichlet beta/Catalan summand \(\chi_4(n)/n^2\). The printed Catalan sums use Decimal approximations of exact finite rational sums; only the integer signs and strike accounting are strictly exact.
* Prime source and endpoint subfamilies: `P_Lower={2,3,5}`; for known primes `p>=7`, `P_R1/R5/R7/R11` by `p%12`. For the source prime \(q\), \(\chi_4(q)=+1\) in R1/R5, \(-1\) in R7/R11.
* The **cofactor is essential**: for odd \(n=qm\), \(\chi_4(n)=\chi_4(q)\chi_4(m)\). A negative q does not imply a negative composite Catalan term. `LPF_q1_signed_chi4`, `LPF_q2_signed_chi4` keep this correctly.
* Prime **endpoint** beta(2) term is recorded as an exact fraction: `chi4(p)/p^2 + chi4(p+g)/(p+g)^2`. For `g%4==2` it is a near-cancellation of relative size `~g/p`; for `g%4==0` both endpoint terms reinforce. This is prime-only endpoint accounting, not the full Catalan series.
* Phase-return is \(q_1q_2\) primorial waves for the unsigned strike pattern, but \(2q_1q_2\) for the **signed** source phase on primorial stages \(W\equiv2\pmod4\). This sign-flip does not make the physical \(1/n^2\) weights periodic.
* Exact overlap correction \(q_1 \cap q_2\) is retained. `LPF_q1_owned_proper` and `LPF_q2_owned_proper` count distinct first proper owners after their square onset. Earlier prime-self/pre-onset strikes are reported separately.
* An optional small-integer factorization **audit only** (`--factor-audit-max`) resolves GPF subfamily and all 13 indexed RSC species for selected physical hits. It never attempts to factor 21-digit endpoints in the hot loop.
* Optional **same-width** first-vs-later control generation uses the unchanged original 5UP/P(n+1) wave-prime generator. It is retrospective, and first and later gaps are not matched by numerical scale.

## Reproduce the archived v2 checks and new signed statistics

Keep these source files in one directory:
- `5UP_Exact_Primorial_Wave_Collision_Spectrum_v2_1.py`
- `first_incidence_local_wave_clocks.csv`
- `high_scale_local_wave_clocks.csv`
- `5UP_FirstIncidence_ExactOwner_Research_v1.py` (needed **only** when `--control-scan` is used)

```bash
python3 test_5UP_Exact_Primorial_Wave_Collision_Spectrum_v2_1.py

python3 5UP_Exact_Primorial_Wave_Collision_Spectrum_v2_1.py \
  --first-wave first_incidence_local_wave_clocks.csv \
  --high-scale high_scale_local_wave_clocks.csv \
  --factor-audit-max 2000000 \
  --control-scan 2000000 \
  --controls-per-width 25 --min-later 10 \
  --out-dir wave_catalan_subfamily_v2_1
```

Small direct replay:

```bash
python3 5UP_Exact_Primorial_Wave_Collision_Spectrum_v2_1.py \
  --single 101412319996363309069 1854 210 11 13
```

## Outputs

`mod4_catalan_prime_subfamily_spectrum.csv`: 391 archived rows, including repeat high-scale checkpoints. Distinct `(p,g,W)` stage records = 375; unique `(p,g)` events = 95. All six v2-compatible unsigned fields match the source CSVs.

`summary_v2_1.json`: per-stage signed/unsigned means, endpoint subfamilies, and the 1854-record replay. `first_vs_later_mod4_controls.csv` and `control_summary_v2_1.json`: finite same-width controls.

**Interpretation:** Signed phase percentiles have no natural universal “higher is better” direction until a predictive hypothesis is separately justified. At W2310 and W30030, the archived mean signed percentile is near 0.5. Retain chi4 for mathematical completeness but judge any predictive usefulness by held-out, preselected candidate-coordinate tests.

## Mathematical identity

Let \(U=\{u=a+t:\;1\le t<g,\;\gcd(u,W)=1\}\), \(a=p\bmod W\), and define

\[b_m(r)=\sum_{u\in U,\;u\equiv r\pmod m}1,\qquad b_m^\chi(r)=\sum_{u\in U,\;u\equiv r\pmod m}\chi_4(u).\]

For \(W\equiv2\pmod4\), and distinct odd external primes \(q_1,q_2\), the unsigned and signed two-clock strikes are

\[H(k)=b_{q_1}(-kW)+b_{q_2}(-kW)-b_{q_1q_2}(-kW),\]

\[H_\chi(k)=(-1)^k\left[b^\chi_{q_1}(-kW)+b^\chi_{q_2}(-kW)-b^\chi_{q_1q_2}(-kW)\right].\]

Each histogram argument is taken modulo its subscript. These identities use integer additions and histogram counts, not polynomial expansion. They say nothing about unstruck positions being prime until the complete proper-owner horizon is resolved.
