# Antigravity Investigation — Newton's Shadow Clock, Fourth-Root Bipartite Buchstab Clocks, Ptolemy's *Harmonics*, Euclidean Solids & Gap-Placement Hardening (`NSC-1`–`NSC-15`)

**Date:** `2026-11-23`  
**Workspace:** `ExactFlickerTheorem/research/Antigravity_Newtons_Shadow_Clock/`  
**Scope:** Strictly isolated research subfolder (`0` `.lean` files inside `research/`, zero edits to `5UP_Newtons_Shadow_Clock_v2/`, `Newtons_Shadow_Clock_MK2/`, `.oldinstructions/`, or canonical `#001`–`#149`). Every claim, identity, and empirical checkpoint below is backed by reproducible Python scripts and saved JSON receipts (**`17` scripts + `17` JSON receipts**).  
**Fidelity:** Preserves all 8 `ExactFlickerTheorem` invariants ([GEMINI.md](../../../GEMINI.md)): pure `PA-PA` channel from exact $\Phi_{0 \to t}^{\mathrm{PA}}$, disjoint LPF/GPF first-ownership, uncollapsed 6-cardinality OMC & Subset-2 tensor data, One-Arm Ratchet Repeating Middle Core, Master Factorial + K-orial/Squarorial anchors, 3-Pair Mod-12 split, Combined Shadow Band, and Difference-of-Squares / neutral scientific framing.

---

## 0. Complete Artifact & Reproducibility Manifest (`17` Scripts + `17` JSON Receipts)

| Track | Script | Saved Receipt | Runtime | Primary Objective & Key Finding |
|---|---|---|---:|---|
| **`NSC-1`** | [nsc1_lagfree_cross_owner_and_g05_r027.py](nsc1_lagfree_cross_owner_and_g05_r027.py) | [nsc1_results.json](nsc1_results.json) | `40.41s` | Phase-filtered cross-owner $k_p k_q \le J_{p,q}$ (`100%` heavy-pair binding vs. `0/276` unfiltered) vs. `G0.5` ($z_4$) |
| **`NSC-2`** | [nsc2_lagfree_moment_gram_floor.py](nsc2_lagfree_moment_gram_floor.py) | [nsc2_results.json](nsc2_results.json) | `3.85s` | 2nd-moment (`ls2`) & 4th-moment (`m4`) Laguerre–Samuelson floors for `W`, `v2` forest, and `G0.5` (`+3,602` on `10! h=210`) |
| **`NSC-2b`** | [nsc2b_symbolic_g05_gram_scaling.py](nsc2b_symbolic_g05_gram_scaling.py) | [nsc2b_results.json](nsc2b_results.json) | `0.21s` | 100% lag-free symbolic `G0.5` diagonal `F7–F13` Gram floor (`+3,022` on `10! h=2310, ph=268`, `var_r = 0.959`) |
| **`NSC-3`** | [nsc3_pythagorean_pentagonal_and_legendre_clock.py](nsc3_pythagorean_pentagonal_and_legendre_clock.py) | [nsc3_results.json](nsc3_results.json) | `1.59s` | Generalized Pentagonal Square-Onset Lattice ($k \le 1{,}000$), Euler–$\chi_{+12}$ sign law, & Codex `S=10,561` guardrail crushed |
| **`NSC-4`** | [nsc4_pentagonal_spawning_and_simplicial_vertices.py](nsc4_pentagonal_spawning_and_simplicial_vertices.py) | [nsc4_results.json](nsc4_results.json) | `0.26s` | `34,546/34,546` exact checks of 0-carry base-$p^{2e}$ Pentagonal spawning, CRT corners, & 2D `G0.5` simplicial collapse (`S4=0`) |
| **`NSC-5`** | [nsc5_exact_clipped_gram_covariance.py](nsc5_exact_clipped_gram_covariance.py) | [nsc5_results.json](nsc5_results.json) | `0.50s` | Clipped off-diagonal `F7–F13` Gram covariance (`+1.1%` at `10! h=210`, `-11.0%` to `-50.2%` strictly negative on `h=2310, 30030`) |
| **`NSC-6`** | [nsc6_2d_triangle_free_simplicial_and_edge_cases.py](nsc6_2d_triangle_free_simplicial_and_edge_cases.py) | [nsc6_results.json](nsc6_results.json) | `2.93s` | 2D triangle-free graph upgrade of `F0196` (`V-1 → V²/4` edges): discovers exact zero-slack Legendre bipartite split |
| **`NSC-7`** | [nsc7_uncollapsed_hypercube_edge_case_audit.py](nsc7_uncollapsed_hypercube_edge_case_audit.py) | [nsc7_results.json](nsc7_results.json) | `0.43s` | Exhaustive `S=1..1,000` + `S=10^6` exact zero-slack verification & uncollapsed hypercube audit (`99.81%` on `10!`, `11` edge sites) |
| **`NSC-7b`** | [nsc7b_symbolic_bipartite_gram_check.py](nsc7b_symbolic_bipartite_gram_check.py) | [nsc7b_results.json](nsc7b_results.json) | `0.57s` | 100% lag-free symbolic Bipartite `F7–F13` Gram floor: **`+378`** on `9! h=210`, **`+5,099`** on `10! h=2310`, `+5,078` `m4` on `10! h=210` |
| **`NSC-8`** | [nsc8_buchstab_quadratic_shell_clocks.py](nsc8_buchstab_quadratic_shell_clocks.py) | [nsc8_results.json](nsc8_results.json) | `0.99s` | Buchstab fourth-root ladder (`S=100..10^6`), 100- & 50-shell consecutive scans (`T_z` CV `0.191%`), & **`100%` zero-persistence edge turnover** |
| **`NSC-9`** | [nsc9_pythagorean_harmonics_and_gauss_spectrum.py](nsc9_pythagorean_harmonics_and_gauss_spectrum.py) | [nsc9_results.json](nsc9_results.json) | `6.58s` | Pythagorean `(A,G,H,C)` musical right triangle (`946/946`), `10,000/10,000` exact pure-`ℤ` quadratic sawtooth, Gauss-sum parity, & Goldbach (`98.06%` in `q ≤ 15`) vs. Legendre (`1.57%`, white-noise flat) harmonic duality |
| **`NSC-10`** | [nsc10_ptolemy_pythagoras_energy_pincer_and_3d_lift.py](nsc10_ptolemy_pythagoras_energy_pincer_and_3d_lift.py) | [nsc10_results.json](nsc10_results.json) | `0.25s` | **Gudermannian *Almagest*–*Harmonics* Unification** ($z_M(r) = \frac{H}{C} + i\frac{g}{C}$, $\tan\frac{\theta}{2} = \tanh\frac{1}{2}\ln\frac{b}{a}$), Modular Gaussian Pole dichotomy, Terminating Newton ($\Delta^3 = 0, \Delta^5 = 0$), & **Greedy `(Q_M, C_M, F_3)` Cardinality Pincer** (`76.4%` saturated-cell rescue, `3D F_3` beats `2D Q_M/C_M`, `+481` on Legendre `S=10,561`) |
| **`NSC-11`** | [nsc11_ptolemy_harmonics_wavelets_stormer_mahler.py](nsc11_ptolemy_harmonics_wavelets_stormer_mahler.py) | [nsc11_results.json](nsc11_results.json) | `0.10s` | Exact-depth $U(W_p)$ wavelet lift & extended zero-dropout lock ($[p^e p_{\mathrm{next}}, p^e p_{\mathrm{next}}^2)$), Størmer (`4, 10, 23, 40`) & Mahler (`0` 4-slot blocks in `11`-limit; `<0.5%` $z$-smooth vs `89.9%` external-cofactor composites on Legendre shells), empirical Baker commas (`3¹²/2¹⁹`, `81/80`, `5⁶/(2⁶·3⁵)`), & `500/500` Prime-Gap Telescope |
| **`NSC-12`** | [nsc12_euclidean_solids_3d_shells_and_simplicial_topology.py](nsc12_euclidean_solids_3d_shells_and_simplicial_topology.py) | [nsc12_results.json](nsc12_results.json) | `0.08s` | 5 Euclidean Solids $\Delta^3$, **NEW `6k±1` `C-A` Centered-Hexagonal Law** ($(6k\mp 1)^3\pm 1 = 18 k H_{2k+[+]}$, $\mathrm{Dod}_k = P_5(k)(3k-2)$, 3D Cubic Spawning), **3D Cubic Shells `(C^3,(C+1)^3)`** (`99.95%` exact, `0` 3-factor slack, CV `0.751%`, `ls2_norm = +0.952`), `G0.5` simplicial curvature (`q_bar: 2.44 → 5.25`, `E/F → 3.01`), & `5`-smooth log-space Bragg order (`44×` WN) |
| **`NSC-13`** | [nsc13_bipartite_gap_placement_and_a7_reset_hardening.py](nsc13_bipartite_gap_placement_and_a7_reset_hardening.py) | [nsc13_results.json](nsc13_results.json) | `5.33s` | **Gap-Placement Window Caps & Strict `A.7` `10!` Reset:** Guarded Fourth-Root Bipartite cuts `v2` `odd` gap cap `402 → 118` (**`1.035×`** true max `114`!) & cuts FI candidates **`30×`** (`99.9%` excl.); on `10!` `A.7` sliver `W_ext = 90,720`, achieves **`5,964 / 5,964 = 100.00%` (`0` slack!)** & flips all 6 `Δ=720` whole-family floors `-113..-220 → +287..+760` (`m4`) / `+501..+1,146` (`mod-5`) |
| **`NSC-14`** | [nsc14_gap_placement_pincer_and_mur_clock_avoidance.py](nsc14_gap_placement_pincer_and_mur_clock_avoidance.py) | [nsc14_results.json](nsc14_results.json) | `0.41s` | **MUR Clock Avoidance & Stencils:** Stage-1 `W210` clears `100%` of `16`-tile cells at `M~10k,30k`; exact **`0.000%`** external LPF-owner persistence (`q ≥ 5`) across `Δ ∈ {2,4,6,8,12}` on `8!`/`9!`; `Δ_M^3 = 0` verified with `0.0` swaps/step on sparse tile; all 12 record prime gaps up to `112` covered by **`2..5` fixed upper primes** |
| **`NSC-15`** | [nsc15_wide_band_guarded_bipartite_and_fine_placement.py](nsc15_wide_band_guarded_bipartite_and_fine_placement.py) | [nsc15_results.json](nsc15_results.json) | `1.43s` | **NEW Universal `4 B^{2/3}` Wide-Band Guarded Fourth-Root Bipartite Zero-Slack Theorem:** `0` mismatches across ALL `149` bands `c=2..150` (`705,794` sites), `C=1` cubic shell (`0` mismatches), & `c=200` (`160,600`-wide = `28.2` Legendre shells, `0` mismatches!); `128`-tile fine-cell pincer (`+18` over `oldB`, `9` pure placement rescues, `5` `Q_M`-only / `5` `C_M`-only) |

---

## Executive Verdict (Six Headline Discoveries Ready for Formalization)

1. **Exact Zero-Slack Fourth-Root Bipartite Legendre Identity & `100%` Zero-Persistence Edge Turnover (`NSC-6`, `NSC-7`, `NSC-8`):**
   - Setting $z = \lfloor\sqrt{S}\rfloor \approx B^{1/4}$, $c = \lfloor B^{1/3}\rfloor$ ($B = (S+1)^2 - 1$), $A_{\mathrm{mid}} = (z, c]$, $B_{\mathrm{hi}} = (c, S]$ yields an **unconditional, zero-slack, zero-$S_3$ exact identity for EVERY integer $S \ge 1$**:
     $$\pi\bigl((S^2, (S+1)^2)\bigr) \;=\; \bigl|T_{\lfloor\sqrt{S}\rfloor}\bigr| \;-\; \sum_{\lfloor\sqrt{S}\rfloor < p \le S} \bigl|S_p(T_{\lfloor\sqrt{S}\rfloor})\bigr| \;+\; \sum_{p \in A_{\mathrm{mid}},\, q \in B_{\mathrm{hi}}} \bigl|S_{pq}(T_{\lfloor\sqrt{S}\rfloor})\bigr|,$$
     verified with **`0` slack on ALL `1,000/1,000` shells $S = 1..1{,}000$** plus large checkpoints through **`S = 1,000,000`** (`162,006 - 110,369 + 20,776 = 72,413 = π`).
   - Every bipartite edge $(p, q) \in A_{\mathrm{mid}} \times B_{\mathrm{hi}}$ obeys $pq > S^{7/6}$, yielding **two unconditional structural laws**:
     - **Unit-Weight Edge Law ($S \ge 64$):** $|S_{pq}(T_z)| \in \{0, 1\}$ identically (verified `100%`).
     - **100% Zero-Persistence Consecutive-Shell Turnover ($S^{7/6} > 4S + 4$, i.e., $S \ge 1{,}000$):** **Zero** bipartite edges can persist from $I_S$ to $I_{S+1}$ (verified `0` persisted out of `~305` edges across all `12/12` transitions `S = 10,555 → 10,567`, and no edge repeats for at least $\lfloor S^{1/6}/2 \rfloor$ shells!).
   - On Buchstab's fourth-root ladder ($u = \log(2S)/\log\sqrt{S} \to 2^+$), exact `S = 10^6` densities match Buchstab theory to `0.5%` (`|T_z|/(S/\ln S) = 2.238` vs. $4\omega(4) \approx 2.244$; semiprimes $k_1 = 1.094$ vs. $\log 3 = 1.099$; triangles $k_3 = 0.1434$; `raw_lb = 71.3%`). Moreover, `Corr(S_1, |E_bip|) = +0.4884` provides strong natural cancellation across consecutive shells.
2. **Fundamental Harmonic Duality Between Linear Goldbach Clocks & Quadratic Legendre Clocks (`NSC-9`):**
   - At `L = 2,310 = 11#` (where `q ≤ 15` is `1.86%` and Just-Intonation `5-smooth` is `1.26%` of AC frequency bins):
     - **Goldbach Linear Clock (`H = 40,320`):** **`98.06%`** of AC variance sits inside `q ≤ 15` (**`52.7×`** white noise!) and **`94.36%`** inside `5-smooth` Just-Intonation harmonics (`q = 3`: `82.78%` Perfect Fifth/Twelfth; `q = 5`: `10.28%` Major Third; `q = 7`: `3.01%`; `q = 15`: `1.30%`; `q = 11`: `0.68%`), matched to **`0.01%`** by `L_bip(E)`! This explains mathematically why Newton's primorial operator $\Delta_{P_n\#}$ collapses Goldbach variance so sharply.
     - **Legendre Quadratic Clock (`S = 10,000..12,309`):** **`q ≤ 15` holds ONLY `1.57%`** (`T_z`: `1.16%`) and **`5-smooth` holds ONLY `0.71%`** — **at or below flat white noise (`1.86%` / `1.26%`)**! Over `91.85%` of Legendre AC energy spreads flatly across higher denominators (`2310: 21.04%`, `1155: 20.08%`, `385: 10.32%`), matching $\varphi(q)/(L - 1)$ to within `1%`!
   - **Why (`10,000 / 10,000` Verified Pure-`ℤ` Identity + Gauss Sum Parity):** Every small prime $p$ obeys the **exact pure-`ℤ` Period-$p$ Quadratic Sawtooth Identity**:
     $$p \cdot A_p(S) \;=\; 2S \;+\; (S^2 \bmod p) \;-\; \bigl(((S+1)^2 - 1) \bmod p\bigr),$$
     whose error $\varepsilon_p(S) = A_p(S) - 2S/p$ is strictly periodic mod $p$, has mean `0`, and has **$O(1)$ variance independent of $S$** (`0.074`–`0.240`) — unlike Goldbach's $O(\mu / p)$ singular-series spikes! Simultaneously, the quadratic phase sum obeys $|G(k, p)| = \sqrt{p}$ (flat white-noise modulus), splitting purely by **Pythagorean primes** ($p \equiv 1 \pmod 4 \implies G(1, p) = +\sqrt{p} \in \mathbb{R}$) vs. **inert primes** ($p \equiv 3 \pmod 4 \implies G(1, p) = +i\sqrt{p} \in i\mathbb{R}$). Consequently, Legendre shell counts exhibit extraordinary stability without primorial freezing (`T_z` CV = **`0.473%`** at `S = 10,500` → **`0.191%`** at `S = 50,000`; `π(I_S)` CV = `2.31%` → `0.948%`, yielding strong Laguerre–Samuelson floors `ls2 = +4,314`, `m4 = +4,468` across `50` consecutive shells!).
3. **Pythagorean Generalized Pentagonal 0-Carry Spawning & Musical-Proportion `(A, G, H, C)` Right Triangle (`NSC-3`, `NSC-4`, `NSC-9`):**
   - Every 6-rough square onset in `R1 mod 24` (`E02/E08`) is indexed by Generalized Pentagonal coordinates $\mathcal{P}(x) = (x^2 - 1)/24$: $(6k \mp 1)^2 = 24 P_5(\pm k) + 1$, alternating gnomons $(k, 2k+1)$, Euler sign $(-1)^k = \chi_{+12}(6k\pm 1) = \chi_4(6k+1) = -\chi_4(6k-1)$, and quadratic Newton termination $\Delta^2 P_s(n) = s - 2,\; \Delta^3 = 0$.
   - **Zero-Carry Base-$p^{2e}$ Spawning (`34,546 / 34,546` exact):** $\mathcal{P}(p^e m) = p^{2e}\mathcal{P}(m) + \mathcal{P}(p^e)$ with $0 \le \mathcal{P}(p^e) < p^{2e}$, giving exact `iff` prime-power depth detection $p^e \mid x \iff \mathcal{P}(x) \equiv \mathcal{P}(p^e) \pmod{p^{2e}}$, commuting hypercube CRT corners, and repeated squaring $\mathcal{P}(x^2) = 24\mathcal{P}(x)^2 + 2\mathcal{P}(x)$.
   - **Pythagorean Musical-Proportion `(A, G, H, C)` Right Triangle (`946 / 946` exact rational checks):** On every Goldbach pair $a + b = 2M = E$ ($g = b - a = 2r$), Arithmetic $A = M$, Geometric $G = \sqrt{ab}$, Harmonic $H = \frac{2ab}{a+b} = M - r^2/M$, and Contraharmonic $C = \frac{a^2+b^2}{a+b} = M + r^2/M$ satisfy $A \cdot H = G^2 = ab$ and $H^2 + g^2 = C^2$, whose integer scaling by $M$ IS literally the Pentagonal right triangle:
     $$\bigl(M H,\;\; M g,\;\; M C\bigr) \;=\; \bigl(ab,\;\; 12\,(\mathcal{P}(b) - \mathcal{P}(a)),\;\; 12\,(\mathcal{P}(a) + \mathcal{P}(b)) + 1\bigr).$$
4. **100% Lag-Free Symbolic Bipartite `F7–F13` Gram Floor (`NSC-2`, `NSC-2b`, `NSC-5`, `NSC-7b`):**
   - Upgrading raw `G0.5` to static Bipartite $A_{\mathrm{mid}} \times B_{\mathrm{hi}}$ boosts 100% lag-free symbolic `F7–F13` Gram + Laguerre–Samuelson floors to **`+378`** on `9! h = 210, ph = 92` (`192` lags, flipped from `-167`, `var_r = 0.919`) and **`+5,099`** on `10! h = 2310, ph = 268` (`157` lags, up from `+3,022`, `var_r = 0.917`), while on unrefined `10! h = 210` (`1,728` lags) `m4` reaches **`+5,078`** (`99.8%` of exact `W`'s `+5,088`).
   - Clipped off-diagonal Gram covariance (`NSC-5`) is only `+1.1%` at `10! h = 210` (`96%` of variance inside rigorous Large-Sieve band $p \le \sqrt{L}$) and strictly **negative** (`-11.0%` to `-50.2%`) on every refined branch (`h = 2310, 30030`).
5. **Uncollapsed Hypercube Audit of Goldbach Residual Edge Cases (`NSC-7`):**
   - On full Goldbach windows $[H/2, H)$, the fourth-root static Bipartite lower bound captures **`182/182 (100.00%, 0 sites)`** at `8!`, **`1,439/1,445 (99.58%, 4 sites)`** at `9!`, and **`9,133/9,150 (99.81%, 11 sites out of 20,675 mirrors)`** at `10!` — strictly `6` flat height-1 $A$-triangles `(1,1,1)` + `5` height-2 $A$-powers `(2,1)`, **`0` in the top square shell**, and `11/11` verified 0-carry Pentagonal CRT.
6. **Phase-Filtered Cross-Owner Gap Compatibility & Honest Scaling Boundaries (`NSC-1`, `NSC-2b`):**
   - Unfiltered $D_F(d)$ fails `0/276` (`6.1×–25.6×` loose); phase-filtered $D_{X_{p,u_p}, X_{q,u_q}}(d)$ binds `100%` of tested heavy pairs (`28/28` at `8!`/`9!`, `10/10` at `10!`), though `min_r` relaxes `0.479 → 0.849 → 0.903`.
   - 2nd-moment Laguerre–Samuelson succeeds lag-free on Goldbach whenever $L \lesssim c\,P_n^2 \log P_n$; asymptotically longer branches require higher moments ($L^{1/(2m)}$) or direct non-moment bounds.

---

## 1. Track `NSC-1`: Sharp Phase-Filtered Cross-Owner Gap Compatibility vs. `G0.5`

Script: [nsc1_lagfree_cross_owner_and_g05_r027.py](nsc1_lagfree_cross_owner_and_g05_r027.py) → [nsc1_results.json](nsc1_results.json) (`40.41s`).

| $N!$ | Stride $h$ | Phase | Lags $L$ | Bank $\|F\|$ | Actual Min $W$ | Lag-Free Ind | Lag-Free Coset | Cross-Owner (`filt`) Binding | Min Ratio $J_{p,q}/(k_p k_q)$ | Best Pair Reduction (`ind → opt`) | `G0.5` ($z_4$) Raw | `G0.5 + F0196` Forest |
|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|---|---:|---:|
| `8!` | `210` | `32` | `24` | `496` | `182` | `-16` | `+37` | **`28 / 28`** | `0.4792` | `(31,41): 33 → 30` | `+84` | **`+122`** |
| `8!` | `210` | `206` | `24` | `498` | `190` | `-20` | `+36` | **`28 / 28`** | `0.5359` | `(31,37): 35 → 31` | `+93` | **`+130`** |
| `9!` | `210` | `2` | `192` | `3,813` | `1,247` | `-627` | `-440` | **`28 / 28`** | `0.8611` | `(11,19): 624 → 600` | `+801` | **`+918`** |
| `9!` | `210` | `82` | `192` | `3,831` | `1,254` | `-624` | `-432` | **`28 / 28`** | `0.8603` | `(11,31): 535 → 519` | `+792` | **`+913`** |
| `9!` | `210` | `88` | `192` | `3,822` | `1,248` | `-607` | `-424` | **`28 / 28`** | `0.8496` | `(11,37): 527 → 517` | `+788` | **`+929`** |
| `9!` | `210` | `92` | `192` | `3,812` | `1,252` | `-618` | `-438` | **`28 / 28`** | `0.8485` | `(11,31): 531 → 516` | `+793` | **`+917`** |
| `9!` | `210` | `136` | `192` | `3,837` | `1,260` | `-620` | `-422` | **`28 / 28`** | `0.8593` | `(11,31): 528 → 516` | `+801` | **`+917`** |
| `9!` | `210` | `194` | `192` | `3,795` | `1,245` | `-605` | `-425` | **`28 / 28`** | `0.8509` | `(11,37): 504 → 493` | `+781` | **`+902`** |
| `9!` | `2310` | `92` | `17` | `3,432` | `1,267` | `-26` | `+627` | `17 / 28` | `0.8853` | `(13,17): 530 → 512` | `+837` | **`+959`** |
| **`10!`** | **`2310`** | **`268`** | **`157`** | **`29,572`** | **`9,150`** | `-4,282` | `-434` | **`10 / 10`** | `0.9030` | `(13,29): 3626 → 3540` | **`+6,386`** | **`+6,823`** |

**Verdict:** Phase-filtering $X_{p, u_p}$ is mandatory for `v3` §5's cross-owner constraint to bind (`100%` heavy-pair binding vs. `0/276` unfiltered). Because `min_r` creeps from `0.48 → 0.85 → 0.90` across `8! → 9! → 10!`, `G0.5` ($z_4 \approx H^{1/4}$, exact `max_k = 3`) and its static Bipartite upgrade (`NSC-6`/`NSC-7b`) deliver dramatically cleaner leverage.

---

## 2. Tracks `NSC-2`, `NSC-2b` & `NSC-5`: Lag-Free Newton-Frozen `F7–F13` Gram Variance & Clipped Covariance

Scripts: [nsc2_lagfree_moment_gram_floor.py](nsc2_lagfree_moment_gram_floor.py) → [nsc2_results.json](nsc2_results.json) (`3.85s`), [nsc2b_symbolic_g05_gram_scaling.py](nsc2b_symbolic_g05_gram_scaling.py) → [nsc2b_results.json](nsc2b_results.json) (`0.21s`), and [nsc5_exact_clipped_gram_covariance.py](nsc5_exact_clipped_gram_covariance.py) → [nsc5_results.json](nsc5_results.json) (`0.50s`).

### 2.1 Empirical 2nd-Moment (`ls2`) & 4th-Moment (`m4`) Floors (`W` vs. `v2 Forest` vs. `G0.5`)

| $N!$ | Stride $h$ | Phase | Lags $L$ | Actual $W$ (`min` / `ls2` / `m4`) | Old `v2` Forest (`min` / `ls2` / `m4`) | **`G0.5` Forest (`min` / `ls2` / `m4`)** | Raw `U` Gram `var_emp / var_diag` |
|---:|---:|---:|---:|---|---|---|---:|
| `7!` | `210` | `2` | `4` | `36` / `35` / `35` | `34` / `33` / `33` | `34` / `32` / `32` | `0.846` |
| `8!` | `210` | `32` | `24` | `182` / `144` / `171` | `119` / `58` / `100` | `122` / `63` / `103` | `1.195` |
| `9!` | `210` | `92` | `192` | `1252` / `430` / `969` | `408` / `-1116` / `-101` | **`917` / `+45` / `+593`** | `0.951` |
| `9!` | `2310` | `92` | `17` | `1267` / `1149` / `1203` | `678` / `479` / `584` | **`959` / `+844` / `+911`** | `0.636` |
| **`10!`** | **`210`** | **`206`** | **`1,728`** | `9174` / `-9725` / **`+5088`** | `-993` / `-42269` / `-9855` | **`6881` / `-9426` / `+3602`** | **`1.012`** |
| **`10!`** | **`2310`** | **`268`** | **`157`** | `9150` / **`+5450`** / **`+7879`** | `1183` / `-6359` / `-1413` | **`6823` / `+3631` / `+6008`** | **`0.894`** |
| **`10!`** | **`30030`** | **`268`** | **`12`** | `9366` / **`+8856`** / **`+9053`** | `2854` / `+1831` / `+2217` | **`7088` / `+6623` / `+6818`** | **`0.776`** |

### 2.2 100% Lag-Free Symbolic `G0.5` Diagonal `F7–F13` Gram Floor (`NSC-2b`, Zero Lag Loop!)

| $N!$ | Stride $h$ | Phase | $L$ | $z_4$ | $\mu_{\mathrm{sym}}$ vs. $\mu_{\mathrm{emp}}$ | $\sigma_{\mathrm{sym}}$ vs. $\sigma_{\mathrm{emp}}$ | `var_emp / var_sym` | **100% Lag-Free `sym_ls2`** | Empirical `emp_ls2` | Actual `min_raw` |
|---:|---:|---:|---:|---:|---|---|---:|---:|---:|---:|
| `7!` | `210` | `2` | `4` | `5` | `35.5` vs `38.0` | `4.9` vs `4.5` | `0.857` | **`+27`** | `+31` | `34` |
| `8!` | `210` | `32` | `24` | `7` | `129.7` vs `130.9` | `24.4` vs `26.7` | `1.199` | **`+12`** | `+4` | `84` |
| `9!` | `2310` | `92` | `17` | `17` | `899.4` vs `901.6` | `71.0` vs `57.6` | `0.659` | **`+615`** | `+672` | `837` |
| **`10!`** | **`2310`** | **`268`** | **`157`** | **`37`** | **`6892.6` vs `6995.2`** | **`309.8` vs `303.5`** | **`0.959`** | **`+3,022`** | **`+3,205`** | `6,386` |
| **`10!`** | **`30030`** | **`268`** | **`12`** | **`37`** | **`6858.6` vs `6898.7`** | **`261.3` vs `203.1`** | **`0.604`** | **`+5,991`** | **`+6,225`** | `6,647` |

### 2.3 Clipped Off-Diagonal `F7–F13` Gram Covariance & Large-Sieve Audit (`NSC-5`)

| $N!$ | Stride $h$ | Phase | $L$ | $Q = \lfloor\sqrt{L}\rfloor$ | Lag-Free `sym_diag` | Guarded `total_var` | **Off-Diag Share (`%`)** | Large-Sieve ($p \le Q$) `act ≤ upper`? | Tail ($p > Q$) `act / diag` |
|---:|---:|---:|---:|---:|---:|---:|---:|:---:|---:|
| `7!` | `30` | `2` | `24` | `4` | `61.7` | `49.5` | `-15.3%` | `True` | `0.871` |
| `8!` | `210` | `32` | `24` | `4` | `601.5` | `710.9` | `+11.0%` | `True` | `1.274` |
| `9!` | `210` | `92` | `192` | `13` | `29,453.8` | `27,977.7` | **`-4.8%`** | `True` (`18,613 ≤ 36,197`) | `0.867` |
| `9!` | `2310` | `92` | `17` | `4` | `14,276.3` | `9,062.1` | **`-50.2%`** | `True` | `0.618` |
| **`10!`** | **`210`** | **`206`** | **`1,728`** | **`41`** | `2,119,950.1` | `2,145,224.8` | **`+1.1%`** | **`True` (`2.05M ≤ 4.03M`)** | **`0.983`** |
| **`10!`** | **`2310`** | **`268`** | **`157`** | **`12`** | `994,367.3` | `888,674.8` | **`-11.0%`** | `True` | **`0.888`** |
| **`10!`** | **`30030`** | **`268`** | **`12`** | **`3`** | `474,879.4` | `368,244.6` | **`-38.7%`** | `True` | **`0.813`** |

**Asymptotic Diagnosis:** Singular-series zero-residue dips ($q \mid E \implies R_q(0) = 0$) create $\sigma/\mu \asymp 1/(P_n\sqrt{\log P_n})$, so 2nd-moment Laguerre–Samuelson succeeds lag-free whenever $L \lesssim c\,P_n^2 \log P_n$. On every refined branch (`h = 2310, 30030`), clipped off-diagonal covariance is strictly negative (`-11.0%` to `-50.2%`), while on `10! h = 210` (`L = 1,728`), **`96%`** of variance lives strictly inside the rigorous Large-Sieve band $p \le \sqrt{L}$ (`+1.1%` off-diagonal).

---

## 3. Tracks `NSC-3` & `NSC-4`: Pythagorean Generalized Pentagonal 0-Carry Spawning & Simplicial Geometry

Scripts: [nsc3_pythagorean_pentagonal_and_legendre_clock.py](nsc3_pythagorean_pentagonal_and_legendre_clock.py) → [nsc3_results.json](nsc3_results.json) (`1.59s`) and [nsc4_pentagonal_spawning_and_simplicial_vertices.py](nsc4_pentagonal_spawning_and_simplicial_vertices.py) → [nsc4_results.json](nsc4_results.json) (`0.26s`, **`34,546 / 34,546` checks 100% exact**).

### 3.1 Exact Pythagorean Figurate & Generalized Pentagonal Identities
1. **Unifying Quadratic Newton Gnomon Ladder ($\Delta^2 P_s(n) = s - 2,\; \Delta^3 P_s(n) = 0$):**
   - $s = 3$ (Triangular $T_n = \binom{n+1}{2}$): governs pair-separation capacity $\binom{k_p}{2} = T_{k_p - 1} \le J_p$ and odd squares $p^2 = 8 T_m + 1$.
   - $s = 4$ (Square $n^2$, gnomon $2n+1$): governs Legendre shells $(S^2, (S+1)^2)$ and Newton's quadratic clock $\Delta^2(-S^2) = -2,\; \Delta^3 = 0$.
   - $s = 5$ (Generalized Pentagonal $P_5(\pm k) = \frac{k(3k \mp 1)}{2}$): **governs EVERY 6-rough square onset in `R1 mod 24` (`E02/E08`)**:
     $$(6k - 1)^2 = 24 P_5(k) + 1, \qquad (6k + 1)^2 = 24 P_5(-k) + 1,$$
     with alternating gnomons $k$ (inner) and $2k+1$ (outer) (`1, 3, 2, 5, 3, 7, ...`) and exact **Euler Pentagonal Sign = Mod-12 Quadratic Character Law**:
     $$(-1)^k \;=\; \chi_{+12}(6k \pm 1) \;=\; \chi_4(6k + 1) \;=\; -\chi_4(6k - 1).$$
   - Verified through $k = 1{,}000$ ($36{,}012{,}001$): **`0 / 999` empty outer pentagonal shells** (`min = 23` primes for $k \ge 50$) and only `k ∈ {1, 2}` empty inner shells (`min = 9` for $k \ge 50$).
2. **Zero-Carry Base-$p^{2e}$ Pentagonal Spawning & Hypercube Laws (`34,546 / 34,546` exact):**
   For any 6-rough integer $x$ with $\mathcal{P}(x) = (x^2 - 1)/24$:
   - **Zero-Carry Affine Spawning (`2,160 / 2,160`):** $\mathcal{P}(p^e m) = p^{2e}\,\mathcal{P}(m) + \mathcal{P}(p^e)$ with $0 \le \mathcal{P}(p^e) = (p^{2e}-1)/24 < p^{2e}$ strictly, so $\mathcal{P}(p^e m) \bmod p^{2e} = \mathcal{P}(p^e)$ and $\lfloor \mathcal{P}(p^e m) / p^{2e} \rfloor = \mathcal{P}(m)$ with **zero carry forever**.
   - **Unique-Residue `IFF` Prime-Power Depth Detector (`30,006 / 30,006`):** $p^e \mid x \iff \mathcal{P}(x) \equiv \mathcal{P}(p^e) \pmod{p^{2e}}$.
   - **Commuting Shared-Vertex Hypercube Corners (`1,500 / 1,500`):** $\Phi_{p^e}(\Phi_{q^f}(z)) = \Phi_{q^f}(\Phi_{p^e}(z)) = \mathcal{P}(p^e q^f m)$ with zero carry mod $p^{2e} q^{2f}$.
   - **Repeated Squaring (`100 / 100`):** $\mathcal{P}(x^2) = 24\,\mathcal{P}(x)^2 + 2\,\mathcal{P}(x)$.
   - **Goldbach Pythagorean–Pentagonal Right Triangle (`780 / 780`):** For $a + b = E = 2M$,
     $$24\,\bigl(\mathcal{P}(b) - \mathcal{P}(a)\bigr) = (b - a)\,E, \qquad (ab)^2 + \bigl(12\,(\mathcal{P}(b) - \mathcal{P}(a))\bigr)^2 = \bigl(12\,(\mathcal{P}(a) + \mathcal{P}(b)) + 1\bigr)^2.$$
3. **Legendre `S = 10,561` Guardrail Crushed (`NSC-3`):** Whole-shell `R027(2S) = +315`, `R027(4S) = +566`, `G0.5` raw `+776` / forest `+797` (`72.4%`), and `GRH14` `log(P_shell) = 20,401.5` vs `log(M_shell) = 0.00` (`0` odd prime powers $\ge 3$ in `19/19` tested shells through `S = 100,000`).

### 3.2 Dimension Collapse Under `G0.5` ($z_4 \approx B^{1/4}$) & Unit-Weight Triangle Geometry (`NSC-4`)

| Carrier | $T_{z_4}$ | Primes (`0`-simp) | Single-Axis $pr$ | **Triangles $pqr$ (`2`-simp)** | $p^2 q$ Edges | $S_2$ / Distinct Edge Types | `S4` | Raw LB (`%`) | Path/Star (`%`) | **Optimal MST Forest (`%`)** |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|
| **GB `8!` (`44,342`)** | `496` | `182` | `248` | `42` | `9` | `140` / `107` | `0` | `84` (`46.1%`) | `119` (`65.4%`) | **`135` (`74.2%`)** |
| **GB `9!` (`396,572`)** | `3,286` | `1,445` | `1,553` | `238` | `22` | `745` / `515` | `0` | `938` (`64.9%`) | `1,056` (`73.1%`) | **`1,119` (`77.4%`)** |
| **GB `10!` (`3,936,508`, `E04`)** | `20,675` | `9,150` | `10,080` | `1,325` | `112` | `4,089` / `2,399` | `0` | `6,386` (`69.8%`) | `6,820` (`74.5%`) | **`7,026` (`76.8%`)** |
| **LEG `S = 10,561`** | `2,525` | `1,101` | `1,258` | `159` | `6` | **`484` / `484`** | `0` | `776` (`70.5%`) | `797` (`72.4%`) | **`1,008` (`91.5%`)** |
| **LEG `S = 50,000`** | `10,317` | `4,605` | `5,021` | `682` | `8` | **`2,054` / `2,054`** | `0` | `3,233` (`70.2%`) | `3,265` (`70.9%`) | **`4,063` (`88.2%`)** |
| **LEG `S = 100,000`** | `19,404` | `8,668` | `9,470` | `1,251` | `13` | **`3,767` / `3,767`** | `0` | `6,152` (`71.0%`) | `6,208` (`71.6%`) | **`7,579` (`87.4%`)** |

---

## 4. Tracks `NSC-6`, `NSC-7` & `NSC-7b`: Exact Fourth-Root Bipartite Identity, Uncollapsed Hypercube Edge Cases & Symbolic Bipartite Gram Floor

Scripts: [nsc6_2d_triangle_free_simplicial_and_edge_cases.py](nsc6_2d_triangle_free_simplicial_and_edge_cases.py) → [nsc6_results.json](nsc6_results.json) (`2.93s`), [nsc7_uncollapsed_hypercube_edge_case_audit.py](nsc7_uncollapsed_hypercube_edge_case_audit.py) → [nsc7_results.json](nsc7_results.json) (`0.43s`), and [nsc7b_symbolic_bipartite_gram_check.py](nsc7b_symbolic_bipartite_gram_check.py) → [nsc7b_results.json](nsc7b_results.json) (`0.57s`).

### 4.1 General 2D Triangle-Free Simplicial Theorem (Upgrading `F0196` from `V - 1` to `V² / 4` Edges)
On any `G0.5` carrier $T_z$ where $B < a b c d$ ($\forall n \in T_z,\; \omega_{>z}(n) \le 3$), for **ANY triangle-free graph** $E \subseteq \binom{P_{\mathrm{late}}}{2}$ (e.g., any bipartite split $P_{\mathrm{late}} = A \sqcup B_{\mathrm{hi}}$):
$$\mathbf{1}_{\mathbb{P}}(n) \;\ge\; 1 - \sum_{p \in P_{\mathrm{late}}} \mathbf{1}_{p \mid n} + \sum_{(p, q) \in E} \mathbf{1}_{pq \mid n} \quad\Longrightarrow\quad \pi(T_z) \;\ge\; |T_z| - S_1 + \sum_{(p, q) \in E} |S_{pq}(T_z)|.$$

### 4.2 Exact Zero-Slack Fourth-Root Bipartite Legendre Identity ($\forall S \ge 1$)
With $z = \lfloor \sqrt{S} \rfloor$, $B = (S+1)^2 - 1$, $c = \lfloor B^{1/3} \rfloor$, $A_{\mathrm{mid}} = \{p \in \mathbb{P} : z < p \le c\}$, and $B_{\mathrm{hi}} = \{q \in \mathbb{P} : c < q \le S\}$:
$$\boxed{\forall S \ge 1,\qquad \pi\bigl((S^2, (S+1)^2)\bigr) \;=\; \bigl|T_{\lfloor\sqrt{S}\rfloor}\bigr| \;-\; \sum_{\lfloor\sqrt{S}\rfloor < p \le S} \bigl|S_p(T_{\lfloor\sqrt{S}\rfloor})\bigr| \;+\; \sum_{\substack{\lfloor\sqrt{S}\rfloor < p \le \lfloor B^{1/3}\rfloor \\ \lfloor B^{1/3}\rfloor < q \le S}} \bigl|S_{pq}(T_{\lfloor\sqrt{S}\rfloor})\bigr|.}$$

**Complete 6-Line Pure-`ℕ` Proof Blueprint:**
1. $(z + 1)^2 \ge S + 1 \implies (z + 1)^4 \ge (S + 1)^2 > B \implies \Omega(n) \le 3$ for all $n \in T_z$.
2. $\Omega(n) = 1$ (prime): $1 - 0 + 0 = 1$.
3. $\Omega(n) = 2$ ($n = pr$): $p, r \le S \implies pr \le S^2 < A$ impossible, so $p \le S < r \implies 1 - 1 + 0 = 0$.
4. $\Omega(n) = 3$ ($n = pqr$, $z < p \le q \le r$): $r > S$ is impossible since $pq \ge (z+1)^2 \ge S + 1 \implies pqr \ge (S+1)^2 > B$, so $p, q, r \le S$:
   - $p = q = r$ ($p^3$): $k = 1 \implies 1 - 1 + 0 = 0$.
   - Two distinct primes ($p^2 q$ or $p q^2$, $p < q$): both $> c \implies p^2 q \ge (c+1)^3 > B$ impossible; both $\le c \implies p q^2 \le (c-1) c^2 < B - 2S = S^2$ impossible (for $S \ge 10$; and for $S \le 9$, $|A_{\mathrm{mid}}| \le 1$). Hence `(nA, nB) = (1, 1) ⇒ 1 - 2 + 1 = 0`.
   - Three distinct primes ($p < q < r$): all three $> c \implies \ge (c+1)^3 > B$; all three $\le c \implies \le c(c-1)(c-2) < B - 2S = S^2$. Hence `(nA, nB) ∈ {(1, 2), (2, 1)} ⇒ nA·nB = 2 ⇒ 1 - 3 + 2 = 0`.
5. **Unit-Weight Edge Corollary ($S \ge 64$):** Every $(p, q) \in A_{\mathrm{mid}} \times B_{\mathrm{hi}}$ obeys $pq > \sqrt{S}\cdot S^{2/3} = S^{7/6} > 2S \implies |S_{pq}(T_z)| \in \{0, 1\}$.

**Exhaustive Verification:** **`0 / 1,000` non-exact shells on $S = 1..1{,}000$** plus exact `0` slack at `S = 6,715`, `9,489`, `10,561`, `50,000`, `100,000`, and **`S = 1,000,000` (`162,006 - 110,369 + 20,776 = 72,413 = π`)**.

### 4.3 Uncollapsed Hypercube Goldbach Edge Cases (`NSC-7`) & Lag-Free Symbolic Bipartite Gram Floor (`NSC-7b`)
- **Goldbach Edge Cases:** `8!`: `182/182 (100.00%, 0 sites)`; `9!`: `1,439/1,445 (99.58%, 4 sites: 2 flat A-triangles + 2 height-2 A-powers)`; `10!`: `9,133/9,150 (99.81%, 11 sites out of 20,675: 6 flat A-triangles + 5 height-2 A-powers, 0 in top square shell, 11/11 verified 0-carry Pentagonal CRT)`.
- **100% Lag-Free Symbolic Bipartite `F7–F13` Gram Floor (`NSC-7b`, Zero Lag Loop!):**

| $N!$ | Stride $h$ | Phase | $L$ | $\mu_{\mathrm{sym}}$ vs. $\mu_{\mathrm{emp}}$ | $\sigma_{\mathrm{sym}}$ vs. $\sigma_{\mathrm{emp}}$ | `var_emp / var_sym` | **100% Lag-Free `sym_ls2`** | Empirical `emp_ls2` | Actual `min W` |
|---:|---:|---:|---:|---|---|---:|---:|---:|---:|
| `8!` | `210` | `32` | `24` | `210.9` vs `210.2` | `13.8` vs `13.9` | `1.028` | **`+144`** | `+144` | `182` |
| **`9!`** | **`210`** | **`92`** | **`192`** | **`1323.9` vs `1330.7`** | **`68.4` vs `65.5`** | **`0.919`** | **`+378`** *(was `-167`!)* | **`+426`** | `1,252` |
| `9!` | `2310` | `92` | `17` | `1310.9` vs `1311.9` | `53.9` vs `42.4` | `0.618` | **`+1,095`** | `+1,143` | `1,267` |
| **`10!`** | **`2310`** | **`268`** | **`157`** | **`9435.4` vs `9596.8`** | **`347.2` vs `332.4`** | **`0.917`** | **`+5,099`** *(was `+3,022`!)* | **`+5,446`** | `9,150` |
| `10!` | `30030` | `268` | `12` | `9385.4` vs `9524.3` | `261.6` vs `209.3` | `0.640` | **`+8,517`** | `+8,831` | `9,366` |

*(Plus at unrefined `10! h = 210, ph = 206` (`L = 1,728` lags), `Bip`'s 4th-moment floor is **`+5,078`** — `99.8%` of exact `W`'s `+5,088`!)*

---

## 5. Track `NSC-8`: Buchstab Fourth-Root Ladder & Quadratic Newton Shell Clocks

Script: [nsc8_buchstab_quadratic_shell_clocks.py](nsc8_buchstab_quadratic_shell_clocks.py) → [nsc8_results.json](nsc8_results.json) (`0.99s`).

### 5.1 Buchstab Fourth-Root Ladder Across Four Decades (`S = 100` to `S = 1,000,000`)
Unlike `#128`'s cube-root cutoff ($z = B^{1/3} \approx S^{2/3}$, sieve ratio $u_{\mathrm{sieve}} = \frac{\log(2S)}{\log z} = 1.5 < 2$, inside the parity-barrier blind spot), our **fourth-root bipartite identity** sets $z = \lfloor \sqrt{S} \rfloor \approx B^{1/4}$, lifting the interval sieve ratio permanently **above $2$**:
$$u_{\mathrm{sieve}}(S) \;=\; \frac{\log(2S)}{\log\lfloor \sqrt{S} \rfloor} \;=\; 2 + \frac{2\log 2}{\log S} + O\!\left(\frac{1}{\sqrt{S}\log S}\right) \;>\; 2.$$
Moreover, inside $T_{\lfloor\sqrt{S}\rfloor}$, every term of the exact identity has clean Buchstab asymptotics normalized by $S / \log S$:
- $|T_z| \sim 4\,\omega(4)\,\frac{S}{\log S} \approx 2.244\,\frac{S}{\log S}$ (vs. exact `2.2382` at $S = 10^6$);
- $\pi(I_S) \sim 1.000\,\frac{S}{\log S}$ (exact `1.0004`);
- Semiprimes $k_1$ ($pr$ with $z < p \le S < r$): $\sim (\log 3)\,\frac{S}{\log S} \approx 1.0986\,\frac{S}{\log S}$ (exact `1.0941`);
- Triangles $k_3$ ($pqr$ with $z < p < q < r \le S$): $\sim (4\omega(4) - 1 - \log 3)\,\frac{S}{\log S} \approx 0.145\,\frac{S}{\log S}$ (exact `0.1434`), with exact bipartite edge count $|E_{\mathrm{bip}}| = 2 k_3 + k_2 \approx 0.287\,\frac{S}{\log S}$ and raw floor $|T_z| - S_1 = \pi - |E_{\mathrm{bip}}| \approx 0.713\,\pi$!

| $S$ | $z = \lfloor\sqrt{S}\rfloor$ | $c = \lfloor B^{1/3}\rfloor$ | $u_{\mathrm{sieve}}$ | $\|T_z\|$ (`÷ S/lnS`) | $\pi(I_S)$ (`÷ S/lnS`) | $k_1$ (`÷ S/lnS`) | $k_3$ (`÷ S/lnS`) | $k_2$ ($p^2 q$) | $S_1$ (`÷ S/lnS`) | $\|E_{\mathrm{bip}}\|$ (`÷ S/lnS`) | Raw LB (`%`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `100` | `10` | `21` | `2.301` | `46` (`2.118`) | `23` (`1.059`) | `18` (`0.829`) | `3` (`0.138`) | `2` | `31` (`1.428`) | `8` (`0.368`) | `15` (`65.2%`) |
| `1,000` | `31` | `100` | `2.213` | `309` (`2.135`) | `152` (`1.050`) | `142` (`0.981`) | `12` (`0.083`) | `3` | `184` (`1.271`) | `27` (`0.187`) | `125` (`82.2%`) |
| `3,162` | `56` | `215` | `2.174` | `867` (`2.210`) | `384` (`0.979`) | `428` (`1.091`) | `52` (`0.133`) | `3` | `590` (`1.504`) | `107` (`0.273`) | `277` (`72.1%`) |
| `10,561` | `102` | `481` | `2.153` | `2,498` (`2.191`) | `1,101` (`0.966`) | `1,242` (`1.090`) | `149` (`0.131`) | `6` | `1,701` (`1.492`) | `304` (`0.267`) | `797` (`72.4%`) |
| `31,622` | `177` | `1,000` | `2.136` | `6,784` (`2.223`) | `3,057` (`1.002`) | `3,306` (`1.083`) | `415` (`0.136`) | `6` | `4,563` (`1.495`) | `836` (`0.274`) | `2,221` (`72.7%`) |
| `50,000` | `223` | `1,357` | `2.129` | `10,269` (`2.222`) | `4,605` (`0.997`) | `4,990` (`1.080`) | `666` (`0.144`) | `8` | `7,004` (`1.516`) | `1,340` (`0.290`) | `3,265` (`70.9%`) |
| `100,000` | `316` | `2,154` | `2.121` | `19,273` (`2.219`) | `8,668` (`0.998`) | `9,388` (`1.081`) | `1,204` (`0.139`) | `13` | `13,026` (`1.500`) | `2,421` (`0.279`) | `6,247` (`72.1%`) |
| `316,227` | `562` | `4,641` | `2.110` | `55,976` (`2.242`) | `24,994` (`1.001`) | `27,326` (`1.094`) | `3,646` (`0.146`) | `10` | `38,284` (`1.533`) | `7,302` (`0.292`) | `17,692` (`70.8%`) |
| **`1,000,000`** | **`1,000`** | **`10,000`** | **`2.100`** | **`162,006` (`2.238`)** | **`72,413` (`1.000`)** | **`79,196` (`1.094`)** | **`10,379` (`0.143`)** | **`18`** | **`110,369` (`1.525`)** | **`20,776` (`0.287`)** | **`51,637` (`71.3%`)** |

### 5.2 Consecutive Quadratic-Shell Stability & `100.00%` Zero-Persistence Bipartite Edge Turnover

| Consecutive Scan | Series | $L$ | `min` | `max` | Mean $\mu$ | StdDev $\sigma$ | **CV (`%`)** | **2nd-Moment `ls2`** | **4th-Moment `m4`** |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **`S = 10,500..10,599`** | $\pi(I_S)$ | `100` | `1,083` | `1,205` | `1,138.29` | `26.29` | **`2.310%`** | **`+877`** | **`+1,033`** |
| *(around `S = 10,561`)* | $\|T_z\|$ | `100` | `2,484` | `2,545` | `2,513.43` | `11.89` | **`0.473%`** | **`+2,396`** | **`+2,466`** |
| *(Corr($S_1$, `BipE`) = `+0.4884`)* | `RawLB` ($T_z - S_1$) | `100` | `772` | `915` | `831.48` | `29.32` | `3.526%` | **`+540`** | **`+708`** |
| *(Corr($T_z$, `comp`) = `+0.1693`)* | $\|E_{\mathrm{bip}}\|$ | `100` | `268` | `359` | `306.81` | `18.13` | `5.908%` | **`+127`** | **`+232`** |
| **`S = 50,000..50,049`** | $\pi(I_S)$ | `50` | `4,525` | `4,738` | `4,620.42` | `43.82` | **`0.948%`** | **`+4,314`** | **`+4,468`** |
| *(unfrozen!)* | $\|T_z\|$ | `50` | `10,264` | `10,343` | `10,299.54` | `19.68` | **`0.191%`** | **`+10,162`** | **`+10,233`** |
| | `RawLB` ($T_z - S_1$) | `50` | `3,201` | `3,408` | `3,312.94` | `47.23` | **`1.426%`** | **`+2,983`** | **`+3,156`** |

- **New Unconditional Theorem — `100%` Zero-Persistence Bipartite Edge Turnover Across Consecutive Shells:**
  Any active bipartite pair $(p, q) \in A_{\mathrm{mid}}(S) \times B_{\mathrm{hi}}(S)$ satisfies $pq \ge (\lfloor\sqrt{S}\rfloor + 1)(\lfloor B^{1/3}\rfloor + 1) > S^{7/6}$. Two consecutive open shells $I_S \cup I_{S+1}$ span total width $(S+2)^2 - S^2 = 4S + 4$. Therefore, **whenever $S^{7/6} > 4S + 4$** (i.e., $S \ge 4097$, and numerically already at $S = 10{,}555$ where $103 \cdot 487 = 50{,}161 > 42{,}224$), **NO bipartite edge $(p, q)$ can hit both $I_S$ and $I_{S+1}$**:
  $$E_{\mathrm{bip}}(S) \cap E_{\mathrm{bip}}(S + 1) \;=\; \emptyset \quad\text{(in fact disjoint for }\lfloor S^{1/6}/2 \rfloor\text{ consecutive shells!)}.$$
  Verified **`12 / 12` consecutive transitions `S = 10,555 → 10,567`**: `persisted_edges = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]` (`100.0%` complete turnover on every single step!).
- **Strong Positive Cancellation Between $S_1$ and $|E_{\mathrm{bip}}|$:** `Corr(S_1, |E_bip|) = +0.4884` on `S = 10,500..10,599`: whenever a shell receives extra triangles $pqr$ (spiking $S_1$ by $+3$), $|E_{\mathrm{bip}}|$ automatically rises by $+2$, cushioning $\pi(I_S) = |T_z| - (S_1 - |E_{\mathrm{bip}}|)$ and keeping $\mathrm{sd}(\pi) = 26.29 < \mathrm{sd}(S_1) = 28.92$!

---

## 6. Track `NSC-9`: Pythagorean Harmonics, Musical-Proportion `(A, G, H, C)` Triangle & Linear-vs-Quadratic Harmonic Duality

Script: [nsc9_pythagorean_harmonics_and_gauss_spectrum.py](nsc9_pythagorean_harmonics_and_gauss_spectrum.py) → [nsc9_results.json](nsc9_results.json) (`6.58s`).

### 6.1 Exact Pythagorean Musical-Proportion `(A, G, H, C)` Right Triangle (`946 / 946` Exact `Fraction` Checks)
For any pair of odd 6-rough integers $(a, b)$ with $a + b = 2M = E$ and gap $g = b - a = 2r$, the four classical Pythagorean means — **Arithmetic** $A = M$, **Geometric** $G = \sqrt{ab}$, **Harmonic** $H = \frac{2ab}{a+b} = M - \frac{r^2}{M}$, and **Contraharmonic** $C = \frac{a^2+b^2}{a+b} = M + \frac{r^2}{M}$ — obey:
$$A \cdot H \;=\; G^2 \;=\; ab, \qquad H^2 + g^2 \;=\; C^2,$$
and clearing the single denominator $M$ produces **literally** our Generalized Pentagonal right triangle (`NSC-4`) in pure `ℕ`:
$$\bigl(M H,\;\; M g,\;\; M C\bigr) \;=\; \bigl(ab,\;\; 12\,(\mathcal{P}(b) - \mathcal{P}(a)),\;\; 12\,(\mathcal{P}(a) + \mathcal{P}(b)) + 1\bigr), \qquad (ab)^2 + \bigl(12\Delta\mathcal{P}\bigr)^2 = \bigl(12\Sigma\mathcal{P} + 1\bigr)^2.$$

### 6.2 Goldbach Linear Clock vs. Legendre Quadratic Clock Harmonic Energy Spectrum (`L = 720 = 6!` & `L = 2,310 = 11#`)

| Signal & Window | $L$ | **Low-Order `q ≤ 15` (`WN`)** | **Just-Intonation `5-smooth` (`WN`)** | Higher Primes | Top 5 Reduced Frequency Denominators `(q, % AC Var)` |
|---|---:|---:|---:|---:|---|
| **Goldbach `W(E)` (`H = 720`)** | `720` | **`84.85%`** (`5.15%`) | `100.00%` (`100%`) | `0.00%` | `(3, 74.05%), (5, 9.35%), (720, 4.37%), (360, 3.41%), (240, 2.77%)` |
| **Goldbach `W(E)` (`H = 40,320`)** | `720` | **`94.39%`** (`5.15%`) | `100.00%` (`100%`) | `0.00%` | `(3, 83.07%), (5, 10.08%), (720, 1.61%), (360, 1.33%), (15, 1.22%)` |
| **Goldbach `W(E)` (`H = 40,320`)** | **`2,310`** | **`98.06%`** (`1.86%`, **`52.7×`**) | **`94.36%`** (`1.26%`, **`74.9×`**) | `1.39%` | **`(3, 82.78%), (5, 10.28%), (7, 3.01%), (15, 1.30%), (11, 0.68%)`** |
| **Goldbach `L_bip(E)` (`H = 40,320`)** | **`2,310`** | **`98.05%`** (`1.86%`) | **`94.36%`** (`1.26%`) | `1.39%` | **`(3, 82.77%), (5, 10.28%), (7, 3.01%), (15, 1.30%), (11, 0.68%)`** |
| **Legendre $\pi(I_S)$ (`S = 10,000+`)** | `720` | `2.97%` (`5.15%`) | `100.00%` (`100%`) | `0.00%` | `(720, 27.42%), (360, 13.71%), (240, 10.58%), (180, 6.91%), (144, 6.66%)` |
| **Legendre $\pi(I_S)$ (`S = 10,000+`)** | **`2,310`** | **`1.57%`** (`1.86%`, **`0.84×`**) | **`0.71%`** (`1.26%`, **`0.56×`**) | **`91.85%`** | **`(2310, 21.04%), (1155, 20.08%), (385, 10.32%), (770, 9.16%), (462, 5.50%)`** |
| **Legendre $\|T_z\|$ (`S = 10,000+`)** | **`2,310`** | **`1.16%`** (`1.86%`) | **`0.65%`** (`1.26%`) | **`91.42%`** | `(1155, 30.57%), (2310, 18.07%), (385, 10.03%), (770, 7.44%), (462, 7.42%)` |
| **Legendre $S_1$ (`S = 10,000+`)** | **`2,310`** | **`1.80%`** (`1.86%`) | **`0.90%`** (`1.26%`) | **`91.59%`** | `(1155, 26.89%), (2310, 17.52%), (385, 10.33%), (770, 8.15%), (462, 6.91%)` |
| **Legendre $\|E_{\mathrm{bip}}\|$ (`S = 10,000+`)** | **`2,310`** | **`1.83%`** (`1.86%`) | **`1.30%`** (`1.26%`) | **`90.99%`** | `(1155, 23.91%), (2310, 18.98%), (385, 10.97%), (770, 9.85%), (462, 6.27%)` |

*(Compare Legendre's top `L = 2,310` percentages against exact flat white-noise bin fractions $\varphi(q)/(L - 1)$: `q = 2310 → 20.79%`, `1155 → 20.79%`, `385 → 10.39%`, `770 → 10.39%`, `462 → 5.20%` — an almost perfect white-noise match!)*

### 6.3 Exact Pure-`ℤ` Period-$p$ Quadratic Sawtooth Law & Quadratic Gauss Sum Pythagorean Parity
1. **Exact Pure-`ℤ` Period-$p$ Quadratic Sawtooth Identity (`10,000 / 10,000` Verified for $p \in \{3..31\}, S \in [1, 1000]$):**
   With $A_p(S) = \lfloor ((S+1)^2 - 1)/p \rfloor - \lfloor S^2/p \rfloor$ counting multiples of $p$ inside $(S^2, (S+1)^2)$:
   $$\boxed{p \cdot A_p(S) \;=\; 2S \;+\; \bigl(S^2 \bmod p\bigr) \;-\; \bigl(((S+1)^2 - 1) \bmod p\bigr).}$$
   **Proof (2 lines, pure `ℕ`/`ℤ`):** By Euclidean division $n = p\lfloor n/p\rfloor + (n \bmod p)$ applied to $n = (S+1)^2 - 1$ and $n = S^2$, subtracting gives $p \cdot A_p(S) + (((S+1)^2 - 1)\bmod p) - (S^2 \bmod p) = ((S+1)^2 - 1) - S^2 = 2S$.
   - Consequently, the exact sawtooth error $\varepsilon_p(S) = A_p(S) - \frac{2S}{p}$ is **strictly periodic mod $p$**, has **exact mean `0`** over $S \bmod p$, and has **$O(1)$ variance independent of $S$** (`p = 3: 0.07407`, `p = 5: 0.24000`, `p = 7: 0.16327`, `p = 11: 0.14876`, `p = 13: 0.20118`)!
2. **Quadratic Gauss Sum Pythagorean Parity Law (`100%` Verified for $p = 3..31$, max error $\le 10^{-12}$):**
   For every odd prime $p$ and $1 \le k < p$, the quadratic-clock DFT $G(k, p) = \sum_{s=0}^{p-1} e^{2\pi i k s^2 / p}$ obeys $|G(k, p)| = \sqrt{p}$ (flat spectrum!) and splits strictly by Pythagorean prime parity:
   $$G(1, p) \;=\; \begin{cases} +\sqrt{p} \in \mathbb{R} & \text{if } p \equiv 1 \pmod 4 \text{ (Pythagorean prime } p = x^2 + y^2\text{)}, \\ +i\sqrt{p} \in i\mathbb{R} & \text{if } p \equiv 3 \pmod 4 \text{ (inert Gaussian prime)}. \end{cases}$$

**Strategic Synthesis of the Harmonic Duality:**
- On **Goldbach (Linear Clock)**, `98.06%` of AC variance lives in low-order Pythagorean/Just-Intonation harmonics (`q ≤ 15`), so **primorial freezing ($\Delta_{P_n\#}$) + `F7–F13` Gram + Bipartite `G0.5`** is the optimal engine (killing `94%–98%` of variance immediately).
- On **Legendre (Quadratic Clock)**, quadratic Gauss sums flatten the spectrum to white noise while the exact Period-$p$ Sawtooth caps every small-prime harmonic at $O(1)$ (independent of $S$!), so **primorial freezing is unnecessary** — instead, the **Exact Fourth-Root Bipartite Identity** (`0` slack, $u > 2$, `100%` zero-persistence edge turnover, `0.19%` `T_z` CV) is the optimal engine!

---

## 7. Track `NSC-10`: Ptolemy's *Almagest*–*Harmonics* Gudermannian Unification & Greedy `(Q_M, C_M, F_3)` Cardinality Pincer

Script: [nsc10_ptolemy_pythagoras_energy_pincer_and_3d_lift.py](nsc10_ptolemy_pythagoras_energy_pincer_and_3d_lift.py) → [nsc10_results.json](nsc10_results.json) (`0.25s`, zero warnings).

### 7.1 Exact Gudermannian Unification of Ptolemy's *Almagest*, Ptolemy's *Harmonics*, Pythagorean `(A, G, H, C)`, & Pentagonal Coordinates (`528 / 528` Exact Checks, max err `3.91e-14`)
For any 6-rough pair $(a, b)$ with midpoint $M = (a+b)/2$, radius $r = (b-a)/2$, gap $g = 2r$, Pythagorean means $H = \frac{2ab}{a+b}$, $C = \frac{a^2+b^2}{a+b}$, and Ptolemaic unit-circle point $z_M(r) = \frac{M^2 - r^2}{M^2 + r^2} + i\frac{2Mr}{M^2 + r^2} = e^{i\theta}$:
$$\boxed{z_M(r) \;=\; \frac{H}{C} + i\,\frac{g}{C} \;=\; \frac{ab + i\,12(\mathcal{P}(b) - \mathcal{P}(a))}{12(\mathcal{P}(a) + \mathcal{P}(b)) + 1},}$$
$$\boxed{\tan\!\left(\frac{\theta}{2}\right) \;=\; \frac{r}{M} \;=\; \tanh\!\left(\frac{1}{2}\ln\frac{b}{a}\right), \qquad \sec\theta + \tan\theta \;=\; \frac{b}{a}, \qquad \theta \;=\; \operatorname{gd}\!\left(\ln\frac{b}{a}\right).}$$
**Meaning:** The angle $\theta = \arg z_M(r)$ on Ptolemy's *Almagest* circle IS literally the **Gudermannian function** of Ptolemy's *Harmonics* multiplicative log-pitch $\ln(b/a)$, with Jacobian $d\theta / d(\ln(b/a)) = \cos\theta = H / C$!

### 7.2 Exact Insertion-Drop Monotonicity, Modular Gaussian Poles & Terminating Newton Energy Evolution (`100%` Exact)
- **Three Monotone Vector Embeddings on $[-M, M]$ (`715 / 715` exact `Fraction`/integer checks):**
  1. **2D Pythagorean Semicircle ($Q_M$, Extremis `2×`):** $P_M(r) = (M^2 - r^2, 2Mr)$, insertion drop $= 2(y-x)(z-y)(4M^2 + (x+y)(y+z)) \ge 6M^2(y-x)(z-y) > 0$.
  2. **2D Ptolemaic Circle ($C_M$, Midpoint `4×`):** $z_M(r) \in S^1$, insertion drop $= \frac{8M^2(y-x)(z-y)(M^2 + xz)}{(M^2+x^2)(M^2+y^2)(M^2+z^2)} \ge 0$.
  3. **NEW 3D Euclidean-Cone Lift ($F_3$, Extremis `3×`):** $F_3(r) = (M^2 - r^2, 2Mr, M^2 + r^2) \in \mathbb{Z}^3$, insertion drop $= 2(y-x)(z-y)(4M^2 + 2(x+y)(y+z)) \ge 4M^2(y-x)(z-y) > 0$.
- **Modular Gaussian Pole Dichotomy (`296 / 296` exact checks):** For every odd prime $q \nmid M$, endpoint strikes $q \mid (M \mp r)$ lock $z_M(r) \equiv \pm i \pmod q$. **Inert primes ($q \equiv 3 \pmod 4$) have `0` denominator poles on the entire circle (`88/88`)**, while **Pythagorean primes ($q \equiv 1 \pmod 4$) have strictly `2` denominator poles** (`60/60`, $r \equiv \pm j M \pmod q$ with $j^2 \equiv -1$).
- **Terminating Newton Energy Evolution:** Verified identically between membership changes: $\Delta_M^3(\text{Burau}) = 0$, $\Delta_M^3(Q_M^{\mathrm{int}}) = 0$, and $\Delta_M^5(Q_M^{\mathrm{anch}}) = 0$.

### 7.3 Greedy Cauchy–Schwarz Diminishing-Capacity Cardinality Producer (`k_min ≤ |R \ S|`)
By one-line Cauchy–Schwarz in $\mathbb{R}^d$, $\delta_F = E_F(S) - E_F(R) \le \sum_j e_{F,j}\,\frac{k_j}{k_j + 1}$. Maximizing greedily over strictly decreasing marginal gains $e_{F,j}/((k_j+1)(k_j+2))$ yields an **exact unconditional lower bound $k_{\min} \le |R \setminus S|$**:
- **Goldbach `8!` Centered 3-Couplings:** `W_{+-}` (`W = 482`): `k_min(Burau/QM/CM/F3) = 235 / 240 / 205 / 237`; `W_{-+}` (`W = 469`): `198 / 206 / 163 / 206`; `W_{++}` (`W = 282`): `125 / 130 / 103 / 129`; `W_{--}` (`W = 313`): `113 / 118 / 93 / 118`.
- **Saturated-Cell Stress Test (`1,734` local cells where $|S_{\mathrm{prosp}}| = |R|$, so raw cardinality $|R| - |S| = 0$ completely fails!):**
  - `1D Burau`: `1,250 / 1,734` (`72.1%`); `2D C_M`: `1,201` (`69.3%`, with **`110` cells where `Q_M` and `C_M` are strictly complementary**); `2D Q_M`: **`1,307`** (`75.4%`, `+57` over Burau); **NEW `3D F_3` Cone Lift: `1,322 / 1,734` (`76.2%`, `+15` over `Q_M` and `+72` over Burau!)**; combined pincer rescue: **`1,324 / 1,734` (`76.4%`)**!
- **Legendre Open Shells (`S = 100 .. 10,561`):** Greedy diminishing capacity certifies **`+17/23` (`73.9%`)** at `S = 100`, **`+83/152` (`54.6%`)** at `S = 1,000`, **`+385/752` (`51.2%`)** at `S = 6,715`, and **`+481/1,101` (`43.7%`)** at Codex's guardrail `S = 10,561` purely from chord energies!

---

## 8. Track `NSC-11`: Ptolemy's *Harmonics* — Exact-Depth $U(W_p)$ Wavelets, Størmer/Mahler Smooth Ceilings & Log-Pitch Commas

Script: [nsc11_ptolemy_harmonics_wavelets_stormer_mahler.py](nsc11_ptolemy_harmonics_wavelets_stormer_mahler.py) → [nsc11_results.json](nsc11_results.json) (`0.10s`).

1. **Exact-Depth $U(W_p)$ Wavelet Lift, Extended Zero-Dropout Lock & Pentagonal Homophony (`p = 5, 7, 11, 13`, `e = 1, 2, 3`, `100%` Exact):**
   - Disjoint exact-depth channel $V_{p,=e} = \{p^e m : \gcd(m, W_p) = 1\}$ runs on the **next prime's** cofactor wheel $U(W_p) = U(B_{p_{\mathrm{next}}})$, stays **`100%` pure $(e+1)$-almost-primes ($p^e q$)** with zero dropouts across $[p^e p_{\mathrm{next}},\; p^e p_{\mathrm{next}}^2)$ (`1.40×–2.47×` past $p^{e+2}$!), and obeys BOTH generalized Ptolemaic homophony $x_{i+1}/x_i = m_{i+1}/m_i$ AND exact 0-carry Pentagonal gap scaling $\Delta\mathcal{P}(p^e m_i) = p^{2e}\Delta\mathcal{P}(m_i)$.
2. **Størmer (`d = 1`) & Mahler $S$-Unit (`d = 2, 4`, Centered `4`-Slot Block) Smooth Ceilings (`≤ 2,000,000`):**
   - `3`-limit `{2, 3}`: `4` Størmer pairs (max `(8, 9)`), `1` odd `d=2` (`(1, 3)`), `0` 6-rough twins, `0` 4-slot blocks.
   - `5`-limit `{2, 3, 5}`: `10` Størmer pairs (max `(80, 81)` syntonic comma), `3` odd `d=2` (max `(25, 27)`), `0` 6-rough twins, `0` 4-slot blocks.
   - `7`-limit `{2, 3, 5, 7}`: `23` Størmer pairs (max `(4374, 4375)`), `6` odd `d=2` (max `(243, 245)`), **`1` 6-rough twin (`(5, 7)` ONLY!)**, **`0` 4-slot blocks**.
   - `11`-limit `{2, 3, 5, 7, 11}`: `40` Størmer pairs (max `(9800, 9801)`), `9` odd `d=2` (max `(243, 245)`), **`1` 6-rough twin (`(5, 7)` ONLY!)**, **`0` 4-slot blocks**!
3. **Quantitative Smooth-vs-Struck Boundary Inside Fourth-Root Legendre Shells (`S = 100 .. 100,000`):**
   - At `S = 10,561` (`z = 102`, `W = 21,122`): **$z$-smooth composites (Ptolemy's pure $P_z$-harmonic lattice) are ONLY `106` (`0.502%`, `max_run = 1`)**, whereas **$z$-struck composites absorbing external cofactors $q > z$ are `18,518` (`87.67%`)**!
   - At `S = 100,000` (`z = 316`, `W = 200,000`): **$z$-smooth collapses to `904` (`0.452%`, `max_run = 2`)** vs. **`179,823` (`89.91%`)** $z$-struck with external cofactors — directly quantifying Mahler's structural boundary inside $(S^2, (S+1)^2)$!
4. **Empirical Baker Log-Pitch Commas & Prime-Gap Epimoric Telescope (`500 / 500` Exact):**
   - 3-limit lattice minimization recovers `4/3` (`498.0c`) → `9/8` (`203.9c`) → `256/243` (`90.2c`, Pythagorean limma) → **`531441/524288 = 3¹²/2¹⁹` (`23.46c`, Pythagorean comma)**.
   - 5-limit recovers `6/5` → `10/9` → `25/24` → **`81/80` (`21.51c`, Ptolemy's syntonic comma)** → **`15625/15552` (`8.11c`, kleisma)**.
   - Gate-1 Linear Square-Onset Sum $p_{n+1}^2 - p_n^2 = (p_n + p_{n+1}) + 2\sum_{m=p_n+1}^{p_{n+1}-1} m$ paired with Ptolemy's Epimoric Telescope $\prod_{m=p_n}^{p_{n+1}-1} \frac{m+1}{m} = \frac{p_{n+1}}{p_n}$ verified **`500 / 500` exact**.

---

## 9. Track `NSC-12`: Euclidean (Platonic) Solids, 3D Cubic Shells, `G0.5` Simplicial Curvature & Quasicrystal Bragg Order

Script: [nsc12_euclidean_solids_3d_shells_and_simplicial_topology.py](nsc12_euclidean_solids_3d_shells_and_simplicial_topology.py) → [nsc12_results.json](nsc12_results.json) (`0.08s`).

1. **5 Euclidean Solids $\Delta^3$ & NEW Exact `6k ± 1` Cubic-Onset (`C-A`) Centered-Hexagonal / Dodecahedral Laws (`1,000/1,000` & `594/594` Exact):**
   - Exact $\Delta^3 = \text{const}, \Delta^4 = 0$ verified: Tetrahedron `{3,3}` (`1`), Octahedron `{3,4}` (`4`), Cube `{4,3}` (`6`), Icosahedron `{3,5}` (`15`), Dodecahedron `{5,3}` (`27`).
   - **Exact `6k ± 1` Cubic-Onset Centered-Hexagonal Factorization (`H_n = 3n(n-1) + 1`, `{6, 3}` lattice):**
     $$\boxed{(6k - 1)^3 + 1 \;=\; 18\,k\,H_{2k}, \qquad (6k + 1)^3 - 1 \;=\; 18\,k\,H_{2k+1}.}$$
   - **Dodecahedral–Pentagonal Product Law & 3D Cubic Spawning:**
     $$\mathrm{Dod}_k \;=\; P_5(k)(3k - 2), \qquad \mathcal{C}(x) := \frac{x^3 - x}{24} = x\,\mathcal{P}(x) = \frac{\mathrm{Tet}_{x-1}}{4} \;\Longrightarrow\; \mathcal{C}(p^e m) = p^{3e}\mathcal{C}(m) + p^e m\,\mathcal{P}(p^e).$$
2. **NEW Theorem — 3D Cubic Shell `(C^3, (C+1)^3)` Fourth-Root Bipartite Identity (`0` 3-Factor Slack, `99.95%` Exact!):**
   On 3D cubic shells $I_C^{(3)} = (C^3, (C+1)^3)$ (width $W_C = 3C^2 + 3C$, $u_{z_3} > 2.2$, $u_{z_4} \to \mathbf{8/3 = 2.667}$):
   - **ALL 3-factor composites (`pqr, p²q, pq²`) have identically `0` bipartite slack** (`c = C` splits every 3-factor composite cleanly across $(z_4, C] \times (C, \sqrt{B}]$!).
   - The **ONLY** residual slack is near-diagonal `B-B` semiprimes $q_1 q_2 \in (C^3, (C+1)^3)$ with $C < q_1 < q_2 \le \sqrt{B}$ (`slack == z3_k2_semiprimes` identically on `7/7` checkpoints: `C=10, 20: 0 slack (100.00%)`; `C=150: 1 slack / 4,567 primes (99.98%)`; `C=200: 4 slack / 7,534 primes (99.95%)`!).
   - On `40` consecutive cubic shells `C = 100..139`, width-normalized density $\pi_C / (W_C / \ln A_C)$ obeys **`mu = 0.9990`, `CV = 0.751%`, `ls2_norm = +0.9522`** (`bip_lb`: `mu = 0.9975`, `CV = 0.767%`, `ls2_norm = +0.9497`)!
3. **`G0.5` 2D Simplicial Complex Topology & Platonic Curvature Evolution (`S = 100 .. 100,000`):**
   - `S = 100`: `V=9, E=11, F=3, chi=+1, q_bar=2.44` (`spherical > 0`).
   - `S = 1,000`: `V=30, E=39, F=12, chi=+3, q_bar=2.60` (`spherical > 0`).
   - `S = 10,561`: `V=221, E=453 (Bip=304), F=149, chi=-83, beta0=1, E/F=3.040, q_bar=4.10` (`spherical`).
   - `S = 50,000`: `V=814, E=2,006 (Bip=1,340), F=666, chi=-526, beta0=1, E/F=3.012, q_bar=4.93` (Icosahedral `{3, 5}` boundary!).
   - `S = 100,000`: `V=1,381, E=3,625 (Bip=2,421), F=1,204, chi=-1,040, beta0=1, E/F=3.011, q_bar=5.25` — confirming triangles are almost `100%` edge-disjoint (`E/F → 3.00`) while $A_{\mathrm{mid}}$ hubs stitch them into ONE connected component (`beta0 = 1`) whose average degree climbs across the Platonic spherical threshold (`q = 5`) toward flat `{3, 6}` (`q = 6`) and hyperbolic negative curvature!
4. **Cut-and-Project Quasicrystal Bragg Spectrum Verification:**
   - Genuine 1D Fibonacci Cut-and-Project Quasicrystal: `top5 = 79.69%`, `IPR = 367.8×` white noise;
   - **5-Smooth Log-Space Prime-Power Lattice (`≤ 10⁶`):** **`top5 = 38.01%`, `top20 = 65.14%`, `IPR = 44.0×` white noise** (vs. Random Poisson Control `top5 = 2.91%`, `IPR = 2.0×` white noise) — confirming genuine long-range quasicrystalline Bragg order (`22×` sharper than Poisson) in log-space!

---

## 10. Lean 4.36 Crystallization (`G2.33` — FORMALIZED & KERNEL-VERIFIED!)

All unconditional pure-`ℕ`/`ℤ`/`ℚ` theorems from **`NSC-1`–`NSC-12`** are now **compiled & verified** in **3 surgical `LAW-5`-clean modules** (`2,140` total lines, all `< 900`, **`46` public theorems**, **`41/41` `#print axioms` strictly `⊆ {propext, Classical.choice, Quot.sound}`**, `0` forbidden tokens even in comments, `0` kernel overrides, `0` `ℝ`/`ℂ` imports `LAW-4`, `lake build` `8,111` jobs + `-D warningAsError=true` PASS):

1. **Module 1 (`861`L, `17` pub thms, `12/12` axioms clean) — [FourthRootBipartiteLegendreIdentity.lean](../../Goldbach/Research/PairedContinuation/FourthRootBipartiteLegendreIdentity.lean):**
   - 2D Triangle-Free Simplicial Complex Lower Bound on any `G0.5` ($B < abcd$) carrier (`pointwise_bipartite_lower_and_exact_iff`, `carrier_bipartite_prime_lower_bound`, `carrier_bipartite_prime_eq_of_split`).
   - **Exact Zero-Slack Fourth-Root Bipartite Legendre Identity** ($\forall S \ge 1$, `legendre_fourthRoot_bipartite_exact_identity`, plus subset version `legendre_fourthRoot_subset_bipartite_exact`) + **Unit-Weight Edge Law** (`S ≥ 64`, `legendre_bipartite_edge_card_le_one`) + **`100%` Zero-Persistence Consecutive-Shell Edge Turnover** (`legendre_bipartite_edge_zero_persistence`, `legendre_bipartite_four_S_add_four_lt_pq`).
   - **Exact Pure-`ℤ` Period-$p$ Quadratic Sawtooth Identity** (`legendre_quadratic_sawtooth_identity`) + zero-mean cycle corollary (`legendre_quadratic_sawtooth_cycle_sum_zero`).
   - **3D Cubic-Shell Exact Near-Diagonal Semiprime Identity** (`cubic_shell_fourthRoot_bipartite_exact_identity`, `0` 3-factor slack — note Lean caught the genuine `C = 1` edge case where `2 ∈ B_hi`, accurately sharpening the hypothesis to `C ≥ 2`) + Reflected Square-Shell Goldbach Exact Bipartite Bridge (`hasGoldbachPair_of_reflected_fourthRoot_bipartite_margin`).

2. **Module 2 (`659`L, `17` pub thms, `17/17` axioms clean) — [PythagoreanPentagonalAndCubicSpawningBridge.lean](../../Goldbach/Research/PairedContinuation/PythagoreanPentagonalAndCubicSpawningBridge.lean):**
   - Generalized Pentagonal Square-Onset Lattice + Euler–$\chi_{+12}$ sign law + 0-carry base-$p^{2e}$ spawning & unique-residue `iff` detector (`pentCoord_zero_carry_and_unique_residue_iff`) + **Exact-Depth $U(W_p)$ Wavelet Lift ($V_{p,=e}$), Extended Zero-Dropout Lock $[p^e p_{\mathrm{next}}, p^e p_{\mathrm{next}}^2)$, & Generalized Ptolemaic Homophony** (`exactDepth_wavelet_extended_lock_and_homophony`).
   - **5 Euclidean Solids $\Delta^3$ Ladder + Exact `6k ± 1` Cubic-Onset (`C-A`) Centered-Hexagonal Law** (`five_euclidean_solids_third_diff`, `six_k_pm_one_cube_centeredHex_and_dod`, `cubicCoord_tet_and_spawning`).
   - **Pythagorean `(A, G, H, C)` & Ptolemaic *Almagest*–*Harmonics* Algebraic Bridge** (`pythagorean_pentagonal_right_triangle_nat`, `pythagorean_AGHC_ptolemy_almagest_harmonics_rat`, and Prime-Gap Multiplicative Epimoric Telescope `ptolemy_prime_gap_epimoric_telescope`).
   - Centered block $B_i = (6i-1, 6i+1)$ 4-slot pairwise coprimality (`centered_block_four_slot_pairwise_coprime`) + directional `(2u, m - 2u)` return clocks (`centered_block_directional_return_clock`).

3. **Module 3 (`620`L, `12` pub thms, `12/12` axioms clean) — [PtolemyPythagorasEnergyPincerAndMomentFloor.lean](../../Goldbach/Research/PairedContinuation/PtolemyPythagorasEnergyPincerAndMomentFloor.lean):**
   - Exact insertion-drop positivity for **2D Pythagorean Semicircle $Q_M$**, **2D Ptolemaic Circle $C_M$** (pure `ℚ`), and **3D Euclidean-Cone Lift $F_3$** (`qm_and_f3_insertion_drop_ge`, `cm_ptolemy_insertion_drop_eq_and_nonneg`), plus **Modular Gaussian Pole Dichotomy** (`ptolemy_modular_gaussian_poles_and_inert_denom`, `0` denominator poles for inert $q \equiv 3 \pmod 4$ proved via elementary Fermat's Little Theorem).
   - **Universal Cauchy–Schwarz Diminishing-Capacity Cardinality Producer** (`diminishing_capacity_drop_le_3d`, `diminishing_capacity_cardinality_witness`) + **Terminating Newton Energy Evolution** (`terminating_newton_energy_evolution`: $\Delta_M^3(\text{Burau}) = \Delta_M^3(Q_M^{\mathrm{int}}) = \Delta_M^5(Q_M^{\mathrm{anch}}) = 0$).
   - Unconditional 4-step square-gear anchor/Lucas law & tandem 4-point exclusion (`dual_gear_four_step_anchor_or_lucas`, `dual_gear_tandem_four_point_exclusion`: unique `q = 7, e = 1, 2 ∣ n`) & Pure-`ℤ` Laguerre–Samuelson 2nd/4th-Moment Floors (`laguerre_samuelson_second_moment_int`, `laguerre_samuelson_all_pos_of_second_moment`, `all_pos_of_fourth_moment_lt_sum_pow4`).


---

## 11. Tracks `NSC-13`–`NSC-15`: Applying `G2.33` Back to Gap Placement, MUR Bitmap Truth & Kernel Hardening (`H1`–`H4`)

Scripts: [nsc13_bipartite_gap_placement_and_a7_reset_hardening.py](nsc13_bipartite_gap_placement_and_a7_reset_hardening.py) → [nsc13_results.json](nsc13_results.json) (`5.33s`), [nsc14_gap_placement_pincer_and_mur_clock_avoidance.py](nsc14_gap_placement_pincer_and_mur_clock_avoidance.py) → [nsc14_results.json](nsc14_results.json) (`0.41s`), and [nsc15_wide_band_guarded_bipartite_and_fine_placement.py](nsc15_wide_band_guarded_bipartite_and_fine_placement.py) → [nsc15_results.json](nsc15_results.json) (`1.43s`).

### 11.1 Major Discovery — Universal `4 B^{2/3}` Wide-Band Guarded Fourth-Root Bipartite Zero-Slack Theorem (`NSC-13B`, `NSC-15A`)
Upgrading `FourthRootBipartiteLegendreIdentity.lean`'s unguarded `divSet` to Jesse's **native proper-square-onset guarded divisor set** $D_P^{\mathrm{guard}}(n) = \{p \in P : p \mid n \wedge p^2 \le n\}$ eliminates **BOTH** the single-Legendre-shell width limit (`2 B^{1/2}`) **AND** the 3D cubic-shell near-diagonal `B-B` semiprime slack (and `C = 1` exception):
- On EVERY semiprime $n = q_1 q_2$ ($q_1 < q_2$), $q_2^2 > n$, so only $q_1$ fires under the proper-square-onset guard (`1 - 1 + 0 = 0` on ANY interval width!).
- On EVERY 3-factor composite $n = p_1 p_2 p_3$ in $T_z$ with $B_{\max} < (z + 1)^4$, $p_1 p_2 \ge (z + 1)^2 > \sqrt{B_{\max}} \ge \sqrt{n} \implies p_3^2 < n$, so all 3 prime factors fire.
- Therefore, for **ANY** $c \ge 2$ and ANY subset $U \subseteq T_z \cap [(c-1)c^2 + 1,\, (c+1)^3 - 1]$ (width **$4 c^2 + 3 c \approx 4 B^{2/3}$**, which is **$2 B^{1/6}\times$ wider than a Legendre shell** and covers **24–30+ consecutive Legendre shells**, ALL 3D cubic shells $(C^3, (C+1)^3)$ for **all $C \ge 1$**, and the **ENTIRE `10!` `A.7` Extremis sliver $W_{\mathrm{ext}} = 90{,}720$**):
  $$\pi(U) \;=\; |U| \;-\; \sum_{p \in A_{\mathrm{mid}} \cup B_{\mathrm{hi}}} \bigl|S_p^{\mathrm{guard}}(U)\bigr| \;+\; \sum_{(p, q) \in A_{\mathrm{mid}} \times B_{\mathrm{hi}}} \bigl|S_{pq}^{\mathrm{guard}}(U)\bigr| \qquad (\mathbf{0\text{ slack!}}).$$
- **Verified Receipts (`0` mismatches everywhere):**
  - All `149` wide bands $c = 2..150$ (`705,794` rough sites, `327,698` primes): **`0` mismatches**.
  - `C = 1` 3D cubic shell `[2..7]`: **`0` mismatches**.
  - `c = 200` wide band `[7,960,001 .. 8,120,600]` (width `160,600` = `28.2` Legendre shells, `21,860` rough sites, `10,055` primes, `2,400` bipartite edges): **`0` mismatches**.

### 11.2 Gap-Placement Window Caps (`v2` Forest vs. `G2.33` Guarded Bipartite, `limit = 500,000`) & Strict `A.7` `10!` Reset (`NSC-13`)
- **Gap-Placement Caps (`NSC-13A`, `0` oracle):** Global odd-prime recovery jumps `75.50% → 98.25%` (`98.72%` dyadic); certified worst-case `odd` gap cap drops **`402 (3.53×) → 118 (1.035×)`** against true maximal gap `114` (`R5 mod 12: 1764 → 372 (1.107×)`, `R11 mod 12: 1176 → 420 (1.094×)`), cutting remaining unexcluded First-Incidence starts by **`30×`** (`11,905 → 396`, **`99.9%`** excluded!).
- **Strict `A.7` `10!` Extremis Reset (`NSC-13B`, `H = 3,628,800`, `W_ext = 90,720`, `Δ = 120 & 720`):**
  - Upper clip recovery: MK.2 `W = 510,510` `3,531 / 5,964 (59.21%)` → **`G2.33` Guarded Bipartite `5,964 / 5,964 (100.0000%, 0 slack!)`**.
  - On `Δ = 720` (`360` targets, `60` per rail `E00..E10`): MK.2's whole-family `ls2` floors (`-113 .. -220`) flip with `G2.33` `m4` to **`+287 .. +760`** without splitting, and `mod-5` floors nearly **double** across all 6 rails (`E00: 577 → 1,146`, `E02: 275 → 501`, `E04: 275 → 547`, `E06: 487 → 960`, `E08: 256 → 522`, `E10: 302 → 578`).

### 11.3 Cross-Lag MUR Clock Avoidance, Fine-Cell Pincer & Stencil Compression (`NSC-14`, `NSC-15B`)
- **Exact `0.0000%` External LPF-Owner Persistence (`q ≥ 5`):** Across ALL five small step widths `Δ ∈ {+2, +4, +6, +8, +12}` on `8!` and `9!`, zero blocked donors retain the same external owner `q ≥ 5`.
- **Stage 1 (`W210`) → Stage 2 (`Q_M, C_M, F_3`) Gap-Placement Pincer:** Clears `100%` (`768/768`) of `16`-tile cells at `M ~ 10k, 30k` by count alone; on fine `128`-tile stress cells (`18,721` nonempty, `661` inconclusive with true witness), `oldB` rescues `318 (48.1%)` vs. `ANY_G233` `326 (49.3%, +18 over oldB, 9 pure placement rescues, 5 Q_M-only & 5 C_M-only)`, confirming the optimal hardened gate is the union `oldB ∨ totB ∨ Q_M ∨ C_M ∨ F_3`.
- **Minimal Backward-Replay Stencils (`ForwardBitmapStepping.lean`):** Across all `12` record prime gaps from `14` (`113..127`) through `112` (`370,261..370,373`, `56` shifts), only **`2..5` fixed upper primes** (`11.2–12.0` shifts/prime) cover `100%` of shifts.
- **Completed Lean 4.36 Kernel-Hardening Cycle (`G2.34`: `H0 (#150) + H1–H4` + Clean-Spine `SignedPvenFoldLedger`, `100%` Green under `-D warningAsError=true`, `0` forbidden tokens even in comments, `0` overrides, `0` `ℝ`/`ℂ` imports `LAW-4`, `65/65` `#print axioms` clean):**
  - **`H0` (Canonical `#150`, `v1.15.0`, `896`L, `32` pub thms, `19/19` clean):** [EuclideanFractionSignatures.lean](../../Topologies/EuclideanFractionSignatures.lean) — full Stage 1 `ef01`–`ef28` + Section 10 WF/fuel-bounded equivalence, `RationalPincer`, & reciprocal harmonic-leg bridge, registered across all `150/150` canonical kernel registries.
  - **`H1` (`571`L, `14` pub thms, `14/14` clean):** [WideBandGuardedBipartiteGapCap.lean](../../Goldbach/Research/PairedContinuation/WideBandGuardedBipartiteGapCap.lean) — Universal `4 B^{2/3}` Guarded Fourth-Root Bipartite Zero-Slack (`∀ c ≥ 1`), `∀ C ≥ 1` 3D Cubic-Shell exact zero-slack, & `LAW-5`-clean Bipartite Gap-Cap / `A.7` middle-replay upgrade replacing `ForwardBitmapStepping.shift_bound_of_rq_tq` and `replayed_middle`.
  - **`H2` (`742`L, `12` pub thms, `12/12` clean):** [TilePlacementBurauGateAndMomentFloor.lean](../../Goldbach/Research/PairedContinuation/TilePlacementBurauGateAndMomentFloor.lean) — Unified 5-channel `(oldB ∨ totB ∨ Q_M ∨ F_3 ∨ C_M)` Tile-Level Burau Gate, universal $\mathbb{Q}^3$ Cauchy–Schwarz multi-witness floor, `#150` reciprocal harmonic-leg bridge, & `(7!)²`/`(6!)²` capstones.
  - **`H3` (`368`L, `12` pub thms, `12/12` clean) + Promoted [SignedPvenFoldLedger.lean](../../Goldbach/Research/PairedContinuation/SignedPvenFoldLedger.lean) (`268`L, `0` quarantined imports):** [OwnerPersistenceAndCenteredReplayCover.lean](../../Goldbach/Research/PairedContinuation/OwnerPersistenceAndCenteredReplayCover.lean) — `SignedPvenFoldLedger` promoted onto clean spine (`#131`/`#140` only), exact `0%` external LPF-owner persistence (`∀ q ≥ 5, Δ ∈ {2,4,6,8,12}`), exact `E ↦ E + Δ` step conservation, centered 3-coupling `(W--, W-+, W++)` bit-slide & at-most-one-hit law, & `LAW-5`-clean replay-stencil cover.
  - **`H4` (`341`L, `8` pub thms, `8/8` clean):** [ExtremisResetGuardedMomentTransfer.lean](../../Goldbach/Research/PairedContinuation/ExtremisResetGuardedMomentTransfer.lean) — Pointwise guarded-bipartite prime minorant (`≤ 1_ℙ` always, `= 1_ℙ` across wide bands), strict `A.7` extremis outside-in reset clip, whole-family `ls2`/`m4` Goldbach certifier, & pure-`ℤ` `D(P + B)` signed-projection transfer + reset-block cover.
