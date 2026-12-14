# Run 10 Worker W3 (R3) Findings — Exact 12-PSK Thue–Morse Polynomial Moment Law, Decode-First $\chi_3$, Original $L(s, \chi)$ Transfer & `#150`/`#151` Whole-Tail Bounds

**Deliverables:**
- Script: `probe_r10_w3_12psk_thuemorse_transfer_and_tails.py` (pure Python stdlib `fractions.Fraction`, `cmath`, `math`, zero banned symbols)
- Receipt: `receipt_r10_w3.json` (`"all_checks_ok": true`, `"audit_passed": true`, deterministic `"results_sha256": "0a2e703e7fac38a8d3eff685670d8789fe41918a641f57ca472ca81e1ca4f387"`, runtime `~1.80 s`)
- Guardrail Logged: **`R10-GUARD-12PSK1`** (`ACTIVE`)

---

## Executive Summary

1. **Exact 12-PSK Thue–Morse Polynomial Moment Law & Decode-First $\chi_3$ (Verified in Exact `Fraction` Arithmetic):**
   - On the four coprime rails $\{1, 5, 7, 11\} \pmod{12}$ (constructed strictly via `b_pulse_z(2, u) == 0` and `b_pulse_z(3, u) == 0`), removing $\sqrt{3}/2$ (real) and $1/2$ (imag) gives exact integer polynomials:
     - **Real ($\chi_{12}$):** $x(1 - x^4)(1 - x^6) \implies$ vanishing orders **$d = 2 \to 3 \to 4 \to 5$** across $12 \to 24 \to 48 \to 96$ slots (whole-block summability $\operatorname{Re}(s) > -1, -2, -3, -4$).
     - **Imag ($\chi_4$):** $x(1 + x^4)(1 - x^6) \implies$ vanishing orders **$d = 1 \to 2 \to 3 \to 4$** ($\operatorname{Re}(s) > 0, -1, -2, -3$; `24`-slot $M_2 = 288 \leftrightarrow 144i$ unscaled).
     - **Decoded-First $\chi_3$:** $x(1 - x^4)(1 + x^6) \implies$ vanishing orders **$d = 1 \to 2 \to 3 \to 4$** ($\operatorname{Re}(s) > 0, -1, -2, -3$).
   - **Post-Sign Multiplication Bug ($h_j^2 = 1$):** Multiplying modulated real and imaginary channels *after* applying the Thue–Morse block sign $h_j \in \{\pm 1\}$ produces $(h_j a_u)(h_j b_u) = a_u b_u$, multiplying $x(1-x^4)(1+x^6)$ by $\prod_{k=0}^{K-1}(1 + x^{12 \cdot 2^k})$ instead of $\prod (1 - x^{12 \cdot 2^k})$. This locks vanishing order at **$d = 1$** with $M_0 = 0$ and **$M_1 = -8, -16, -32, -64$** across $12, 24, 48, 96$ slots. Decode-first-then-sign restores $d = 1 \to 2 \to 3 \to 4$ identically.
2. **Whole-Remaining-Tail Bounds Across Critical Strip & Left Half-Plane:**
   - Using $d$-th order Taylor remainder bounds (for $\operatorname{Re}(s) > 1 - d \implies \operatorname{Re}(s) + d > 1 > 0$) and `#121` integral comparison, every convergent channel satisfies $\sum_{B \ge B_0} |T_{\mathrm{blk}}(B; s)| \le C(s, d) B_0^{-(\operatorname{Re}(s) + d - 1)}$ across `49` `(channel, s)` pairs (`s = 0.5+14.1347i`, `0.75+5i`, `-0.5`, `-1.5`, `-2.5`) and `8` dyadic cutoffs $B_0 = 2^m A_K$ (`408` total checks, including `16` divergent boundary checks where $\operatorname{Re}(s) \le 1 - d$).
   - **Precision Finding:** Direct IEEE-754 summation of $\sum_u w_u (B + u)^{-s}$ suffers up to 21 digits of catastrophic cancellation at $d = 5, s = -2.5$ ($B^{2.5} \sim 10^{10}$ vs. signal $\sim 10^{-11}$). Expanding around block midpoints $B_{\mathrm{mid}} = B + A_K/2$ starting at exact degree $d$ (using $\widetilde{M}_0 = \dots = \widetilde{M}_{d-1} = 0$) eliminates cancellation completely and recovers empirical dyadic decay slopes matching $-(\operatorname{Re}(s) + d - 1)$ within `< 0.005`.
3. **Original $L(s, \chi)$ Transfer vs. Non-Multiplicative Thue–Morse Obstruction (`R10-GUARD-12PSK1`):**
   - **Unmodulated 12-slot restriction (`K=0`):** Recovers $L(s, \chi_{12})$ verbatim, $(1 + 3^{-s}) L(s, \chi_4)$, and $(1 + 2^{-s}) L(s, \chi_3)$ to $< 3.6 \times 10^{-14}$.
   - **Periodic 24-slot alternation (`K=1`, $[+1,-1]$):** Since $(-1)^{\lfloor n/12 \rfloor} = \chi_3(n)\chi_8^*(n)$ on $\gcd(n, 12) = 1$, $K=1$ shifts the underlying character: $D_{\chi_{12}}^{(1)} = (1 - 3^{-s}) L(s, \chi_8^{\mathrm{odd}})$, $D_{\chi_4}^{(1)} = L(s, \chi_{24})$, and $D_{\chi_3}^{(1)} = (1 + 3^{-s}) L(s, \chi_8^*)$ (verified to $< 1.2 \times 10^{-16}$).
   - **Periodic 48-slot (`K=2`) & Infinite Thue–Morse (`h_j = (-1)^{s_2(j)}`):** Destroys multiplicativity immediately ($a(5)^2 = +1 \ne -1 = a(25)$, $a(13)^2 = +1 \ne -1 = a(169)$, $a(35) = -\chi(11) \ne +\chi(11) = a(5)a(7)$). The infinite Thue–Morse series $T_\chi^{\mathrm{TM}}(s)$ satisfies a 2-adic self-similar difference equation making it entire on all of $\mathbb{C}$ (verified at $s = -0.5, -1.5, -2.5$), yet $T_\chi^{\mathrm{TM}}(s) / D_\chi^{(0)}(s)$ varies strongly with $s$ and matches neither $(1 - 2^{1-s})$ nor any finite Euler factor.
   - **Contrast with `#151` `anchor60` & `#150` `RationalPincer`:** Unmodulated `anchor60` ($A = 60 = \mathrm{lcm}(1..5)$, 16 slots) achieves octupole vanishing $d = 3$ ($\operatorname{Re}(s) > -2$, `M = [0, 0, 0, -21600, ...]`) purely through the **exact multiplicative Euler lift** $(1 + 3^{-s})(1 - 5^{-s}) L(s, \chi_4)$ (verified to $< 2.5 \times 10^{-16}$), cutting tail error by **`103,365.32×`** over $A = 12$ and satisfying every `#150` `RationalPincer` bound in `EuclideanAnchorLighthouseCriticalStripBridge.lean`.

---

## 1. `#013` Wave-Shear Carrier & Prefix-to-Tail Transport

All Wave-0 coprime slot sets (`A = 12, 24, 48, 96`, `A = 60` `anchor60`, `A = 420` `anchor420`) were built strictly via `b_pulse_z(p, u) = (u // p) - ((u - 1) // p)` and transported onto Wave Tails $t_{\mathrm{wave}} \ge 1$ with `#013` `WaveShearQuotientWitness` verification (`A * t_wave + r_slot == d * u_cof + rem`):

| Anchor | Prime Factors | Wave-0 Slots `\|R\|` | `t_max` Waves | Transported Addresses | `#013` Witness Checks | Prefix-to-Tail Laws (`C(a, H+tD+r) = C(a,H) + t\|R\| + C(a+H,r)`) |
|---|---|---:|---:|---:|---:|---:|
| `A12` | `[2, 3]` | 4 | 32 | 132 | 528 | 75 |
| `A24` | `[2, 3]` | 8 | 16 | 136 | 680 | 75 |
| `A48` | `[2, 3]` | 16 | 8 | 144 | 864 | 75 |
| `A96` | `[2, 3]` | 32 | 6 | 224 | 1344 | 60 |
| `A60_anchor60` | `[2, 3, 5]` | 16 | 25 | 416 | 2496 | 75 |
| `A420_anchor420` | `[2, 3, 5, 7]` | 96 | 6 | 672 | 4704 | 60 |

Total live receipts: `18,187` division-difference pulse checks, `10,616` `#013` witness checks, and `420` prefix-to-tail transport laws verified with zero exceptions.

---

## 2. Exact Symbolic `Fraction` Polynomial Moment Law & Decode-First $\chi_3$

Multiplying each base rail polynomial by $\prod_{k=0}^{K-1}(1 - x^{12 \cdot 2^k})$ matches pointwise Thue–Morse sign evaluation $h_j = (-1)^{s_2(j)}$ identically across all slots and yields exact vanishing orders $d$ (verified via exact synthetic division by $(x-1)^d$ and falling-factorial moments $F_r = P^{(r)}(1)$):

| Channel | Base Polynomial | Slots | $d$ | Summable $\operatorname{Re}(s) >$ | Exact Power Moments $[M_0, M_1, M_2, M_3, M_4, M_5]$ |
|---|---|---:|---:|---:|---|
| `real_chi12` | $x(1 - x^4)(1 - x^6)$ | 12 | 2 | $-1$ | `[0, 0, 48, 864, 11616, 141120]` |
| `real_chi12` | — | 24 | 3 | $-2$ | `[0, 0, 0, -1728, -82944, -2770560]` |
| `real_chi12` | — | 48 | 4 | $-3$ | `[0, 0, 0, 0, 165888, 19906560]` |
| `real_chi12` | — | 96 | 5 | $-4$ | `[0, 0, 0, 0, 0, -39813120]` |
| `imag_chi4` | $x(1 + x^4)(1 - x^6)$ | 12 | 1 | $0$ | `[0, -12, -144, -1548, -16416, -174732]` |
| `imag_chi4` | — | 24 | 2 | $-1$ | `[0, 0, 288, 10368, 281664, 6946560]` |
| `imag_chi4` | — | 48 | 3 | $-2$ | `[0, 0, 0, -20736, -1990656, -133332480]` |
| `imag_chi4` | — | 96 | 4 | $-3$ | `[0, 0, 0, 0, 3981312, 955514880]` |
| `decoded_first_chi3` | $x(1 - x^4)(1 + x^6)$ | 12 | 1 | $0$ | `[0, -8, -96, -1112, -12864, -147368]` |
| `decoded_first_chi3` | — | 24 | 2 | $-1$ | `[0, 0, 192, 6912, 191616, 4861440]` |
| `decoded_first_chi3` | — | 48 | 3 | $-2$ | `[0, 0, 0, -13824, -1327104, -89349120]` |
| `decoded_first_chi3` | — | 96 | 4 | $-3$ | `[0, 0, 0, 0, 2654208, 637009920]` |
| `post_sign_bug_chi3` | $\times \prod (1 + x^{12\cdot 2^k})$ | 12 | **1** | $0$ | `[0, -8, -96, -1112, -12864, -147368]` |
| `post_sign_bug_chi3` | ($h_j^2 = 1$ bug) | 24 | **1** | $0$ | `[0, -16, -384, -9136, -217344, -5156176]` |
| `post_sign_bug_chi3` | — | 48 | **1** | $0$ | `[0, -32, -1536, -73568, -3523584, -168643232]` |
| `post_sign_bug_chi3` | — | 96 | **1** | $0$ | `[0, -64, -6144, -589504, -56561664, -5425993024]` |

Also verified on Euler anchors: `A60_chi4` has $d = 3$ (`[0, 0, 0, -21600, -2592000, -220824000]`), `A420_chi4` has $d = 3$, and `A420_chi3` has $d = 3$ (because $7 \mid 420$ gives $1 - \chi_3(7) = 0$).

---

## 3. Whole-Remaining-Tail Envelopes $\sum_{B \ge B_0} |T_{\mathrm{blk}}(B; s)| \le C(s, d) B_0^{-(\operatorname{Re}(s) + d - 1)}$

For $\operatorname{Re}(s) > 1 - d$ (so $\operatorname{Re}(s) + d > 1 > 0$, ensuring $(1 + \tau)^{-(\operatorname{Re}(s) + d)} \le 1$ on $\tau \in [0, 1]$), Taylor's integral remainder gives the explicit, $B_0$-independent whole-tail constant:
$$C_{\mathrm{blk}}(s, d) = \frac{|s(s+1)\cdots(s+d-1)|}{d!} \sum_u |w_u| u^d, \qquad C(s, d) = \frac{C_{\mathrm{blk}}(s, d)}{A_K} \left(1 + \frac{1}{\operatorname{Re}(s) + d - 1}\right).$$

Selected convergent channels (all `49` `(channel, s)` cases and all `8` dyadic cutoffs $m_0 \in \{1, 2, 4, 8, 16, 32, 64, 128\}$ satisfy `actual_upper <= envelope`):

| Channel | $d$ | $s$ | Theoretical Slope | Empirical Slope | $C_{\mathrm{tail}}(s, d)$ | Tail Est ($m_0 = 1$) | Envelope ($m_0 = 1$) | Tail Est ($m_0 = 128$) | Envelope ($m_0 = 128$) |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|
| `real_chi12_48` | 4 | `0.5+14.1347i` | `-3.50` | `-3.4959` | `8.001e+08` | `4.396e-01` | `1.044e+03` | `9.51e-08` | `4.401e-05` |
| `real_chi12_48` | 4 | `0.75+5i` | `-3.75` | `-3.7487` | `1.792e+07` | `1.122e-02` | `8.885e+00` | `2.00e-10` | `1.113e-07` |
| `real_chi12_48` | 4 | `-0.5` | `-2.50` | `-2.4996` | `1.944e+04` | `2.831e-03` | `1.218e+00` | `1.82e-08` | `6.569e-06` |
| `real_chi12_48` | 4 | `-1.5` | `-1.50` | `-1.4998` | `1.388e+04` | `1.495e-01` | `4.175e+01` | `1.121e-04` | `2.883e-02` |
| `real_chi12_48` | 4 | `-2.5` | `-0.50` | `-0.5000` | `4.165e+04` | `3.828e+01` | `6.012e+03` | `3.445e+00` | `5.314e+02` |
| `real_chi12_96` | 5 | `0.5+14.1347i` | `-4.50` | `-4.4952` | `2.881e+12` | `9.642e-02` | `3.461e+03` | `2.00e-10` | `1.140e-06` |
| `real_chi12_96` | 5 | `-2.5` | `-1.50` | `-1.4998` | `8.862e+06` | `3.172e+00` | `9.421e+03` | `2.379e-03` | `6.506e+00` |
| `imag_chi4_24` | 2 | `-0.5` | `-0.50` | `-0.5000` | `2.412e+01` | `6.025e-01` | `4.924e+00` | `5.413e-02` | `4.353e-01` |
| `anchor60_chi4` | 3 | `0.5+14.1347i` | `-2.50` | `-2.4961` | `6.306e+06` | `5.756e-01` | `2.261e+02` | `1.375e-05` | `1.220e-03` |

In all `16` boundary cases with $\operatorname{Re}(s) \le 1 - d$ (`imag_chi4`/`decoded_chi3` at `d=1,2,3` when `s=-0.5,-1.5,-2.5`, and `real_chi12` at `d=2,3` when `s=-1.5,-2.5`), partial sums grow monotonically by `2.10×–31.41×` from `m=100` to `m=400`, confirming sharpness of the $\operatorname{Re}(s) > 1 - d$ boundary.

---

## 4. Original $L(s, \chi)$ Transfer, Dyadic Eta Factors & `#150`/`#151` `anchor60`

### 4.1 Exact Transfer at $K = 0$ and $K = 1$ vs. Breakdown at $K \ge 2$ and Infinite Thue–Morse

1. **Unmodulated 12-slot ($K=0$):**
   - $D_{\chi_{12}}^{(0)}(s) = L(s, \chi_{12})$ (max error $3.50 \times 10^{-14}$)
   - $D_{\chi_4}^{(0)}(s) = (1 + 3^{-s}) L(s, \chi_4)$ (max error $1.44 \times 10^{-14}$)
   - $D_{\chi_3}^{(0)}(s) = (1 + 2^{-s}) L(s, \chi_3)$ (max error $2.51 \times 10^{-14}$)
2. **Periodic 24-slot ($K=1$, $[+1, -1]$):** On $\gcd(n, 12) = 1$, $(-1)^{\lfloor n/12 \rfloor} = \chi_3(n)\chi_8^*(n)$, twisting every channel to a different conductor:
   - $D_{\chi_{12}}^{(1)}(s) = (1 - 3^{-s}) L(s, \chi_8^{\mathrm{odd}})$ (max error $2.26 \times 10^{-16}$)
   - $D_{\chi_4}^{(1)}(s) = L(s, \chi_{24})$ (error $0.0$)
   - $D_{\chi_3}^{(1)}(s) = (1 + 3^{-s}) L(s, \chi_8^*)$ (max error $1.11 \times 10^{-16}$)
3. **Dyadic Eta Twist vs. Block Alternation:**
   - Pointwise alternation $\sum_{n \ge 1} (-1)^{n-1} \chi_3(n) n^{-s} = (1 + 2^{1-s}) L(s, \chi_3)$ holds cleanly (max error $5.29 \times 10^{-14}$).
   - On dyadic block anchors $A = 2^m$ with $(-1)^{\lfloor n/A \rfloor} \chi_4(n)$: $A = 4$ equals $\chi_8^*$ (multiplicative), whereas $A = 8$ and $A = 16$ break multiplicativity ($a(3)^2 = +1 \ne -1 = a(9)$ at $A = 8$; $a(5)^2 = +1 \ne -1 = a(25)$ at $A = 16$).
4. **Infinite Thue–Morse $T_\chi^{\mathrm{TM}}(s)$ (`K -> inf`):**
   - Satisfies the exact 2-adic self-similar difference equation $T_\chi^{\mathrm{TM}}(s) = \sum_{k=0}^\infty h_k \sum_u \chi(u)\bigl((24k+u)^{-s} - (24k+12+u)^{-s}\bigr)$ and converges across the entire complex plane (`diff(200, 400) <= 1.42e-14` at $s = -0.5, -1.5, -2.5$).
   - **Non-Multiplicativity:** $a(5)^2 = +1 \ne -1 = a(25)$, $a(13)^2 = +1 \ne -1 = a(169)$, $a(35) = -\chi(11) \ne +\chi(11) = a(5)a(7)$ (both for 48-slot periodic and infinite Thue–Morse).
   - **Ratio Test:** $T_{\chi_{12}}^{\mathrm{TM}}(s) / D_{\chi_{12}}^{(0)}(s)$ shifts from `0.9518` ($s=0.75$) to `0.8287 - 0.1153i` ($s=0.75+5i$) to `0.3822 + 0.0739i` ($s=0.5+14.1347i$), differing from $(1 \pm 2^{1-s}) D^{(0)}$ by `0.74..5.02`.

### 4.2 Contrast with `#151` `anchor60` & `#150` `RationalPincer`

At $s = 0.75$, $J = 25$ inside `LighthouseQuadrupoleContinuation` / `EuclideanAnchorLighthouseCriticalStripBridge`:

| Anchor | Slots | $d$ | Euler Transfer to $L(s, \chi_4)$ | `|Err_{>25}|` | `#150` Rational Bound | `|BilateralSpine|` | `|BilateralErr|` |
|---|---:|---:|---|---:|---|---:|---:|
| `A = 12` | 4 | 1 | $(1 + 3^{-s}) L(s, \chi_4)$ | `0.0134700566` | `>= 134/10000` | `0.01922787` | `0.00391708` |
| `A = 60` (`anchor60`) | 16 | 3 | $(1 + 3^{-s})(1 - 5^{-s}) L(s, \chi_4)$ | `1.30315045e-07` | `[13/10^8, 131/10^9]` | `7.141582e-07` | `2.202700e-10` |
| `A = 420` (`anchor420`) | 96 | 3 | $(1 + 3^{-s})(1 - 5^{-s})(1 + 7^{-s}) L(s, \chi_4)$ | `3.08992599e-08` | `<= 31/10^9` | `4.046372e-08` | `1.243210e-11` |

`A = 12` to `A = 60` error reduction ratio = **`103,365.32× > 10^5×`**, with `Euler` transfer errors `<= 2.48e-16` across `0.75`, `0.75+2i`, `0.75+5i`, and `0.5+14.1347i`.

---

## 5. New Guardrail Logged: `R10-GUARD-12PSK1`

- **ID:** `R10-GUARD-12PSK1` (`ACTIVE`)
- **Statement:** 12-PSK Thue–Morse block-sign modulation $h_j = (-1)^{s_2(j)}$ achieves arbitrary vanishing moment order $d = d_0 + K \to \infty$ (entire continuation $\operatorname{Re}(s) > 1 - d \to -\infty$), **but** destroys multiplicativity ($a(5)^2 \ne a(25)$, $a(35) \ne a(5)a(7)$) and prevents any clean $(1 - 2^{1-s})$ or finite Euler-factor transfer back to $L(s, \chi_{12}), L(s, \chi_4), L(s, \chi_3)$. Post-sign multiplication induces $h_j^2 = 1$ ($d = 1$ lock on $\chi_3$, $M_1 = -16, -32, -64$), whereas decode-first-then-sign restores $d = 1 \to 2 \to 3 \to 4$. By contrast, `#151` `anchor60` (`d = 3`, capped per `RH-GUARD-16a`) retains exact multiplicative Euler transfer $(1 + 3^{-s})(1 - 5^{-s}) L(s, \chi_4)$ and critical-strip zero equivalence via `#150` `RationalPincer`.
