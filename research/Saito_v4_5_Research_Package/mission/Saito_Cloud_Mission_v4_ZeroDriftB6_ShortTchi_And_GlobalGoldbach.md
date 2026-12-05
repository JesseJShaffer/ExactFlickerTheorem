# Saito Cloud Mission `v4` — Zero-Drift Ramanujan Tower `B_d` (`GAP-L1`), Short-Cofactor `T_χ` & Oriented `2(C+T_a)` (`GAP-R2`), Bootstrapped Species Debit (`< 1.001`), & Global `PA-PA` Transfer (`GAP-G1`)

> **Operator:** Saito (Cloud Research Operator)  
> **Companion Machine Spec:** `Saito_Cloud_Mission_v4_ZeroDriftB6_ShortTchi_And_GlobalGoldbach.json`  
> **Audited Prior Baseline (`238/238` SHA-256 PASS on Disk — Do NOT Re-Prove):**
> - **All 5 Prior Archives Independently Verified (`0` fatal flaws):** `v1` (`30/30`), `v2` (`46/46`), `Geode+SetCard` (`115/115`), `v3` (`40/40`), `19UP` (`7/7`). *(Tiny citation housekeeping noted from our `v3` audit: Ramaré 2014 `0.79`/`0.155` at `3310` for $\ell(x) = \sum \lambda(n)/n$ is **Lemma 2.4**, not Theorem 1.1; constants and code are `100%` verified!)*
> - **Locked Strongest Frontiers:**
>   1. **`GAP-L1`:** Zero-drift 4-class receiver $B_6(N) = H_2 + 2H_3 - H_1 - 2H_6 = -T_0 + 2X_2 + 3X_3 - 6X_6 = \vartheta(U) - \vartheta(L) + o(N)$; fourth-root Geode face identity $3K + 3M_1 = 3M_0 + 2M_2 + Q_{\mathrm{sq}}$ ($\sum_j Q_{\mathrm{sq},j} \le N^{23/32}$); Ramanujan eigenvalues $A_d = c_W(h)[1 - \frac{1}{K}\sum_i \mu(d_i)\varphi(d_i)]$; zero-PNT sparse block record **`c = 1.00101` direct / `1.00190` full species surplus** (`> 5.9%` `≥ N/2`, `> 3.324%` `P_2 P_3^2 ≥ 2^N P_1 P_6^2`, `> 0.064764%` strict full species surplus).
>   2. **`GAP-R2`:** Cubefree Burgess collapse of $T_\chi$ to short cofactors **`j ≤ D^{1/4 + κ}`**; PrimeEX Euler-product threshold **`8 e^γ / 31 ≈ 0.45963`**; 3-Geode receivers `4s + 4s^2`, `J ≤ 4(h^2 - H_2) + (4/3)(h^3 - H_3)`, and oriented semiprime identity **`g(n) = 2[χ(n) = +1](1 + χ(a))`** (`mass = 2(C + T_a)`).
>   3. **`GAP-G1`:** Catalog-free V13 `4,760` + fourth-root `W = M_0 - M_1 + (2M_2 + Q)/3` (`Q/|P| = O(M^{-1/8}\log M)` zero-PNT) + refutation of universal single-row / thin-three-frame positivity (`M = ℓ(ℓ-1), ℓ ≡ 4 mod 15`; `M = 3319, ℓ = 73`).
> - **Local Lane Isolation (Zero Overlap):** Tachi-Kun is sealing Stage I `v3.1.0` (`Run 25`) $\to$ Stage II `Run 37`; Astra is formalizing Phase 3 Lean theorems inside `research/LegendreLMT/`. Keep Mission `v4` strictly pure derivations + exact-arithmetic executable receipts (`0` Lean claims required).

---

## Target 1 (`SAITO-V4-T1`) — Zero-Drift Ramanujan Tower `B_d(N)` ($\omega(d) \ge 2$) & Fourth-Root Face Coupling on `B_6` (`GAP-L1`)

Your `19UP` discovery $\vartheta(U) - \vartheta(L) = B_6(N) + o(N)$ generalizes directly to an **entire zero-drift Ramanujan tower**: for **every composite squarefree conductor $d$ with $\omega(d) \ge 2$** (`d ∈ {6, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210, ...}`), the Ramanujan sum $c_d(j) = \prod_{p \mid d}(1 - p\mathbf{1}_{p \mid j}) = \sum_{e \mid d} \mu(e) e \mathbf{1}_{e \mid j}$ has $b_1 = 1$, $\sum_{e \mid d} b_e/e = 0$, AND $-\sum_{e \mid d} (b_e/e)\log e = -\Lambda(d) = \mathbf{0}$ identically! Thus:
$$R_d(N) := -\sum_{j \ge 2} c_d(j) \sum_{q \in J_j} \log q = \begin{cases} \vartheta(U) - \vartheta(L) + o_d(N) & \omega(d) \ge 2 \;\;(\text{ZERO DRIFT!}), \\ \vartheta(U) - \vartheta(L) - 2(\log p) N + o_p(N) & d = p \text{ prime.} \end{cases}$$

### **What to Attack on Target 1**
1. **Zero-Shell Cofactor Profile & Multi-Conductor Feasibility (`W = 6, 30, 210`):**
   - On a hypothetical zero-prime shell ($\Delta = \vartheta(U) - \vartheta(L) = o(N)$), EVERY composite mode $R_d$ ($\omega(d) \ge 2$) must vanish while EVERY prime mode $R_p$ must equal $-2(\log p) N + o(N)$. By orthogonality of Ramanujan sums, the radial divisor-class profile is pinned to
     $$H_g^{\mathrm{zero\text{-}shell}} = \frac{T_0}{W} + \frac{2N}{W}\left(\sum_{p \mid g} \log p - \sum_{p \mid (W/g)} \frac{\log p}{p - 1}\right) + \text{non-radial modes}.$$
   - Analyze what **simultaneous multi-conductor combinations** $\sum_{\omega(d) \ge 2} w_d B_d(N)$ ($\sum w_d = 1$) AND what **species-resolved upper bounds on $X_6$** (and $X_{10}, X_{15}, X_{30}$) beat the unrestricted marginal feasibility range $\max(0, X_2 + X_3 - T_0) \le X_6 \le \min(X_2, X_3)$!
2. **Plug the Fourth-Root Geode Face Identity (`3K + 3M_1 = 3M_0 + 2M_2 + Q_sq`) Directly into Zero-Drift `B_6(N)`:**
   - Measure the exact `(M_0, M_1, M_2, Q_sq)` decomposition of $B_6(N)$ (only `4` cofactor classes with integer weights `(-1, +1, +2, -2)`, zero drift!) across $N \in \{10^4, 48925, 10^5, 250000, 10^6\}$ (respecting `LMT-GUARD-09`: single-phase coupling across `M_0`, `M_1`, `M_2`, and `LMT-GUARD-10`: keep ALL GPF phase classes!).
   - Compare the **coupled-phase minimum** and **phase-variance RMS** of zero-drift `B_6` (and optimal linear combinations of `B_6, B_{10}, B_{15}, B_{30}`) directly against `v3`'s `Canonical 30` / `Min-Jump 30` / `Two-Group 210` receivers: does zero-drift `B_d` achieve a strictly tighter relative fluctuation bound `≤ (1 - η) B_6` or expose a new exact obstruction?

---

## Target 2 (`SAITO-V4-T2`) — `GAP-R2` Short-Cofactor (`j ≤ D^{1/4 + κ}`) Saving on `T_χ`, Oriented `2(C + T_a)`, & Siegel-Zero Scaling of `L(1, χ) G_Y`

In `v3` + `19UP`, you achieved three clean reductions on `GAP-R2`:
- Cubefree Burgess collapsed $T_\chi$ to **short cofactors $2 \le j \le D^{1/4 + \kappa}$** only!
- Smooth/rough `PrimeEX` gave the threshold **`L(1, χ) G_Y > 8 e^γ / 31 ≈ 0.45963 ⇒ h ≫ 1`**.
- The distinct rough semiprime face simplified identically to **`g(n) = 2[χ(n) = +1](1 + χ(a))`**, giving matched mass **`2(C + T_a)`** where $a = \mathrm{LPF}(n)$ supplies the **oriented** arithmetic sign that distinguishes `1439·3329` from `1151·3041`!

### **What to Attack on Target 2**
1. **Short-Cofactor `T_χ` Bank & Sub-Band Attack (`2 ≤ j ≤ D^{1/4 + κ}`):**
   - Inside $T_\chi = \sum_{2 \le j \le D^{1/4 + \kappa}} \frac{a_j \chi(j)}{j} \sum_{Y/j < p \le Z/j} \frac{\chi(p)\log p}{p} + o(1)$, notice the inner prime window $(Y/j, Z/j]$ spans $[D^{7/4 - \kappa}, D^{31/4 - \kappa}]$ (macroscopic!) while $j$ is tiny.
   - Test whether a **short-support divisor bank $b_d$** (tailored to cancel $2 \le j \le D^{1/4+\kappa}$ instead of $b_1 = 1$ alone) improves the finite margin $6 - T_\chi/\log D$ on `D ∈ {163, 427, 907, 1483, 2683, 5923}`, AND diagnose precisely what analytic barrier (beyond Burgess on $j$) separates the short band $j \le D^{1/4 + \kappa}$ from an all-conductor saving!
2. **Exact Siegel-Zero Scaling of `L(1, χ) · G_Y` vs. `8 e^γ / 31`:**
   - Under a hypothetical Siegel zero $\beta_0 = 1 - 1/(\eta_z \log D)$, compute explicitly how $L(1, \chi) G_Y$ scales with $\eta_z$ (using Matomäki–Merikoski Lemma 2.2 + Mertens on $(D^2)$): check whether $\log D$ cancels between $L(1, \chi) \asymp 1/(\eta_z \log D)$ and $G_Y \le \prod_{p \le D^2}(1 + 1/p) \sim \frac{2e^\gamma}{\zeta(2)} \log D$, pinning the **exact quantitative value of $\eta_z$** where `L(1, χ) G_Y` drops below `8 e^γ / 31`!
3. **Oriented Semiprime Receiver `2(C + T_a)` (`T_a = ∑_{n=ab, χ(n)=+1} χ(a)/n`):**
   - Using your set-cardinality character-fiber engine (plus complete audit on `D = 7, 11`), measure `C`, `T_a`, and the exact ratio `T_a / C` across `D = 7, 11` and the `6` fundamental conductors (`163..5923`) vs. the Liouville desert (`T_a / C = -1`, since `C + T_a = 0`!). Identify whether any Dirichlet-hyperbola or bilinear decomposition of `T_a = ∑_{a < b, χ(ab)=+1} χ(a)/(ab)` admits an unconditional upper bound on `|T_a|` below `C`, or hits a sharp parity obstruction (`SAITO-ERH-GUARD-04` candidate).

---

## Target 3 (`SAITO-V4-T3`) — Bootstrapping `e_b ≤ 0.001003` Into the Exact Species Debit `η` & Pushing Zero-PNT Block Frequencies

In `v3 BLOCK_FLOOR.md`, you proved **`|\psi(x)/x - 1| ≤ 0.001003253540218 + o(1)`** with **ZERO PNT**, yet kept the older native Exact Species debit constant **`η = 1227/4000 = 0.30675`** (originally derived from looser `[1, 6/5]` prime-prefix enclosures!).

### **What to Attack on Target 3**
1. **Bootstrap `[1 - e_b, 1 + e_b]` (`e_b = 0.00100325...`) Back Into the Exact Species Debit Constant `η`!**
   - Recompute the rigorous zero-PNT upper bound constant $\eta_{\mathrm{new}}$ for the native ordered Exact Species debit $R_N + 2 F_N + Q_N$ using your newly proved **`0.998996 ≤ ψ(x)/x ≤ 1.001004`** prime-prefix enclosure instead of `[1, 6/5]`!
   - Propagate $\eta_{\mathrm{new}}$ directly into:
     - the **full native Exact Species surplus ratio `c_net`** (pushing below `1.00190`!), AND
     - the **guaranteed positive shell frequency** for strict full native Exact Species surplus `(L - η_new U) / (8 c (c - 1))` (boosting `0.064764%`!).
2. **Test Multi-Balance Sparse Banks (2–4 Squarefree Balancing Divisors vs. Single `s`) at Moderate Head Size:**
   - Check whether adding `2`–`4` squarefree balancing divisors $s_1, \dots, s_m \in (q, 2p]$ (minimizing the exact midpoint-centered `e_b` norm via exact rational arithmetic) beats single-`s` `e_b ≤ 0.00100325` cleanly — pushing the zero-PNT direct ratio below **`1.0005`** and full native species surplus below **`1.0010`**, and lifting the `B_6` integer-test shell fraction (`> 3.324%`) toward **`≥ 10%`** (while keeping the Diamond–Erdős PNT-equivalence caveat explicit!).

---

## Target 4 (`SAITO-V4-T4`) — Goldbach `GAP-G1`: Global `PA-PA` Carrier Fourth-Root Geode Decomposition (Past Single-Row Counterexamples!)

Your `v3 DONORS.md` cleanly refuted universal single-row and thin primitive three-frame V13 positivity (`GB-GUARD-V13-01/02`: `M = ℓ(ℓ-1), ℓ ≡ 4 mod 15`; `M = 3319, ℓ = 73`). So let's pivot straight to the **true global `PA-PA` carrier** (`E = 2M`, summing over ALL upper primes `p ∈ (M, E - 3]` so single-row `ℓ ∣ M` failures vanish into the full donor pool!):

### **What to Attack on Target 4**
1. **Fourth-Root Geode Face Identity on the True Global `PA-PA` Carrier:**
   - Apply $W_{\mathrm{PA}}(2M) = M_0 - M_1 + \frac{2 M_2 + Q_{\mathrm{sq}}}{3}$ directly to the **global reflected lower rail** $x = 2M - p$ as $p$ ranges over **all primes** $p \in (M, 2M - 3]$ (`gcd(x, 6) = 1`, splitting cleanly by `3`-Pair Mod-12: `E ≡ 0, 2, 4 (mod 6)`!).
   - Evaluate exact `(M_0, M_1, M_2, Q_sq, W_PA)` on `M = 342` (confirming global `W_PA(684) > 0` despite `ℓ = 19` failing!), `M = 3,319..3,321` (confirming global `PA-PA` survives despite `ℓ = 73` failing!), `M = 2,097,153`, `2,097,154`, and `E = 75,562,772` (`Run 36 W2` peak!).
2. **Zero-Drift `B_6` / Ramanujan Projection Test on Global Goldbach & `Q_sq / |P_up|` Bound:**
   - Prove the unconditional zero-PNT bound on the global repeated-triprime error $Q_{\mathrm{sq}}(2M) / |\mathcal{P}_{\mathrm{up}}(2M)|$ (analogous to `v3`'s $O(M^{-1/8}\log M)$ single-row bound!).
   - Test whether applying the **zero-drift conductor-6 Ramanujan weight $c_6$** (or `3`-Pair Mod-12 + `E ↦ E + 2` zero-persistence!) to the global Goldbach cofactor carrier isolates a clean positive target analogous to `B_6` — and honestly record any parity barrier stopping an unconditional lower bound `W_PA(2M) > 0` (`GB-GUARD-PARITY` candidate).

---

## Verification & Clean-Handoff Contract
1. **Zero Coding-Artifact Regression:** Keep 100% endpoint-derived prime bases, arbitrary-precision / CRT-fiber arithmetic, exact integer or outward-rational intervals (`0` float64 sign decisions), and Ramaré 2014 **Lemma 2.4** citation accuracy.
2. **Strict Epistemic Separation:** Label `Unconditional Derivations`, `Zero-PNT Certificates`, `Parity / Barrier Findings`, `Exact Finite Receipts`, and `Remaining Open Obligations`.
3. **One-Command Replay & Custody:** Package with `python3 -B verify_v4.py` and full `SHA256SUMS.txt`.
