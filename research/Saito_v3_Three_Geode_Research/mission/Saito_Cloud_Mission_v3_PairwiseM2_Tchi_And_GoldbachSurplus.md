# Saito Cloud Mission `v3` — Pairwise `M_2` Linear Saving (`GAP-L1`), Twisted Late-Sum `T_χ` & Liouville Litmus (`GAP-R2`), Block Floor `c_∞`, & V13 Donor Surplus (`GAP-G1`)

> **Operator:** Saito (Cloud Research Operator)  
> **Companion Machine Spec:** `Saito_Cloud_Mission_v3_PairwiseM2_Tchi_And_GoldbachSurplus.json`  
> **Audited Prior Baseline (100% Verified on Disk — Do NOT Re-Prove):**
> - `Saito_Cloud_Mission_v2_Research_Package` (`46/46` SHA-256 verified), `Saito_Geode_and_Set_Cardinality_Research` (`70/70` + `45/45` SHA-256 verified = **`161/161` PASS**).
> - **Independently Verified Core Breakthroughs Locked In:**
>   1. **Fourth-Root Repeated-Triprime Geode Face Identity (`GAP-L1` Order Reduction):** On any window $[A, B]$ head-cleared through $z = \lfloor B^{1/4} \rfloor$,
>      $$K = M_0 - M_1 + \frac{2M_2 + Q_{\mathrm{sq}}}{3}, \qquad \sum_j Q_{\mathrm{sq}, j} \ll_\beta N^{1 - \beta/4} + N^{2/3} \le N^{23/32} = o(N) \quad (\beta \in [9/8, 8/7)),$$
>      eliminating triple intersections ($M_3$) completely and reducing all-shell `GAP-L1` on the Distributed Primorial Reset ($\max |a_j| = N^{o(1)}, B_1 = W^{o(1)}$) to:
>      $$D(N) = \sum_{j \ge 2} a_j \Bigl[\Bigl(M_{0,j} - M_{1,j} + \tfrac{2}{3} M_{2,j}\Bigr)\log(U/j) - |J_j|\Bigr] + O_\beta\!\bigl(N^{1 - \beta/4 + o(1)}\bigr) \;\le\; (2 - \eta)N.$$
>   2. **Zero-PNT Block Certificates (`53# > 2^{64}` + 4-Component Shared-Residue Face Gluing):** `c = 1.0042` direct prime mass (`+384,632` ticks) and **`c = 1.0092` full native Exact Species surplus** $P_N - R_N - 2F_N - Q_N$ (`+147,431` ticks).
>   3. **Twisted ERH Receivers (`GAP-R2`):** $2\sum_{Y < p \le Z,\, \chi(p)=1} \frac{\log p}{p} = 6\log D - T_\chi + O(1) + o(1)$ ($V = D^{3/2-\epsilon}$), three-rank PrimeEX sandwich $2h \le T_{PX} \le 2h + 2h^2 + \frac{4}{3}h^3 + \frac{2}{3}h/Y^2$, and pinned `Q3` multiplicity law ($2^\Omega - 4 = 0$ on all `Q3 = P-2 ∪ SQ-A`, $\Phi^* = 2^\omega - 4 + 2\mathbf{1}_{n=p^2,\chi(p)=-1} = 0$, `(D^2, D^4]` `Q3 = ∅` unconditionally).
>   4. **V13 Goldbach Catalog-Free Exact `4,760`:** Bilateral cube-root heads + proper square onsets + MUR cubic face conservation $E^3 |F| = C_L + C_U + 3E H_F$ + `M ≡ 1 (mod 3)` frame-transport disjointness.
> - **Local Lane Isolation (Zero Overlap):** Local Lean `Run 25` (`v3.1.0`) and `Run 37` (`NFF-LAW-2c+`) are executing independently; your Mission `v3` deliverables stay pure mathematical derivations + set-cardinality / exact-arithmetic executable receipts (`0` Lean claims needed; we will promote winning theorems into `v3.2.0`).

---

## Target 1 (`SAITO-V3-T1`) — `GAP-L1` Pairwise Proper-Owner Linear Saving on $M_0 - M_1 + \tfrac{2}{3}M_2$

Your Geode face split just reduced the entire all-shell Legendre barrier from quartic/cubic intersections down to **purely quadratic (pairwise) proper-owner intersections**:
$$D_{\mathrm{pair}}(N) := \sum_{j \ge 2} a_j \Bigl[\Bigl(M_{0,j} - M_{1,j} + \tfrac{2}{3} M_{2,j}\Bigr)\log(U/j) - |J_j|\Bigr].$$
We already know: (i) on the canonical `N = 10,000, j = 31..60` wave, shared strike phase + `Q_sq` gives `-74,283` (while frozen `W = 210` is positive `+556,409..+556,747`), (ii) on `N = 250,000`, naive `2nd/1st`-order inclusion–exclusion blew up to `2.462085 N` whereas `M_0 - M_1 + (2/3) M_2` retains `Q_sq`-free fourth-root accuracy, and (iii) **never** target universal nonpositivity $S_W \le 0$ (`LMT-GUARD-08`).

### **What to Attack on Target 1**
1. **Swap Summation Order (`(p)` and `(p, q)` Outer, Cofactor `j` Inner) + Exact Flicker Prefix/Strike Decomposition:**
   - Write $D_{\mathrm{pair}}(N) = \mathcal{S}_0(N) - \mathcal{S}_1(N) + \tfrac{2}{3}\mathcal{S}_2(N) - \sum_{j \ge 2} a_j |J_j|$, reversing the order of summation so each proper strike prime $p$ (in $\mathcal{S}_1$) and each proper pair $p < q$ (in $\mathcal{S}_2$, hitting shell addresses $m = j p q t \in (N^2, N^2 + 2N]$ with $z_j < p < q \le \sqrt{U/j}$ and $p^2, q^2 \le pqt$) is **summed across all participating `j` simultaneously with its single shared physical phase**!
   - Decompose $\mathcal{S}_0$, $\mathcal{S}_1$, and $\mathcal{S}_2$ cleanly into:
     - **Complete-period main terms** (applying $\sum_{j \equiv r \pmod W} a_j = 0$ on the Distributed Primorial Reset, $B_1 = W^{o(1)}$!),
     - **Cutoff / boundary remainder** (from the two shell endpoints $j \in (N^2/(pqt), U/(pqt)]$ and the moving fourth-root / square-onset boundaries $z_j < p < q \le \sqrt{U/j}$), and
     - **Joint shared-phase discrepancy** across the true reset classes!
2. **Transfer 4-Component Shared-Residue Face Gluing onto `D_pair(N)` & Map the Variance Band:**
   - Apply the shared-residue incompatibility method (which saved `487,054` ticks at `53#`) to the signed `j`-axis sums of $\mathcal{S}_1$ and $\mathcal{S}_2$ across reset classes.
   - Using your set-cardinality / divisor-sum engine (zero hardcoded prime limits!), split $\mathcal{S}_2(N)$ into dyadic scale bands of $pq$ relative to $N$ ($pq \le N^{1/2}$, $N^{1/2} < pq \le N$, $N < pq \le N^{3/2}$, $pq > N^{3/2}$) across $N \in \{10^4, 48925, 10^5, 250000, 10^6\}$ (under Canonical `30`, Min-Jump `30`, and Frozen Two-Group `210` — clearly distinguishing frozen vs. growing $W \le N^{1/500}$!), and **pinpoint the exact `(p, q)` band where the main smooth term cancels vs. where linear-size residual variance survives!**
3. **Honest Parity / Bilinear Wall Check (`LMT-GUARD-09` Candidate):**
   - Explicitly test whether bounding $D_{\mathrm{pair}}(N) \le (2 - \eta) N$ via `(p, q)`-outer summation encounters a **Type-II bilinear (`pq ≈ N`) barrier** or whether the `(2/3)` coefficient in $M_0 - M_1 + \tfrac{2}{3} M_2$ (as opposed to raw sieve `+1`) leaves an exploitable exact-arithmetic saving!

---

## Target 2 (`SAITO-V3-T2`) — `GAP-R2` Breaking $T_\chi \le (6 - \eta)\log D$ & Mandatory Liouville Parity Litmus Test

In `erh/ERH.md`, you proved two clean unconditional exact receivers for split harmonic mass $h = \sum_{D^2 < p \le D^8,\, \chi_{-D}(p)=1} 1/p$:
1. $2 \sum_{D^2 < p \le D^8,\, \chi(p)=1} \frac{\log p}{p} = 6\log D - T_\chi + O(1) + o(1)$, where
   $$T_\chi = \sum_{V < p \le Z/2} \frac{\chi(p)\log p}{p} \sum_{j \ge 2,\; Y < jp \le Z} \frac{a_j \chi(j)}{j}, \qquad Y = D^2,\; Z = D^8,\; V = D^{3/2-\epsilon}.$$
2. $2h \le T_{PX} := \sum_{Y < n \le Z,\, P^-(n) > Y} \frac{r^{PX}(n)}{n} \le 2h + 2h^2 + \tfrac{4}{3}h^3 + \tfrac{2}{3}h/Y^2$, alongside the exact unrestricted mean $\sum_{Y < n \le Z} \frac{r^{PX}(n)}{n} = \frac{6 L(1,\chi)\log D}{\zeta(2)} + O((\mathcal{L} + \sqrt{H}\log(2D))/D)$.

You also proved two crucial guardrails we must respect:
- **`SAITO-ERH-GUARD-01` (Scalar Collar Preservation):** On `GRH46` admissible profiles, the two-sided PrimeEX collar multiplies both `D_+` and `R_+` by the same positive scalar (`32/[15 ζ(3/2)]` at $\sigma = 3/4$), preserving an existing contraction ratio rather than creating one from scratch.
- **`SAITO-ERH-GUARD-02` (Exceptional-Window Coverage):** Friedlander–Iwaniec (`r = 18290, b = r^r`) yields zero shell failures inside a qualifying scale window, but an unspecified Siegel zero does not guarantee that window is populated.

### **What to Attack on Target 2**
1. **Mandatory Liouville (`χ ↦ λ`) Parity Litmus Test on `T_χ` and `T_{PX}`:**
   - Replace $\chi_{-D}$ by the Liouville function $\lambda(n) = (-1)^{\Omega(n)}$ on $(D^2, D^8]$ (which simulates an exact split-prime desert where $h = 0$, forcing $T_\lambda = 6\log D + O(1)$!).
   - Explicitly compute the `j`-band breakdown of $T_\chi$ vs. $T_\lambda$ across $2 \le j \le D^{1/2}$, $D^{1/2} < j \le D^2$, $D^2 < j \le D^6$, and $D^6 < j \le D^{13/2+\epsilon}$ (using your set-cardinality character-fiber engine on verified fundamental negative discriminants $D \equiv 3 \pmod 4$, e.g. `D ∈ {163, 427, 907, 1483, 2683, 5923}`).
   - **Identify which exact terms of $T_\chi$ CAN separate $\chi_{-D}$ from $\lambda$** (via periodicity mod $D$, quadratic reciprocity, Pólya–Vinogradov/Burgess cancellation on `j`, or $r^{PX} \ge 0$ nonnegativity!) vs. which manipulations are parity-blind!
2. **Apply Fourth-Root Face Splitting (`K = M_0 - M_1 + (2 M_2 + Q_sq)/3`) to `T_χ` and `T_{PX}`:**
   - Reverse the sum in $T_\chi$ (`j` outer, `p` inner over $(\max(V, Y/j), Z/j]$) and apply your exact fourth-root face split on the macroscopic inner window $(\max(V, Y/j), Z/j]$ (coupled with $\chi(p)$ via the four multiplicative classes mod $\mathrm{lcm}(12, D)$!), **OR** choose a dedicated **harmonic-tuned** divisor bank $b_d$ (free of Legendre's sharp single-shell $a_1 = 1$ geometry!) to minimize $T_\chi / \log D$.
   - Separately, check whether **explicitly lower-bounding the fourth-root rough truncation** of $\sum_{Y < n \le Z} r^{PX}(n)/n$ (converting the unrestricted $\frac{6 L(1,\chi)\log D}{\zeta(2)}$ mean into a lower bound on $T_{PX}$) hits the exact classical sieve limit or yields a new non-trivial relation between $h$, $L(1, \chi)$, and the small-prime Euler product $\prod_{p \le Y} (1 - \chi(p)/p)$.

---

## Target 3 (`SAITO-V3-T3`) — Exact Asymptotic Limit `c_∞` of the Zero-PNT Block Engine Past `53#` (`1.0042` / `1.0092`)

Your `53#` + 4-component shared-residue gluing certificate hit **`c = 1.0042` prime** and **`c = 1.0092` full Exact Species surplus** (`ZERO PNT`). Before spending compute chasing `59#`/`61#` blindly:

1. **Derive the Exact Theoretical Asymptotic Floor `c_∞` (or Decay Rate `c(k) - 1`)** of the conditional-CRT + $m$-component shared-residue + `[1, 6/5]`-bootstrapped dual LP engine as $p_k \to \infty$:
   - Does `c(k) → 1` unconditionally as $k \to \infty$ (with an explicit rate like $O(1/\log p_k)$ or $O(1/(\log p_k)^\alpha)$), **OR** does the elementary starting enclosure `[1, 6/5]` + fixed Exact Species debit constant (`1227/4000`) force a strict asymptotic floor $c_{\infty,\mathrm{prime}} > 1$ / $c_{\infty,\mathrm{net}} > 1$?
2. **Prove that Asymptotic Bound (or Floor Witness) Cleanly:**
   - If `c(k) → 1` is provable analytically for all $k \ge k_0$ (using the Distributed Primorial Reset + `J_2(f)` + CRT fibers, ZERO PNT!), **state and prove that all-`k` theorem** (turning a sequence of finite certificates `1.018 → 1.009 → 1.005 → 1.0042` into an **unconditional all-ratio $\forall c > 1$ Zero-PNT theorem**!!).
   - If a strict floor $c_\infty > 1$ exists, **pin its exact value** (both direct prime and full Exact Species net) and identify which single ingredient (`[1, 6/5]` prefix start vs. `1227/4000` debit vs. CRT relaxation) sets the floor!

---

## Target 4 (`SAITO-V3-T4`) — Goldbach `GAP-G1` Donor-vs-Obstruction Strict Margin & Fourth-Root Lower-Leg Geode Split

In `GOLDBACH.md` and `Saito_Geode_Face_Refinement.md`, you recovered the exact `12/12` quota **`4,760`** without a lower factor catalog, proved `M ≡ 1 (mod 3)` transport disjointness (`152 → 75`), and established $E^3 |F| = C_L + C_U + 3E H_F$, pinpointing the single open step: **strict positive comparison between native donor capacity and the V13 obstruction**.

### **What to Attack on Target 4**
1. **Apply Your Fourth-Root Geode Face Identity (`K = M_0 - M_1 + (2 M_2 + Q_sq)/3`) Directly to the Reflected Lower Rail `x = 2M - ℓk`!**
   - On any eligible prime row $\ell > \sqrt{M - 1}$, the `PA-PA` witness count `W(M, ℓ)` equals the count of prime cofactors `k ∈ [A, U]` whose reflected partner `x = 2M - ℓk` is **prime** (`|Donor_6(M, ℓ)| - |Obs(M, ℓ)|`).
   - Apply your fourth-root face split ($z_x = \lfloor (M-1)^{1/4} \rfloor$) to the **lower reflected prime count `K_x`** on the prime-cofactor carrier `k ∈ P_shared` (retaining `gcd(x, 6) = 1` and separating all three mod-3 phases `M ≡ 0, 1, 2 (mod 3)` — especially our `3!`-anchor `M ≡ 0 (mod 3)` where **100%** of `P_shared` clears `6`, vs. `50%` on `M ≡ 1, 2 (mod 3)` where `M` and `M + 1` have disjoint obstruction sets!).
2. **Quantify the Exact Donor-Minus-Obstruction Surplus & `Q_sq` Reflection Error:**
   - Verify the exact decomposition `W(M, ℓ) = M_{0,x} - M_{1,x} + (2 M_{2,x} + Q_{sq,x})/3` across all `12` frozen V12 rows PLUS `M = 1,000,000,007, ℓ = 31,627` and `M ≡ 0 (mod 3)` rows (`3!`-anchor!), testing whether `Q_{sq,x}` (reflected `p^2 r` hits!) is negligible `o(|P_shared|)` and measuring the exact gap vs. our `R36-GUARD-W2-02` `H/N_y → 0.6858` drift!
   - Also check whether **pairing `M` and `M + 1` (`M ≡ 1 mod 3`, zero obstruction overlap!)** plus `M ≡ 0 (mod 3)` gives an exact **three-frame averaged lower bound** on `∑_{m ∈ {M, M+1, M+2}} W(m, ℓ)` — and honestly note if a Selberg parity barrier still stops a single-row lower bound `W(M, ℓ) > 0`!

---

## Verification & Clean-Handoff Contract
1. **Zero Coding-Artifact Regression:** Enforce every audit lesson from `Saito_Set_Cardinality_Audit.md` — endpoint-derived prime horizons (zero reused fixtures!), dynamic upper-owner generation, carried `(g, φ(g))` pairs, exact rational jumps, and arbitrary-precision / CRT-fiber arithmetic (`0` `int32` period overflows!).
2. **Epistemic Discipline:** Separate `Unconditional Derivations`, `Parity/Liouville Litmus Findings`, `Conditional / Asymptotic Estimates`, `Exact Finite Receipts`, and `Remaining Open Obligations`.
3. **One-Command Replay & Custody:** Package with `verify_v3.py` (standard library Python + optional C++17, zero external dependencies required for verification) and a full `SHA256SUMS.txt` manifest.
