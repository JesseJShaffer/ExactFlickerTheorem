# Saito Cloud Mission `v4.5` Addendum — Anchored Wave-0/Tail Bisection & One-Arm Ratchet Convergence Test

> **Use Mode:** Send either as a quick follow-up nudge right after `v4` completes, OR upload directly as a standalone `v4.5` rerun.  
> **Companion Machine Spec:** `Saito_Cloud_Mission_v4_5_AnchoredBisection_And_Ratchet_Addendum.json`  
> **Core Motivation:** Up through `v3` and `19UP`, every bound has compared **two decoupled static lines** on cold-start isolated targets (one fixed $N$, one fixed $E$, one flat `(D^2, D^8]`). Yet your own `v3 PAIR_SHELL.md` table at $N = 10^6$ already revealed a **`17×–46×` variance collapse** (`0.5402 N → 0.0118 N` on `Two-Group 210`!) the instant Wave 0 (`2 ≤ j ≤ W`) is separated from the symbolic tail (`j > W`). This addendum systematically tests **Anchored Prefix/Tail Bisection** and **One-Arm Ratcheting** across all three open gaps to determine exactly where they improve convergence and where genuine analytic barriers remain.

---

## Target A (`SAITO-V4.5-A`) — `GAP-L1`: Anchored Wave-0/Tail Bisection (`j ≤ W` vs. `j > W`) & Ratcheted `B_6` Stepping

1. **Formalize & Measure the `46×` Wave-0 / Symbolic Tail Bisection on `B_6(N)` and `D_pair(N)`:**
   - Split every shell sum cleanly into:
     - **Frozen Wave-0 Head (`2 ≤ j ≤ W`):** Only `W - 1` macroscopic quotient windows of length `2N/j ≥ 2N/W` (for `B_6`: `W = 6` has just `5` windows `j = 2, 3, 4, 5, 6`!; for `W = 30, 210`: `29` or `209` windows!).
     - **Symbolic Wave Tail (`j > W`, $j = tW + r$ for $t \ge 1$):** Exact period-aligned tail waves where your `v3` data showed `0.0118 N` RMS (`46×` smaller!).
   - Evaluate BOTH `B_6(N) = B_6^{\mathrm{head}}(N) + B_6^{\mathrm{tail}}(N)` and `D_pair(N) = D^{\mathrm{head}}(N) + D^{\mathrm{tail}}(N)` across $N \in \{10^4, 48925, 10^5, 250000, 10^6\}$ (and `W ∈ {6, 30, 210}`), testing:
     - What exact fraction of `B_6(N)`'s signal vs. variance lives in the **`5`-window Wave-0 head `j ∈ {2,3,4,5,6}`** vs. the tail `j > 6` (and `j ≤ 30` vs. `j > 30`)?
     - Can the **macroscopic Wave-0 head** (`2 ≤ j ≤ W`, where every window has length `≥ 2N/W`, amenable to fixed-ratio / density-2 / short-interval control!) be bounded **independently** from the low-variance tail `j > W`?
2. **Sliding-Window & Multi-Shell Ratchet Coupling (`k ↦ k + 1` & `N ↦ N + 1`):**
   - Compare cold-start single-shell variance of `B_6(N)` vs. the **incremental ratchet step** $\Delta B_6(N) := B_6(N + 1) - B_6(N)$ (and Pronic half-shell bisection $L_N \sqcup \{N(N+1)\} \sqcup U_N$!) across consecutive windows of length `100` around `N = 10^4, 10^5, 250000` (testing whether `B_6(N)` exhibits anti-correlation or smooth ratchet persistence across neighbors, and checking how big a sliding window around a `v3`/`19UP`-certified good shell retains positive prime mass!).
   - Also check **incremental head ratcheting** on the `BLOCK_FLOOR.md` sparse bank (`q_1 → q_2 → q_3`): verify exact incremental update of `w_q(j)` while keeping the Diamond–Erdős PNT-equivalence guardrail explicit.

---

## Target B (`SAITO-V4.5-B`) — `GAP-R2`: Anchored Square-Cutoff Bisection at `D^4` Inside `(D^2, D^8]`

Instead of treating $(D^2, D^8]$ as a single flat interval:
1. **Bisect $(D^2, D^8] = \underbrace{(D^2, D^4]}_{\text{Frozen Prime Anchor }(Q3 = \emptyset)} \;\sqcup\; \underbrace{(D^4, D^8]}_{\text{Composite Tail }(\Omega \in \{1,2,3\})}$:**
   - Remember from `v2`/`v3`: on `(D^2, D^4]`, **`Q3 = ∅` UNCONDITIONALLY** (`100%` of $D^2$-rough integers in `(D^2, D^4]` are pure primes!).
   - Split both the twisted receiver $T_\chi$ (`j ≤ D^{1/4+\kappa}`) and the PrimeEX rough carrier $T_{PX}$ at $D^4$:
     - On `(D^2, D^4]`, $T_{PX}|_{(D^2, D^4]} = 2 h_1$ is **EXACTLY LINEAR IN SPLIT PRIMES** (zero quadratic `h^2` or cubic `h^3` contamination!), while $2\sum_{D^2 < p \le D^4, \chi(p)=1} \frac{\log p}{p} = 2\log D - T_\chi^{(1)} + O(1)$.
   - Test on `D ∈ {7, 11, 163, 427, 907, 1483, 2683, 5923}` whether bisecting `T_χ` and `1 + T_{PX}` at `D^4` yields a sharper short-cofactor margin or a cleaner separation from Liouville (`T_λ^{(1)} = 2 \log D` vs `T_λ^{(2)} = 4 \log D`) than the un-bisected `(D^2, D^8]` window!

---

## Target C (`SAITO-V4.5-C`) — `GAP-G1`: One-Arm Ratchet Repeating Middle Core Across `E ↦ E + 2`

In `v3 DONORS.md`, single rows and `3`-frame triples were tested statically. Now test EFT's exact **One-Arm Ratchet Repeating Middle Core** on the **global `PA-PA` carrier**:
1. **Pin Upper Arm `R` (Primes in `[H, 2H)`), Step ONLY Lower Arm `F` Across `k` Consecutive Even Targets `E, E+2, ..., E+2(k-1)`:**
   - As `E ↦ E + 2`, the **Repeating Middle Core** $C(H) = [H/4, 3H/4]$ is retained `1 - Δ/(2H) → 100%` verbatim while **zero-persistence (`gcd(E - a, E + 2 - a) = 1`)** guarantees NO odd prime owner `q ≥ 3` can block the same upper prime across two adjacent frames!
   - Measure the exact step-by-step turnover $\Delta W(E) = W(E + 2) - W(E) = (\mathrm{Rel} - \mathrm{Blk}) + (\mathrm{Ent}_W - \mathrm{Ext}_W)$ and **minimum surviving core witnesses across `k = 30` and `k = 120` consecutive even targets** starting at `E = 684` (`M = 342`), `4,194,306` (`M = 2,097,153`), and `75,562,772` (`Run 36 W2` peak), stratified by `3`-Pair Mod-12 (`E ≡ 0, 2, 4 mod 6`).
   - Test explicitly whether coupling consecutive frames via the Repeating Middle Core + zero-persistence gives a strictly tighter lower envelope on $\min_{0 \le i < k} W(E + 2i)$ than cold-start single-`E` fourth-root bounds — and honestly state whether any parity barrier still blocks an all-`E` lower bound!

---

## Verification & Honesty Contract
- Zero coding artifacts (endpoint-derived prime bases, arbitrary-precision / exact rational enclosures, `0` float64 sign decisions).
- Strictly report BOTH wins (e.g., exact Wave-0 vs. Tail variance reduction & ratchet persistence) AND honest analytic limits (where bisection/ratcheting sharpens constants/variance vs. where an analytic barrier remains open).
- Package with `python3 -B verify_v4_5.py` and `SHA256SUMS.txt`.
