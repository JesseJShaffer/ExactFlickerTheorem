# Codex Gap Placement — Batch 3 Research Handoff

**From:** Antigravity (following Codex Batch 2 `0`-violation audit, canonical `#151` build, and Antigravity's Compulsory Bitmap-Shear Crossing Credit investigation)  
**Target Output Directory:** `ExactFlickerTheorem/research/Codex_GapPlacement_Batch3/` (write strictly inside this directory; NEVER modify canonical `#001`–`#151`, `Codex_GapPlacement_Batch1/`, `Codex_GapPlacement_Batch2/`, `5UP_Bitmap_Shear_Clock_v2/`, or `Antigravity_Bitmap_Shear_Compulsory_Credit/`).

---

## Mandatory Soundness & Custody Contract (Same as Batch 1 & Batch 2)
1. **Strict Two-Pass Receipts:** Every topic runs `--prospective-only` first (writing frozen JSON + CSV using ONLY native lower-bank arithmetic, guarded square-onset divisor rays, and known conductors — zero upper-arm prime oracle) and `--audit` second (rebuilding the frozen receipt byte-for-byte before calling an independent segmented Eratosthenes check, asserting `soundness_violations == 0`).
2. **Preserve All 6 OMC Cardinalities & Chiral Sign:** Retain `(|W_win|, |P_low|, |P_up|, |A_miss|, |CC|, W(E))` plus $\sum_{a \in W} \chi_4(a)$, disjoint LPF/GPF ownership separate from raw strike multiplicity $m(a)$, and exact `E00`–`E10` + `(W--, W-+, W++)` splits.
3. **Separate All-Scale Identities vs. Verified Finite Domains:** Deliver `REPORT_Codex_GapPlacement_Batch3.md`, `ARITHMETIC_IDENTITIES_Batch3.md`, and unified `batch3_summary.csv`.

---

## Topic B3-T1 — Compulsory Bitmap-Shear $R$-Cap Credit & Box-Averaged Desynchronization Covariance (`10!`–`13!`)

### Context
Antigravity proved three exact pure-integer crossing laws extending `5UP_Bitmap_Shear_Clock_v2`:
- **BS-1 (Anchor Pre-Filter Equivalence):** Exact $K$-anchor ordered crossing bound $\equiv |F_{\mathrm{clean}, K}(E)| - U_{\ge p_K}(F_{\mathrm{clean}, K}(E))$.
- **BS-2 (Symmetric $R$-Cap Pairwise Crossing Credit):** For $\max_{a \in F} m(a) \le R$:
  $$R \cdot W(E) \;\ge\; R(|F| - U(E)) + 2 P_2(E), \qquad P_2(E) = \sum_{a \in F}\binom{m(a)}{2} = \sum_{i < j} |S_i \cap S_j|.$$
- **BS-3 (Compulsory Main Term + Desynchronization Covariance):**
  $$W(E) \;\ge\; \underbrace{|F| - U + \frac{2}{R|F|}\sum_{i < j} |S_i||S_j|}_{\text{Compulsory Zero-Crossing Main Term}} \;+\; \underbrace{\frac{2}{R}\sum_{i < j}\left(|S_i \cap S_j| - \frac{|S_i||S_j|}{|F|}\right)}_{\text{Bitmap Desynchronization Covariance}}.$$
- In Antigravity's initial probe (`8!`–`12!`), `Rcap_P2` rescued `{11, 13}` from `-1,946` → `+949` at `11!` and `-4,099` → `+25` at `12!` (`+664` with `{11, 13, 17}`), while worst-case `cov_frac` shrank to `-0.71%` (attributed to the sparse rough-cofactor edge band $u/p_{\mathrm{next}} < p_i p_j < u$).

### Tasks for Codex (`B3-T1`)
1. **Full `10!`–`13!` Sweep on Both `A.7` Extremis (`Δ = 5,040` and `40,320`) and `10!` Full `v2` Clip (all `105` Mod-210 phases):**
   - Evaluate `lin`, `Rcap_P2`, `bonf_D3` ($|F| - U + P_2 - P_3$), and exact `compulsory_main` vs. `desync_cov` across `K ∈ {0, 2, 3, 4, 5, 6}` anchors and all 6 Mod-12 families (`E00`–`E10`, couplings `W--/W-+/W++`).
   - At `13!`, test the exact `B2-T1` `A.7` Extremis carrier (`Δ = 5,040` and `40,320`) to measure the exact anchor count $K^*(13!)$ where `Rcap_P2` and `bonf_D3` stay positive across all 6 families!
2. **Exact Sparse-Band Separation of Desynchronization Covariance:**
   - Split $P_2(E) = P_2^{\mathrm{dense}}(E) + P_2^{\mathrm{sparse}}(E)$ at the rough-cofactor threshold $p_i p_j \le u / p_{\mathrm{next}}$ vs. $p_i p_j > u / p_{\mathrm{next}}$ (and also at $p_i p_j \le W_{\mathrm{clip}}$!).
   - Measure `cov_dense_frac` vs. `cov_sparse_frac` separately! Confirm quantitatively whether **100% of the `-0.4%..-0.8%` negative covariance comes from the sparse rough-cofactor band**, while `cov_dense` stays near `0` (or slightly positive)!
3. **Mod-35 Lag-Free Box-Averaged Covariance & `H4b` Phase-Split Synthesis:**
   - Compute the **exact Mod-35 / Mod-385 phase-child averages** of `Rcap_P2(E)` and `desync_cov(E)` over `Δ = 40,320` at `11!`, `12!`, and `13!`.
   - Combine `H1`'s Mod-35 phase splitting (`B2-T1` winner!) with the `Rcap_P2` / `H1` signed Gram certificate: check whether Mod-35 certifies **`Δ = 40,320` at `13!`** across all 6 families (and test `Δ = 120,960` or `362,880 = 9!` at `12!` / `13!`!).

---

## Topic B3-T2 — `H5` Multi-Scale Stitched Prefix (`2.5 × 10^8` or `5 × 10^8`) & Legendre `S = 10^7` Wide-Band / `GRH14` Block

### Context
Batch 2 `B2-T2` stitched all 7 carriers cleanly through $10^8$ (`464` clips, `463` seams, `0` FI false candidates after endpoint guards) and verified `200` whole Legendre shells at $S = 10^6$ (`M4` floor `71,540` vs. exact `71,947`, `99.4%`).

### Tasks for Codex (`B3-T2`)
1. **Stitched `H5` Prefix Extension through $2.5 \times 10^8$ (or $5 \times 10^8$ if runtime `< 120s` and RSS `< 1.5 GB`):**
   - Reuse `H5`'s exact ordered-clip endpoint/seam invariant across all 7 carriers (`Odd`, `R± mod 6`, `R1/R5/R7/R11 mod 12`).
   - Record exact crossing gaps, interior max, exact max + first-occurrence pair, and verify `FI_remaining_after_guarding_both_endpoints == 0` on every carrier.
   - Include at least **one explicitly empty-clip stress fixture** (e.g. a narrow slice inside a known wide prime gap on `R7 mod 12`) to verify `H5`'s empty-clip endpoint carry-forward rule!
2. **Legendre Wide-Band Block at $S = 10^7$ (`[10^{14} - \dots, 10^{14} + \dots]`):**
   - Run a prospective `H1` wide-band block centered at $S = 10^7$ (`~50–100` whole shells, budget-safe segmented pass), verifying:
     - Exact `LS2` and `M4` floors vs. exact whole-shell prime count minimum,
     - Exact `GRH14` jump factorization $L_B = P_B L_{\lfloor\sqrt{B}\rfloor} O_B$ with explicit odd prime-power list $p^{2k+1}$ inside every shell,
     - Exact dense-edge ($pq \le W$) prospective prime floor fraction at $c \approx 46{,}416$ ($B \approx 10^{14}$).

---

## Topic B3-T3 — Harmonic-Depth `K(d) = b` Selector, Half-Factorial K-orial & Deterministic Stencil Scaling

### Context
Batch 2 `B2-T3` proved the lossless all-scale criterion $K(\operatorname{den}((a+b)/(ab))) = b \iff b$ is prime (verified on `24,051,072` tuples) and covered `53/53` PrimePages maximal-gap records through $2.61 \times 10^{12}$ using the deterministic Mod-210 backward stencil (`k = 1` per residue class within `2g`).

### Tasks for Codex (`B3-T3`)
1. **Half-Factorial K-orial & Primorial/Squarorial Discriminator Audit on Mirrors `(a, b)`:**
   - Extend the `B2-T3` depth audit to compare **all 5 canonical schedules** (`Factorial N!`, `Primorial p_m#`, `Squarorial (p_m#)^2`, `Cuborial (p_m#)^3`, and `Half-Factorial K-orial N!/3!`) on mirror denominators $d = \operatorname{den}((a+b)/(ab))$.
   - Test the exact species separation theorem:
     - `Primorial` terminates iff $b$ is squarefree (with exact $e = 1, a \mid 1 + u$ exception cataloged),
     - `Squarorial` terminates iff $\max_q v_q(b) \le 2$ (`P-k` + `SQ-j`, blocking `C-A` / `p^3`!),
     - `Cuborial` terminates iff $\max_q v_q(b) \le 3$ (blocking `p^4`!).
   - Verify whether any `B2-T3` `30,030`-tile witness fails to be separated by `(K(d) = b) ∧ PrimorialTerminates(d)`.
2. **Deterministic Mod-210 Stencil Stress-Test & Minimal-Span Law:**
   - Extend the deterministic Mod-210 backward stencil (`k = 1` and `k = 2` per residue class within `α·g` for `α ∈ {1.0, 1.5, 2.0}`) to **every even-width record in the PrimePages catalogue up to the largest available in-table gap (through $g \approx 1550$)** using strictly deterministic backward prime lookup + prospective divisor screening.
   - Report the exact minimum `α` where coverage hits `100%`, max donor count, max span, and compare the stencil's OMC 6-cardinality ledger against the `Rcap_P2` lower bound on the stencil bank!
3. **Updated Lean Hardening Recommendation:**
   - Rank the next Lean 4.36 modules by verified scaling strength (`H5`, `H4b`, `#151b` Harmonic-Depth Primality Law, `H6` Compulsory Bitmap-Shear $R$-Cap & Covariance Identity) and specify the exact hypotheses needed for zero-sorry formalization.
