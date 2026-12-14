# 2D Imaginary LPF / GPF Ownership Rules (`IdeasConvoContinued.pdf` Adaptation)

**Status:** Verified Step-1 Research & Codification Package (`all_checks_ok: true`, isolated from active `/teamwork` work).  
**Verification Suite:** [verify_imaginary_lpf_gpf_rules.py](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryLPF_GPF_OwnershipRules/verify_imaginary_lpf_gpf_rules.py)  
**Verified Receipt:** [lpf_gpf_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryLPF_GPF_OwnershipRules/lpf_gpf_receipt.json)

**Canonical Stage-6 & Run-1 Connectors Adapted:**
- `#065` [LPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/LPFownershipRules.lean)
- `#066` [PseudoLPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PseudoLPFownershipRules.lean)
- `#067` [GPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/GPFownershipRules.lean)
- `#068` [PseudoGPFownershipRules.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PseudoGPFownershipRules.lean)
- `#155` [PrimorialLittleOmegaAndLPFGPFHistoryBounds.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/LimitsAndBounds/PrimorialLittleOmegaAndLPFGPFHistoryBounds.lean)
- Run 1 Pure-Discrete Cores: [ImaginaryModularSignatureAndSpeciesBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/ImaginaryModularSignatureAndSpeciesBridge.lean), [GaussianSpeciesRSCAndHNFBridge.lean](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/RiemannHypothesis/Research/GaussianSpeciesRSCAndHNFBridge.lean)

---

## 1. Rule-by-Rule Crosswalk (`1D` Stage 6 $\to$ `2D` Imaginary Space)

Total canonical primary ordering on $\mathbb{Z}[i]$ ($Q_1 = \{a > 0, b \ge 0\}$) and $\mathbb{Z}[\omega]$ ($S_6 = \{a > b \ge 0\}$):
$$\pi_1 \prec \pi_2 \;\Longleftrightarrow\; \bigl(N(\pi_1),\; \mathrm{re}(\pi_1),\; \mathrm{im}(\pi_1)\bigr) <_{\mathrm{lex}} \bigl(N(\pi_2),\; \mathrm{re}(\pi_2),\; \mathrm{im}(\pi_2)\bigr).$$
Nonzero associates outside $Q_1$/$S_6$ retain their exact unit factor inside the 2-bit cube-phase register `(b_arc, b_imag)` in $\mathbb{Z}[i]$ (or 6-unit register in $\mathbb{Z}[\omega]$) instead of collapsing under `natAbs`.

### 1.1 LPF First-Ownership Rules (`IG-LPF-1`..`IG-LPF-5`, from `#065`)
- **`IG-LPF-1` (Factorization & Restoration):** Every primary $\alpha$ with $N(\alpha) \ge 2$ satisfies $\pi_{\mathrm{lpf}} = \mathrm{gaussLPF}(\alpha)$, $\alpha = u_{\mathrm{cof}} \cdot \pi_{\mathrm{lpf}} \cdot \mathrm{primary}(\alpha / \pi_{\mathrm{lpf}})$, with exact unit $u_{\mathrm{cof}} \in \mu_4$ restored via the 2-bit cube-phase `(b_arc, b_imag)`.
- **`IG-LPF-2` (2D Square Cutoff, Zero CubeShell):** For every composite primary $\alpha$ ($\Omega_G(\alpha) \ge 2$), $N(\mathrm{gaussLPF}(\alpha))^2 \le N(\alpha)$ and $\mathrm{gaussLPF}(\alpha) \preceq \mathrm{gaussLPF}(\mathrm{primary}(\alpha / \mathrm{gaussLPF}(\alpha)))$.
- **`IG-LPF-3` (Iterated Peel Termination & Power Floor):** Iterating $\alpha \mapsto \mathrm{primary}(\alpha / \mathrm{gaussLPF}(\alpha))$ terminates at $1$ in exact $\Omega_G(\alpha)$ steps and obeys $N(\mathrm{gaussLPF}(\alpha))^{\Omega_G(\alpha)} \le N(\alpha)$.
- **`IG-LPF-4` (Signature Reversal Dual):** Ordering distinct primary factors by $\prec$ gives `gaussGPFSignature α = (gaussLPFSignature α).reverse`, with primary product equality $\mathrm{primary}(\prod \pi^e) = \alpha$.
- **`IG-LPF-5` (2D Anchored Voronoi First-Owner Sieve):** Inside centered Voronoi waves around anchor $A \in \mathbb{Z}[i]$, all coprime composites partition disjointly across their unique `gaussLPF` owners $\pi \perp A$ (`652 / 652` composites at $A = 6$, zero double counting).

### 1.2 GPF Quotient-Zone, Birth-Norm & Above-$\sqrt{U}$ Rules (`IG-GPF-1`..`IG-GPF-5`, from `#067`)
- **`IG-GPF-1` (Cofactor vs. Shell Precursor Disambiguation — `IdeasConvoContinued` pp. 7, 11, 12):** Separate one-step `gaussGPFCofactor α := primary(α / gpf)` from full-shell precursor `gaussGPFShellPrecursor α := primary(α / gpf^{v_{gpf}(α)})`, obeying `gpf(shellPrecursor) ≺ gpf(α)` whenever `shellPrecursor ≠ 1`.
- **`IG-GPF-2` (Four GPF Attachment Modes):** `UnitNeutral`, `PrimeSource` ($v = 1$, cofactor $1$), `LinearPAttach` ($v_{\mathrm{gpf}} = 1$, composite), and `SelfPowerLift` ($v_{\mathrm{gpf}} \ge 2$) lift verbatim.
- **`IG-GPF-3` (Above-$\sqrt{U}$ Eight-Species Extinction):** For every primary $\alpha$ with $N(\alpha) \le U$ and $N(\mathrm{gaussGPF}(\alpha)) > \lfloor\sqrt{U}\rfloor$, **all 8** composite `k = 0` species (`SQ_A, SQ_B, SQ_SQ, C_A, SQ_A_C_A, SQ_B_C_A, C_C, SQ_C`) vanish identically; every survivor belongs to `{P_A, P_B, P_SQ, P_C, P_SQ_C}` (`0` failures across `U = 5,000` in `ℤ[i]` and `U = 3,000` in `ℤ[ω]`).
- **`IG-GPF-4` (2D Species Birth Norms & Max GPF Norm Bounds):** Replacing 1D $(2, 3, 5)$ with 2D norm tuple $(N(q_0), N(q_1), N(q_2)) = (2, 5, 5)$ in $\mathbb{Z}[i]$ and $(3, 4, 7)$ in $\mathbb{Z}[\omega]$ satisfies $N(q_0) \le N(q_1)$, so all 14 `speciesMinBirth` and `speciesGPFMaxBound` inequalities hold verbatim (`0` failures across all `3,926` Gaussian and `1,815` Eisenstein elements).
- **`IG-GPF-5` (Stage Semiprime Creation Count):** Ordering primary primes as $\pi_0 \prec \pi_1 \prec \dots$, the exact number of primary semiprimes (`P_B ⊔ SQ_A`, $\Omega_G = 2$) with $\mathrm{gpf} = \pi_n$ is `n + 1` (`n` `P_B` + `1` `SQ_A`, verified across `n = 0..39`).

### 1.3 Pseudo-LPF / Pseudo-GPF, Joint Shells, History & `ESR4` Rules (`IG-PSEUDO-1`..`IG-PSEUDO-5`, from `#066`, `#068`, `#155`)
- **`IG-PSEUDO-1` (`PS_SQ` Even-Depth Lock):** For every composite primary $\alpha$ with coarse `pseudoSpecies α = .PS_SQ`, $2 \le v_{\mathrm{lpf}}(\alpha)$ and $v_{\mathrm{lpf}}(\alpha) \equiv 0 \pmod 2$.
- **`IG-PSEUDO-2` (Disjoint Joint `(π_r, π_g)` Owner Shells — `CR-OWN-002`):** Joint shells $J_{\pi_r, \pi_g}(U) := \{2 \le N(\alpha) \le U \mid \mathrm{lpf}(\alpha) = \pi_r \land \mathrm{gpf}(\alpha) = \pi_g\}$ partition all `3,925` non-unit primary Gaussian elements up to norm `5,000` (and `1,814` Eisenstein elements up to norm `3,000`).
- **`IG-PSEUDO-3` (Exact History Surplus Characterization — `CR-COM-003` & `#068`):** Defining `historyMultiplicity α := ∏_{π ∣ α} partExec(sqExp(v_π(α)))` and `historySurplus α := historyMultiplicity α - 1`:
  $$\mathrm{historySurplus}(\alpha) = 0 \;\Longleftrightarrow\; \forall \pi \mid \alpha,\; v_\pi(\alpha) \in \{1, 2, 3, 5\} \quad(\text{i.e., } \mathrm{sqExp}(v_\pi(\alpha)) \le 1).$$
  *(Important empirical precision catch: `#155`'s header comment summarized `historySurplus = 0` loosely as 4th-power-free, whereas `#068` L207 proves `e = 5` (`SQ_A * C_A`, `sqExp 5 = 1`) also has `localHistoryCount 5 = 1`, yielding `64` valid `e = 5` cases in `ℤ[i]` up to norm `5,000` and `5` in `ℤ[ω]` up to norm `3,000`!)* When `historySurplus α > 0`, every prime $\pi_p$ with $v_{\pi_p}(\alpha) \in \{4\} \cup [6, \infty)$ satisfies $N(\alpha) \ge \mathrm{altHistoryMinOnset}(\pi_r, \pi_g, \pi_p)$ (`0` failures).
- **`IG-PSEUDO-4` (Constructive 2D Primorial `smallOmega` Bounds — `#155`):** Let $P_G(k) = \prod_{j < k} N(\pi_j)$ (`1, 2, 10, 50, 450, 5850, ...` in $\mathbb{Z}[i]$; `1, 3, 12, 84, 588, 7644, ...` in $\mathbb{Z}[\omega]$). Whenever $N(\alpha) < P_G(k)$, strictly $\omega_G(\alpha) < k$.
- **`IG-PSEUDO-5` (2D Symmetric Pair `ESR4` Incidence = Covered + Excess):** Around any 2D midpoint $M \in \mathbb{Z}[i]$ over radius box $R$, partitioning valid pairs $(M - R, M + R)$ by `JointCofactorRegime` (`PP/PC/CP/CC`) gives exact support incidence identity:
  $$\sum_{\pi \in J} \#\{R : \pi \in \mathrm{pairProperSupport}_G(M, R, J)\} \;=\; |\mathrm{Covered}| + \sum_{R \in \mathrm{Covered}} \bigl(|\mathrm{pairProperSupport}_G(M, R, J)| - 1\bigr),$$
  with $\min_{\prec_G}(\mathrm{pairProperSupport}_G) = \mathrm{pairProperOwner}_G$.

---

## 2. Exact 14-Species Birth-Norm Comparison (`ℕ` vs. `ℤ[i]` vs. `ℤ[ω]`)

All theoretical and observed first-birth norms below match [lpf_gpf_receipt.json](file:///home/nothideokuze/NewMagik/ExactFlickerTheorem/research/ImaginaryLPF_GPF_OwnershipRules/lpf_gpf_receipt.json) with **zero failures**:

| Species | 1D `ℕ` `(2,3,5)` | 2D `ℤ[i]` `(2,5,5)` Theory | 2D `ℤ[i]` Observed (`≤ 5,000`) | Count (`ℤ[i] ≤ 5,000`) | 2D `ℤ[ω]` `(3,4,7)` Theory | 2D `ℤ[ω]` Observed (`≤ 3,000`) |
|---|---:|---:|---:|---:|---:|---:|
| `UNIT` | `1` | `1` | `1` | `1` | `1` | `1` |
| `P_A` | `2` | `2` | `2` | `669` | `3` | `3` |
| `P_B` | `6` | `10` | `10` | `1,929` | `12` | `12` |
| `SQ_A` | `4` | `4` | `4` | `19` | `9` | `9` |
| `SQ_B` | `16` | `16` | `16` | `7` | `81` | `81` |
| `SQ_SQ` | `36` | `100` | `100` | `28` | `144` | `144` |
| `C_A` | `8` | `8` | `8` | `8` | `27` | `27` |
| `SQ_A_C_A` | `32` | `32` | `32` | `3` | `243` | `243` |
| `SQ_B_C_A` | `128` | `128` | `128` | `3` | `2,187` | `2,187` |
| `C_C` | `216` | `1,000` | `1,000` | `4` | `1,728` | `1,728` |
| `P_SQ` | `12` | `20` | `20` | `885` | `36` | `36` |
| `P_C` | `24` | `40` | `40` | `328` | `108` | `108` |
| `SQ_C` | `72` | `200` | `200` | `22` | `432` | `432` |
| `P_SQ_C` | `1,800` | `1,000` | `1,000` | `20` | `3,024` | *(> 3,000 cap)* |

Notice why `C_C` and `P_SQ_C` BOTH tie at norm `1,000` in `ℤ[i]`: `(1+i)^3 * (1+2i)^3` (`C_C`) and `(1+i)^3 * (1+2i)^2 * (2+i)` (`P_SQ_C`) both have norm `8 * 125 = 1,000` because `5` splits into two distinct conjugate primes of norm `5`!

---

## 3. Formal Guardrails (`IG-LPF-GUARD-*`)

- **`IG-LPF-GUARD-1` (Conjugate Norm-Tie Trap):**
  Ordering by norm alone fails because distinct conjugate primes share identical norms (`5 = N(1+2i) = N(2+i)` in `ℤ[i]`, `7 = N(3+ω) = N(3+2ω)` in `ℤ[ω]`):
  - At `α = 5` (`ℤ[i]`, norm `25`), `lpf = (1, 2) ≺_G (2, 1) = gpf` (`N(lpf) = N(gpf) = 5`, `ω_G = 2`);
  - At `α = 5 + 10i` (`N = 125`), `lpf = (1, 2)` and `gpf = (2, 1)` (`N = 5`, `ω_G = 2`, `(1+2i)^2(2+i)`);
  - At `α = 7` (`ℤ[ω]`, norm `49`), `lpf = (3, 1) ≺_E (3, 2) = gpf` (`N = 7`, `ω_E = 2`).
  **Rule:** Always compare primes using full lexicographic key `(norm, re, im)` (never `norm` alone), including inside `altHistoryMinOnset` (`#068`)!
- **`IG-LPF-GUARD-2` (`h_D > 1` Certified HNF Ideal Lift):**
  Element-level LPF/GPF holds only for class number `h_D = 1` (Euclidean `ℤ[i]`, `ℤ[ω]`, etc.). At `D = 23` (`h_{23} = 3`), ideal placement requires formal `is_valid_ideal_hnf(23, a, b, c)`: triple `(3, 1, 1)` fails (`3 ∤ 1² + 1 + 6 = 8`), whereas valid `(2, 0, 1) · (2, 1, 1) = (2, 0, 2)` and `(3, 0, 1) · (3, 2, 1) = (3, 0, 3)` multiply to exact principal ideal `(6, 0, 6)` with `idealLPF = (2, 0, 1) ≺ idealGPF = (3, 2, 1)`, `ω_ideal = Ω_ideal = 4`, `species = P_B`, and `historySurplus = 0`.

---

## 4. Post-Teamwork Pure-Discrete Lean 4.36 Integration Blueprint (`LAW-4` / `LAW-5` Clean)

After the active `/teamwork` integration completes, implement all adapted Stage-6 rules in one self-contained pure-discrete (`0` `ℝ`/`ℂ` imports, `< 650` lines) module:

- **Target File:** `ExactFlickerTheorem/RiemannHypothesis/Research/ImaginaryLPFGPFOwnershipRulesBridge.lean`
- **Public Imports:**
  - `LimitsAndBounds.LPFownershipRules` (`#065`)
  - `LimitsAndBounds.PseudoLPFownershipRules` (`#066`)
  - `LimitsAndBounds.GPFownershipRules` (`#067`)
  - `LimitsAndBounds.PseudoGPFownershipRules` (`#068`)
  - `LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds` (`#155`)
  - `RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge` *(from Run 2)*
- **Core Declarations to Prove (Zero Forbidden Tokens, `-D warningAsError=true`):**
  1. `gaussLexLE` / `gaussLexLT` (`(gaussNormSq π, π.re, π.im)` total linear order on primary $Q_1$), `gaussLPF`, `gaussLPFCofactor`, `gaussLPF_mul_cofactor_with_cubePhase` (`IG-LPF-1`), `gaussLPF_square_cutoff` (`IG-LPF-2`), `iterGaussLPF_terminates_in_bigOmega` (`IG-LPF-3`), `gaussGPF_eq_reverse_gaussLPF_sig` (`IG-LPF-4`), and `gaussLPF_lt_gaussGPF_iff_smallOmega_ge_two` (`IG-LPF-GUARD-1`).
  2. `gaussGPFShellPrecursor`, `gaussAboveSqrt_k0_species_extinction` (`IG-GPF-3`), `gaussSpeciesMinBirth_sound` & `gaussSpeciesGPFMaxBound_sound` anchored on `(2, 5, 5)` (`IG-GPF-4`), and `gaussStageSemiprime_count_eq` (`IG-GPF-5`).
  3. `gauss_ps_sq_even_depth_lock` (`IG-PSEUDO-1`), `gaussJointOwnerShell_partition` (`IG-PSEUDO-2`), `gaussHistorySurplus_zero_iff_sqExp_le_one` & `gaussAltHistoryMinOnset_sound` (`IG-PSEUDO-3`, exact `#068` `e ∈ {1,2,3,5}` law!), `gaussPrimorial_smallOmega_bound` (`IG-PSEUDO-4`), and `gaussESR4_incidence_eq_covered_add_excess` (`IG-PSEUDO-5`).
  4. Certified `D = 23` `ValidIdealHNF` LPF/GPF placement witness for `(2,0,1) · (2,1,1) · (3,0,1) · (3,2,1) = (6,0,6)` (`IG-LPF-GUARD-2`).
- **Serial Post-Teamwork Verification Commands:**
  1. `lake -d /home/nothideokuze/NewMagik/ExactFlickerTheorem env lean -D warningAsError=true ExactFlickerTheorem/RiemannHypothesis/Research/ImaginaryLPFGPFOwnershipRulesBridge.lean`
  2. One-shot `#print axioms` check via `lake env lean --stdin` confirming `⊆ {propext, Classical.choice, Quot.sound}`
  3. `python3 -B ExactFlickerTheorem/Tracking/Build_Audits/audit_eft_skeleton_and_hygiene.py --strict-mathlib --audit-research` confirming `passed=True` and `0` `LAW-4`/`LAW-5` regressions.
