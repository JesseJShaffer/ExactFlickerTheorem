# Batch 030 — Universal Arithmetic Theorems, Methods, Identities and Certified Outcomes

**Source date:** 2026-10-12. **Manifest:** 10 source files, 179,655 bytes. **Project:** 5UP-MUR-Space.

## Mathematical record convention

**Universal exact arithmetic** means the result holds for every integer or parameter satisfying the explicitly stated domain. **Universal exact conditional theorem** identifies a universally valid implication under stated hypotheses. **Exact set definition** identifies a formally specified carrier or membership predicate. **Certified finite arithmetic** identifies a verified value or an exhaustive bounded computation; source-reported and independently executed validations retain their respective provenance.

Every record includes its theorem/result, complete domain, arithmetic method or proof, conclusion/outcome, and original source pointers. Numerical set counts specify the counted carrier and counting convention.

**Reciprocal/square-root factor reconstruction:** testing all prime stages through $\lfloor\sqrt n\rfloor$, extracting their exact exponents and retaining the final prime cofactor recovers the entire prime factorization. The reciprocal map $d\leftrightarrow n/d$ then recovers all positive divisors. On each physical target $E$, stages through $\lfloor\sqrt E\rfloor$ reconstruct complete endpoint factorization; the stage-restricted incidence cardinality and the full reconstructed prime-incidence cardinality are recorded as separate exact populations.

## Source register and original-file integrity

| ID | Source | Bytes | Original SHA-256 |
|---|---|---:|---|
| S01 | [5UP_TrackA_Geometric_Empirical_Research_Handoff_2026-10-12.md](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view) | 21,683 | `894f3d1cf80f55c10c34543bac2fcc3cf6fd19606460b155460889fa32b9119e` |
| S02 | [5UP_TrackA_Geometric_DualOutcome_Lean_Path_2026-10-12.md](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view) | 27,904 | `e84cac02b00e8cd31596f0a85434a740e19c47990eba60bc74cfa81e473e27ad` |
| S03 | [5UP_TrackA_Gate8_Local_Handoff_2026-10-12.md](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view) | 7,443 | `a0266362386f707b05e976dce73ae974b7bb5e00d8bc996ce40e06dc30e6f8c4` |
| S04 | [5UP_TrackA_Constructive_Species_Projection_Continuance_Handoff_2026-10-12.md](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view) | 17,607 | `e19e4f8606d030aafa937348d2b21149305f15735d24872f28bec7aa53c9b1d6` |
| S05 | [5UP_TrackA_ET3_Species_Frontiers_and_ET4_Continuance_Checkpoint_2026-10-12.md](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view) | 11,798 | `231f37acb435c613c062025437713683a74a6d22c809143f207c32c85963bd9a` |
| S06 | [5UP_Twin_Prime_Strategy_v2_PartA_R0_Mod4_Alignment_Addendum_2026-10-12.md](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view) | 20,921 | `a544184dde339d18a461f29691daae8f4d16b2047255e637ed5a4e0ce88197b3` |
| S07 | [5UP_TrackA_Extended_Testing_Plan_Mod4_Integrated_Update_2026-10-12.md](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view) | 12,172 | `02737f4835c74b06099bf82a8e835231dcaa504d7d8280a66ce4a4080db7abbc` |
| S08 | [5UP_TrackA_Mod4_Dual_Census_Extended_Research_Plan_2026-10-12.md](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view) | 20,029 | `0e77edccf7babb0ffac9a557fdcd9c850500ffdead33f76b1a8449873b864b0f` |
| S09 | [5UP_TrackA_Geometric_Set_Research_Checkpoint_2026-10-12.json](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view) | 18,228 | `d5ac576e42370469a2c4991dc061af50b76947e76eff43cbf4c1c1628a287909` |
| S10 | [5UP_TrackA_Geometric_Set_Research_Checkpoint_2026-10-12.md](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view) | 21,870 | `758c139eb263a04edd146d5dd3eec8adf905dc5e2d6f38089099fa2efbda4d58` |

**Registered allocation:** 10 original sources; 179,655 bytes.

## Numbered arithmetic and evidence records

### A. Universal divisor reflection and complete square-root factorization

#### PR-030-001 — Reciprocal divisor-pair involution

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $d\mid n\iff n/d\mid n$ and $d(n/d)=n$.

**Domain and hypotheses.** Every integer $n\ge2$ and positive divisor $d$ of $n$.

**Method / proof.** Divide $n$ by $d$; applying the transformation twice returns $d$.

**Conclusion / outcome.** Every divisor has a unique complementary divisor, with a single fixed point when $n$ is a square.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-002 — Square-root divisor partition

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $D(n)=D_{\le\sqrt n}(n)\cup\{n/d:d\in D_{\le\sqrt n}(n)\}$.

**Domain and hypotheses.** Every $n\ge2$, $D(n)=\{d\ge1:d\mid n\}$.

**Method / proof.** For each divisor pair, at least one member is at most $\sqrt n$; reflect that member across the product $n$.

**Conclusion / outcome.** The complete positive-divisor set is reconstructed from the lower half and its complementary partners.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-003 — Square fixed-point criterion

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $d=n/d\iff d^2=n$ for a positive divisor $d$.

**Domain and hypotheses.** Every $n\ge2$.

**Method / proof.** Multiply the equality by $d$ and apply positive square-root uniqueness.

**Conclusion / outcome.** A square has one central self-paired divisor; a nonsquare has zero central self-paired divisors.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view).

#### PR-030-004 — Exact divisor-count reflection

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\tau(n)=2|D_{<\sqrt n}(n)|+\mathbf1_{n\text{ square}}$.

**Domain and hypotheses.** Every integer $n\ge2$.

**Method / proof.** Pair all strict lower divisors with strict upper divisors; count the central square-root member separately.

**Conclusion / outcome.** An exact arithmetic divisor-count formula applies at every magnitude.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-005 — Small-prime composite detection

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $n\text{ composite}\implies \operatorname{LPF}(n)\le\lfloor\sqrt n\rfloor$.

**Domain and hypotheses.** Every composite integer $n\ge4$.

**Method / proof.** Write $n=ab$ with $1<a\le b$; the smaller factor has a prime divisor at most $a\le\sqrt n$.

**Conclusion / outcome.** Every composite has a prime stage at or below its square-root horizon.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-006 — Complete prime factorization from square-root stages

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $n=\bigl(\prod_{p\le\sqrt n}p^{v_p(n)}\bigr)r$, where $r=1$ or $r$ is prime.

**Domain and hypotheses.** Every integer $n\ge2$, with all indicated prime powers extracted successively.

**Method / proof.** Divide out each prime $p\le\lfloor\sqrt n\rfloor$ until it ceases to divide; any composite residual has a prime divisor in the already exhausted range.

**Conclusion / outcome.** The extracted prime powers and the final residual yield the entire unique prime factorization for every $n$.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-007 — Full endpoint factorization using target horizon

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $x=\bigl(\prod_{p\le\sqrt E}p^{v_p(x)}\bigr)r_x$ with terminal $r_x\in\{1\}\cup\mathbb P$.

**Domain and hypotheses.** Every integer $E\ge4$ and $2\le x\le E$; full successive prime-power extraction.

**Method / proof.** All prime divisors required to certify composite residuals lie within $\sqrt x\le\sqrt E$.

**Conclusion / outcome.** One target-level prime inventory through $\lfloor\sqrt E\rfloor$ reconstructs every endpoint factorization.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-008 — Terminal cofactor upper-stage uniqueness

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $n\le E$ contains at most one prime factor, counted with multiplicity, greater than $\sqrt E$.

**Domain and hypotheses.** Every $E\ge2$ and $2\le n\le E$.

**Method / proof.** Two such prime factors would have product greater than $E$.

**Conclusion / outcome.** The residual upper-stage prime is uniquely recoverable when present.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view).

#### PR-030-009 — All-divisor reconstruction from full prime powers

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $D(n)=\{\prod_{p\mid n}p^{b_p}:0\le b_p\le v_p(n)\}$; $\tau(n)=\prod_{p\mid n}(v_p(n)+1)$.

**Domain and hypotheses.** Every $n\ge2$.

**Method / proof.** Apply unique prime factorization; choose the exponent of each divisor independently.

**Conclusion / outcome.** Every positive divisor and the divisor cardinality follow from the square-root stage factorization.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-010 — Canonical endpoint cofactor from a zero fiber

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $p\mid x\iff x=pQ$ for integral $Q=x/p$; $p<x\iff Q\ge2$.

**Domain and hypotheses.** Every $x>1$ and prime $p$ dividing $x$.

**Method / proof.** Euclidean division has zero residual exactly at divisibility, and comparison by $p$ translates into a quotient bound.

**Conclusion / outcome.** Each proper prime incidence has an exact complementary quotient coordinate.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-011 — Distinct small-prime incidence measure

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $I_{\le H}(x)=\#\{p:p\le H,\ p\in\mathbb P,\ p\mid x,\ p<x\}$.

**Domain and hypotheses.** Every $x>1$, $H\ge2$.

**Method / proof.** Count the specified prime factors in the lower-stage support inventory.

**Conclusion / outcome.** The stage-restricted incidence is an exact finite support population.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-012 — Full proper-prime incidence measure

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $I_{\rm all}(x)=\#\{p:p\in\mathbb P,\ p\mid x,\ p<x\}=I_{\le H}(x)+I_{>H}(x)$.

**Domain and hypotheses.** Every $x>1$ and integer cutoff $H\ge2$.

**Method / proof.** Partition the reconstructed complete prime-factor support by its location relative to $H$.

**Conclusion / outcome.** Stage-restricted and complete incidence counts have an exact additive relationship.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-013 — Physical example of terminal large prime cofactor

**Evidence class.** Certified finite arithmetic.

**Theorem / identity / result.** $55=5\cdot11$, $\lfloor\sqrt{70}\rfloor=8$, and $11=55/5$.

**Domain and hypotheses.** At $E=70$, physical pair $(L,U)=(15,55)$ and midpoint $M=35$, radius $R=20$.

**Method / proof.** The lower prime stage 5 reveals the terminal prime cofactor 11; both are proper prime divisors of 55.

**Conclusion / outcome.** Complete reconstruction yields the prime-factor support $\{5,11\}$ while the cutoff-eight incidence registers the prime 5.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-014 — Higher prime support reconstructed from quotient

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\operatorname{Supp}(n)=\{p\le\sqrt E:p\mid n\}\cup\bigl(\{r\}\text{ if terminal }r>1\bigr)$.

**Domain and hypotheses.** For $2\le n\le E$, after successively removing every lower-stage prime power.

**Method / proof.** Apply the terminal cofactor primality theorem and deduplicate the recovered prime support.

**Conclusion / outcome.** Complete prime support is computable from the bounded inventory and quotient operations.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

### B. Exact MUR carrier, product inversion and complete-cover sets

#### PR-030-015 — Physical radius domain

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\mathcal R_M=\{R\in\mathbb N:0\le R\le M-3,\ R\not\equiv M\pmod2\}$.

**Domain and hypotheses.** Every integer $M\ge3$, even target $E=2M$.

**Method / proof.** Select nonnegative radii yielding ordered odd endpoints at least three.

**Conclusion / outcome.** The full oriented physical carrier has a canonical definition.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-016 — Closed physical cardinality

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $|\mathcal R_M|=\lfloor(M-1)/2\rfloor$.

**Domain and hypotheses.** Every integer $M\ge3$.

**Method / proof.** Count the prescribed parity class in $[0,M-3]$.

**Conclusion / outcome.** Exact number of physical radii at every target.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-017 — Exact parity rank coordinate

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $R=b+2j$, $b=1$ for even $M$ and $b=0$ for odd $M$, $0\le j<|\mathcal R_M|$.

**Domain and hypotheses.** Every $M\ge3$.

**Method / proof.** Successive admissible radii have spacing two.

**Conclusion / outcome.** The rank map bijects a consecutive integer interval with the physical set.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-018 — Fixed-sum endpoint reconstruction

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $L=M-R$, $U=M+R$, and $L+U=2M=E$.

**Domain and hypotheses.** Every $M\ge3$ and $R\in\mathcal R_M$.

**Method / proof.** Add the endpoint definitions.

**Conclusion / outcome.** Every radius determines a unique constant-sum ordered endpoint pair.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-019 — Physical endpoint inequalities

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $3\le L\le M\le U\le E-3$; both endpoints are odd.

**Domain and hypotheses.** Every physical radius.

**Method / proof.** Apply $0\le R\le M-3$ and the opposite-parity constraint.

**Conclusion / outcome.** The entire carrier is physically placed and oriented.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-020 — Product-radius parabola

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $C_M(R)=LU=M^2-R^2$ and $C_M(R)+R^2=M^2$.

**Domain and hypotheses.** Every integer $M,R$, with physical placement for $R\in\mathcal R_M$.

**Method / proof.** Expand the difference of squares.

**Conclusion / outcome.** Exact geometric product balance for every midpoint.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-021 — Exact product envelope

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $6M-9\le C_M(R)\le M^2$.

**Domain and hypotheses.** Every physical radius at $M\ge3$.

**Method / proof.** Bound $0\le R\le M-3$ and substitute in $M^2-R^2$.

**Conclusion / outcome.** The extremis position attains the minimum; an eligible diagonal attains the upper envelope.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-022 — Product injectivity

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $C_M(R)=C_M(S)\iff R=S$.

**Domain and hypotheses.** All nonnegative radii $R,S$ in a fixed physical carrier.

**Method / proof.** Equality of squared distances implies equality of nonnegative radii.

**Conclusion / outcome.** Products uniquely identify physical radii at each fixed target.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-023 — Integer inverse placement

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $R=\sqrt{M^2-C}$ with $M^2-C$ a nonnegative square and the recovered $R\in\mathcal R_M$.

**Domain and hypotheses.** Every $M\ge3$, proposed integer product $C$.

**Method / proof.** Solve the exact product equation and apply parity and endpoint range guards.

**Conclusion / outcome.** The square, parity and physical-range conditions characterize the placed product image.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-024 — Secant product identity

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $C_M(S)-C_M(R)=-(R+S)(S-R)$.

**Domain and hypotheses.** Every integer $M,R,S$.

**Method / proof.** Factor the difference of squares.

**Conclusion / outcome.** Exact secant law for the complementary product parabola.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-025 — Discrete first difference

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $C_M(R+h)-C_M(R)=-2Rh-h^2$.

**Domain and hypotheses.** Every integer $M,R,h$.

**Method / proof.** Expand the shifted quadratic polynomial.

**Conclusion / outcome.** Explicit local product displacement at arbitrary integer step.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view).

#### PR-030-026 — Constant discrete second difference

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $C_M(R+2h)-2C_M(R+h)+C_M(R)=-2h^2$.

**Domain and hypotheses.** Every integer $M,R,h$.

**Method / proof.** Subtract two consecutive first differences.

**Conclusion / outcome.** For physical odd-endpoint radius steps $h=2$, the exact second difference is $-8$.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view).

#### PR-030-027 — Geometric pair perimeter

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $P_{\rm pair}=2(L+U)=2E$ and $P_{\rm pair}(E+2)-P_{\rm pair}(E)=4$.

**Domain and hypotheses.** Every positive complementary pair of sum $E$.

**Method / proof.** Apply the ordinary rectangle perimeter formula.

**Conclusion / outcome.** Each fixed-sum pair has the same perimeter; advancing the target by two advances perimeter by four.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view).

#### PR-030-028 — Unit-versus-pair rectangle invariant

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\operatorname{Area}_{\rm unit}(E)=E=\operatorname{SemiPerimeter}_{\rm pair}(L,U)$.

**Domain and hypotheses.** Every even $E\ge4$, unit rectangle sides $(2,E/2)$, complementary pair $L+U=E$.

**Method / proof.** Compute unit area and half the paired rectangle perimeter.

**Conclusion / outcome.** A shared exact invariant connects the two distinct geometric rectangles.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view).

#### PR-030-029 — Diagonal parity and endpoint

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $R=0\in\mathcal R_M\iff M\equiv1\pmod2$; then $(L,U,C)=(M,M,M^2)$.

**Domain and hypotheses.** Every $M\ge3$.

**Method / proof.** Apply the carrier parity at $R=0$, then substitute.

**Conclusion / outcome.** An odd midpoint supports a unique physical diagonal square.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-030 — Goldbach witness radius set

**Evidence class.** Exact set definition.

**Theorem / identity / result.** $W_M=\{R\in\mathcal R_M:\operatorname{Prime}(L)\land\operatorname{Prime}(U)\}$.

**Domain and hypotheses.** Every $M\ge3$.

**Method / proof.** Use exact primality membership of both reconstructed endpoints.

**Conclusion / outcome.** Exact positive-set membership is defined for every target.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-031 — Blocked set and disjoint decomposition

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $B_M=\mathcal R_M\setminus W_M$, $\mathcal R_M=W_M\sqcup B_M$.

**Domain and hypotheses.** Every $M\ge3$.

**Method / proof.** Partition finite radius members by the witness predicate.

**Conclusion / outcome.** Exact physical cardinality balance $|\mathcal R_M|=|W_M|+|B_M|$.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-032 — Fixed-sum product witness equivalence

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\Omega(LU)=2\iff\operatorname{Prime}(L)\land\operatorname{Prime}(U)$.

**Domain and hypotheses.** All physical endpoints $L,U>1$.

**Method / proof.** Use $\Omega(LU)=\Omega(L)+\Omega(U)$ and positive multiplicative depths.

**Conclusion / outcome.** A Role A semiprime product at the fixed-sum physical placement characterizes a prime pair.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-033 — Placed witness-product injection

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $P_M=\{C_M(R):R\in W_M\}$ and $|P_M|=|W_M|$.

**Domain and hypotheses.** Every finite physical witness set at fixed $M$.

**Method / proof.** Restrict product injectivity to the witness subset.

**Conclusion / outcome.** Distinct Goldbach radii have distinct fixed-target products.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-034 — Complete-cover characterization

**Evidence class.** Universal exact conditional theorem.

**Theorem / identity / result.** $\operatorname{CoverAssignments}(M)\ne\varnothing\iff B_M=\mathcal R_M\iff W_M=\varnothing$.

**Domain and hypotheses.** Every $M\ge3$, with a cover assigning one certified proper prime/side to every physical radius.

**Method / proof.** Construct a certificate at each blocked radius; conversely an assigned proper divisor identifies a blocked radius.

**Conclusion / outcome.** Exact total-cover equivalence for every target, including arbitrary radius-set size.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-035 — Counter-midpoint membership definition

**Evidence class.** Exact set definition.

**Theorem / identity / result.** $\mathcal Z=\{M\ge3:W_M=\varnothing\}$.

**Domain and hypotheses.** Every integer midpoint $M\ge3$.

**Method / proof.** Use the exact witness-set predicate as membership condition.

**Conclusion / outcome.** The zero-witness midpoint set has a fixed mathematical definition over all eligible targets.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

### C. Proper ownership, capacity, redundancy and cube cutoffs

#### PR-030-036 — Lower and upper raw zero fibers

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $p\mid L\iff R\equiv M\pmod p$, and $p\mid U\iff R\equiv-M\pmod p$.

**Domain and hypotheses.** Every physical $(M,R)$ and prime $p$.

**Method / proof.** Substitute $L=M-R$, $U=M+R$ into the divisibility congruences.

**Conclusion / outcome.** Every raw MUR prime shadow has a unique explicit radius residue class.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-037 — Proper prime/quotient side condition

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $p\text{ proper at }x\iff\operatorname{Prime}(p)\land p\mid x\land x/p\ge2$.

**Domain and hypotheses.** Every $x\ge2$, prime $p$.

**Method / proof.** Use integer divisibility and compare the complementary quotient against one.

**Conclusion / outcome.** Proper ownership is detected from Wave zero residual and Shear quotient.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-038 — Blocked radius proper-owner criterion

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $R\in B_M\iff \exists(p,\mathrm{side})\ \operatorname{ProperHit}(M,R,p,\mathrm{side})$.

**Domain and hypotheses.** Every physical radius.

**Method / proof.** A composite endpoint has a proper least prime factor; every proper prime hit supplies a composite endpoint.

**Conclusion / outcome.** Exact membership equivalence between blocked pairs and nonempty owner-choice sets.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-039 — First-owner partition

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $B_M=\bigsqcup_p\mathcal O_{M,p}$ with $p$ the least prime properly dividing either endpoint.

**Domain and hypotheses.** Every $M\ge3$, all proper prime hits on each physical radius.

**Method / proof.** Assign each blocked radius its unique least proper prime and take fibers of that function.

**Conclusion / outcome.** Canonical owner fibers are disjoint and their sizes sum to $|B_M|$.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-040 — All proper divisor assignments

**Evidence class.** Exact set definition.

**Theorem / identity / result.** $\operatorname{CoverAssignments}(M)=\prod_{R\in\mathcal R_M}\operatorname{OwnerCertificate}(M,R)$.

**Domain and hypotheses.** Every fixed physical shell; owner certificate specifies side, prime, proper division and cofactor.

**Method / proof.** Form the dependent product of each radius’s proper owner choice set.

**Conclusion / outcome.** The mathematical cover object represents all complete certified row assignments.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-041 — Strict owner-witness cardinality

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $|B_M|+|W_M|=|\mathcal R_M|$.

**Domain and hypotheses.** Every $M\ge3$.

**Method / proof.** Count the disjoint witness/blocked partition.

**Conclusion / outcome.** A strict upper bound $|B_M|<|\mathcal R_M|$ supplies a witness.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-042 — Distinct proper-incidence multiplicity

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $m_M(R)=\#\{p\in\mathbb P:p<L,\ p\mid L\ \lor\ p<U,\ p\mid U\}$.

**Domain and hypotheses.** Every physical radius and declared prime-support horizon.

**Method / proof.** Deduplicate a prime shared by the two endpoint sides before counting.

**Conclusion / outcome.** Exact per-radius distinct-prime obstruction multiplicity.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-043 — Side-qualified and distinct-prime accounting

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $I_{\rm side}=I_{\rm distinct}+D_{\rm both}$, where $D_{\rm both}$ counts radius/prime labels hitting both sides properly.

**Domain and hypotheses.** Every finite physical shell and common prime horizon.

**Method / proof.** Count each prime/radius once and add the second side exactly when both sides carry proper hits.

**Conclusion / outcome.** The side-qualified and distinct-prime ledgers obey an exact conversion.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-044 — Incidence excess identity

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $I+G=N+X$, where $I=\sum_{R\in B_M}m_M(R)$, $G=|W_M|$, $N=|\mathcal R_M|$, $X=\sum_{R\in B_M}(m_M(R)-1)$.

**Domain and hypotheses.** Every complete physical carrier and prime horizon detecting all blocked rows.

**Method / proof.** Combine $I=|B_M|+X$ with $N=|B_M|+G$.

**Conclusion / outcome.** Exact incidence, distinct-coverage, redundancy, and witness conservation.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-045 — Excess-credit witness inequality

**Evidence class.** Universal exact conditional theorem.

**Theorem / identity / result.** $I\le U_I$, $X\ge L_X$, $U_I<N+L_X\ \Longrightarrow G>0$.

**Domain and hypotheses.** Every finite physical carrier with the preceding incidence-excess identity.

**Method / proof.** Substitute certified bounds into $G=N+X-I$.

**Conclusion / outcome.** Quantified exact positive-witness condition using incidence and redundancy.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view).

#### PR-030-046 — Canonical small-prime detection horizon

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $H(E)=\lfloor\sqrt E\rfloor$ detects a proper prime factor on every composite physical endpoint.

**Domain and hypotheses.** Every even $E\ge6$ and odd physical $3\le x\le E-3$.

**Method / proof.** Apply $\operatorname{LPF}(x)\le\sqrt x<\sqrt E$.

**Conclusion / outcome.** The cutoff captures the blocked-row projection over the entire physical shell.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-047 — Square-root cutoff incidence projection

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\{R:\exists p\le H(E)\text{ proper at }R\}=B_M$.

**Domain and hypotheses.** Every even $E\ge6$ with the full physical carrier.

**Method / proof.** Use the least prime factor of a composite endpoint.

**Conclusion / outcome.** Exactly the blocked radii are detected by square-root prime stages.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-048 — Full prime-support reconstruction for capacity refinement

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $I_{\rm all}(M,R)=I_{\le H(E)}(M,R)+I_{>H(E)}(M,R)$.

**Domain and hypotheses.** Every physical radius; distinct prime/radius incidences in both counts.

**Method / proof.** Reconstruct endpoint prime support by trial division to $H(E)$ plus terminal residual, then partition its prime labels.

**Conclusion / outcome.** An exact adapter converts the tested small-prime incidence count into complete proper-prime incidence.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-049 — Base-safe reserve set

**Evidence class.** Exact set definition.

**Theorem / identity / result.** $S(E,z)=\{R\in\mathcal R_M:\forall p\le z\ (p\in\mathbb P\Rightarrow p\text{ has an empty proper endpoint hit})\}$.

**Domain and hypotheses.** Every even $E\ge6$ and integer $z\ge2$.

**Method / proof.** Filter the complete radius carrier using finite proper-prime stage tests.

**Conclusion / outcome.** A cutoff-indexed physical reserve is defined over all target sizes.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-050 — Fresh-tail distinct blocked set

**Evidence class.** Exact set definition.

**Theorem / identity / result.** $T(E,z)=\{R\in S(E,z):\exists p\in\mathbb P,\ z<p\le H(E),\ p\text{ proper at }R\}$.

**Domain and hypotheses.** Every $E,z$ on the complete composite-detection horizon.

**Method / proof.** Collect later-stage proper hits at base-safe radii.

**Conclusion / outcome.** One distinct blocked-radius set is obtained independently of hit multiplicity.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-051 — Tail incidence capacity

**Evidence class.** Exact set definition.

**Theorem / identity / result.** $U(E,z)=\sum_{R\in S(E,z)}\#\{p\in\mathbb P:z<p\le H(E),\ p\text{ proper at }R\}$.

**Domain and hypotheses.** Every even target and integer cutoff.

**Method / proof.** Sum the distinct prime/radius incidences over the reserve set.

**Conclusion / outcome.** Exact tail upper-envelope count in the declared cutoff frame.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-052 — Incidence bound on tail union

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $|T(E,z)|\le U(E,z)$.

**Domain and hypotheses.** Every complete physical shell and cutoff.

**Method / proof.** Each radius in the tail union contributes at least one counted prime/radius incidence.

**Conclusion / outcome.** The incidence count is an upper bound on distinct blocked radii.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-053 — Exact overlap slack by row multiplicity

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $U(E,z)-|T(E,z)|=\sum_{R\in T(E,z)}(m_{E,z}(R)-1)\ge0$.

**Domain and hypotheses.** Every finite reserve with the declared tail-prime multiplicity.

**Method / proof.** Subtract one union indicator per struck radius from its incidence count.

**Conclusion / outcome.** All duplicate tail incidences are represented by nonnegative overlap slack.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-054 — Exact cutoff-independent witness reconstruction

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $S(E,z)=T(E,z)\sqcup W(E)$, so $W(E)=S(E,z)\setminus T(E,z)$.

**Domain and hypotheses.** Every even $E\ge6$ and integer $z\ge2$, with terminal horizon $H(E)$.

**Method / proof.** Complete composite detection assigns each composite to a base or tail prime stage.

**Conclusion / outcome.** An exact set partition recovers the physical prime-pair witness set for every declared cutoff.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-055 — Witness capacity lower bound

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $|W(E)|\ge\max(0,|S(E,z)|-U(E,z))$.

**Domain and hypotheses.** Every even $E\ge6$, integer cutoff $z\ge2$.

**Method / proof.** Use $|W|=|S|-|T|$ and $|T|\le U$, then apply nonnegative cardinality.

**Conclusion / outcome.** An exact witness lower-bound formula applies at every target and cutoff.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-056 — Positive-margin conditional theorem

**Evidence class.** Universal exact conditional theorem.

**Theorem / identity / result.** $|S(E,z)|>U(E,z)\Longrightarrow |W(E)|\ge1$.

**Domain and hypotheses.** Every even $E\ge6$ and integer cutoff $z\ge2$.

**Method / proof.** The preceding integer lower bound is positive under the strict inequality.

**Conclusion / outcome.** A certified strict reserve produces a physical prime-pair witness.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-057 — Cube roughness bound

**Evidence class.** Universal exact conditional theorem.

**Theorem / identity / result.** $\operatorname{LPF}(x)>y$, $1<x<(y+1)^3\Longrightarrow\Omega(x)\in\{1,2\}$.

**Domain and hypotheses.** Every integer $y\ge2$ and $x>1$ with the stated prime-factor restriction.

**Method / proof.** Every prime factor is at least $y+1$; three factors force $x\ge(y+1)^3$.

**Conclusion / outcome.** A prime-or-semiprime depth classification holds on the specified complete rough carrier.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-058 — Product depth additivity

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\Omega(LU)=\Omega(L)+\Omega(U)$.

**Domain and hypotheses.** Every pair of positive integers $L,U>1$.

**Method / proof.** Add the prime exponents in the product.

**Conclusion / outcome.** The total prime multiplicity gives an exact depth class for every paired product.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-059 — Cube-safe C2/C3/C4 partition

**Evidence class.** Universal exact conditional theorem.

**Theorem / identity / result.** $\Omega(L),\Omega(U)\in\{1,2\}\Longrightarrow \Omega(LU)\in\{2,3,4\}$.

**Domain and hypotheses.** Every paired-safe physical radius satisfying the cube-cutoff hypotheses on both endpoints.

**Method / proof.** Enumerate the three possible sums $1+1$, $1+2$, and $2+2$.

**Conclusion / outcome.** The restricted physical population partitions into C2 prime/prime, C3 prime/semiprime, and C4 semiprime/semiprime.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

### D. Arithmetic species and ordered activation frontiers

#### PR-030-060 — Prime valuation and support depth

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\Omega(n)=\sum_pv_p(n)$, $\omega(n)=\#\{p:v_p(n)>0\}$.

**Domain and hypotheses.** Every integer $n\ge2$.

**Method / proof.** Use the unique prime-power decomposition.

**Conclusion / outcome.** Total multiplicity and distinct support are exact integer species coordinates.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-061 — Exponent signature classification

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\lambda(n)=\operatorname{sort}(\{v_p(n):v_p(n)>0\})$ with sum $\Omega(n)$ and length $\omega(n)$.

**Domain and hypotheses.** Every integer $n\ge2$.

**Method / proof.** Collect and sort the positive exponents of the unique factorization.

**Conclusion / outcome.** The full exponent multiset determines the arithmetic multiplicity species.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-062 — Global fixed-depth/support minimum

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $F(m,k)=2^{m-k}\prod_{i=1}^k p_i$.

**Domain and hypotheses.** Every $m\ge k\ge1$, where $p_i$ is the $i$-th prime.

**Method / proof.** Choose the $k$ smallest distinct primes and assign all $m-k$ extra multiplicities to the smallest prime.

**Conclusion / outcome.** This is the smallest integer with $\Omega=m$ and $\omega=k$.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-063 — Odd endpoint fixed-depth/support minimum

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $F_{\rm odd}(m,k)=3^{m-k}\prod_{i=1}^k q_i$.

**Domain and hypotheses.** Every $m\ge k\ge1$, $q_i=3,5,7,\ldots$ the odd primes.

**Method / proof.** Select the first $k$ odd prime bases and attach repeated multiplicity to 3.

**Conclusion / outcome.** The smallest odd integer of the specified species is determined exactly.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-064 — Fixed exponent-profile minimum

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $G(a_1,\ldots,a_k)=\prod_{i=1}^k p_i^{a_i}$ for $a_1\ge\cdots\ge a_k\ge1$.

**Domain and hypotheses.** Any positive exponent partition with distinct prime support of size $k$.

**Method / proof.** Exchange a larger exponent onto a smaller prime: the product weakly decreases; use the least $k$ prime bases.

**Conclusion / outcome.** The canonical minimum for an exact exponent multiset is attained by descending-exponent/ascending-prime order.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-065 — Odd fixed exponent-profile minimum

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $G_{\rm odd}(a_1,\ldots,a_k)=\prod_{i=1}^kq_i^{a_i}$ with $q_1=3$.

**Domain and hypotheses.** Every sorted positive profile and odd distinct prime support.

**Method / proof.** Apply the same rearrangement inequality over the odd primes.

**Conclusion / outcome.** An exact lower magnitude threshold holds for every odd endpoint of that profile.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-066 — Successive support-frontier ratio

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $F(m,k+1)/F(m,k)=p_{k+1}/2$ and $F_{\rm odd}(m,k+1)/F_{\rm odd}(m,k)=q_{k+1}/3$.

**Domain and hypotheses.** Every $1\le k<m$.

**Method / proof.** Cancel common prime-product factors in consecutive minimum formulas.

**Conclusion / outcome.** Exact multiplicative displacement between neighboring support-depth layers.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-067 — Fixed-LPF square activation

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\operatorname{LPF}(n)=q$, $n\text{ composite}\Longrightarrow n\ge q^2$.

**Domain and hypotheses.** Every composite integer $n$ and its least prime factor $q$.

**Method / proof.** Write $n=qQ$; the cofactor has prime factors at least $q$ and hence $Q\ge q$.

**Conclusion / outcome.** The first composite member of the LPF-$q$ rail is $q^2$.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-068 — Fixed-LPF higher-depth frontier

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\operatorname{LPF}(n)=q\Longrightarrow n\ge q^{\Omega(n)}$.

**Domain and hypotheses.** Every integer $n\ge2$.

**Method / proof.** Each prime factor with multiplicity is at least its least prime factor $q$.

**Conclusion / outcome.** The multiplicity-$k$ activation frontier is $q^k$.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-069 — Semiprime layer below owner cube

**Evidence class.** Universal exact conditional theorem.

**Theorem / identity / result.** $q^2\le n<q^3$, $\operatorname{LPF}(n)=q$, $n\text{ composite}\Longrightarrow\Omega(n)=2$.

**Domain and hypotheses.** Every composite $n$ on an LPF-$q$ rail with the displayed size bounds.

**Method / proof.** Three prime factors would contribute at least $q^3$.

**Conclusion / outcome.** The entire specified LPF rail interval comprises semiprimes, including prime squares.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-070 — Repeated-prime modular activation

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $v_q(n)=a\iff n\equiv0\pmod{q^a}$ and $n\not\equiv0\pmod{q^{a+1}}$.

**Domain and hypotheses.** Every prime $q$, $n>0$, and integer exponent $a\ge0$.

**Method / proof.** Apply the exact definition of the prime valuation.

**Conclusion / outcome.** Prime-power species membership follows a complete congruence class modulo $q^{a+1}$.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-071 — Canonical geometric factor rail

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $n=qQ$, $Q\ge q$, and every prime factor of $Q$ is at least $q$.

**Domain and hypotheses.** Every composite $n$ with least prime factor $q$.

**Method / proof.** Extract the least prime and apply its minimality to the cofactor support.

**Conclusion / outcome.** Exact owner/quotient rails are available at every composite magnitude.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-072 — First global prime square

**Evidence class.** Certified finite arithmetic.

**Theorem / identity / result.** $4=2^2$, $\Omega(4)=2$, $\omega(4)=1$.

**Domain and hypotheses.** Positive integers in increasing order.

**Method / proof.** Apply the minimum fixed-exponent species formula.

**Conclusion / outcome.** The global prime-square frontier begins at four.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-073 — First global prime cube

**Evidence class.** Certified finite arithmetic.

**Theorem / identity / result.** $8=2^3$, $\Omega(8)=3$, $\omega(8)=1$.

**Domain and hypotheses.** Positive integers in increasing order.

**Method / proof.** Apply the fixed-depth prime-power frontier.

**Conclusion / outcome.** The global depth-three prime-power frontier begins at eight.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-074 — First mixed squarelike species

**Evidence class.** Certified finite arithmetic.

**Theorem / identity / result.** $12=2^2\cdot3$, $\Omega(12)=3$, $\omega(12)=2$.

**Domain and hypotheses.** Global positive integers, exponent signature $(2,1)$.

**Method / proof.** Use the minimum fixed exponent profile with two distinct bases.

**Conclusion / outcome.** Twelve is the least mixed squarelike depth-three integer.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-075 — First odd squarelike species

**Evidence class.** Certified finite arithmetic.

**Theorem / identity / result.** $45=3^2\cdot5$ with signature $(2,1)$.

**Domain and hypotheses.** Positive odd integers.

**Method / proof.** Apply the odd fixed exponent-profile minimum.

**Conclusion / outcome.** The earliest odd mixed squarelike endpoint is forty-five.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-076 — First three-distinct-prime species

**Evidence class.** Certified finite arithmetic.

**Theorem / identity / result.** $30=2\cdot3\cdot5$ and first odd member $105=3\cdot5\cdot7$.

**Domain and hypotheses.** Positive integers and odd-positive subclass.

**Method / proof.** Take the products of the first three global and first three odd primes.

**Conclusion / outcome.** Exact earliest values with $\Omega=\omega=3$ in both domains.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

#### PR-030-077 — Squarefree primorial frontier residue

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $P_k=\prod_{i=1}^k p_i\equiv6\pmod{12}$ for every $k\ge2$.

**Domain and hypotheses.** Every prime index $k\ge2$.

**Method / proof.** The factor $2\cdot3=6$ contributes residue six; all later prime factors are odd and coprime to 6.

**Conclusion / outcome.** The first $k$ prime squarefree support frontier has a fixed modulo-twelve residue.

**Sources.** [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

### E. Source-preserving advance, modulo-four census and Wave recurrence

#### PR-030-078 — Even-target modulo-four partition

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $E\equiv0\pmod4$ or $E\equiv2\pmod4$ for every even $E$.

**Domain and hypotheses.** Every even $E\ge6$.

**Method / proof.** Reduce even integers modulo four.

**Conclusion / outcome.** Exactly two target-residue channels organize the ordered MUR census.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-079 — Modulo-four physical endpoint fiber at class zero

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $E\equiv0\pmod4\Longrightarrow(L,U)\bmod4\in\{(1,3),(3,1)\}$ and $LU\equiv3\pmod4$.

**Domain and hypotheses.** Every physical pair of an even target divisible by four.

**Method / proof.** Both endpoints are odd and sum to zero modulo four.

**Conclusion / outcome.** The target-zero branch has opposite endpoint residues and a product congruent to three.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-080 — Modulo-four physical endpoint fiber at class two

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $E\equiv2\pmod4\Longrightarrow(L,U)\bmod4\in\{(1,1),(3,3)\}$ and $LU\equiv1\pmod4$.

**Domain and hypotheses.** Every physical pair of an even target congruent to two modulo four.

**Method / proof.** Both endpoints are odd and sum to two modulo four.

**Conclusion / outcome.** The target-two branch has matching endpoint residues and a product congruent to one.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-081 — Modulo-four shell cardinality formulas

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $E=4t\implies|\mathcal R_{E/2}|=t-1$; $E=4t+2\implies|\mathcal R_{E/2}|=t$.

**Domain and hypotheses.** Every $t$ with $E\ge6$.

**Method / proof.** Insert $M=2t$ or $M=2t+1$ into the exact radius-count formula.

**Conclusion / outcome.** Closed shell populations follow from target class.

**Sources.** [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-082 — Within-shell residue-fiber disjoint union

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\mathcal R_M=\bigsqcup_{a,b\in\{1,3\}}\mathcal R_M^{a,b}$, where $\mathcal R_M^{a,b}=\{R:(L\bmod4,U\bmod4)=(a,b)\}$.

**Domain and hypotheses.** Every physical carrier.

**Method / proof.** Assign each endpoint its unique odd residue class.

**Conclusion / outcome.** A canonical two-cell subpartition exists within either target modulo-four class.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-083 — Source-preserving target advance

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\tau_{M,s}(R)=R+s/2$ maps $\mathcal R_M$ injectively into $\mathcal R_{M+s/2}$.

**Domain and hypotheses.** Every $M\ge3$, positive even integer $s$.

**Method / proof.** Add the same half-target increment to midpoint and radius; parity and range remain admissible.

**Conclusion / outcome.** A strictly order-preserving physical embedding exists at every even advance.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-084 — Lower-source invariance

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $L_{M+s/2}(R+s/2)=L_M(R)$.

**Domain and hypotheses.** Every transported physical radius.

**Method / proof.** Cancel the common half-target increments in $M+s/2-(R+s/2)$.

**Conclusion / outcome.** Lower endpoint integer, factor signature and prime-owner profile are conserved.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-085 — Upper complement advance

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $U_{M+s/2}(R+s/2)=U_M(R)+s$.

**Domain and hypotheses.** Every transported radius and even $s>0$.

**Method / proof.** Add the midpoint and radius increments.

**Conclusion / outcome.** Exact upper-endpoint integer recurrence.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-086 — Source-ray product progression

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $C_{E+s}(L)-C_E(L)=sL$ for $C_E(L)=L(E-L)$.

**Domain and hypotheses.** Every fixed positive lower source $L$ with physically placed old/new pairs.

**Method / proof.** Compute $L(E+s-L)-L(E-L)$.

**Conclusion / outcome.** The product advances linearly in the target along each fixed lower-source ray.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-087 — Explicit source-transport entrant set

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\mathcal R_{M+d}\setminus\tau(\mathcal R_M)=\{b_0,b_0+2,\ldots,a_0+d-2\}$, with $a_0=1$ if $M$ is even and $0$ otherwise, and $b_0=1$ if $M+d$ is even and $0$ otherwise.

**Domain and hypotheses.** Every integer $M\ge3$, positive $d=s/2$, and standard empty-initial-sequence convention.

**Method / proof.** Compare the new radius rank sequence with the translated old sequence, identifying the shorter initial prefix.

**Conclusion / outcome.** All newly introduced physical positions are determined exactly.

**Sources.** [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-088 — Plus-two transport entrant case

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $s=2$ adds one diagonal $R=0$ when $M$ is even, and zero entrants when $M$ is odd.

**Domain and hypotheses.** Every $M\ge3$.

**Method / proof.** Specialize the source-transport entrant sequence to $d=1$.

**Conclusion / outcome.** Exact successor row-count change at each even target.

**Sources.** [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-089 — Plus-four transport entrant case

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $s=4$ adds $R=1$ for even $M$ and $R=0$ for odd $M$.

**Domain and hypotheses.** Every $M\ge3$.

**Method / proof.** Specialize the source-transport entrant sequence to $d=2$.

**Conclusion / outcome.** Exactly one new lower-source position accompanies each same-modulo-four target advance.

**Sources.** [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-090 — Witness turnover conservation

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $|W_{M+d}|+|\operatorname{Loss}_{M,s}|=|W_M|+|\operatorname{Gain}_{M,s}|$.

**Domain and hypotheses.** Every $M\ge3$ and even positive $s=2d$, with gain/loss formed relative to the injected witness set.

**Method / proof.** Partition the transported old witnesses and new witnesses into their common, lost and gained subsets.

**Conclusion / outcome.** Exact witness-number conservation under every source-preserving target advance.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-091 — Multi-target witness telescope

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $|W_t|+\sum_{i<t}|\operatorname{Loss}_i|=|W_0|+\sum_{i<t}|\operatorname{Gain}_i|$.

**Domain and hypotheses.** Every finite chain of source-preserving target advances.

**Method / proof.** Sum successive conservation equations and cancel intermediate witness cardinalities.

**Conclusion / outcome.** Exact gain/loss accounting for arbitrary finite time horizons.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view).

#### PR-030-092 — Quantified every-target reserve implication

**Evidence class.** Universal exact conditional theorem.

**Theorem / identity / result.** $g_0+\sum_{i<t}a_i>\sum_{i<t}\ell_i$ and $g_0\le|W_0|$, $a_i\le|\operatorname{Gain}_i|$, $\ell_i\ge|\operatorname{Loss}_i|$ imply $|W_t|>0$.

**Domain and hypotheses.** Every finite succession of even targets with the stated certified bounds.

**Method / proof.** Apply comparison inequalities to the exact telescope.

**Conclusion / outcome.** Positive initial reserve and bounded gains/losses give a conditional witness at each specified index.

**Sources.** [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view).

#### PR-030-093 — Fixed-slot higher-prime phase

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $q\mid(jA+u)\iff j\equiv-uA^{-1}\pmod q$.

**Domain and hypotheses.** Every factorial $A=N!$, prime $q>N$, full slot $u$, integer index $j$.

**Method / proof.** Invert $A$ modulo the external prime $q$.

**Conclusion / outcome.** Raw higher-prime strikes occur in one residue class of the factorial Wave index modulo $q$.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-094 — External prime phase recurrence

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $q\mid(jA+u)\iff q\mid((j+q)A+u)$.

**Domain and hypotheses.** Every external prime $q\nmid A$ and fixed full slot $u$.

**Method / proof.** The two integers differ by $qA$.

**Conclusion / outcome.** Exact higher-prime raw-zero return every $q$ Wave indices.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-095 — Factorial/primorial full-slot conversion

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $A=N!=\Gamma W$, $u=cW+a$ gives $jA+u=(j\Gamma+c)W+a$.

**Domain and hypotheses.** Every $N\ge2$, $W=N\#$, $0\le u<A$, $0\le c<\Gamma$, $0\le a<W$.

**Method / proof.** Divide full factorial slot by primorial and substitute $A=\Gamma W$.

**Conclusion / outcome.** An exact $\Gamma$-lag correspondence transfers factorial Waves to primorial subblocks.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-096 — Reflected cross-side strike identity

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $q\mid L_j$, $q\mid U_{j+h}\Longrightarrow q\mid(E-hA)$; $q\mid U_j$, $q\mid L_{j+h}\Longrightarrow q\mid(E+hA)$.

**Domain and hypotheses.** Fixed even target $E$, $L_j=jA+u$, $U_j=E-L_j$, and physical compared positions.

**Method / proof.** Add the indicated lower and upper reflected endpoint integers.

**Conclusion / outcome.** Opposing endpoint strike phases satisfy exact target-anchor resonance equations.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view).

### F. Twin-prime structural frames and modulo-four transport

#### PR-030-097 — Full structural twin-slot carrier

**Evidence class.** Exact set definition.

**Theorem / identity / result.** $A_B^{(2)}=\{u:0\le u<B,\ \gcd(u(u+2),W)=1\}$.

**Domain and hypotheses.** Primorial $W=P\#$, $P\ge3$, anchor $B=\Gamma W$ with integer $\Gamma\ge1$.

**Method / proof.** Filter every full slot against prime factors incorporated into $W$.

**Conclusion / outcome.** A well-defined two-sided structural candidate support repeats across complete $B$ segments.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-098 — Exact twin structural wheel capacity

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $|A_W^{(2)}|=\prod_{3\le p\le P\,;\,p\text{ prime}}(p-2)$.

**Domain and hypotheses.** Every primorial $W=P\#$ with $P\ge3$.

**Method / proof.** At odd prime $p$ exclude the two residues $0,-2$; at 2 select odd residues, then combine by CRT.

**Conclusion / outcome.** The product gives the exact count of twin-safe residues in one full primorial period.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-099 — Full-anchor twin-safe multiplicity

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $|A_B^{(2)}|=\Gamma|A_W^{(2)}|$.

**Domain and hypotheses.** Every full $B=\Gamma W$ anchor and primorial lower-prime support.

**Method / proof.** Each of the $\Gamma$ complete primorial subblocks carries the same coprime mask.

**Conclusion / outcome.** Structural twin-safe capacity scales linearly with the number of complete primorial subblocks.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-100 — Twin integer and center lift

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $x_j(u)=jB+u$, $y_j(u)=x_j(u)+2$, $m_j(u)=x_j(u)+1$.

**Domain and hypotheses.** Every integer segment index $j\ge0$ and full slot $0\le u<B$.

**Method / proof.** Define a twin candidate by lower endpoint, upper endpoint and midpoint.

**Conclusion / outcome.** Each full slot produces one oriented twin integer-pair state.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-101 — Twin structural mask periodicity

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\gcd(x_j(u)(x_j(u)+2),W)=\gcd(u(u+2),W)$.

**Domain and hypotheses.** Every $j\ge0$, $B=\Gamma W$.

**Method / proof.** Reduce both endpoints modulo the primorial divisor of $B$.

**Conclusion / outcome.** The incorporated lower-prime twin-safe mask is invariant across full segments.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-102 — Twin center modulo-four orientation

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $m\equiv0\pmod4\implies(x,y)\equiv(3,1)\pmod4$; $m\equiv2\pmod4\implies(x,y)\equiv(1,3)\pmod4$.

**Domain and hypotheses.** Every odd twin endpoint pair with gap two and even center $m$.

**Method / proof.** Subtract or add one to each even center congruence.

**Conclusion / outcome.** The center residue fully determines the oriented endpoint residue pattern.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-103 — Twin structural and realized counts

**Evidence class.** Exact set and counting definitions.

**Theorem / identity / result.** $Q_{j,a}=|A_{j,a}|$, $C_{j,a}=\sum_{u\in A_{j,a}}[\operatorname{Prime}(x_j(u))][\operatorname{Prime}(y_j(u))]$, $F_{j,a}=Q_{j,a}-C_{j,a}$.

**Domain and hypotheses.** Each segment $j$ and center class $a\in\{0,2\}$; $A_{j,a}$ full structural slots with center residue $a$.

**Method / proof.** Partition by center class and sum the exact prime-pair indicator.

**Conclusion / outcome.** Structural, realized and unrealized full-slot populations admit exact cardinalities.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-104 — Twin center class transport

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $m_{j+1}(u)\equiv m_j(u)+B\pmod4$.

**Domain and hypotheses.** Every fixed full slot $u$ and integer segment index $j$.

**Method / proof.** Subtract adjacent lifted center values to obtain $B$.

**Conclusion / outcome.** An exact segment-to-segment class map follows from the anchor congruence.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-105 — Primorial mod-four class swap

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $W=P\#\equiv2\pmod4$ for $P\ge3$, hence $B=\Gamma W\equiv2\pmod4$ for odd $\Gamma$.

**Domain and hypotheses.** Every primorial through an odd prime and odd positive $\Gamma$.

**Method / proof.** The primorial contains the prime 2 once; the remaining factors are odd.

**Conclusion / outcome.** Adjacent full-slot twin centers swap classes 0 and 2 for odd-$\Gamma$ anchors.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-106 — Even-multiplicity anchor class preservation

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\Gamma\equiv0\pmod2\implies B\equiv0\pmod4$.

**Domain and hypotheses.** Every positive even $\Gamma$ and $B=\Gamma W$ with odd-prime primorial $W$.

**Method / proof.** Multiply $W\equiv2\pmod4$ by an even integer.

**Conclusion / outcome.** Adjacent fixed-slot twin centers preserve their modulo-four class.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-107 — Balanced structural twin classes for even gamma

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $Q_{j,0}=Q_{j,2}=\tfrac\Gamma2|A_W^{(2)}|$.

**Domain and hypotheses.** Every $B=\Gamma W$ with even $\Gamma$, every segment $j$.

**Method / proof.** Pair the even and odd primorial subblocks by adding $W$, preserving the structural mask while switching mod-four center class.

**Conclusion / outcome.** The complete structural twin-safe populations have equal cardinality in the two center classes.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-108 — Twin fixed-slot signed change

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $D_{j,a}=\sum_{u\in A_{j,a}}(T_{j+1}(u)-T_j(u))$.

**Domain and hypotheses.** Every finite structural full-slot center class at segment $j$.

**Method / proof.** Subtract two Boolean prime-realization indicators on the same slot before aggregating.

**Conclusion / outcome.** Exact signed twin realization drift is registered on matched physical slots.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-109 — Twin fixed-slot turnover

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\chi_{j,a}=\sum_{u\in A_{j,a}}|T_{j+1}(u)-T_j(u)|$.

**Domain and hypotheses.** Every structural twin center class and adjacent segments.

**Method / proof.** Count changed Boolean realization states through absolute first differences.

**Conclusion / outcome.** Exact binary twin realization turnover is available in both modulo-four classes.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-110 — Observed slot-weight reconstruction

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $w_T(u;J)=1+\sum_{j\in J}T_j(u)$, so $w_T(u;J)-1=\sum_{j\in J}T_j(u)$.

**Domain and hypotheses.** Every full slot $u$ and declared finite segment sample $J$.

**Method / proof.** Subtract the one-unit smoothing constant.

**Conclusion / outcome.** The exact observed realization count is recovered from the archived weighted state.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-111 — Fixed-slot twin carrier at segment boundary

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $x_j(u)\in[jB,(j+1)B)$ for $0\le u<B$; $y_j(u)=x_j(u)+2$.

**Domain and hypotheses.** Every integer $j\ge0$ and full slot $u$.

**Method / proof.** Classify candidate ownership by lower endpoint block index.

**Conclusion / outcome.** Boundary-crossing upper endpoints are retained under one unique lower-slot owner.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

#### PR-030-112 — Twin T5 occupancy recurrence

**Evidence class.** Source-reported formal/finite arithmetic checkpoint.

**Theorem / identity / result.** $C_+=C_--M_\ell$, $J_\ell=C_--(\ell-1)M_\ell$, $\mathcal E_{\mathrm{new}}=(\ell-2)\mathcal E_{\mathrm{old}}+B_{\mathrm{old}}J_\ell$.

**Domain and hypotheses.** Historical T5 prime-cofactor occupancy definitions and exact rail/owner partition from the cited checkpoint.

**Method / proof.** Apply the source-reported integer recurrence to its stage-defined populations.

**Conclusion / outcome.** The cumulative count follows the recorded T5 arithmetic recurrence under its named rail parameters.

**Sources.** [S06](https://drive.google.com/file/d/1VUndLODqM5J6MoJue2k7hFb251k0iYdS/view).

### G. Four-dimensional Gate X phase arithmetic and exact CRT order

#### PR-030-113 — Complex pair phase coordinates

**Evidence class.** Exact structural definition.

**Theorem / identity / result.** $z_0=(e^{2\pi iL/3}+e^{2\pi iL/5})/(2\sqrt2)$, $z_1=(e^{2\pi iU/7}+e^{2\pi iU/11})/(2\sqrt2)$.

**Domain and hypotheses.** Every pair of integer endpoints $L,U$.

**Method / proof.** Combine two unit-circle phases per endpoint into a normalized complex coordinate.

**Conclusion / outcome.** A four-real-coordinate modular map $\Phi=(\Re z_0,\Im z_0,\Re z_1,\Im z_1)$ is defined.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-114 — Gate X phase-norm identity

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\|\Phi\|^2=[2+\cos(4\pi L/15)+\cos(8\pi U/77)]/4$.

**Domain and hypotheses.** Every integer endpoints $L,U$.

**Method / proof.** Expand squared moduli of the two complex phase sums and apply $|e^{i\alpha}+e^{i\beta}|^2=2+2\cos(\alpha-\beta)$.

**Conclusion / outcome.** An exact norm-square formula is available for the entire integer image.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-115 — Gate X exact unit-sphere criterion

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\|\Phi\|=1\iff15\mid L\ \land\ 77\mid U$.

**Domain and hypotheses.** Every pair of integer endpoints $L,U$.

**Method / proof.** The squared norm reaches one exactly when both cosine terms equal one; integer divisibility fixes both phase alignments.

**Conclusion / outcome.** The unit-sphere preimage is exactly the congruence intersection of the two endpoint moduli.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-116 — Spherical inversion as reciprocal radius

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $I(v)=v/\|v\|^2$ and $\|I(v)\|=1/\|v\|$.

**Domain and hypotheses.** Every nonzero $v\in\mathbb R^4$.

**Method / proof.** Scale Euclidean vector lengths by the reciprocal squared norm.

**Conclusion / outcome.** Inversion reflects vector radius about the unit sphere.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-117 — Spherical inversion involution

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $I(I(v))=v$.

**Domain and hypotheses.** Every nonzero vector $v\in\mathbb R^4$.

**Method / proof.** Evaluate the squared norm of $I(v)$ and substitute into the repeated inversion formula.

**Conclusion / outcome.** Applying the spherical inversion twice restores the original vector.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-118 — Spherical inversion fixed-point criterion

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $I(v)=v\iff\|v\|=1$.

**Domain and hypotheses.** Every nonzero vector $v\in\mathbb R^4$.

**Method / proof.** Cancel $v$ in the inversion equation and solve $\|v\|^2=1$.

**Conclusion / outcome.** The unit sphere is the exact fixed-point locus of the inversion.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-119 — Classification-encoded radial control

**Evidence class.** Exact structural definition.

**Theorem / identity / result.** $\Phi_{\rm cert}(M,R)=(1+b_M(R))u(M,R)$ with $\|u(M,R)\|=1$.

**Domain and hypotheses.** Every physical radius and a chosen unit direction; $b_M(R)$ counts its distinct proper prime owners.

**Method / proof.** Scale the given unit direction by one plus the owner-count coordinate.

**Conclusion / outcome.** Its norm records the owner count exactly as $1+b_M(R)$.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-120 — Encoded sphere/owner equivalence

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\|\Phi_{\rm cert}(M,R)\|=1\iff b_M(R)=0\iff R\in W_M$.

**Domain and hypotheses.** Every physical radius, with the complete proper-owner set.

**Method / proof.** Compute the positive radial scale and use the exact empty-owner/witness equivalence.

**Conclusion / outcome.** The certification-encoded unit-radius state characterizes the witness predicate algebraically.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-121 — CRT reconstruction of Gate X residues

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $(a,b)=(L\bmod15,U\bmod77)$ gives $R\equiv M-a\pmod{15}$ and $R\equiv b-M\pmod{77}$.

**Domain and hypotheses.** Every fixed midpoint $M$ and its physical radius $R$.

**Method / proof.** Substitute $L=M-R$ and $U=M+R$ into the integer remainders.

**Conclusion / outcome.** The signature provides two exact linear radius congruences.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-122 — CRT primitive period of ordered radius

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\gcd(15,77)=1$ yields one radius residue class modulo $1155$.

**Domain and hypotheses.** Every fixed midpoint $M$ and integer phase signature $(a,b)$.

**Method / proof.** Apply the Chinese remainder theorem to the two coprime moduli.

**Conclusion / outcome.** The phase fiber is an exact arithmetic progression with period 1155 in unrestricted integer radius.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-123 — Physical parity-lifted Gate X period

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $R=r_*+2310k$, $0\le r_*<2310$, with $R\in\mathcal R_M$.

**Domain and hypotheses.** Every fixed midpoint $M$, phase signature $(a,b)$ and physical odd-endpoint parity.

**Method / proof.** Combine the modulo-1155 CRT class with physical parity by CRT using $\gcd(1155,2)=1$.

**Conclusion / outcome.** One unique residue class modulo 2310 represents all admissible physical radii of the given signature.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-124 — Ordered phase-fiber index

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $k=(R-r_*)/2310$ and $0\le R\le M-3$.

**Domain and hypotheses.** Every fixed-midpoint physical phase fiber reconstructed as above.

**Method / proof.** Solve the arithmetic progression for its integer order index.

**Conclusion / outcome.** The quotient restores exact radius rank, midpoint orientation and product.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-125 — Single-radius phase-fiber bound

**Evidence class.** Universal exact conditional theorem.

**Theorem / identity / result.** $M\le2312\Longrightarrow$ each Gate X integer signature has at most one physical radius at fixed $M$.

**Domain and hypotheses.** Every physical target with the displayed midpoint bound.

**Method / proof.** Physical radii lie in an interval $[0,M-3]$ of width below 2310, so one congruence class contains at most one member.

**Conclusion / outcome.** Every phase signature uniquely locates a radius within this midpoint interval.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-126 — First physically possible same-midpoint phase collision

**Evidence class.** Certified finite arithmetic.

**Theorem / identity / result.** $E=4626$, $M=2313$, $R=0,2310$ is the first same-midpoint signature collision.

**Domain and hypotheses.** Across all even physical target shells with integer radius order.

**Method / proof.** A repeated phase signature requires radius difference at least 2310 and odd-center first radius zero.

**Conclusion / outcome.** The first admissible repeated ordered phase fiber is attained at the stated exact target.

**Sources.** [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-127 — Explicit global signature collision

**Evidence class.** Certified finite arithmetic.

**Theorem / identity / result.** $(L,U)=(3,37)$ at $E=40$ and $(33,37)$ at $E=70$ both have $(L\bmod15,U\bmod77)=(3,37)$.

**Domain and hypotheses.** The two specified physical targets.

**Method / proof.** Compute the endpoint residues and primality statuses by integer arithmetic.

**Conclusion / outcome.** The same global residue signature occurs for both a prime pair and a composite-endpoint pair.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-128 — Explicit unit-sphere composite configuration

**Evidence class.** Certified finite arithmetic.

**Theorem / identity / result.** $(L,U)=(15,77)$ at $E=92$ has $15\mid L$, $77\mid U$, $\|\Phi\|=1$.

**Domain and hypotheses.** The physical midpoint $M=46$, radius $R=31$.

**Method / proof.** Apply the exact sphere congruence test and factor both endpoints.

**Conclusion / outcome.** A composite/composite pair occupies the exact Gate X unit-sphere boundary.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

### H. Bounded verified Gates 0–8 and Gate X research outcomes

#### PR-030-129 — Full Gate 8 physical population

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $998$ complete even targets and $249{,}500$ physical radius rows.

**Domain and hypotheses.** Every even $E=6,8,\ldots,2000$, with all physical radii for each target.

**Method / proof.** Enumerate every midpoint $3\le M\le1000$ and every admissible parity/range radius; reconcile both physical constructors.

**Conclusion / outcome.** Full finite physical population exactly reproduced by the independent arithmetic audit.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-130 — Full Gate 8 prime-pair population

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $26{,}550$ prime-pair witness radii.

**Domain and hypotheses.** The 998 complete even targets from 6 through 2000.

**Method / proof.** Classify each lower and upper endpoint using exact prime factorization.

**Conclusion / outcome.** Every tested target has a witnessed pair; the total is 26,550.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-131 — Full Gate 8 blocked population

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $222{,}950$ blocked physical radii.

**Domain and hypotheses.** The same 249,500-row full carrier.

**Method / proof.** Take the exact complement to the 26,550 certified witness rows.

**Conclusion / outcome.** $26{,}550+222{,}950=249{,}500$ exactly.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-132 — Gate 8 complete midpoint occupancy

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $\mathcal Z\cap\{3,4,\ldots,1000\}=\varnothing$.

**Domain and hypotheses.** Every midpoint $3\le M\le1000$ fully enumerated in the finite release.

**Method / proof.** Count certified PP radii separately within every full physical shell.

**Conclusion / outcome.** Each of the 998 checked even target shells has positive exact witness occupancy.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-133 — Cube-safe finite product-depth reconciliation

**Evidence class.** Source-reported finite reconciliation.

**Theorem / identity / result.** $43{,}704=26{,}550+15{,}410+1{,}744$ for safe C2/C3/C4 rows.

**Domain and hypotheses.** Source-declared proper-prefix-safe cube carrier in the finite Gate 3 release.

**Method / proof.** Apply the endpoint roughness and multiplicative-depth partition within the recorded safe membership flags.

**Conclusion / outcome.** The source-reported three disjoint depth populations sum to the exact safe total.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-134 — Raw factor-side incidence inventory

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $880{,}679$ total raw side-qualified distinct-prime-support hits.

**Domain and hypotheses.** All 249,500 physical rows with both endpoint prime supports.

**Method / proof.** Independently factor endpoints and count all prime-factor support labels on both sides.

**Conclusion / outcome.** The entire raw side-qualified count is reproduced.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-135 — Proper endpoint-side incidence inventory

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $717{,}187$ side-qualified proper prime hits.

**Domain and hypotheses.** Every physical row and endpoint side on $E=6..2000$.

**Method / proof.** Independently count prime support labels $p<x$ for each endpoint $x$.

**Conclusion / outcome.** The exact proper side-qualified population is reproduced.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-136 — Prime-endpoint equality raw hits

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $163{,}492$ prime self-divisor side hits, with $717{,}187+163{,}492=880{,}679$.

**Domain and hypotheses.** The full finite endpoint-side census.

**Method / proof.** Count the prime endpoint support self-hit separately from proper prime support.

**Conclusion / outcome.** The exact raw/proper/equality incidence partition is independently reproduced.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-137 — Distinct radius/prime proper incidences

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $667{,}833$ distinct physical radius/prime proper-hit cells.

**Domain and hypotheses.** The full physical finite carrier and complete endpoint prime supports.

**Method / proof.** Take a union of the two endpoint proper-prime support sets for every radius before counting.

**Conclusion / outcome.** Full distinct-prime incidence total independently reproduced.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-138 — One canonical first owner per blocked row

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $222{,}950$ canonically owned blocked rows.

**Domain and hypotheses.** All blocked radii of the finite physical carrier.

**Method / proof.** Select the least proper prime from each radius’s nonempty proper-owner set.

**Conclusion / outcome.** Each blocked radius receives one canonical owner and the owner-fiber count equals the blocked count.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-139 — Gate 6 cutoff-positive witness bounds

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $z=(3,5,7,11)$ gives positive lower-bound counts $(175,643,998,998)$ across 998 targets.

**Domain and hypotheses.** Full finite target census and four declared cutoffs.

**Method / proof.** Compute the strict reserve/capacity difference for each complete physical shell.

**Conclusion / outcome.** The four cutoff-specific target counts are independently reproduced.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-140 — Gate 6 summed certified lower bounds

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $\sum_E\max(0,|S(E,z)|-U(E,z))=(716,4827,14934,19625)$ for $z=(3,5,7,11)$.

**Domain and hypotheses.** Full finite census of even $E=6..2000$.

**Method / proof.** Aggregate individual exact reserve/capacity lower bounds.

**Conclusion / outcome.** The four sum-of-lower-bound totals match the finite Gate 6 release.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-141 — Gate 4 signed Wave turnover record population

**Evidence class.** Source-reported finite reconciliation.

**Theorem / identity / result.** $997\cdot4\cdot2=7{,}976$ typed signed-turnover entries.

**Domain and hypotheses.** Adjacent even-target comparisons from $E=6$ through $E=2000$, four frames $(6,30,210,2310)$, two turnover types.

**Method / proof.** Multiply the declared complete transition count by frame and type dimensions.

**Conclusion / outcome.** The Gate 4 archive reports 7,976 correctly scoped signed-turnover records.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-142 — Gate 5 inverse product randomized probes

**Evidence class.** Source-reported finite reconciliation.

**Theorem / identity / result.** $7{,}165$ sampled integer product-placement controls.

**Domain and hypotheses.** Dated finite Gate 5 validation fixture selection.

**Method / proof.** Run direct enumeration and inverse square/parity reconstruction on preselected products.

**Conclusion / outcome.** The source reports agreement of direct and inverse placed-pair membership.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-143 — Gate 7 mandatory and boundary fixtures

**Evidence class.** Source-reported finite reconciliation.

**Theorem / identity / result.** $9$ mandatory controls, $353$ boundary-jitter controls, and $1{,}433$ off-seed sampled rows from 205 targets.

**Domain and hypotheses.** The declared Gate 7 finite adversarial selection.

**Method / proof.** Compare exact physical, owner and inverse member states under boundary, sample and fixture protocols.

**Conclusion / outcome.** The archived Gate 7 checkpoint records successful cross-gate arithmetic reconciliation.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-144 — Gate 7 malformed certificate controls

**Evidence class.** Source-reported finite reconciliation.

**Theorem / identity / result.** $29$ deliberately altered certificate fixtures were detected by the validator.

**Domain and hypotheses.** Finite Gate 7 mutation suite.

**Method / proof.** Check the complete proper-owner certificate and hash/member integrity against altered records.

**Conclusion / outcome.** Twenty-nine mutation controls returned their prescribed rejection outcomes.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-145 — Gate X unique residue signature population

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $1{,}155$ distinct signatures $(L\bmod15,U\bmod77)$.

**Domain and hypotheses.** All 249,500 physical rows across 998 target shells.

**Method / proof.** Construct the integer endpoint residue pair for each row and count its distinct values.

**Conclusion / outcome.** Independent exact arithmetic reproduces the 1,155 signature classes.

**Sources.** [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-146 — Gate X mixed-label signature population

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $607$ distinct signatures each carry at least one witness row and at least one blocked row across the finite target census.

**Domain and hypotheses.** The full 249,500-row Gate X integer-signature census.

**Method / proof.** Group the independently computed exact witness/blocked labels by integer residue signature.

**Conclusion / outcome.** All 607 mixed-label classes are independently reproduced.

**Sources.** [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-147 — Gate X unit-sphere congruence population

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $219$ physical rows satisfy $15\mid L$ and $77\mid U$ within $E=6..2000$.

**Domain and hypotheses.** Every physical pair in the finite Gate X study.

**Method / proof.** Count the exact modular unit-sphere criterion instead of approximating cosine equality.

**Conclusion / outcome.** The 219 unit-sphere positions are independently reproduced and have composite endpoints.

**Sources.** [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-148 — Gate X binary classification population

**Evidence class.** Certified finite arithmetic; source and independent rerun.

**Theorem / identity / result.** $(TP,FP,FN,TN)=(0,219,26550,222731)$ for the unit-sphere boundary versus physical PP membership.

**Domain and hypotheses.** The finite Gate X/8 joined census of 249,500 rows.

**Method / proof.** Compare exact divisibility-defined sphere membership with independently factored prime-pair labels.

**Conclusion / outcome.** The four disjoint categories sum to 249,500 and reproduce the recorded model comparison.

**Sources.** [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-149 — Track A Gate 8 archival acceptance

**Evidence class.** Source-reported host verification.

**Theorem / identity / result.** Q00–Q10 and Q12 complete-carrier set checks reconciled with zero cross-gate symmetric differences.

**Domain and hypotheses.** Source-reported host-validated Gate 8 v1 full release and its SHA-256 member receipts.

**Method / proof.** Audit two physical constructors, owner/species classification and inverse placement across all selected complete shells.

**Conclusion / outcome.** The final full exact-set release is recorded as reconciled.

**Sources.** [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-150 — Separate Gate X acceptance receipt

**Evidence class.** Source-reported host verification.

**Theorem / identity / result.** Gate X full phase and sphere-inversion study passed its bounded host verification.

**Domain and hypotheses.** October 12 host Gate X v1 research release and recorded exact integer-signature controls.

**Method / proof.** Reconcile 249,500 source physical rows with phase signatures, inversion calculations and comparison counts.

**Conclusion / outcome.** A separate verified finite phase-geometry artifact is archived.

**Sources.** [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-151 — Finite forced-blocking fixtures

**Evidence class.** Certified finite arithmetic.

**Theorem / identity / result.** $E=18$, $(L,U)=(9,9)$ has proper 3 on both sides; $(3,15)$ has proper upper factors 3 and 5.

**Domain and hypotheses.** The indicated complete even target shell.

**Method / proof.** Factor each endpoint, list prime/side/quotient certificates and check physical radius.

**Conclusion / outcome.** Verified examples realize shared-side, multi-prime and repeated-owner configurations.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-152 — Prime self-zero equality fixture

**Evidence class.** Certified finite arithmetic.

**Theorem / identity / result.** $E=10$, $(L,U)=(3,7)$ has a raw $3$-zero at the lower prime endpoint and an empty proper-divisor set on that endpoint.

**Domain and hypotheses.** The indicated prime/prime pair.

**Method / proof.** Compute $3\mid3$ and the quotient $3/3=1$; independently test both endpoint primalities.

**Conclusion / outcome.** The pair satisfies exact witness membership and the self-zero quotient criterion.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

### I. Formal interfaces, compatibility and exact finite audit provenance

#### PR-030-153 — Exact full integer signature from SPF stages

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $x=\prod_p p^{v_p(x)}$ recovered by sequential smallest-prime-factor stages.

**Domain and hypotheses.** Every $x\ge2$ with complete factor inventory through its square-root horizon.

**Method / proof.** Repeatedly divide the current cofactor by its least prime divisor and retain multiplicities.

**Conclusion / outcome.** A constructive factor-support and exponent-signature algorithm applies at arbitrary finite magnitudes.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S05](https://drive.google.com/file/d/1A-zlk9Q9TSqvDswGW8jwWty_qCZlwAuZ/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-154 — Direct and inverse physical-set reconstruction equality

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\{(M,R,L,U,C):R\in\mathcal R_M\}$ equals the physical guarded reconstruction from integer products $C=M^2-R^2$.

**Domain and hypotheses.** Every midpoint $M\ge3$, using the exact physical placement predicate for products.

**Method / proof.** Construct physical points by radius and reconstruct them by the nonnegative square-root inverse, then apply uniqueness of the root.

**Conclusion / outcome.** The direct and inverse physical representations are bijective at every eligible midpoint.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-155 — Proper-hit and witness set extensional equality

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $R\in W_M\iff\text{both endpoint proper-prime divisor sets are empty}$.

**Domain and hypotheses.** Every physical radius and complete divisor reconstruction.

**Method / proof.** Use the elementary prime criterion that an integer above one with an empty proper-prime-divisor set is prime.

**Conclusion / outcome.** Exact first-owner and witness sets share one complete physical carrier.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

#### PR-030-156 — Odd-endpoint source-stage union

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $\bigcup_{R\in\mathcal R_M}\{L_M(R),U_M(R)\}=\{3,5,7,\ldots,2M-3\}$.

**Domain and hypotheses.** Every integer $M\ge3$.

**Method / proof.** Lower endpoints enumerate odd values to the midpoint and reflection supplies all remaining upper values.

**Conclusion / outcome.** One full target shell supplies an exact ordered odd-integer census through its upper endpoint limit.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-157 — Future endpoint factor-stage coverage

**Evidence class.** Universal exact conditional theorem.

**Theorem / identity / result.** $B\ge\lfloor\sqrt{E_1-3}\rfloor$ suffices to factor all physical endpoints in the complete target $E_1$.

**Domain and hypotheses.** Every even future target $E_1\ge6$, with all primes through the integer bound $B$ determined.

**Method / proof.** Every endpoint $x\le E_1-3$ has all composite-detection primes within the known stage inventory; terminal cofactors certify the complete factorization.

**Conclusion / outcome.** An explicit arithmetic horizon gives constructive future-shell factorization from a finite prime inventory.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-158 — Source-stage prime-square activation

**Evidence class.** Universal exact arithmetic.

**Theorem / identity / result.** $q>B$ the first new prime stage has its first LPF-$q$ composite at $q^2$, realized as upper extremis endpoint for $E_1=q^2+3$.

**Domain and hypotheses.** Every integer stage bound $B\ge2$ and its next prime $q$.

**Method / proof.** The first composite of least prime factor $q$ is $q^2$; position it opposite lower source three.

**Conclusion / outcome.** A constructive activation target for new prime-owner stages is obtained.

**Sources.** [S04](https://drive.google.com/file/d/1hRVT6s0sASJ9HFe-y4xATwDDrmXot2jA/view), [S07](https://drive.google.com/file/d/1zZXpOBDyRrzOb51A4xB0xIfWdzdmtFf_/view), [S08](https://drive.google.com/file/d/1wmnuCUMimfG0KDsTuswbl5dHsNwLIRSm/view).

#### PR-030-159 — Aligned two-outcome cover certificate

**Evidence class.** Universal exact conditional theorem.

**Theorem / identity / result.** $\operatorname{CoverAssignments}(M)\ne\varnothing\iff\mathcal Z\ni M$.

**Domain and hypotheses.** Every $M\ge3$ with the complete physical prime/side certificate definition.

**Method / proof.** Combine the complete-cover equivalence with the counter-midpoint set definition.

**Conclusion / outcome.** Positive and complete-cover set descriptions have exact complementary membership semantics.

**Sources.** [S01](https://drive.google.com/file/d/1l8czm-NB7MrOPUirQuB4869463JW8cw4/view), [S02](https://drive.google.com/file/d/1P_VwK7P5RfKOupkNcWDjPXcelyDd468a/view), [S03](https://drive.google.com/file/d/1mjVnmFWIxoRX3tTPkb1rAmmofE_zRDgD/view), [S09](https://drive.google.com/file/d/1nkz0qUytUyyuesHCwzG3lnwzVq5qzWOF/view), [S10](https://drive.google.com/file/d/1Go7TDrWwc2jnP-JIPd-wgFnlRWVaJb2x/view).

## Independent finite arithmetic audit

**Result:** 1,557,828 recorded bounded assertion and population events; every declared control passed.

The exact trial-division reconstruction covers every $n$ from 2 through 2,000 and every physical endpoint on 998 target shells. Independently recomputed counts include raw and proper endpoint-side hits, radius/prime deduplication, accepted Gate 6 margins, Gate X sphere/congruence signatures, fixed full-slot Twin mod-four balance, and bounded arithmetic-species minima.

**Companion artifacts:** `Batch_030_Independent_Audit.json` and `batch030_arithmetic_audit.py`.

## Evidence classification totals

| Evidence class | Records |
|---|---:|
| Universal exact arithmetic | 105 |
| Certified finite arithmetic | 11 |
| Exact set definition | 7 |
| Universal exact conditional theorem | 10 |
| Exact set and counting definitions | 1 |
| Source-reported formal/finite arithmetic checkpoint | 1 |
| Exact structural definition | 2 |
| Certified finite arithmetic; source and independent rerun | 15 |
| Source-reported finite reconciliation | 5 |
| Source-reported host verification | 2 |
| **Total** | **159** |

**Universal arithmetic conclusion.** Square-root prime-stage factorization and divisor reflection reconstruct all factors for every integer in their stated domains. Fixed-sum MUR geometry, proper prime ownership, residue transport, species minima and conditional capacity inequalities hold for all eligible parameters. Exact finite Gate 8/Gate X populations are preserved with their complete tested carriers.

**Record total:** 159. **Source total:** 10. **Manifest bytes:** 179,655.
