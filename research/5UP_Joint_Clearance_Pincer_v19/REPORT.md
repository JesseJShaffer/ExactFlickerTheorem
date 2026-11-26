# 5UP v19 — Joint Clearance Pincer and Signed Residual Convergence

## Scope and status

This pass extends v18 on the same five selected binding narrow-return cells, 9! through 13!, with one physical bisection and the inherited mod-420 / source-11 conditioning. It does not increase the benchmark scale, prove all-scale positivity, or change the protected J1 recycled two-endpoint path. The narrow-return bank is the separately guarded Burau route. No Lean source was edited or compiled. The arithmetic certificate uses the prior native prime alphabet, known lower donors, and the narrow rough-product catalog; no upper prime labels enter it. The optional direct divisibility audit runs after the moment construction. The new local error pincer and telescoping identity are unconditional under their stated hypotheses; the aggregate all-scale residual bound remains open.

## 1. Exact complete-period pair potential

On a fixed cell E_t=e+h*t, 0<=t<J, use z=floor(sqrt(E_max/2))+1, b=floor((E_min-3)/z), and Q=primes in [z,b]. The reflected upper clip has lower endpoint > E_max/2, so all earlier prime clocks p<z are square-active throughout. Require the v18 clip checks, including upper endpoint <z^3 and diameter <2z. Remove donors failing locked clocks p|h. Let A be this fixed bank and P the remaining distinct external earlier primes, coprime to h. All these primes exceed 2 in the tested path. Let d_P=product_{p in P}(p-1)/p and w_P(a,b)=product_{p in P}(p-2+[p|(a-b)])/p. Include ordered pairs, diagonal included (w(a,a)=d_P). CRT gives the complete-period first and second clearance means f_P(A)=|A|d_P and g_P(A)=sum_{a,b in A} w_P(a,b). These are period means, not a density assumption on physical clips.

Fix a positive integer center c before reading the clipped reserve. Define the complete-period centered potential F_P(A;c)=g_P(A)-2c f_P(A)+c^2. This is the average squared deviation of earlier clearance from c. Its nonnegativity follows from that interpretation. Choose c by rounded complete-period first mean in the implementation (using enclosing integer products). No assumption that the complete-period mean equals the clipped mean.

## 2. Exact conditional promotion and joint histogram

For next p in P, set T=P\{p}, A_u={a in A:a mod p != u}. Uniformly over the p children, each donor survives p-1 phases and each ordered pair survives p-2+[p|(a-b)] phases. Therefore

    F_P(A;c) = (1/p) sum_u F_T(A_u;c).

This identity retains every pair collision and has no independence assumption on physical donors. The same identity holds separately for f,g. Set W_u=F_T(A_u;c). For an arbitrary symmetric ordered-pair weight matrix w_T, let g=sum_{a,b}w_T(a,b), row_u=sum_{a mod p=u,b in A} w_T(a,b), inner_u=sum_{a mod p=b mod p=u}w_T(a,b). Then g_T(A_u)=g-2 row_u+inner_u. The first potential is f_T(A_u)=d_T(|A|-h_u), where h_u is the donor histogram. This is a collective parent-slot calculation, not an independent maximum of each slot. It can be formed from pair separation weights by physical quotient/residual, without materializing the enormous full period.

The implementation encloses the full rational products on scale 10^9, rounding lower bounds down and upper bounds up after every positive factor. For nonzero difference d, w_T(d)=product((p-2)/p)*product_{p|d}((p-1)/(p-2)); diagonal is computed separately. It uses a bounded difference table and sums nonnegative pair weights over surviving pairs. Row-sum subtraction is performed within the same lower or upper weight matrix, so each resulting sum still encloses the corresponding true sum; no independent subtraction of mismatched endpoints. Explicit int64 sum guard for tested banks. c is a chosen integer, not an inferred exact mean. All error endpoints subsequently use Python integer arithmetic.

## 3. Exact clipped residual pincer

Write J=kp+s, 0<=s<p. The physical residue u_t=(e+h*t) mod p visits each phase k times plus the s-phase cyclic arc I={u_0,...,u_{s-1}}. The signed discrepancy between the actual phase-weighted child potential and its full-period expectation is

    epsilon = sum_{u in I} W_u - (s/p) sum_u W_u.

Complete periods contribute zero to this discrepancy. For 0<s<p,

    epsilon = s(p-s)/p * (mean_I W - mean_{not I} W).

Hence |epsilon| <= s(p-s)/p * (max W-min W). This is sharp among arbitrary real weights in the given range. It is zero when s=0. A sharper uniform bound for fixed weights and stride is obtained by taking the maximum over cyclic arcs of length s in the order u=h*j mod p. Define the zero-sum antiderivative Psi(v)=sum_{j<v}(W_{h*j mod p}-mean W). Extend Psi periodically. Then epsilon=Psi(start+s)-Psi(start), bounded by osc(Psi), or by the sharper fixed-s cyclic arc maximum. This is an exact discrete pincer, not a bound based on independent per-congruence errors. For interval-valued W, compute the cyclic upper bound with positive coefficients on upper endpoints and negative on lower endpoints, and conversely for lower. Intersect the result with the oscillation envelope. For a fixed bank, stride, center, and next source, discrepancies are additive under adjacent physical cuts: the interior boundary cancels. With a new expanded bank, recompute the mixed pair terms rather than reuse the old potential unchanged.

## 4. Full prefix telescoping and terminal residual

For a prefix conductor, each parent residue track has a physical first lag e_r, stride h_r, length J_r and a retained bank A_r. The preceding phase-mean identity holds at every node. Its clipped error is the cyclic pincer above with its actual local start and stride. Sum the local errors across a disjoint prefix-refinement level. By induction, for a finite prefix tree cut at any depth,

    sum_leaf J_leaf F_remaining(A_leaf;c)
      = J_root F_all(A_root;c) + sum_internal epsilon_node.

If every early source is eventually applied, F_empty(A;c)=(|A|-c)^2. The resulting sum is the exact early centered energy. No physical cutoff is omitted. If stopped before all sources, add the signed remaining-tail error: actual early energy minus the leaf reference sum. The proof is a telescoping sum of child potential differences. It is not legitimate to set the remaining-tail error to zero merely because the conductor exceeds J. In a singleton cell, later clocks may still remove all donors.

The current numerical implementation exposes the first external source p=11 or 13 as a separate interval-enclosed pincer, and computes the remaining tail difference using exact signed CRT moment arithmetic inherited from v18. It does not claim to estimate that residual independently of the full early moments. The general multiple-stage identity is checked independently using exact rational small examples: 1080 telescoping checks, 990 fixed-bank physical cuts, and 6012 cyclic residual bound cases.

## 5. Existing least-active-pivot source home (not a new sieve)

Actual mounted FirstPivotMobiusEngineArchiveImport.lean contains sum_coprime_eq_mobius_conductors, exact_low_plus_site_tails, sum_site_tails_eq_sum_groupedPivotTail, r027_grouped_pivot_tail_eq_crt_ledger, r027_charge_hierarchy, r027_exact_gap_identity. For the first moment use the domain of (t,a), f_1=E_t-a. For ordered second moment use (t,a,b), f_2=(E_t-a)(E_t-b). All factors are positive on the legal carrier. Joint clearance equals coprimality of f_2 with the early source product. The existing theorem is on Finset Nat; use an injective finite tuple encoding or generalize its domain argument. Its exact grouped pivot identity can supply both moments on a common conductor threshold D. If L_i is the low-conductor contribution and T_i(p) is the exact signed grouped-pivot tail of the i-th moment, then

    E_early(c)=J c^2+L_2-2c L_1+sum_p [T_2(p)-2c T_1(p)].

A sufficient upper bound charges max(0,T_2(p)-2c T_1(p)) only AFTER coupling these signed terms at each pivot. This is no worse than independently charging max(0,T_2(p))+2c max(0,-T_1(p)). To compare to the full-period potential, apply the same decomposition to the periodic reference and subtract the corresponding grouped terms, keeping the rational scale exact. This is the source-backed symbolic route for a one-sided uniform tail estimate. It is a derived recommendation, not implemented in this pass as an independent tail bound, and not newly compiled. In particular no pointwise positivity premise or parity-survival assumption may be used to bound the pivot tail.

## 6. Late catalog, offset clocks, and strict failure condition

Let P(t) be early-clear donor count and H(t) the late rough-product hits on that bank. Each late product has all factors >=z and clears the earlier clocks, hence H<=P. Use the unfiltered narrow product catalog; primitive loss is absorbed because a|E implies a|(E-a)>a. Product uniqueness and exact GPF placement are retained. The actual screened return count is R=P-H. For the fixed center,

    E_final(c)=sum(P-c)^2 + sum H^2 - 2 sum P H + 2c sum H.

The final three terms are signed late energy, not independent maxima. They are computed by exact singleton and progression intersections. Alternative independent norm bound is |R(t)-c|<=floor(sqrt(E_early))+floor(sqrt(sum H^2)); if K is a valid per-lag late capacity, sum H^2<=K sum H. This alternative is weaker but can use an independently supplied late budget. Keep all source depth labels and pseudo-clock offsets in the actual FTDM carrier: for a depth p^e on stride h_r, return period p^e/gcd(h_r,p^e); nested depth pulses are not new physical losses. The code uses their guarded distinct-prime obstruction projection, not a new full RSC/pseudo RSC decoding of every earlier composite. No novel quantitative bound from the pseudo clock is claimed here. G0.4 dense-tail disjointness is used only after dense clearance, never to remove the final square screen.

If a failed point exists, R(t0)=0 forces E_final(c)>=c^2. More strongly R(t)>=max(0,c-floor(sqrt(upper_energy))). For a proper uniform proof, it suffices to establish for every legal cell:

    J F_all(A;c) + upper_signed_prefix_error + upper_signed_tail_error
       + upper_signed_late_energy < c^2.

All upper bounds must be jointly valid for that cell, not estimated from measured successful targets. This is a sufficient condition. Complete-period positivity alone is not sufficient; error may consume the margin. Optimize c only from prior certified information or take a portfolio of valid bounds. The older centered-moment receiver remains stronger on these binding cells.

## 7. Audited results and limitations

See summary.csv for root and first physical split. The five binding cells contain 200 distinct targets; 400 incidences after counting root and split twice; 75 phase records. All fixed reference center certificates are positive (even when using the one-stage cyclic envelope with the actual remaining-tail residual). Complete-period reference alone satisfies its energy threshold on these finite phase records, but is not a sound clipped certificate. All 66 nonzero remainder records have a strictly tighter cyclic envelope than the oscillation bound. Remaining-tail residual is strictly negative on 7/75 and positive on 68/75 (interval bounds); do not discard its sign or assume it is small. Its upper ratio to periodic main can exceed 8 on these records. For the binding fixed-center 13! root phase 6: E0=7005398408, J=13 on stride 4620, n=1448, c=356, next source 13. One complete phase cycle gives prefix error exactly zero. Periodic energy in [4671.181642696,4853.897643796]; exact early energy 30754; residual in [25900.102356204,26082.818357304]; signed late energy 23233; final energy 53987. Conservative interval upper 54169.7160011, less than c^2=126736. Reference floor 124; exact centered floor 236 on this child; actual 269. Across root phase children centered minimum 227, reference minimum 124, actual minimum 266. After physical split reference min 164, centered 245, actual 266. Inherited v15 259 remains stronger. No independent uniform tail estimate was obtained. The report does not count previous finite results as a proof.

## 8. Source-home integration

Actual mounted files inspected: PnPlusOneFlickerEvolution.lean (transported_flicker_roots_and_bilateral_pn1_continuance); FirstPivotMobiusEngineArchiveImport.lean (grouped-pivot identities above); TargetEnvelopeBisection.lean (gridCut_inside, productEnvelope_mono, bisectProductCap_sound, bisectProductCap_complete); OwnerPersistenceAndCenteredReplayCover.lean (exact_step_conservation_and_disjoint_lpf_partition); v18's exact signed clock implementation. Reuse these and the existing PseudoFTDM/ExactFTDM decoders; proposed connectors, not compiled: conditional_pair_clearance_potential_mean, clipped_phase_arc_error_pincer, prefix_potential_residual_telescoping, centered_grouped_pivot_tail_cap, late_catalog_centered_energy_transport. Bisection completeness requires the pointwise cap; it does not prove it. Preserve protected route and narrow-return route separately. No new axioms, sorry, decide/native_decide, or disguised closure hypotheses in the mathematical derivations. No Lean toolchain available in the current container.

## Reproduce

    OPENBLAS_NUM_THREADS=1 python clearance.py --audit
    python pincer_audit.py

Omit --audit to run prospective arithmetic only. The script imports the retained v18 progression arithmetic and native_v07_reference.py. The input v15_cells.csv selects the historical binding cells by prior portfolio minima, not by new upper prime labels. No resource overrides. All interval energies in clearance.csv use denominator den=p*10^9; actual early/late/final energies and cardinalities are integers. Reference floors use the conservative signed interval upper; cyclic_reference_floor and separated_late_floor in summary.csv are postprocessed from the same arithmetic columns. See clearance.py for source guards.
