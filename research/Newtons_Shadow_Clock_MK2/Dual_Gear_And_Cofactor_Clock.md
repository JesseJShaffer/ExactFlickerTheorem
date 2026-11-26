# Dual-gear returns and cofactor credits

Use the original [v06 dual gears](../rank2_spatial_gap_bound/06_dual_fibonacci_gear_lucas_gap_audit.py), [v07 First Incidence audit](../rank2_spatial_gap_bound/07_first_incidence_burau_capacity_predictor.py), [v08 phase ranking](../rank2_spatial_gap_bound/08_gate1_w210_analytic_vs_hl_audit.py), and [DualClock FTDM v0.4](../5UP_Stage11_DualClock_FTDM_G6_v0_4_Package/5UP_Stage11_DualClock_FTDM_G6_Findings_v0_4.md). The v07 sample checked 51 first-incidence anchors in its specified disjoint index bands, with the largest first escape index 6. This is finite evidence. The greedy v07 coverage computation provides a feasible cover estimate, and the v08 expected-event scores are search rankings. Rigorous first-incidence floors require physical exclusion of earlier starts, with endpoint and interior guards.

## Anchor restrictions for four-step returns

**Unconditional deduction.** Use \(X_n=p_0+AF_n\) and \(Y_n=p_0+AF_n^2\) on the original clips. Retain both canonical gear updates, including the square gear’s intermediate \(F_nF_{n+1}\) state. At \(A\equiv6\bmod12\) the two coordinates agree mod 12 at each common index, with rail shifts \(0,6,6\) repeating every three indices. The outer MUR transition still selects the minus-minus, mixed, or plus-plus coupling.

Suppose \(q\ge5\) is prime, \(q\nmid A\), and \(q^e\mid Y_n,Y_{n+4}\) with \(e\ge1\). Write \(a=F_n\), \(b=F_{n+1}\), \(c=F_{n+4}=2a+3b\), and \(\epsilon=(-1)^n\). Use the [canonical Cassini identity](../../FlickerWaveform/Evolution/FibonacciGearTransitions.lean) and the [four-step Lucas factorization](../../FlickerWaveform/Evolution/LucasLimiters.lean). They give

\[
b^2-ab-a^2=\epsilon,\qquad
c^2-a^2=3(a+b)(a+3b).
\]

The factors \(a+b\) and \(a+3b\) cannot both vanish modulo \(q\), since consecutive Fibonacci numbers are coprime and \(q\ge5\). The full prime power therefore divides one factor.

- If \(q^e\mid a+b=F_{n+2}\), then \(c\equiv-a\) and \(a^2\equiv\epsilon\pmod{q^e}\). The return requires \(q^e\mid p_0+\epsilon A\).
- If \(q^e\mid a+3b=L_{n+2}\), then \(c\equiv a\) and \(5a^2\equiv-9\epsilon\pmod{q^e}\). The return requires \(q^e\mid 5p_0-9\epsilon A\).

For each fixed anchor and parity, these are two tests on the candidate owner before reading the particular gear locations. If an owner fails both tests, it cannot hit two adjacent sampled positions in its four-step square chain. A chain of \(m\) clipped samples with consecutive indices spaced by four then has at most \(\lceil m/2\rceil\) hits from that owner and depth. Onset, first ownership, and physical cofactor clipping still apply to the retained hits.

**Unconditional tandem exclusion.** If the same source and depth also divide both linear positions \(X_n,X_{n+4}\), then \(c\equiv a\) and \(a^2\equiv a\pmod{q^e}\). The case \(a\equiv0\) would force \(b\equiv0\bmod q\). The remaining case is \(a\equiv1\pmod{q^e}\), which forces \(q^e\mid 5+9\epsilon\). The only possibility is \(q=7,e=1,n\) even, with \(p_0\equiv-A\bmod7\). At \(A=210\), 7 is already absorbed, so no external owner can strike all four positions. The exception can occur at \(A=30,p_0=19,n=18\), with four distinct positions and true first owner 7 at each one.

Across the saved 51 anchors and 255 four-step comparisons, the square-onset horizon allows 16,297 potential source-repeat events. The anchor test leaves 416, and the Lucas-factor test leaves 40. Direct guarded reads find 22 repeats. There are still 35 cases where all four positions are composite. One uses \(p_0=139,n=3,A=210\), with first owners \(13,11,19,11\) in order \(X_n,Y_n,X_{n+4},Y_{n+4}\). Retain the missing step from sparse gear comparisons to uniform full-lag coverage.

## Cofactor-wheel credits on a J1 donor bank

**Unconditional specialization.** Fix a physical lower-prime bank \(F\) and legal reflected upper clip with ceiling \(B\). Let \(z\) satisfy \(B<(z+1)^3\), and let \(F_z\) be the remaining donors after the complete early-owner screen through \(z\). Use the native square-cutoff horizon and let \(q\) range over primes \(z<q\le\lfloor\sqrt B\rfloor\). Within this explicitly screened subcarrier, each residual composite is uniquely \(qu\) with primes \(q\le u\). Equality \(q=u\) is allowed on the J1 carrier. For the prospective catalog count candidate pairs \((q,u)\) with \(q\le u,\ E-qu\in F\), the original clip and rail restrictions, and \(\gcd(u,W)=1\). Every prime divisor of \(W\) is at most \(z\).

A prime candidate cofactor gives one true owned hit on \(F_z\). A composite candidate satisfies \(u\le B/q<(z+1)^2\), hence its least prime factor is at most \(z\). These candidates are the recoverable ghost counts. On these exact physical donor sites the prospective count equals true owner hits plus ghost **pairs**. A widened lower catalog can introduce extra slack, and multiple ghost pairs can share one physical product. The positive-margin certificate uses

\[
|F_z|- \sum_q U_W(q)\ \le\ W(E).
\]

An added cofactor prime through \(z\) decreases the candidate budget by exactly the number of newly excluded cofactor pairs. The cofactor upgrade, higher-owner resolution, and disjoint spatial partition are separate operations. The bound can join the tilewise forest portfolio once both ceilings refer to the same witness population.

**Binding-case replay.** At E04 target \(3{,}936{,}508\), take the 52,557 lower donors on the compatible minus rails before early absorption. Screening through 11 recovers exactly the 29,572-donor archived bank. The native upper clip is \([2{,}122{,}127,3{,}573{,}611]\) and \(z=152\). The complete early screen leaves 15,233 donors. Late owner fibers contain 6,083 true hits, giving 9,150 witnesses by independent verification.

| Cofactor wheel | Ghost pairs | Prospective witness floor |
|---:|---:|---:|
| 210 | 6,548 | 2,602 |
| 2,310 | 5,302 | 3,848 |
| 30,030 | 4,348 | 4,802 |
| 510,510 | 3,713 | 5,437 |

The 2,310 wheel already accounts for the archived early absorption on the cofactor side. The next two screens remove 954 and 635 ghost pairs respectively. These floors apply to one binding target. The previously recorded forest floor applies over the 157-lag branch.

## Legendre guardrail and research order

At \(S=10{,}561\) the fixed eight mod-210 rail/half-shell certificates have maximum margin zero. The existing adaptive quarter-shell R7 certificate has margin \(+5\), and mod 2,310 gives a whole-shell margin \(+91\). Preserve this failed sufficient condition in any G6 transfer.

Continue from the native gear/Burau placement, then compute clipped owner-return capacities on each of the six MUR families. Apply early cofactor exclusions on the actual physical tile before taking the worst lag. For First Incidence use the ranked phases as a search order and retain checked earlier-start exclusions. A uniform proof still needs a covering argument on the original MUR lag interval together with a bound on distinct-owner handoffs.

[Reproducible replay](replay_dual_gear_and_cofactor.py) · [Saved results](dual_gear_and_cofactor_replay.json)
