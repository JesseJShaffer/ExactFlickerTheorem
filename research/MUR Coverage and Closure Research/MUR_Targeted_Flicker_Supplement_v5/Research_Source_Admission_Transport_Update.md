## 27 Exact source admission and quantitative cap reduction

This stage adds **49 checked public theorems**, bringing the targeted supplement to **423 across 32 audited modules**. Source-bank admission now has an exact physical increment, an exact usable-cap recurrence, and a quantitative lower estimate obtained from the compiled native correlated-owner construction. The accompanying frame transport gives exact donor turnover and full quotient/remainder carry.

Two operations remain distinct. Admitting another reflected credit source holds the target E=2M, the earlier-owner cutoff and inherited row caps fixed. Moving to another target changes the donor bank, reflected endpoints and potentially the owner horizon. The new results account for each operation without assuming that either has a uniformly positive surplus.

### Exact novelty on the existing physical carrier

For an outer owner p, let Jp be the existing joint owned-cofactor row and XQ the union of proper reflected credits from source bank Q. Admitting a source r adds only

```math
D_{p,r}(Q)=C_{p,r}\setminus X_Q,
\qquad
C_{p,r}=\operatorname{jointProperCredit}(E,L,U,p,r).
```

A credit certifies that a potential loss has a composite reflected endpoint and can be removed from the upper-prime loss bound. The proper square onset remains part of Cpr.

[CreditBankGrowth.lean](MURClosure/CreditBankGrowth.lean) proves the disjoint insertion law

```math
X_{Q\cup\{r\}}=X_Q\sqcup D_{p,r}(Q)
```

and the exact residual balance

```math
|J_p\setminus X_{Q\cup\{r\}}|
+
|D_{p,r}(Q)|
=
|J_p\setminus X_Q|.
```

These identities allow arbitrary finite source banks and automatically give zero novelty for an already-admitted source. The separate interpretation as certified composite credit uses prime sources, as in the existing construction.

### The inherited minimum determines usable gain

Write Np=|Jp∖XQ|, let bp be the inherited collision cap, and let dp=|Dp,r(Q)|. The retained old row cap is min(bp,Np). Existing headroom is

```math
H_p=[N_p-b_p]_+.
```

The exact usable cap reduction is

```math
G_{p,r}=[d_p-H_p]_+.
```

The new proof establishes

```math
\min(b_p,N_p-d_p)+G_{p,r}
=
\min(b_p,N_p).
```

All natural-number subtractions are truncated at zero. Counting a new credit therefore need not give an equal reduction in the retained cap: the reduction begins after the old minimum's headroom is exhausted.

The formula is summed over precisely the existing earlier-owner set. For a fixed target and fixed lower-owner cutoff q*, let B(Q) denote promotionEarlierCreditCap and let G(Q,r) be the summed usable gain. Then

```math
B(Q\cup\{r\})+G(Q,r)=B(Q).
```

For any finite admission list, the intermediate banks and their actual gains telescope:

```math
B(Q_{\mathrm{final}})
+
\sum_i G(Q_i,r_i)
=
B(Q_{\mathrm{initial}}).
```

The Lean definition accumulates each gain against the bank present at that step. It does not subtract overlaps repeatedly or charge the initial headroom again at every stage. The final sum is bounded by the initial cap.

These are exact identities on the stronger retained exact-union cap. The new work preserves that cap throughout source growth.

### Native consecutive-prime admission is exactly a reflected LPF row

[CreditCutoffPromotion.lean](MURClosure/CreditCutoffPromotion.lean) uses the actual native PnPlusOneEvolutionStep. Its fields give consecutive primes u=s.p_next and r=s.p_after, with no prime between them. The complete prime banks satisfy

```math
Q_r=Q_u\cup\{r\}.
```

On the native physical upper-product interval, the new module proves

```math
D_{p,r}(Q_u)
=
\{k\in J_p:
\neg\operatorname{Prime}(2M-pk)
\ \land\
\operatorname{minFac}(2M-pk)=r\}.
```

The generic theorem retains r²≤E−pk explicitly. Its native specialization derives the physical lower bound from the existing product window and uses the composite LPF square bound to obtain the exact owner row. Prime-self positions remain excluded from credit.

The resulting cardinal step is

```math
|X_{Q_r}|
=
|X_{Q_u}|+
|\operatorname{jointComplementOwnerRow}_{p,r}|.
```

There is no independence assumption about divisibility strikes. Contiguous earlier-source coverage removes their overlap exactly through reflected least-factor ownership.

The reflected credit cutoff r and the lower-owner cutoff q* have different roles. The quantitative recurrence keeps q* fixed while extending the reflected credit bank. A later change of owner horizon needs its own accounting.

### A compiled native count producer now feeds the admission gain

The applicable native estimate is [CatalanCorrelatedOwners.lean](https://drive.google.com/file/d/1FA2fn2t3u3-qnNqhpBiiAWyx2F-Q4gi0/view), already in the compiled baseline. Its t11_lower_le_cleanJoint proves a finite lower bound for the clean two-owner cell without assuming a surviving witness or a positive margin.

[CreditAdmissionBound.lean](MURClosure/CreditAdmissionBound.lean) maps each cofactor to its actual lower product k↦pk. The existing owner construction already proves minFac(pk)=p, so the native earlier-lower-source veto term is exactly zero. Only earlier reflected sources remain.

For the incoming source r, define

```math
V_{p,r,t}=
\{k\in C_{p,r}:t\mid E-pk\},
\qquad
F_{p,r}
=
\left[
|C_{p,r}|-
\sum_{\substack{t<r\\t\ {\rm prime}}}|V_{p,r,t}|
\right]_+.
```

The new module proves

```math
F_{p,r}
\le
|\operatorname{jointComplementOwnerRow}_{p,r}|
=
|D_{p,r}(Q_u)|
```

for the native consecutive-prime admission. The original reciprocal carrier and proper square onset are retained. Every reflected veto keeps the native signed phase and gcd compatibility condition:

```math
\gcd(p,t)\mid -E,
\qquad
k\equiv\operatorname{clockPhaseInt}(p,t,-E)
\pmod{\operatorname{clockPeriod}(p,t)}.
```

No global deletion of target-dividing reflected sources is introduced. The gcd guard handles incompatible or resonant strides on the actual physical carrier.

After the inherited headroom is paid, the proved usable floor is

```math
\underline G_{p,r}=[F_{p,r}-H_p]_+
\le G_{p,r}.
```

Summing over the unchanged earlier-owner bank yields the central new quantitative result:

```math
B(Q_r)+\sum_p\underline G_{p,r}\le B(Q_u).
```

This inequality has no positive-surplus or surviving-witness premise. It is an unconditional finite lower estimate for admission gain, under the native carrier and prime-source conditions. The reflected veto sum can still charge an address more than once, so Fpr can be zero. The headroom can also absorb a positive Fpr. Establishing sufficiently large accumulated gain remains the tail obligation.

The native phase identity identifies exact filtered counts. The general clipped clock-count theorem must still be restricted to the joint physical carrier when used to evaluate them; a full-period density is not substituted for those counts.

### What the native promotion review establishes

| Native result | Contribution to this construction |
|---|---|
| Consecutive-prime source rule | Exactly one new source enters the contiguous credit bank |
| Complete-wheel unit and bilateral evolution | Exact full-cycle residue multiplication, with separate clipped-phase laws |
| Native correlated-owner T11 estimate | A finite lower bound for the newly admitted reflected-LPF row, now connected to usable cap gain |
| Local corrected continuance | Its survival conclusion retains an explicit segment surplus premise |
| Universal prime-pair coset promotion | Produces arbitrarily large targets in a residue class; a prescribed target still needs its own count comparison |

The source crosswalk is included as Verification/CreditAdmissionSourceCrosswalk.md in the [supplement](https://chatgpt.com/library?file_id=libfile_3c26f6b8bd048191bb2debeab2d3e7fb&account_id=personal). It preserves the native residual reduction and distinguishes existing count producers from conditional survival statements.

## 28 Exact transport between physical MUR frames

[MURFrameTransport.lean](MURClosure/MURFrameTransport.lean) treats an arbitrary natural step M→M+d on the actual upper-prime bank DM=(M,2M−3]∩Primes. Its retained, removed and newborn banks have exact clipped intervals.

| Bank | Physical prime interval |
|---|---|
| Retained | M+d < g ≤ 2M−3 |
| Removed | M < g ≤ min(2M−3,M+d) |
| Newborn | max(2M−3,M+d) < g ≤ 2(M+d)−3 |

The old and new banks split into disjoint parts, giving

```math
|D_{M+d}|+|\mathrm{Removed}|
=
|D_M|+|\mathrm{Newborn}|.
```

The exact cardinalities are

```math
|\mathrm{Retained}|=\pi(2M-3)-\pi(M+d),
```

```math
|\mathrm{Removed}|=
\pi(\min(2M-3,M+d))-\pi(M),
```

```math
|\mathrm{Newborn}|=
\pi(2(M+d)-3)-\pi(\max(2M-3,M+d)).
```

These are natural-number differences, so empty overlap is handled by truncation. The formulas hold for every natural d≥0 and M≥3, including steps for which the two physical windows are disjoint.

Removal from this strict upper bank is a window event. It is not a compositeness assertion or a claim that the donor cannot participate in another pair.

### Retaining the upper donor fixes the transport direction

For a retained physical prime donor g, let ρ=g−M and a=2M−g. The new frame satisfies

```math
\rho>d,
\qquad
\rho_{\mathrm{new}}=g-(M+d)=\rho-d,
\qquad
\rho_{\mathrm{new}}+d=\rho,
```

and

```math
a_{\mathrm{new}}=2(M+d)-g=a+2d.
```

The translated radius belongs to the actual new native radius bank. Its map is injective on retained donors, and its image has exactly the retained donor count.

This is the fixed-upper-donor transport. The earlier fixed-lower-endpoint construction has a different radius direction because it preserves a different physical endpoint. Each formula keeps its endpoint convention explicit.

### Full modular signatures carry with the physical endpoint

For every positive modulus q, including prime-power instances, the module proves

```math
\left\lfloor\frac{a+2d}{q}\right\rfloor
=
\left\lfloor\frac aq\right\rfloor
+
\left\lfloor\frac{(a\bmod q)+2d}{q}\right\rfloor,
```

```math
(a+2d)\bmod q=((a\bmod q)+2d)\bmod q.
```

The proper-source signature retains both the translated phase and the square onset:

```math
q^2\le a_{\mathrm{new}}\ \land\ q\mid a_{\mathrm{new}}
\quad\Longleftrightarrow\quad
q^2\le a+2d\ \land\
((a\bmod q)+2d)\bmod q=0.
```

These identities preserve the complete quotient/remainder information needed by the physical modular coordinate system. They do not assume that lower-endpoint ownership persists across the step.

For a positive native frame parameter, the final transport theorem proves

```math
a+2d\in\operatorname{frameWinners}(A,2(M+d))
\quad\Longleftrightarrow\quad
\operatorname{Prime}(a+2d)
```

on a retained upper donor. Its upper primality and frame bounds are established by membership. Primality of the shifted lower endpoint remains the condition to be established; old lower primality is not an input or a substitute.

The physical coordinate transport and its cardinal preservation are now checked. Comparing Cayley angular or gap energy across the changing midpoint remains separate; no cross-frame energy monotonicity follows merely from translating the retained radii.

### The remaining quantitative proof task

The next construction can use the new identities in one explicit ledger: at each physical frame, admit reflected sources with their proved usable gain; between frames, account for exact donor births and removals, altered lower-endpoint signatures, and any changed owner horizon.

A complete tail producer must prescribe a source-bank policy and establish enough accumulated gain to make the native capacity comparison strict on the required residual targets. It can use stronger bounds on the same first-owner cells and the already retained larger-bank exact-union construction. The alternative energy route still needs an independent bound on the complete obstruction catalog that produces a strict energy deficit.

The previously established fixed-Q≤31 ceiling remains unchanged. This continuation adds formal admission and transport laws; it introduces no new numerical experiment or improved finite margin claim.

Bisection retains the compiled finite range and the native easy branches. The residual reduction remains 4≤M with composite M and composite 2M−3; its native theorem derives M≥6. No extra M≥129 assumption is inserted. A uniform producer must cover the required residual tail after the certified range and applicable wave reductions.

### Verification ledger

| New module | Checked public theorems | Result |
|---|---:|---|
| [CreditBankGrowth.lean](MURClosure/CreditBankGrowth.lean) | 17 | Physical novelty, exact headroom-adjusted cap gain, and finite-path telescoping |
| [CreditCutoffPromotion.lean](MURClosure/CreditCutoffPromotion.lean) | 6 | Native successor cutoff and exact reflected-LPF admission |
| [CreditAdmissionBound.lean](MURClosure/CreditAdmissionBound.lean) | 8 | Native T11 lower estimate and summed quantitative cap reduction |
| [MURFrameTransport.lean](MURClosure/MURFrameTransport.lean) | 18 | Exact donor turnover, reversible retained radii and complete modular carry |
| This stage | 49 | Total supplement inventory now 423 public theorems across 32 audited modules |

All 49 new public theorems passed warnings-as-errors compilation, complete public axiom audits and independent leanchecker replay. The admission audit additionally checks the two selected native T11 declarations. The audited foundations are restricted to propext, Classical.choice and Quot.sound. The new sources contain no prohibited placeholders, decision shortcuts, added axioms or resource overrides.

The preceding 374 checked public theorems and the 141-module native baseline remain unchanged. The selected new proofs are formally verified; uniform capacity or energy separation remains open.

The compiled prefix remains E≤4,194,304. The newer E≤223,093,290 claim and the wider current factorial Wave-0 sibling sources retain source-inspected status. The historical full_MUR_success body remains unavailable, and its reported sorryAx dependency has not been independently cleared.

The [updated supplement](https://chatgpt.com/library?file_id=libfile_3c26f6b8bd048191bb2debeab2d3e7fb&account_id=personal) contains the complete new sources, source crosswalk, audits and preserved preceding construction. The [verification receipt](https://chatgpt.com/library?file_id=libfile_2eb293a1c4ac8191848c551867f354d0&account_id=personal) records the theorem inventories and separate evidence levels.
