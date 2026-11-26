# Exact MUR transport with a fixed upper prime donor

## The physical convention

`MURClosure.MURFrameTransport` keeps the upper prime donor `g` at the same integer address while the midpoint changes from `M` to `M+d`. Both midpoints remain explicit. This is different from holding the lower endpoint fixed: the fixed-upper-donor radius changes from `rho=g−M` to `rho−d`, while the reflected lower endpoint changes from `a=2M−g` to `a+2d`.

All bank definitions and partition/count results permit every natural `d`, under `M≥3`. No small-step or overlapping-window assumption is needed. The native-winner equivalence additionally requires the usual `A>0` frame guard.

## Exact retained, removed, and newborn banks

Let

\[
D_M=\{g\text{ prime}:M<g\le2M-3\},\qquad
D_{M+d}=\{g\text{ prime}:M+d<g\le2(M+d)-3\}.
\]

These are the existing native `murUpperPrimeBank` sets. The new definitions are their actual intersection and differences:

\[
R=D_M\cap D_{M+d},\quad
X=D_M\setminus D_{M+d},\quad
N=D_{M+d}\setminus D_M.
\]

The membership theorems identify the exact clipped windows:

| Bank | Exact prime window |
|---|---|
| Retained `R` | `M+d < g ≤ 2M−3` |
| Removed `X` | `M < g ≤ min(2M−3,M+d)` |
| Newborn `N` | `max(2M−3,M+d) < g ≤ 2(M+d)−3` |

The module proves disjoint partitions `D_M=R∪X` and `D_(M+d)=R∪N`. Their exact cardinal balance is

\[
|D_{M+d}|+|X|=|D_M|+|N|.
\]

The exact prime-count formulas are

\[
|R|=\pi(2M-3)-\pi(M+d),
\]

\[
|X|=\pi(\min(2M-3,M+d))-\pi(M),
\]

\[
|N|=\pi(2(M+d)-3)-\pi(\max(2M-3,M+d)).
\]

Subtraction is natural-number truncation, matching empty prime intervals. Thus the retained formula still applies when `M+d≥2M−3` and there is no overlap. At `d=0`, the intersection is the original bank and both differences are empty by the definitions. No asymptotic prime estimate is used.

Removal means departure from this strict upper window, not loss of primality. A prime donor reaching `g=M+d` is at the new midpoint and is removed from the strict upper bank even if it forms the diagonal prime pair. A donor crossing farther below the midpoint changes its orientation. Likewise a newborn upper prime does not automatically have a prime reflected endpoint.

## Radius transport and cardinality

The exact retained old-radius bank is

\[
\{g-M:g\in R\}
=\{\rho\in\operatorname{nativeCayleyUpperRadii}(A,M):d<\rho\}.
\]

For each retained `g`, the module proves

\[
d<g-M,
\qquad
g-(M+d)=(g-M)-d,
\qquad
[g-(M+d)]+d=g-M.
\]

The new radius is proved to belong to the actual new-frame native radius bank. The map `g↦g−(M+d)` is injective on retained donors. The two-step radius image—first form the old retained radii, then subtract `d`—equals the direct new-frame radius image, and its cardinality is exactly `|R|`.

This guards against a genuine truncation issue: subtracting `d` from every old natural radius would collapse all radii `rho≤d` to zero. Those addresses are precisely outside the retained domain. The proven injectivity and cardinality statement applies to the correctly clipped retained bank.

## Reflected endpoint and complete modular carry

For the same retained donor,

\[
2(M+d)-g=(2M-g)+2d=a+2d.
\]

At every positive natural modulus `q`, `retained_lower_div_mod_carry` proves both parts of the exact signature:

\[
\left\lfloor\frac{a+2d}{q}\right\rfloor
=\left\lfloor\frac aq\right\rfloor
 +\left\lfloor\frac{(a\bmod q)+2d}{q}\right\rfloor,
\]

\[
(a+2d)\bmod q=((a\bmod q)+2d)\bmod q.
\]

The added quotient term retains every crossing, including steps spanning several whole periods. The theorem is valid for all positive moduli, so it can be instantiated at prime powers as well as primes. The upper address `g` itself is unchanged.

For a prime source, the proper onset must also be kept. The module's exact `retained_lower_proper_strike_iff` retains that guard explicitly:

\[
q^2\le2(M+d)-g\ \land\ q\mid2(M+d)-g
\]

if and only if

\[
q^2\le a+2d\ \land\ ((a\bmod q)+2d)\bmod q=0.
\]

The identity itself is proved for every positive natural `q`; interpreting `q` as a prime source uses the original native source convention. Prime-power remainder transport does not replace the source's proper-onset or valuation rules. Target resonance, least-prime ownership, and the active owner cutoff can change with the new frame; none is silently declared invariant.

## What is proved about the next native winner

`retained_new_winner_iff_shifted_lower_prime` proves the exact condition

\[
a+2d\in\operatorname{frameWinners}(A,2(M+d))
\iff\operatorname{Prime}(a+2d)
\]

for a retained upper prime donor and `A>0`. The interval and upper-primality requirements come from the actual new native bank. No premise says the old lower endpoint is prime, and no claim says old lower primality persists. To prove renewal or a positive count in the new frame, an application still needs a proved bound or primality/ownership argument for the shifted lower endpoints, together with the exact newborn/removed bank terms.

This module supplies physical turnover and the complete per-modulus arithmetic transport needed for that next step. It does not assert a uniform positive margin, monotonicity of paired-winner counts, or a cross-frame energy monotonicity law. No moving-circle model or normalization that discards the midpoint is introduced.

## Verification and provenance

The module has 18 public theorems and three bank definitions. The receipt `MURFrameTransportVerification.json` records strict compilation, the complete public axiom audit, independent kernel replay, and exact source identity. The dedicated audit source, runner, logs, and `MURFrameTransportSources.json` provide the reproducibility evidence and unchanged dependency hashes.

Only the new module and its dedicated evidence files were written. Previously verified proof modules and native sources remain unchanged; no wider current-source module is newly claimed as replayed.
