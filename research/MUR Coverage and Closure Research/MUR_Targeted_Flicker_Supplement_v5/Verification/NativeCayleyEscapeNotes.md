# Native upper-radius bank and Cayley escape

`MURClosure.NativeCayleyEscape` closes the identification step between the generic finite-bank energy theorem and the actual native upper-prime bank. The definitions and proofs use `UpperRasterMUR` and the verified `CayleyChordEnergy`; wider current-source geometry modules are not imported or reclassified as replayed.

## The actual physical bank

For `M≥3`, the definition is exactly

\[
R_M=\{g-M:g\in\operatorname{murUpperPrimeBank}(A,M)\}.
\]

`mem_nativeCayleyUpperRadii` proves

\[
r\in R_M\iff 0<r\;\land\;r\le M-3\;\land\;\operatorname{Prime}(M+r).
\]

The translation is injective on the upper bank because all of its donors exceed `M`. Hence `card_nativeCayleyUpperRadii` proves the exact inclusive prime-count formula

\[
|R_M|=\pi(2M-3)-\pi(M).
\]

This is the existing native FTDM prime supply in radius coordinates. It is not an enlarged continuum carrier or an independently postulated set of circle addresses.

## The complete obstruction catalog

The second definition is the actual filter

\[
C_M=\{r\in R_M:\neg\operatorname{Prime}(M-r)\}.
\]

Its membership theorem retains the complete radius interval and prime upper endpoint. It has no semiprime restriction, omitted composite rank, or additional source cutoff. Because `r≤M−3`, every reflected endpoint in this catalog is at least three.

For `A>0`, `mem_nativeCayleyEscape` proves

\[
r\in R_M\setminus C_M
\iff 0<r\;\land\;r\le M-3\;\land\;
M-r\in\operatorname{frameWinners}(A,2M).
\]

The proof uses the actual native `mem_frameWinners` characterization and the guarded reflection identity `2M−(M−r)=M+r`. Thus no separate claim identifying an arbitrary covering catalog with native obstructions is needed in the final receiver.

## The exact conditional energy receiver

For `M≥6`, use the common sentinels `lo=0` and `hi=M−2`. Every bank radius is strictly between them, since `0<r≤M−3`. Neither sentinel is added to the counted bank. The upper sentinel still allows the physical radius `M−3`, whose reflected endpoint is the prime three, while the midpoint radius zero remains excluded by the original strict upper bank.

The new theorem `nativeCayley_energy_deficit_escape` takes exactly the explicit inequality

\[
\operatorname{energy}_{M,0,M-2}(R_M)
 <\operatorname{energy}_{M,0,M-2}(C_M).
\]

It concludes that some original `r∈R_M` has both `Prime(M+r)` and `Prime(M−r)`, with `M−r∈frameWinners A (2M)` and `M−r<M`. The compact corollary `nativeCayley_energy_deficit_winner` returns the native lower-coordinate witness directly.

The receiver does not generate this strict inequality. In particular, defining the exact obstruction catalog through reflected primality is an exact specification, not a newly independent way to evaluate or bound that catalog for every target. A later arithmetic, owner-ledger, or energy estimate must prove the comparison. The current result removes the generic-bank identification obligation while leaving the quantitative positivity obligation explicit.

## Verification and limits

The six public declarations are the radius membership theorem, exact supply cardinality, obstruction membership, native escape equivalence, detailed energy escape theorem, and compact native-winner theorem. The receipt `NativeCayleyEscapeVerification.json` records strict compilation, the complete public axiom audit, independent kernel replay, and exact source identity. The audit source, runner, logs, and `NativeCayleyEscapeSources.json` provide reproducibility and provenance.

No full-Pven ledger theorem was duplicated. The exact obstruction definition covers all reflected nonprimes, while its existing LPF/cardinality decomposition remains in the already verified native ledger modules. No all-target positive deficit, new stationary-action model, higher-harmonic injectivity, or wider current-source replay is asserted.
