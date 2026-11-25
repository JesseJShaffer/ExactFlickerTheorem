# Independent review of joint placement and anchored counts

## Scope and conclusion

This is a read-only mathematical review of the compiled task-owned sources
`MURClosure/JointPlacementCredit.lean`,
`MURClosure/AnchoredCosetBisection.lean`,
`MURClosure/FractionalFrameShear.lean`, and
`MURClosure/FullWaveGap.lean`. No new test or compilation was performed for
this review. The individual module audits are separate evidence.

The joint-credit inequalities are sound under their stated hypotheses.
No subtraction or coverage defect was identified. Exact accounting and
promotion interfaces still require a quantitative producer of a uniform
strict margin.

## Credit subtraction

For each outer owner p, the source proves L_p + R_p = J_p and C_p ≤ R_p:
actual aligned losses plus rejected reflected placements exhaust the true
joint placement set, and the credited union is a subset of the rejected set.
Thus L_p + C_p ≤ J_p, giving L_p ≤ J_p − C_p in natural arithmetic.
The subset also guarantees C_p ≤ J_p, preventing artificial gains from
truncated subtraction.

Taking the minimum with an earlier valid row bound and summing remains
valid. With the exact upper-bank ledger, S − B_credit ≤ the strict native
winner cardinality. If B_credit ≥ S the lower bound is zero. Positivity
still requires B_credit < S.

The p=3 contribution remains its exact aligned count: the earlier cap is
already that count, while the new credited bound is at least the actual
loss. The total cap is therefore not yet a fully independent symbolic
estimate of every row.

Relevant declarations: `murUpper_joint_row_balance`,
`jointCreditUnion_subset_rejected`,
`murUpper_aligned_card_le_joint_sub_credit`,
`murUpperAlignedLossSum_le_jointCreditCap`,
`murUpperStrictWinners_ge_supply_sub_jointCreditCap`.

## Proper source strikes and nonresonance

The proper strike guard q² ≤ E−pk is essential. Together with q prime and
q dividing E−pk it excludes the prime-self false positive E−pk=q. Raw
divisibility alone would not provide this credit. The union counts each
physical cofactor address once even when multiple sources strike it.
Reflected LPF rows supply a disjoint alternative, with exact covering
requiring 2 ≤ E−pk ≤ V.

The diagonal-empty theorem correctly requires U ≤ E. Under its physical
guard, p dividing both pk and E−pk would force p dividing E.

Outer-owner nonresonance pruning must not be transferred to inner credit
sources. A credit source q dividing E can remain useful when q differs
from p. For example E=462, p=5, k=7 gives E−pk=427=7·61. The source q=7
divides E and supplies a proper credit. The current definitions allow it.

## Exact periods and anchored extension

The period is the actual lcm of the prior-primorial ownership modulus and
12. The joint residue set intersects the two filters on the same physical
cofactor addresses. Canonical residues and positive periods are supplied.

Every full period contains the same residue mass regardless of its
starting phase. The tail's original start is valid because the removed
prefix length is a multiple of the joint period. Neither the tail nor the
second half of a bisection is reset to phase zero.

The anchor-extension identities require a frozen owner set and frozen
periodic masks. Increasing E by a multiple of 12 freezes the collision
mask, but generally changes reflected strike phases modulo other primes,
outer-owner nonresonance, physical clipping, and the square-active owner
set. No periodicity of primes follows.

The discrepancy bound is independent of the number of periods for fixed
period and residue pattern. Its constant grows with the primorial
period. When a physical row is shorter than one period, the entire count
is a tail. A global proof must control the aggregate tails and source
entry across square thresholds.

## Full-horizon credit

For the concrete upper bank, reflected addresses lie in [M+1,2M−3].
If Q contains every prime through sqrt(2M−3), every rejected reflected
address has a proper LPF strike in Q. The credit union then equals the
rejected set, and the credited cap equals the exact aligned loss sum.

This is a complete finite sieve and useful exact accounting. Proving that
this exact cap is strictly below supply for every target is equivalent
to proving a strict native winner exists for every target in scope.
Finite success with full-horizon Q does not establish an independent
bounded-source uniform margin.

## Fractional frame and first-wave qualifications

A shear preserves the opposite full FTDM sample while rereading the moved
endpoint. Address translation preserves cardinality, not primality.

The illustrative pair (2t,11t) is geometry only. For positive even t, both
entries are composite. The valid common-bank receiver ranges over
arbitrary fixed upper addresses and requires both reflected prime
conditions. The transformation 12t→13t preserves even targets only when
t is even; this specialization covers multiples of 26, not all even
targets. The common bank must satisfy both frame guards simultaneously.

A first primal blocked wave concerns prime supply, not paired MUR
occupancy. The starting quotient determines whether the prefix is
included. Fractional displacements need not preserve wave boundaries;
quotient carries and clipped phases remain necessary.

The unit anchor is one: every residue is zero, while the quotient retains
the entire physical address. This does not make primes period one.
The factorial construction proves that a blocked full wave exists after
any prescribed quotient, not a useful numerical estimate for its first
occurrence. Promoting the width changes the wave grid and its first-event
problem.

## One next symbolic lemma, proposed but not implemented

For fixed primes 5≤p<q, let D_p and R_p(E) be the existing joint period and
residue pattern. Clip the actual cofactor interval at

a = lowerCofactor(L,p),
b = min(floor(U/p), floor((E−q²)/p)),
n = max(0,b+1−a).

With the proper onset guard handled explicitly, q is coprime to D_p.
The congruence pk≡E mod q supplies one lift of each residue in R_p(E)
per period D_p·q. An exact full-period-plus-tail theorem for
`jointProperCredit` would therefore yield

card(jointProperCredit) ≥ floor(n/(D_p·q)) · card(R_p(E)).

This is a symbolic certified-credit lower bound without testing reflected
primality. Credits from several q must still be combined through the
union or disjoint reflected ownership; their separate lower bounds
cannot simply be added.

This proposal is intentionally deferred while applicability of the
existing Pn+1 and coset promotion providers is assessed.

