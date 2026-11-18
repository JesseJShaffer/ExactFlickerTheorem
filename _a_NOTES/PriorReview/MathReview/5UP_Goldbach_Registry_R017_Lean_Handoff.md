# R017 Developer Handoff — Product-Packing, Resonance, Seventh-Order Owner Tail

**Status:** arithmetic independently audited; standalone Lean draft STAGED ONLY; no local Lean/lake executable, no host source installation and no acceptance receipt. Preserve R001–R016 and the installed kernel unchanged.

## Fixed parent and source custody

- R016 JSON parent SHA-256: `85b44b842c585ff2be147df1f3d1eef62bc43e347562f11bc4ff6fc0274f07dc`.
- R017 appends exactly 24 theorem entries. Original 443 entries and 81 source objects remain identical.
- Most recent kernel review is S02-09B: **315/541** paths; Track A complete 145/145, Track B CRT/Phase 6/6, Track B Base/Tail 7/7.
- Existing V71 C12 host-accepted in isolated staging; C13 ProofFix1 host receipt not found in checked ledger. No status inferred from source-only audits.

## Mathematics to formalize first

Let E=2M≥6, 1≤L≤M−1, raw pair (p,q), and odd lower x=3+2n∈[3,M]. Require p²≤x, q²≤E−x, p∣x, q∣E−x. For each finite set A of distinct odd earlier primes r<p dividing x, product p*ΠA divides x, so it is ≤M. Similarly q*ΠB≤E−x on the upper side. Also E−x≥M and x≥p², E−x≥q². This makes the minimal-product split test a rigorous *necessary* condition for k lower plus j upper earlier-prime events.

When r∣E, events r∣x and r∣(E−x) coincide. For r∤E they are disjoint. This is an exact resonance rule only for the **same prime r**; it does not convert composite lower positions into prime-source singleton strikes.

The compressed event system has moments S1,...,S7 counted by actual compatible CRT progressions and H5's `slidingStartCoverageMultiplicity`, with natural clipping at both ends. The odd seventh Bonferroni upper is S1−S2+S3−S4+S5−S6+S7. For m event labels, its sitewise excess above union equals C(m−1,7). Thus the product ceiling ≤7 makes this upper exact, and the corresponding ordered true first-owner cell count is exactly computable after exclusions. Set D17 to max(D16, the compressed phasewise floor) so no R016 certificate degrades.

**Never identify a raw pair with a genuine owner without ruling out every earlier-prime hit.** Track B S02-09B `antiShieldTailBlockedOffsets` filters genuine base survivors, a stricter carrier than arbitrary R017 raw pairs. First prove a typed set injection respecting this restriction.

## Quantitative audit / regression gates

- Main `audit_r017.py`: 156 even targets, 907 policy configurations, 32,481 raw owner-cell evaluations, 9,097 product-cap spot checks. 16,763 cell evaluations had product cap at most 7. 1 policy strictly improved, 0 nonpositive→positive, 9 still nonpositive.
- `independent_r017.py`: 520 owner cells, 9,100 product checks, 34,368 opposite-side resonance checks, 83 cells checked to be exactly counted under cap≤7 using independent trial division.
- E=661584, x=323323=19*7*11*13*17, y=338261=23*7*11*191; p=19,q=23, L=1: D16=84, D17=85, independent true owner cell count=85. r=7,11 divide E and produce duplicate event labels across endpoints. Full policy B16=−23109→B17=−23108, actual weighted witness count=7648: NOT a global positive certificate.
- E=2000 z=5 K=17 L=1: B17=−4 although 37 prime pairs exist. Preserve this failed policy.

## Ordered Lean tasks

1. Type the `Finset` of genuine owner candidates and prove exact `rawOwnerPair` ↔ CRT phase plus square/physical guards.
2. Prove distinct-prime product divisibility and bound the actual event multiplicity by product cap. Handle empty raw cells separately.
3. Prove resonance equivalence, compress exactly duplicate labels for `r∣E`; preserve nonresonant disjointness.
4. Prove seventh-order sitewise binomial identity in integers and its weighted union upper over arbitrary finite sites.
5. Connect H5 exact clipped weight, H8 obstruction-multiplicity equivalence, S02-09A paired-safe phase and S02-09B base-tail survivor/first-owner carrier by explicit membership, not name coincidence.
6. Prove `D16≤D17≤firstOwnerCellWeight`, the disjoint owner catalogue sum, and `B17≤weightedGoldbachSuccess` on the native carrier.
7. Check compilation and imported axioms on pinned host. Only after acceptance consider any claim of a certified native Lean theorem.
8. Find a genuinely independent all-target cutoff/margin inequality and certify the finite base; do not substitute a positive finite scan for that theorem.

**Host run:** compile only in isolated staging, set `--max-seconds 570` and PSS below 8 GiB; record compiler exit, `.olean`, complete `#print axioms` outputs, import graph and hash manifests. Do not edit current kernel or Drive files in place.
