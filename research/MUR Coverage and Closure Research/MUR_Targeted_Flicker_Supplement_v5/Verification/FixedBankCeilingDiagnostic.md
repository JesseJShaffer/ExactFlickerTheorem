# Fixed-bank ceiling: exact saved Q≤31 evidence

**The frozen exact counts already rule out closure by perfect veto/overlap accounting alone for Q={5,7,11,13,17,19,23,29,31} on these four targets, while the current carrier and old row cap are retained.** No new full enumeration was performed. This report reuses the existing exact finite qCut31 results and reconciles them with the current native row definitions and guarded promotion receiver.

## Exact fixed-bank ceiling

For each nonresonant owner, the ideal row cap is min(old_b, J−|X_Q|), where X_Q is the exact union of proper reflected strikes from this fixed bank. These are the already-recorded `refined_caps_by_qcut` values at qCut31. The final-owner row has J=1, exact Q-credit=1, and ideal cap0 at every point. Removing that row therefore does not change the earlier-owner sum. The guarded final-source capacity remains1.

| M | Supply | Saved exact full cap | Final-owner row cap | Guarded final capacity | Ideal promotion cap | Supply minus ideal cap |
|---:|---:|---:|---:|---:|---:|---:|
| 2,097,153 | 140,336 | 254,394 | 0 | 1 | 254,395 | -114,059 |
| 2,097,154 | 140,336 | 196,734 | 0 | 1 | 196,735 | -56,399 |
| 111,546,646 | 5,896,966 | 10,172,581 | 0 | 1 | 10,172,582 | -4,275,616 |
| 111,546,648 | 5,896,965 | 14,426,204 | 0 | 1 | 14,426,205 | -8,529,240 |

## Separate the two remaining losses

The first difference below can in principle be recovered by exact ownership and overlap accounting for the existing bank. The second difference remains even after that recovery.

| M | Current grouped promotion cap | Ideal fixed-Q promotion cap | Remaining counting overestimate | Deficit that remains with exact Q accounting |
|---:|---:|---:|---:|---:|
| 2,097,153 | 314,279 | 254,395 | 59,884 | 114,059 |
| 2,097,154 | 224,613 | 196,735 | 27,878 | 56,399 |
| 111,546,646 | 12,379,745 | 10,172,582 | 2,207,163 | 4,275,616 |
| 111,546,648 | 18,826,920 | 14,426,205 | 4,400,715 | 8,529,240 |

Thus further B-only tightening at fixed Q≤31 cannot make this particular cap receiver strict at any of the four points. More source support or an independently stronger row bound is required for that inequality. This conclusion is scoped to the current J carrier, old_b minimum, and credit-bank construction; it is not a statement that a target lacks a witness.

## Definition and row reconciliation

| Issue | Reconciliation |
|---|---|
| Physical bank and interval | The saved odd n∈[3,M−1] reflects to g=2M−n in the native upper bank [M+1,2M−3]. Even reflected lower addresses cannot pair with a prime upper donor in this regime. |
| Full ownership | The old least-factor row minFac(p*k)=p agrees with the compiled native owner/cofactor bridge. k≥p and p*k≤M−1 preserve the full square-cutoff carrier and every cofactor rank. |
| Target-dividing outer owners | Both constructions omit exactly p∣2M; all retained p satisfy p²≤M−1 and p∤2M. Owner2 is consequently absent. |
| Joint carrier | For p≥5 both use the same owned row intersected with k and reflected g on mod-12 unit rails. The original residue expression matches the current existential collision-mask definition. |
| Low source3 | When present, p=3 keeps J=O and old_b=A. The exact union subtraction cannot reduce the cap below A, and the saved refined row equals A at every recorded cutoff. |
| Credit sources2 and3 | The historical Q≤31 bank and current Q={5,…,31} give the same credit union: g is odd throughout; high-owner J forces g mod12 to be a unit, and for p=3, g≡E mod3≠0 because that owner is retained only when3∤E. |
| Diagonal ell=p | No retained row has a diagonal credit: p∣(E−p*k) would imply p∣E, contrary to the outer-owner filter. |
| Target-dividing credit sources | Credit sources are not globally pruned by ell∣E. Earlier resonant sources are automatically empty through cofactor ownership; later target-dividing sources remain eligible. The original reflected-LPF threshold respects this distinction. |
| Proper square onset | The original code checks LPF(g)²≤g before recording credit. For these four points and Q≤31, g≥M+1>31², so the explicit reciprocal square clips do not further shorten the physical carrier. |
| Union and multiplicity | For the contiguous prime bank≤31, an address has any proper strike iff its reflected LPF≤31. Recording its LPF counts that physical address once, agreeing with jointCreditUnion. |
| Exact cap | The historical min(old_b,J−credit_union) is exactly the current ideal row expression. Its saved aggregate is reused; selected exact rows and full baseline sums are reconciled without re-enumeration. |
| Promotion | All owners lie at or below the stored final q. Its saved exact row cap is0, while the target-aware final-source capacity is1, so ideal guarded promotion cap equals the saved exact full cap plus1. |

## Final-owner evidence

These rows are directly present in the frozen original `selected_rows`, so their zero caps are checked from exact saved Q-credit counts, independently of the newer lower floors.

| M | Final owner q | O | J | old_b | Exact Q-credit | Ideal row cap | Current grouped row cap |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2,097,153 | 1,447 | 1 | 1 | 1 | 1 | 0 | 0 |
| 2,097,154 | 1,447 | 1 | 1 | 1 | 1 | 0 | 0 |
| 111,546,646 | 10,559 | 1 | 1 | 1 | 1 | 0 | 0 |
| 111,546,648 | 10,559 | 1 | 1 | 1 | 1 | 0 | 0 |

## Existing larger-bank evidence

The earlier adaptive diagnostic already recorded the following first strict prime cutoffs for the exact full cap. The promotion margins below come from the separately frozen PromotionCapacityDiagnostic at those same cutoffs. No new search or scaling law is inferred.

| M | Saved first strict cutoff | Saved guarded promotion margin |
|---:|---:|---:|
| 2,097,153 | 661 | +66 |
| 2,097,154 | 643 | +127 |
| 111,546,646 | 5,477 | +38 |
| 111,546,648 | 5,443 | +874 |

## Evidence locations and limits

The JSON records SHA256 hashes and exact source anchors for the historical measurement and the current carrier, ownership, collision, credit, and promotion definitions. The reconciliation script confirms baseline sums and all retained original selected rows against the later full owner ledger. It also checks current grouped/short rows, exact saved final-owner credit, low-source preservation, and the final guarded capacity.

The original full per-owner qCut31 credit table was not retained: the original JSON has exact aggregate caps and selected rows. The complete aggregate cap is therefore reused from that frozen execution, not reconstructed from a new enumeration. Its original C++ source and stored hashes match the frozen evidence. The general set identification is a source/algebra crosswalk; this script does not certify the original numerical execution inside Lean. No fresh bitset run, sieve, prime test, or cofactor scan was performed.

The smaller E≤4,194,304 anchor retains its independently compiled status, and the larger E≤223,093,290 anchor remains source-inspected only. No verification status is upgraded here.

Reproduce with `python FixedBankCeilingDiagnostic.py`. The script reads only the named frozen evidence/source files and writes this crosswalk and its JSON receipt.
