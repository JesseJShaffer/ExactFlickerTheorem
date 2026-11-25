# Fresh shared-kernel taxonomy comparison

Checked the user-provided shared kernel's ExactSpecies folder on 2026-11-25:

- Kernel: https://drive.google.com/drive/folders/1IrddIXau2mx7m1HLcod1BDKx6ia9_8Gu
- ExactSpecies: https://drive.google.com/drive/folders/1Y8lVHHtQCRkLq3LAr5h1eGU84fcF0xip

The three requested canonical Lean files are byte-for-byte identical to the previously compiled native snapshot. No new build is needed to establish equivalence of these three source texts. This is not a claim that the whole shared kernel or its dependency closure has been compared.

| File | Raw bytes | Provider modified time (UTC) | Comparison |
|---|---:|---|---|
| SixRail_EvenSpecies.lean | 41421 | 2026-11-21T14:16:16.478Z | Identical bytes and SHA-256 |
| RSC_canonicalDefinitions.lean | 47899 | 2026-11-19T11:36:44.938Z | Identical bytes and SHA-256 |
| ExactSpecies_canonicalDefinitions.lean | 30645 | 2026-11-19T10:27:44.486Z | Identical bytes and SHA-256 |
| PrimeEvenSubfamilies.MD | 3373 | 2026-11-19T02:10:24.870Z | Not present as a standalone baseline file |

## Taxonomy findings

The fresh SixRail_EvenSpecies source still defines six populated mod-12 target rails above the lower boundary, the five-state odd-core overlay, and the legacy 6-by-6 classifier. The legacy classifier has the same six proved vacuous cells: 6, 9, 18, 21, 30, 33. Its comments continue to distinguish the 25-group overlay from the legacy 36-cell representation.

The fresh ExactSpecies_canonicalDefinitions source still defines Fine-14 with UNIT, P_A, and twelve composite labels. The RSC source still carries the full indexed fields k, j, j0, ell, c0, s, B; the S/C shared-source information is unchanged.

The fresh PrimeEvenSubfamilies.MD explicitly names “The 6 Even Families” and describes six modulo-12 residue lanes. It does not explicitly identify twelve even families. Its older lower-prime boundary ambiguity and erroneous E_2 boundary row remain in this source note; these do not supersede the compiled classifiers.

No explicit new twelve-even-family definition was found in these four checked files. The twelve composite Fine-14 classes remain a mathematically verified candidate, but identifying them with the user's intended twelve subfamilies still requires explicit source evidence or confirmation. The byte match preserves the applicability of the newly compiled TargetTaxonomy adapter to these three taxonomy source texts.

## Provenance

Raw downloads are preserved under ExactSpecies/. Full SHA-256 checksums, original and fresh paths, Drive file IDs, URLs, and dates are recorded in taxonomy_source_comparison.json. The new Drive copies were created on 2026-11-25, while their preserved modified times remain November 19–21; a new file ID or creation time alone therefore does not demonstrate changed source contents.

