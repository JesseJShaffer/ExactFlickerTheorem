# 5UP v2.1a — Mod-4 Catalan Same-Subfamily First-Incidence Controls

## Source and scope

Based on the user-validated v2.1 primorial-wave spectrum and the original 5UP recursive P(n+1) prime generator. This is a supplementary, non-destructive study; the validated v2.1 source is unchanged.

First occurrences and later gaps are matched on **exact width and starting Prime Subfamily** (`P_R1`, `P_R5`, `P_R7`, `P_R11`). Two choices of later samples are compared: up to 25 evenly spread occurrences and the nearest 25 chronologically. Score calculations use the original v2.1 `phase_spectrum`.

**Important:** Neither same-width nor same-subfamily matching removes the inherent numerical-scale difference between first and later occurrences. A 95% width-level bootstrap interval is descriptive; widths and stages need not be independent.

## Findings

| W | Controls | Widths | Unsigned delta | Signed delta | Signed minus unsigned | Signed-delta 95% interval |
|---:|---|---:|---:|---:|---:|---|
| 30 | Spread | 36 | +0.0580 | +0.0845 | +0.0265 | [-0.0103, +0.1746] |
| 30 | Nearest | 36 | +0.0343 | +0.0873 | +0.0530 | [-0.0147, +0.1859] |
| 210 | Spread | 34 | +0.0515 | +0.0963 | +0.0448 | [-0.0102, +0.1956] |
| 210 | Nearest | 34 | +0.0217 | +0.1013 | +0.0796 | [-0.0021, +0.2018] |
| 2,310 | Spread | 28 | +0.0225 | -0.0078 | -0.0303 | [-0.1122, +0.1019] |
| 2,310 | Nearest | 28 | +0.0073 | +0.0024 | -0.0050 | [-0.1060, +0.1121] |
| 30,030 | Spread | 18 | +0.0371 | -0.0557 | -0.0928 | [-0.1966, +0.0898] |
| 30,030 | Nearest | 18 | +0.0229 | -0.0512 | -0.0741 | [-0.1947, +0.0931] |

All eight signed-delta intervals contain zero; as do the eight signed-over-unsigned incremental intervals. This does not support claiming predictive advantage for the signed score from this dataset. It DOES support preserving χ₄ in exact Catalan bookkeeping and prime-wave phase transport.

## Exact mathematical identities used

For primorial W≡2 (mod 4) and fixed odd offset a, the modulo-4 character alternates with each primorial wave: χ₄((k+1)W+a) = −χ₄(kW+a). For odd external sources q₁,q₂ coprime to W, the unsigned two-source union repeats every q₁q₂ waves, while the signed χ₄ union repeats every 2q₁q₂ waves. Source prime χ₄(q) is not composite sign χ₄(qm); multiply by χ₄(m).

## Reproduce

```bash
python3 test_5UP_Mod4_SameRail_Control_Audit_v2_1a.py
python3 5UP_Mod4_SameRail_Control_Audit_v2_1a.py \
  --scan-limit 2000000 --controls-per-width 25 --min-matches 5 \
  --bootstrap 6000 --out-dir same_rail_control_v2_1a
```

## Next proof/research objective

Before checking primality, rank **all admissible candidate starts** within held-out numerical bands using (1) unsigned owner deficit, (2) source-specific signed χ₄ cofactor contributions, and (3) R1/R5/R7/R11 endpoint routing. Compare top-1%, top-5%, and top-10% recall for exact-width first incidences. Pre-register training versus test bands and preserve chronological coverage; never treat a statistical rank as a first-occurrence exclusion certificate.
