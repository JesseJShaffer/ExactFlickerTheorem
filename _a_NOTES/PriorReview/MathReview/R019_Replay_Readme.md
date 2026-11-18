# R019 reproducibility instructions

This is **the official R019 successor to the existing Drive canonical R018**, not the conflicting early R017-derived scratch registry. The ZIP embeds the authenticated R001–R018 canonical registry ancestry and R018 primary math/scripts, followed by R019 sources and audits.

To replay in a Linux Python 3 environment with the extracted tree rooted at `/mnt/data`:

```bash
python3 /mnt/data/r019_work/audit_r019.py
python3 /mnt/data/r019_work/independent_r019.py
python3 /mnt/data/r019_work/validate_r019.py
python3 /mnt/data/r019_work/package_r019.py
```

The R019 archive includes both the canonical R018 registry JSON and the entire canonical R018 ZIP under their original basenames at archive root, so extraction into `/mnt/data` supplies all inputs the R019 validation script uses. The manifest verifies them independently.

Mathematical boundary: the 26 R019 cube-safe statements use proper prime-divisor base safety on BOTH endpoints and strict `(N+1)^3>E−3`; finite positivity results do not imply universal Goldbach. Staged Lean source is not host accepted.
