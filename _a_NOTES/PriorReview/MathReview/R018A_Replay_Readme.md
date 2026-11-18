# R018A consolidated replay — canonical R018 preserved

R018A appends 26 strict-base/cofactor-first-owner results to the **actual October 17 canonical R018**, not to the conflicting October 22 experimental R018 draft. The archive includes 19 chronological registry JSON snapshots R001–R018A, the exact 496-record canonical R018 JSON, the R014–R017 arithmetic helper modules and the R018A cofactor audit/independent oracle scripts. It also includes the staged Lean definitions and R019 Exact Species intake checkpoint.

Extract this ZIP preserving directory structure below `/mnt/data`, then run:

```
python3 /mnt/data/r018_work/audit_r018.py
python3 /mnt/data/r018_work/independent_r018.py
python3 /mnt/data/r018a_work/validate_r018a.py
python3 /mnt/data/r018a_work/verify_r018a_archive.py
```

The two Python arithmetic oracles run without internet/Lean and stay within host memory policy. They are **bounded tests**, not a proof of the universal positive margin. The last command validates 19 ancestor hashes and every ZIP member hash. The R018A staged Lean source is **not host compiled**. No canonical registry/source/kernel file has been overwritten.
