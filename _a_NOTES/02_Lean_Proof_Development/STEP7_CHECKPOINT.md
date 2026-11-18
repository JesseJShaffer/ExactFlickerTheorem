# 5iBER AI Step 7 — Babel Field Tower Preliminary Checkpoint

## Exact source
- Source bytes: 6,188,800
- Source SHA-256: `5d9979cd0c0e1f7245492051ecb70adae25d253611466827709dbbf9f51faa65`
- BF16 field-plane reconstruction: **PASS**
- Babel container reconstruction across all tested keep sizes: **PASS**

## Babel hierarchy
- Parapet: 2,048 source bytes
- Default strong keep: 16 parapets = 32,768 source bytes
- Nested address: keep quotient/remainder -> parapet quotient/remainder -> byte remainder
- Strong-anchor table: one 64-bit physical offset per keep

## 32 KiB runtime-oriented candidate
- Container bytes: **4,156,206**
- Conventional whole-stream zlib9 + 64B: **4,518,478**
- Exact gain vs conventional comparator: **8.0176%**
- Metadata bytes: **5,364**
- Keep count: **189**
- Prototype Python full decode: **4.48 MiB/s**

## Whole-stream field-plane storage candidate
- Container bytes: **3,959,052**
- Exact gain vs conventional comparator: **12.3809%**
- Prototype Python full decode: **3.87 MiB/s**

## Simple value-anchor candidate
- Exponent raw zlib9: 1,111,091
- Exponent role-anchor + metadata: 1,119,702
- Mantissa raw zlib9: 2,498,085
- Mantissa role-anchor + metadata: 2,498,127

The constant role-mode subtractive value anchor did not beat the unshifted planes.
This rejects only that anchor form; it does not reject the hierarchical Babel routing
geometry, square-Q anchors, modular-power rules, or other typed 5iBER anchors.

## Status
The field-plane Babel representation is a positive exact signal and should proceed
to an optimized decoder/runtime experiment.
