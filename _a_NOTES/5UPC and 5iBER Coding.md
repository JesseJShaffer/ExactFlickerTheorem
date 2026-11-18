# 5UPC and 5iBER Coding Advances — Complete Mathematical and Computational Reference

5UP / MUR / FiberSpace · October 29, 2026

The 5UPC and 5iBER coding research has developed from exact numerical compression into a broader system for representing, storing, querying, reconstructing, and computing directly on structured data.

The most important development is that the mathematical representation can participate in computation itself.

\\[ \boxed{ \text{Encode} \rightarrow \text{Index} \rightarrow \text{Query or Compute} \rightarrow \text{Reconstruct when required} } \\]

This creates a connection between mathematical coding theory and the disk-first HPC architecture we are developing for AI models.

The research currently has three major branches:

| Branch                           | Principal contribution                                                                                                        |
| -------------------------------- | ----------------------------------------------------------------------------------------------------------------------------- |
| 5UPC                             | Exact containers, columnar coding, integer/floating-point encodings, integrity, portable reconstruction                       |
| 5iBER Compression Lab (CL1–CL12) | Native coding primitives, arithmetic generation, source-derived columns, encoded-domain operations, physical storage geometry |
| 5iBER AI (Steps 1–15)            | Native BF16 field coding, direct encoded-domain GEMV, streamed transformer execution, memory-owner optimization               |

The unifying mathematical idea is:

\\[ \boxed{ \text{Canonical value} + \text{compact structural coordinates} + \text{exact reconstruction rules} } \\]

We can use this system for more than reducing file sizes. It also supports smaller working sets, selective memory access, reduced disk traffic, deterministic parallel processing, and computation using the encoded representation.

## 1. Mathematical foundations

### 1.1 Quotient–remainder coding

For every integer \\(X\\) and positive modulus \\(m\\), Euclidean division gives a unique pair:

\\[ \boxed{X=mQ+R,\qquad 0\le R\<m.} \\]

With

\\[ Q=\left\lfloor\frac Xm\right\rfloor,\qquad R=X\bmod m, \\]

the reconstruction is one multiplication and one addition.

Status: Universal exact arithmetic, for all integers and positive moduli.

This is the foundation for the project's `DEC_QR`, `RAT_QR`, integer anchors, block coordinates, and nested address calculations.

Consider the integer sequence

\\[ 10001,\ 10002,\ 10003,\ 10004,\ 10005. \\]

With modulus \\(m=1000\\), the quotient and remainder fields are:

| Original \\(X\\) | \\(Q\\) | \\(R\\) |
| ---------------- | ------- | ------- |
| 10001            | 10      | 1       |
| 10002            | 10      | 2       |
| 10003            | 10      | 3       |
| 10004            | 10      | 4       |
| 10005            | 10      | 5       |

The quotient is constant, and the remainder follows a progression.

This allows the encoder to choose different storage methods for the two fields.

For instance, the quotient might use run-length encoding, while the remainder uses a narrow bit-packed representation or delta coding.

The compression gain comes from structure in the data. The quotient/remainder representation makes that structure accessible to the codec.

### 1.2 Exact arithmetic on encoded values

Suppose

\\[ X=mQ_x+R_x,\qquad Y=mQ_y+R_y. \\]

Addition with carry

\\[ s=R_x+R_y \\]

\\[ \boxed{ Q\_{X+Y}=Q_x+Q_y+\left\lfloor\frac sm\right\rfloor } \\]

\\[ \boxed{R\_{X+Y}=s\bmod m.} \\]

Since the remainder values are below \\(m\\), the carry belongs to \\(\\{0,1\\}\\).

Subtraction with borrow

For \\(X\ge Y\\), define

\\[ b= \begin{cases} 1,&R_x\<R_y,\\\ 0,&R_x\ge R_y. \end{cases} \\]

Then

\\[ \boxed{ Q\_{X-Y}=Q_x-Q_y-b } \\]

\\[ \boxed{ R\_{X-Y}=R_x-R_y+bm. } \\]

Multiplication

\\[ \boxed{ Q\_{XY} = mQ_xQ_y+Q_xR_y+Q_yR_x+ \left\lfloor\frac{R_xR_y}{m}\right\rfloor } \\]

\\[ \boxed{R\_{XY}=(R_xR_y)\bmod m.} \\]

Comparison

\\[ \boxed{ X\<Y \iff Q_x\<Q_y \ \lor\ (Q_x=Q_y\land R_x\<R_y). } \\]

These identities hold for every canonical quotient/remainder pair in their stated domains.

Their computational significance is considerable. A program can perform arithmetic on encoded fields, process quotient-only comparisons, and retain integer-exact results before converting them to an external numerical representation.

### 1.3 Arithmetic aggregation

For a collection \\(X_i=mQ_i+R_i\\),

\\[ \boxed{ \sum\_{i=1}^{N}X_i = m\sum\_{i=1}^{N}Q_i+\sum\_{i=1}^{N}R_i. } \\]

Similarly, reduction modulo a divisor \\(d\mid m\\) satisfies

\\[ \boxed{X_i\bmod d=R_i\bmod d.} \\]

Therefore, residue-class queries at such moduli can operate exclusively on the remainder field.

This is one of the central CL1 encoded-operation identities.

Status: Universal exact arithmetic; the CL1 experiment additionally measured 480/480 encoded-operation comparisons matching their direct results.

### 1.4 Divisibility and local phase

If \\(d\mid m\\), then

\\[ mQ\equiv0\pmod d, \\]

so

\\[ X\equiv R\pmod d. \\]

This gives a direct relationship between stored remainder values and modular queries.

For an anchor \\(A\\), the corresponding Lighthouse identity is

\\[ \boxed{ d\mid A \Longrightarrow (A+t)\bmod d=t\bmod d. } \\]

The same arithmetic is useful for periodic masks, coprime-residue coding, sparse coordinate generation, and nested address reconstruction.

Status: Universal exact.

## 2. The original 5UPC container architecture

The `5UPC v0.1` specification establishes an important principle: the file format carries the information needed to reconstruct the exact original data, together with integrity records.

The reference container uses:

```
5UPC1 magic          5 bytes
Header length        uint32 little-endian
Header               UTF-8 JSON
Payload              encoded streams
```

The header identifies the data kind, codec, decoded size, stream descriptions, physical offsets, parameters, and hashes.

The original reference implementation is `core/fivupc.py`.

The container supports four primary kinds:

| Kind     | Data                       |
| -------- | -------------------------- |
| `csv`    | Structured tabular columns |
| `floats` | Floating-point data        |
| `mask`   | Boolean/modular masks      |
| `raw`    | General byte sequences     |

The encoder validates reconstruction before accepting an encoded result.

The decoder validates the restored data against the corresponding integrity record.

The original 5UPC1 release uses Python standard-library decoding, providing a portable exact reconstruction path.

Status: Implemented and tested for the supported format and codec contracts.

Source: [5UPC v0.1 Container Specification](https://drive.google.com/file/d/1tsh9c_3UB2vg7xeUlfxCcUvdrYwHVOrG/view?utm_source=chatgpt.com).

## 3. Integer-column coding

The `INT_COLUMNAR` system examines each column independently.

The principal codecs are:

| Codec              | Representation                    | Best suited to                              |
| ------------------ | --------------------------------- | ------------------------------------------- |
| `COL_CONST`        | One repeated value                | Constant columns                            |
| `COL_RLE`          | Value plus run length             | Long repeated runs                          |
| `COL_DELTA_VARINT` | Differences plus compact integers | Progressions and counters                   |
| `COL_DICT`         | Distinct values plus indexes      | Repeated categorical values                 |
| `COL_RAW_GZIP`     | Exact raw content                 | General text and source-specific formatting |

### 3.1 Delta coding

For values \\(X_0,\ldots,X\_{N-1}\\), define

\\[ D_0=X_0, \qquad D_i=X_i-X\_{i-1}. \\]

Reconstruction follows

\\[ \boxed{ X_i=X_0+\sum\_{j=1}^{i}D_j. } \\]

Status: Universal exact for integer sequences.

For

\\[ X=[1000,1002,1004,1006,1008], \\]

the encoded first value and differences are

\\[ [1000,2,2,2,2]. \\]

This is especially useful for sorted numerical data, monotone counters, progression indices, and timestamp sequences.

The native implementation combines differences with signed-integer mappings such as zigzag encoding, variable-length integers, bitpacking, or entropy coding.

### 3.2 Run-length coding

A repeated sequence

\\[ [a,a,a,a,a,b,b,c,c,c] \\]

can be represented as

\\[ [(a,5),(b,2),(c,3)]. \\]

If a run begins at position \\(s\\) and has length \\(\ell\\), then its coverage is

\\[ [s,s+\ell). \\]

This makes run-length coding a natural partner to periodic owner states and long stretches of identical stage metadata.

### 3.3 Dictionary coding

For a column with a small alphabet

\\[ V=\\{v_0,\ldots,v\_{k-1}\\}, \\]

store one copy of each value, then record a sequence of indexes.

Each index can be represented using

\\[ \boxed{w=\lceil\log_2 k\rceil} \\]

bits when fixed-width packing is selected.

If a column contains five distinct values, three bits suffice for each index.

The same principle later appears in `DICT_F64`, structured header coding, repeated strings, and compact owner-code arrays.

### 3.4 Exact source-text preservation

The initial 5UPC CSV implementation preserves the original distinction between canonical integer text and other textual forms.

For example, the text strings `7`, `007`, and `+7` can represent the same mathematical integer while remaining different source-byte sequences.

The encoder selects textual preservation for representations whose original spelling is part of the exact reconstruction contract.

The later CL6–CL12 work extends this principle to additional CSV formatting, structured header fields, and source-derived files.

### 3.5 Measured results

For the real \\(E=10^8\\) research ledgers, the initial `INT_COLUMNAR` experiment recorded:

RC6 integer-column storage benchmark

Gzip reference

# 2,320,643 B

5UPC columnar

# 769,044 B

## 3.02× compression advantage

Finite, measured result with byte-exact reconstruction on the recorded ledger dataset.

This demonstrates how structured integer columns can benefit from different codecs selected per column.

## 4. Decimal and rational numerical coding

### 4.1 `DEC_QR`: exact decimal-grid coding

For decimal-grid data, choose

\\[ D=10^w. \\]

Convert each value to a scaled integer

\\[ K=Dx \\]

under the representation's exact-grid and round-trip conditions.

Then

\\[ K=mQ+R \\]

and

\\[ \boxed{ x=\frac{mQ+R}{D}. } \\]

The reference encoder searches for the smallest supported decimal scale that preserves the original IEEE value exactly when reconstructed.

Its source-integrity checks include floating-point bit-pattern round trips and safe scaled-integer arithmetic.

For example,

\\[ x=12.3456,\qquad D=10000 \\]

gives

\\[ K=123456. \\]

Choosing \\(m=1000\\),

\\[ K=123(1000)+456. \\]

Therefore,

\\[ \boxed{x=\frac{123456}{10000}=12.3456.} \\]

Status: Universal exact rational reconstruction for valid integer-grid coordinates; implemented codec validation on supported IEEE inputs.

### 4.2 GCD granularity detection

A major improvement was recognizing that the data may occupy a coarser grid than its printed decimal scale suggests.

For scaled integers \\(K_1,\ldots,K_N\\), define

\\[ g=\gcd(K_1,\ldots,K_N). \\]

Then

\\[ K_i=gJ_i \\]

with integer \\(J_i\\).

The representation can encode \\(J_i\\) and store \\(g\\) once.

For a compatible reduced modulus \\(m'=D/g\\), when \\(g\mid D\\),

\\[ J_i=m'Q_i+R_i. \\]

Reconstruction is

\\[ \boxed{ x_i=\frac{g(m'Q_i+R_i)}{D}. } \\]

This is exact.

For a dataset whose scaled values are all divisible by five, the common factor can be removed from the individual stored values.

That is a genuine reduction in the integer magnitudes required by the payload.

The RC6 research found this more effective than searching arbitrary radix bases for structured rational data.

### 4.3 `RAT_QR`: denominator-derived rational coding

The next improvement replaces an assumed decimal denominator with one derived from the data.

For rational source values

\\[ x_i=\frac{a_i}{b_i} \\]

in lowest terms, define

\\[ \boxed{ D=\operatorname{lcm}(b_1,\ldots,b_N). } \\]

Then

\\[ \boxed{ K_i=a_i\frac{D}{b_i} } \\]

is an integer.

Each \\(K_i\\) can be encoded with quotient/remainder arithmetic.

Reconstruction is

\\[ \boxed{x_i=\frac{K_i}{D}.} \\]

Status: Universal exact rational identity for finite collections of rational values.

For example,

\\[ \frac13,\quad\frac27,\quad\frac5{21} \\]

all fit the common denominator

\\[ D=21. \\]

They become

\\[ 7,\quad6,\quad5 \\]

over 21 respectively.

The source codec determines candidate rational representations and verifies their reconstruction against the original floating-point bit patterns.

Its measured results included:

| Data family                   | Recorded gain versus comparator |
| ----------------------------- | ------------------------------- |
| Fractions with denominator 21 | 1.34×                           |
| Sevenths                      | 1.40×                           |
| Thirds                        | 1.37×                           |
| Fractions with denominator 64 | 1.29×                           |

The central advance is deriving the denominator from the represented data.

This is relevant to financial records, rational scientific constants, probabilities, fixed-scale geometry, measurement records, and exact numerical interchange.

### 4.4 Bitpacking versus variable-length coding

Once an integer stream is obtained, the physical byte representation is selected separately.

For a bounded integer stream with

\\[ 0\le R\<m, \\]

a fixed-width representation needs

\\[ \boxed{w=\lceil\log_2m\rceil} \\]

bits per value for \\(m>1\\), with the singleton case using a constant representation.

Two principal choices are:

- `VARINT_GZIP`: variable-length integer stream followed by compression.
- `BITPACK_GZIP`: fixed-width packed stream followed by compression.

The implementation records which choice wins for each stream.

The RC6 measurements found additional reductions of approximately 5–10% for several fixed-precision families through this independent post-processing layer.

The mathematical value representation and the physical byte representation are therefore independently optimized.

## 5. Exact IEEE floating-point coding

The 5UPC research extended the quotient/remainder approach to IEEE floating-point data by treating the raw bit pattern as the canonical source object.

### 5.1 Float64: `IEEE_QR`

An IEEE binary64 value has three fields:

\\[ \boxed{ \text{sign: }1,\quad \text{exponent: }11,\quad \text{fraction: }52\text{ bits}. } \\]

The project's `IEEE_QR` encoding groups these into:

\\[ \text{sign+exponent}=12\text{ bits} \\]

and

\\[ \text{mantissa/fraction}=52\text{ bits}. \\]

For a 64-bit word \\(W\\),

\\[ \boxed{ W=2^{52}H+L } \\]

where

\\[ 0\le H<2^{12}, \qquad 0\le L<2^{52}. \\]

The inverse operation reproduces the original word exactly.

Status: Universal exact bitwise identity for all 64-bit words.

This applies to the bit patterns representing ordinary finite numbers, positive and negative zero, subnormal numbers, infinities, and NaNs, including their payload bits.

The initial implementation compresses the high and low fields separately.

This is useful because exponent and sign fields may have substantial repetition in scientific and engineering data.

### 5.2 Bitwise reconstruction versus numerical reconstruction

The project preserves an important distinction.

A floating-point value can be reconstructed numerically, while a byte-exact container also preserves the original representation.

For example, IEEE positive zero and negative zero have different sign bits.

Likewise, NaN payloads may carry different fraction patterns.

The bitwise codec preserves the complete source word.

This gives a particularly strong archival representation for numerical datasets, neural-network weights, reproducible experiments, and mathematical verification.

### 5.3 `DICT_F64`: pattern dictionaries

The next float64 improvement was to store frequently repeated bit patterns in a dictionary.

Suppose a dataset contains \\(N\\) values drawn from \\(k\\) distinct IEEE words.

The representation is:

\\[ \text{Dictionary}=(W_0,\ldots,W\_{k-1}) \\]

and

\\[ \text{Indexes}=(i_0,\ldots,i\_{N-1}). \\]

Reconstruction is simply

\\[ \boxed{W_j=\operatorname{Dictionary}[i_j].} \\]

Status: Universal exact, provided each index selects a valid dictionary entry.

The recorded experiment on a price list with five distinct values improved from a 54,855-byte comparison to 34,965 bytes, a 1.57× ratio.

The codec planner evaluates applicable representations and selects the smallest verified result.

## 6. Modular wheel and survivor coding

The `WHEEL_MASK` codec is one of the most characteristically 5UP coding advances.

It stores a periodic eligibility structure as a mathematical generator.

Let

\\[ B=\prod\_{p\in P}p \\]

be the product of a selected set of primes.

Define the coprime-residue alphabet:

\\[ \boxed{ \mathcal R_B= \\{r:0\le r\<B,\ \gcd(r,B)=1\\}. } \\]

The alphabet has

\\[ \boxed{|\mathcal R_B|=\varphi(B)} \\]

members.

For \\(B=30\\),

\\[ \mathcal R\_{30} = \\{1,7,11,13,17,19,23,29\\}. \\]

The values in this alphabet repeat every 30 positions.

### 6.1 Coprime-index coding

For an eligible integer,

\\[ X=BQ+r, \qquad r\in\mathcal R_B, \\]

store the index \\(i\\) such that

\\[ r=\mathcal R_B[i]. \\]

Then

\\[ \boxed{X=BQ+\mathcal R_B[i].} \\]

Since \\(\varphi(30)=8\\), the residue index needs three fixed bits rather than the five bits required to represent an arbitrary residue from 0 to 29.

This is a universal exact reconstruction for the selected coprime domain.

The CL1 implementation adds an exception representation for values belonging to other residue classes.

### 6.2 `WHEEL_MASK`

For a set distributed over the eligible positions, store a bit for each eligible residue position rather than each position of the complete numerical domain.

The decoder regenerates the eligible locations from the known modulus and residue alphabet.

Conceptually,

\\[ \boxed{ X=BQ+\mathcal R_B[i] } \\]

is the position generator, while a compact bit stream determines which generated positions belong to the stored set.

The original 5UPC wheel codec also retains physical exceptions associated with the selected target and policy.

For the \\(E=10^8\\) test, the recorded sizes were:

| Encoding               | Size     |
| ---------------------- | -------- |
| Gzip of uint16 array   | 7.97 MB  |
| Bit-packed mask + gzip | 0.417 MB |
| `WHEEL_MASK`           | 0.146 MB |

The structured form was approximately 2.9× smaller than the bit-packed comparator.

Status: Finite measured result over the recorded 25-million-position test.

### 6.3 Nested wheel refinement

The prime-support hierarchy has an additional exact property.

For primorial anchors,

\\[ P_k^\\#\mid P\_{k+1}^\\#. \\]

Consequently,

\\[ \boxed{ X\bmod P_k^\\# = (X\bmod P\_{k+1}^\\#)\bmod P_k^\\#. } \\]

This is a universal exact refinement identity.

It allows larger modular structures to retain the coordinates of their smaller predecessors.

The coding research identified this as an especially valuable design principle: nested refinement preserves arithmetic progression structure and predictable locality.

The corresponding RC6 control compared independent CRT residue splitting with nested wheel-style representations. On the tested ledger columns, independent residue splitting required 3.5–8× as many bytes as the delta-varint comparison.

The nested progression design therefore remains the principal modular representation for 5UPC/5iBER storage.

## 7. From CL1 to CL12: the native compression laboratory

This laboratory is a substantial part of the coding research and deserves to be included in the full history.

It progressively transformed the original 5UPC codec ideas into a structured, arithmetic, source-derived storage system.

### 7.1 Development sequence

| Stage         | Main advancement                                                        |
| ------------- | ----------------------------------------------------------------------- |
| CL1           | Modular encodings and operations on stored coordinates                  |
| CL2           | Ledger validation, source derivations, entropy/density studies          |
| CL3           | Containers with encoded operations through a column plan                |
| CL4           | Bundle containers and zoned column layouts                              |
| CL5           | Project-native encodings and coding methods                             |
| CL6           | Native range coder, primorial/square anchors, structured text           |
| CL7           | Mathematical source rules, owner generation, range-coded zones          |
| CL8           | Structured header coding, prime-index coding, residual rules            |
| CL9           | Derived extension files and query-friendly prime-index blocks           |
| CL10          | Faster planning, additional mathematical rules, answer classification   |
| CL11 / CL11.1 | Keyed rollups, derived file ordering, improved integrity, one-row reads |
| CL12          | Physical disk units, CRC validation, native BF16/F16 tensor ingestion   |

The later laboratory implementations use the project's own range-coding and native arithmetic modules rather than treating a general-purpose compression library as the central codec.

### 7.2 CL1: modular-coordinate coding

CL1 compared several different representations.

| Representation    | Mathematical structure                        |
| ----------------- | --------------------------------------------- |
| `native_delta`    | Difference sequence                           |
| `for_block`       | Block minimum plus bounded offsets            |
| `grid`            | \\(X=BQ+r\\)                                  |
| `aligned`         | Segment number plus local residues            |
| `coprime`         | \\(X=BQ+\mathcal R_B[i]\\)                    |
| `aligned_coprime` | Aligned segments with coprime residue indexes |
| `wheel_bitmap`    | Periodic eligible positions plus occupancy    |
| `text_gzip`       | Conventional textual comparison               |

For `for_block`, if a block has minimum value \\(a\\), represent

\\[ \boxed{X_i=a+\delta_i.} \\]

The offset width can be derived from the block range:

\\[ w=\left\lceil \log_2(1+\max_i\delta_i) \right\rceil \\]

with a constant representation for zero-width cases.

CL1 also implemented the `upack` primitive, which uses the natural unsigned bit width for nonnegative streams.

The recorded CL1 test included 1,075 self-test checks and 480/480 encoded-operation matches in its measurement run.

It also demonstrated that the best coding strategy depends on data geometry: wheel structure was particularly effective on wheel-generated positions, while conventional delta coding remained competitive on sorted samples.

### 7.3 CL6: adaptive range coding

CL6 introduced a project-native 32-bit range coder with adaptive models.

Its coding families included symbol sequences, integer bit-length streams, and contextual byte streams.

The adaptive frequency model uses a Fenwick-tree-based cumulative-count structure.

For a symbol \\(s\\) with frequency \\(f_s\\) and total frequency \\(F\\), an ideal entropy code length is associated with

\\[ -\log_2\left(\frac{f_s}{F}\right). \\]

The adaptive coder updates its model as symbols are processed.

This permits repeated patterns to receive increasingly efficient code lengths.

The mathematical principle is information-theoretic; its finite-byte implementation is specified by the range-coder algorithm.

### 7.4 Primorial-anchored range coding

CL6 introduced `int_rc_anchor@B`.

For

\\[ B\in\\{6,30,210,2310\\}, \\]

represent an integer as

\\[ \boxed{X=BQ+r.} \\]

The quotient stream is delta-coded.

The residue stream uses an adaptive model conditioned on earlier residue values.

For instance, a recurring modular pattern may show a sequence of residues whose next value is highly predictable from the preceding value.

The codec can exploit this while preserving the exact quotient/remainder reconstruction.

### 7.5 Square-anchor coding

CL6 also introduced `int_rc_square`.

Represent an integer in the form

\\[ \boxed{X=k^2+s.} \\]

The square anchor is selected according to the codec's documented nearest-square policy.

If the data is concentrated near squares, then \\(s\\) may frequently equal

\\[ 0,\quad1,\quad-1. \\]

Those frequently occurring offsets can receive compact symbols.

Example:

\\[ 100,\ 101,\ 99,\ 121,\ 122,\ 120. \\]

This can be represented as square anchors and local offsets:

\\[ (10,0),\ (10,1),\ (10,-1),\ (11,0),\ (11,1),\ (11,-1). \\]

The identity \\(X=k^2+s\\) is universal exact for integer coordinates. The benefit of this encoding is measured on datasets with concentration near square anchors.

### 7.6 CL7: mathematical generation rules

CL7 significantly expanded the concept of storing a mathematical rule instead of a complete column.

Representative rules include:

| Rule      | Reconstruction                                         |
| --------- | ------------------------------------------------------ |
| `powaff`  | \\(v=MK^e+C\\)                                         |
| `modc`    | \\(v=u\bmod d\\)                                       |
| `owner`   | Least qualifying prime owner under the stage predicate |
| `cumsum`  | \\(v_i=\sum\_{j\le i}u_j\\)                            |
| `diff`    | \\(v_i=u_i-u\_{i-1}\\)                                 |
| `prodsum` | \\(v=AB\pm CD+k\\)                                     |
| `ratio3`  | Specified textual rendering of \\((A+k)B/C\\)          |

Every proposed rule is checked against the source values before selection.

For example, if a column is exactly

\\[ v_i=u_i\bmod7, \\]

the container can store the source column and a compact modular rule.

The derived column is regenerated during reconstruction.

This is a meaningful advancement because the rule itself becomes the compressed representation.

### 7.7 CL8–CL9: structured headers and derived datasets

The next development applies compression to the representation metadata itself.

CL8 added structured header coding using contextual tags, integer widths, string dictionaries, front coding, and repeated-key structures.

Instead of writing the same long field names into each object, the format records them through compact indexes and contextual references.

CL9 extended this to whole derived files.

For example, the research includes derived Buchstab and roughness-profile files computed from previously stored source ledgers.

Where a derived value matches the source-defined calculation, it can be regenerated from its dependencies.

This introduces a new level of storage optimization:

\\[ \boxed{ \text{Stored source data} + \text{exact generation program} = \text{derived dataset}. } \\]

The source program, dependency order, numeric-operation order, and rendering conventions form part of the reconstruction contract.

### 7.8 CL10: mathematical planning and encoded queries

CL10 introduced several important improvements.

Exponent-modular rules

\\[ \boxed{v=K^u\bmod d.} \\]

For \\(\gcd(K,d)=1\\), multiplicative order gives

\\[ K^{u+\operatorname{ord}\_d(K)} \equiv K^u\pmod d. \\]

For general finite modulus arithmetic, the exponent sequence is eventually periodic.

This offers a compact representation for modular exponent patterns.

Column-modulus rules

\\[ \boxed{v_i=u_i\bmod w_i.} \\]

Hybrid square anchors

\\[ \boxed{v=B(k^2+s)+r.} \\]

This combines square geometry with a modular remainder.

Residual rules

For

\\[ v_i=su_i+c+\varepsilon_i, \\]

the codec stores the source, parameters, and residuals.

Its exact sum can be computed as

\\[ \boxed{ \sum_i v_i = s\sum_i u_i+Nc+\sum_i\varepsilon_i. } \\]

This can support whole-column aggregation using previously available summaries.

CL10 also classified query answers into four modes:

| Answer class | Method                                    |
| ------------ | ----------------------------------------- |
| `summary`    | Return an existing aggregate or histogram |
| `generated`  | Evaluate a recorded mathematical rule     |
| `partial`    | Read a selected subset of values          |
| `full`       | Process the complete column               |

This is an especially important conceptual advancement: a query's computational cost becomes an explicit property of the encoded representation.

The CL10 planner optimizations reduced one 6-row, 40-column planning case from 164 seconds to 11.7 seconds. The broader test bundles recorded 40–45% planning-time reductions for the specified comparisons.

### 7.9 CL11: derived rollups and source dependencies

CL11 introduced more sophisticated inter-file relationships.

Suppose a detailed stage ledger contains rows grouped by target and prime stage.

A summary file may be obtained through

\\[ \boxed{ A_g=\sum\_{i:\operatorname{group}(i)=g}v_i. } \\]

Other supported group operations include minimum, maximum, first value, last value, and row count.

CL11.1 ensures that a derived rollup is ordered after the source file it references.

This enables reconstruction by a dependency-respecting traversal of the file plan.

For large scientific projects, this is useful because many summary tables and reporting files are exact functions of earlier data.

The container can therefore preserve their generation rule and source dependency.

### 7.10 CL12: physical disk coding

CL12 is particularly important for our disk-first 5iBER direction.

It introduced physical `.5upc` units with a fixed 16-slot layout.

CL12 physical unit layout

Each slot is 128 or 256 bytes, giving a total physical unit size of 2 KiB or 4 KiB.

Let \\(S\\) be the slot size.

The physical unit size is

\\[ \boxed{U=16S.} \\]

The data capacity per unit is

\\[ \boxed{D=15S.} \\]

Thus each unit has a nominal data fraction

\\[ \boxed{\frac DU=\frac{15}{16}=93.75\\%.} \\]

For logical stream offset \\(x\\),

\\[ q=\left\lfloor\frac xD\right\rfloor,\qquad r=x\bmod D. \\]

The corresponding physical byte address for a payload byte is

\\[ \boxed{ \operatorname{physical}(x) = q(16S)+S+r. } \\]

Status: Universal exact arithmetic for the specified CL12 physical-unit geometry.

The unit header contains its address, version, CRC records, segment-start metadata, stream length, and other reconstruction fields.

The decoder can read the units covering a requested segment and validate their contents.

CL12 also introduced native BF16/F16 ingestion from `.safetensors`.

Its documented self-test suite contains 15,040 checks, including physical-unit reconstruction, CRC validation, exact 16-bit tensor patterns, and source-file ingestion.

The `tensors` command was reported at approximately 100,000 values per second for combined encode/decode activity in the recorded implementation.

This is a concrete predecessor to the proposed Wave-Native `.5iber` format.

Source: [CL12 Physical Container and BF16 Coding Reference](https://drive.google.com/file/d/1LSSAzZv-GZzbAcWvHj-4D8fep86ud4np/view?utm_source=chatgpt.com).

## 8. Exact computation directly on the stored form

The coding project also demonstrated that encoded data can support useful operations directly.

### 8.1 Exact threshold queries

If

\\[ X=mQ+R \\]

and the threshold is

\\[ T=mQ_T+R_T, \\]

then

\\[ \boxed{ X\<T \iff Q\<Q_T \ \lor\ (Q=Q_T\land R\<R_T). } \\]

A query can therefore inspect the quotient first.

The RC6 test reported that only 0.05%–0.93% of queried rows required the remainder field under the selected threshold workloads.

### 8.2 Exact aggregate statistics

The same representation supports integer-exact sums and higher moments.

For integer values \\(K_i\\), the population variance is

\\[ \boxed{ \operatorname{Var}(K) = \frac{N\sum_iK_i^2-(\sum_iK_i)^2}{N^2}. } \\]

For rational-grid values \\(x_i=(g/D)K_i\\),

\\[ \boxed{ \operatorname{Var}(x) = \left(\frac gD\right)^2 \frac{N\sum_iK_i^2-(\sum_iK_i)^2}{N^2}. } \\]

Covariance follows the corresponding exact integer cross-product identity.

These are universal exact identities for every finite input population. Their machine implementations use arithmetic widths sufficient for the intermediate values.

The RC6 numerical experiments illustrated the benefit of exact integer aggregation on high-dynamic-range data, especially where direct floating-point moment subtraction encounters strong cancellation.

### 8.3 Block summaries and pruning

A sorted or bounded data block can carry a compact summary such as

\\[ (\min B,\max B,\sum B,\text{count}). \\]

For a threshold query \\(X\<T\\), a block whose maximum is below \\(T\\) contributes its full count.

A block whose minimum is at least \\(T\\) contributes zero.

The remaining blocks are inspected at finer resolution.

This is the principle behind the RC6 cold-storage query improvements.

The recorded benchmark reduced minimum logical bytes required from 1,202,755 for the whole-gzip reference to 20,087 for columnar storage with block summaries.

Status: Measured on the specified corpus and query.

This technique generalizes to databases, search indexes, telemetry repositories, and model-block selection.

## 9. Babel Field Tower: the native AI coding branch

The next major branch moved exact field coding into real neural-network computation.

### 9.1 BF16 representation

A BF16 word consists of:

\\[ \boxed{ 1\text{ sign bit} + 8\text{ exponent bits} + 7\text{ fraction bits}. } \\]

The exact bit reconstruction is

\\[ \boxed{ W=2^{15}S+2^7E+M. } \\]

The Babel representation separates these fields into independently coded planes.

### 9.2 Parapets and keeps

The initial Babel hierarchy uses:

\\[ \text{Parapet}=2048\text{ source bytes} \\]

and

\\[ \text{Strong keep}=16\text{ parapets} =32768\text{ source bytes}. \\]

Its nested coordinate structure is:

```
Tensor
   ↓
Keep
   ↓
Parapet
   ↓
Field plane
   ↓
Local source value
```

A strong-anchor table identifies the physical location of each keep.

This provides selective reads and bounded decoding.

The 32 KiB configuration used 189 keeps for the 6,188,800-byte source sample.

### 9.3 Exact reconstruction

The implementation reconstructs each BF16 source word from its fields.

The Step 7 and Step 8 checkpoints report byte-exact source reconstruction.

For the sample:

| Representation                   | Size        |
| -------------------------------- | ----------- |
| Original BF16                    | 6,188,800 B |
| Whole-stream zlib comparator     | 4,518,478 B |
| Babel, 32 KiB keeps              | 4,156,206 B |
| Babel, whole-stream field planes | 3,959,052 B |

The 32 KiB configuration saved approximately 8.02% versus the whole-stream zlib comparator in that test.

The whole-stream field-plane form saved approximately 12.38%, while the 32 KiB form provided independently addressable keeps.

This illustrates the central tradeoff between density and direct access.

### 9.4 Selective exponent and magnitude operations

Separating the fields enables selective computation.

For exponent extraction, the runtime requests only the exponent plane.

In Step 8, the measured exponent-only access times were:

| Operation                               | Mean latency |
| --------------------------------------- | ------------ |
| Babel exponent-only                     | 62.38 μs     |
| Block-zlib decode + exponent extraction | 148.08 μs    |

The selective Babel path was approximately 2.37× faster in the recorded test.

For absolute maximum scans, BF16 magnitude comparisons can use exponent and fraction fields.

The sign field is irrelevant to the magnitude.

Step 9 recorded:

| Operation                                  | Throughput              |
| ------------------------------------------ | ----------------------- |
| Block-zlib → BF16 → absolute maximum       | 116.43 million values/s |
| Babel exponent/fraction → absolute maximum | 144.99 million values/s |

The direct field path was approximately 1.245× faster.

### 9.5 Direct encoded-domain dot product

For vectors \\(w\\) and \\(x\\),

\\[ y=\sum_iw_ix_i. \\]

The Babel direct-compute path reconstructs weight values from sign/exponent/fraction fields into the arithmetic pipeline.

It uses bounded local state rather than producing an entire intermediate BF16 tensor.

Step 9 recorded:

| Path                      | Throughput              |
| ------------------------- | ----------------------- |
| Block-zlib → BF16 → dot   | 101.99 million values/s |
| Babel planes → direct dot | 120.15 million values/s |

The Babel result was approximately 1.178× faster, with the reported maximum numerical difference equal to zero under the test's fixed accumulation order.

### 9.6 Full-tensor GEMV

For matrix \\(W\\) and vector \\(x\\),

\\[ \boxed{y=Wx.} \\]

The streamed implementation partitions the weight matrix into blocks:

\\[ \boxed{ y_i=\sum_b\sum\_{j\in B_b}W\_{ij}x_j. } \\]

For every block, the runtime can decode or reconstruct weights locally and add their contribution to the output accumulator.

The Step 10 real-tensor measurements included:

| Tensor              | Block-zlib | Babel direct | Speedup |
| ------------------- | ---------- | ------------ | ------- |
| Q projection        | 16.759 ms  | 12.058 ms    | 1.3899× |
| MLP up projection   | 43.427 ms  | 31.277 ms    | 1.3885× |
| MLP down projection | 43.849 ms  | 31.611 ms    | 1.3871× |

Each case passed the resident-reference output-equality check.

### 9.7 Streamed layer bundles

Step 11 combined 21 real projection cases across layers 0, 16, and 31.

The aggregate results were:

| Execution         | Total time |
| ----------------- | ---------- |
| Resident raw BF16 | 180.423 ms |
| Block-zlib        | 526.722 ms |
| Babel staged      | 449.216 ms |
| Babel direct      | 380.331 ms |

Babel direct was approximately 1.385× faster than block-zlib for the compressed-stream comparison.

The representation also used approximately 11.16% fewer stored bytes than the equal-granularity block-zlib payloads.

This provided evidence for separating three policies:

\\[ \boxed{ \text{storage owner} \neq \text{compressed execution owner} \neq \text{resident execution owner}. } \\]

The storage representation and the fastest in-memory representation may be different.

### 9.8 Full transformer traversal

Step 14 extended the native test to all 32 transformer layers and 224 projection tensors.

The tested full projection storage footprint was:

| Form       | Bytes       |
| ---------- | ----------- |
| Raw BF16   | 629,145,600 |
| Block-zlib | 499,500,535 |
| Babel      | 443,535,854 |

The Babel representation was approximately 29.50% smaller than raw BF16 and 11.20% smaller than the equal-granularity block-zlib payloads.

The 8-token prefill and 1-token decode test preserved exact internal hidden-state and K/V-cache equality between the native execution policies.

### 9.9 Step 15: runtime ownership and memory budgets

Step 15 measured a resident-cache frontier.

Decode latency versus persistent raw weight memory

Step 15, 32-layer SmolLM2 projection runtime.

1.6K ms2.4K ms3.2K ms4K ms4.8K ms0 MiB32 MiB64 MiB128 MiB256 MiB384 MiBFull

The storage owner remains the compact Babel representation.

The execution owner selects which projection tensors receive persistent raw BF16 residency.

This provides a concrete memory-versus-runtime tradeoff for the tested native model traversal.

Status: Finite measured results on the recorded model, hardware, and workload.

Source checkpoints: [Step 7](https://drive.google.com/file/d/1Zt21ElpGn6A_KrtdxCwxoeGK6VW4PXe9/view?utm_source=chatgpt.com) · [Step 9](https://drive.google.com/file/d/1wcIewmJj492C550j58Oj9xS05C_FqOXQ/view?utm_source=chatgpt.com) · [Step 11](https://drive.google.com/file/d/107O5YTjAqy038B83gMJQJDZwJfxDvGqz/view?utm_source=chatgpt.com) · [Step 15](https://drive.google.com/file/d/10uRtEpATPHxbLY6_qg1wyC6jBaNSV5FE/view?utm_source=chatgpt.com).

## 10. Integrity, portability, and reproducibility

The 5UPC research also developed several important engineering controls.

### 10.1 Source reconstruction hashes

For a source byte sequence \\(X\\), compute

\\[ H=\operatorname{SHA256}(X). \\]

The decoder reconstructs \\(X'\\) and checks

\\[ \operatorname{SHA256}(X')=H. \\]

This supplies a practical integrity check for accidental corruption.

The exact-codec contract remains the stronger identity

\\[ \boxed{\operatorname{Decode}(\operatorname{Encode}(X))=X.} \\]

### 10.2 CL12 physical-unit CRC

Each CL12 physical unit carries CRC-32 records for its header and data.

The decoder validates the individual unit before assembling the logical stream.

This supports local identification of damaged storage units and selective range reconstruction.

### 10.3 Bundle-level integrity

CL11 introduced an 8-byte per-file digest prefix alongside a full bundle digest.

The bundle digest is constructed from file paths and complete file digests in the recorded order.

This gives each file a compact local diagnostic while retaining a complete bundle-level integrity record.

### 10.4 Deterministic coding

The RC6 research also identified the importance of reproducible headers, timestamps, stream ordering, and codec parameters.

The current native laboratory records hashes, source dependencies, selected codec modes, and test parameters.

For a future `.5iber` runtime, deterministic encoding would enable reproducible model builds and reliable block-by-block comparison across machines.

### 10.5 Optional authenticated storage

The original 5UPC reference also included keyed sealing with independent integrity and encryption modes.

The arithmetic encoding, source hashing, authenticated metadata, and encryption layers are separate.

The reconstruction coordinates remain exact and reversible, while the cryptographic layer provides its own protection properties.

For future public and community-facing model storage, standard authenticated-encryption mechanisms would provide a practical production implementation.

## 11. Planned coding advances: Lighthouse, Rays, Shears, and Flicker

This is where the current coding research leads.

The full 5iBER execution architecture places the disk representation at the foundation.

### 11.1 Lighthouse-based physical frames

A Lighthouse frame provides a stable execution/storage anchor.

For physical address \\(X\\) and frame size \\(A\\),

\\[ \boxed{ X=AQ+R. } \\]

The frame number is \\(Q\\), and the local offset is \\(R\\).

Nested Lighthouse frames can represent models, layers, tensors, keeps, and individual field planes.

### 11.2 Ray-generated addresses

A homogeneous physical stream can be generated by

\\[ \boxed{ \operatorname{offset}(k)=a+kd. } \\]

This makes the address of the next block an arithmetic calculation.

Variable-length compressed streams can use prefix lengths and sparse exceptions alongside the regular Ray descriptor.

### 11.3 Shear transformations

Logical execution coordinates can be translated to physical storage coordinates through exact quotient/remainder arithmetic.

For an additive displacement \\(\delta\\),

\\[ X'=X+\delta. \\]

If

\\[ X=mQ+R, \\]

the translated coordinates follow

\\[ \boxed{ Q'=Q+\left\lfloor\frac{R+\delta}{m}\right\rfloor, \qquad R'=(R+\delta)\bmod m. } \\]

This is universal exact arithmetic.

### 11.4 Flicker event coding

Instead of encoding every execution-state snapshot, the scheduler can retain a base state and a sequence of transitions.

\\[ \boxed{ S\_{t+1}=\operatorname{Apply}(S_t,\Delta_t). } \\]

The event \\(\Delta_t\\) may represent a memory-owner transition, prefetch activation, block release, KV-page activation, or execution-Rary boundary.

The arithmetic event representation is a proposed runtime application of the project's established phase/Flicker machinery.

### 11.5 Exact memory-budget allocation

For a fixed memory budget,

\\[ \boxed{ M\_{\rm total} = M\_{\rm runtime} +M\_{\rm KV} +M\_{\rm activation} +M\_{\rm scratch} +M\_{\rm IO} +M\_{\rm CPUhot} +M\_{\rm GPUhot}. } \\]

The proposed planner assigns each block a canonical identity and a storage/execution owner.

The compact disk representation can remain persistent while bounded working buffers support computation.

This is the essential transition from a coding format into an execution/storage subsystem.

## 12. Summary of proven arithmetic and measured implementation results

| Result                                                 | Mathematical or empirical scope                 | Classification                        |
| ------------------------------------------------------ | ----------------------------------------------- | ------------------------------------- |
| Euclidean quotient/remainder reconstruction            | All integers, positive modulus                  | Universal exact                       |
| Q/R addition, subtraction, multiplication              | Canonical integer coordinates                   | Universal exact                       |
| Q/R lexicographic comparison                           | Canonical integer coordinates                   | Universal exact                       |
| Common-denominator rational reconstruction             | All valid finite rational collections           | Universal exact                       |
| GCD granularity reduction                              | Integer-scaled data with recorded common factor | Universal exact                       |
| Residue projection when \\(d\mid m\\)                  | All integer coordinates                         | Universal exact                       |
| Primorial/factorial modular refinement                 | Nested divisibility anchors                     | Universal exact                       |
| Coprime-residue index reconstruction                   | Selected coprime alphabet and exact exceptions  | Universal exact                       |
| Delta, dictionary, run-length reconstruction           | Valid encoded streams                           | Universal exact                       |
| IEEE bit-plane reconstruction                          | Every source word in the specified IEEE width   | Universal exact                       |
| Nearest-grid error bound                               | Valid real inputs and rounding rule             | Universal exact bound                 |
| 5UPC columnar compression                              | Recorded \\(E=10^8\\) ledger files              | Measured, 3.02×                       |
| WHEEL_MASK compression                                 | Recorded 25-million-position domain             | Measured, 2.9×                        |
| CL1 encoded operations                                 | 480 selected cases                              | Measured exact agreement              |
| CL6–CL12 source-derived coding                         | Documented source/rule contracts and self-tests | Implemented and development-tested    |
| CL12 physical units                                    | 2 KiB/4 KiB units and tested CRC/reconstruction | Implemented and development-tested    |
| Babel BF16 exact reconstruction                        | Recorded source samples/tensors                 | Measured exact agreement              |
| Babel direct GEMV                                      | Tested real projection tensors                  | Measured exact agreement and speedups |
| Step 14 complete layer traversal                       | 32 layers and recorded prefill/decode workload  | Measured exact internal agreement     |
| Step 15 owner frontier                                 | Selected memory budgets and decode workload     | Measured                              |
| Wave-Native disk execution and bounded memory planning | Proposed Steps 16 onward                        | Research-stage architecture           |

## 13. Applications across computing

These coding methods can be applied to several different computational environments.

| Application               | Coding mechanism                                       | Benefit                                         |
| ------------------------- | ------------------------------------------------------ | ----------------------------------------------- |
| Scientific archives       | Exact Q/R and field-plane representations              | Reproducible compact storage                    |
| Financial records         | Decimal/rational grids                                 | Exact currency and fixed-scale reconstruction   |
| Sensor systems            | GRID and columnar coding                               | Controlled precision and lower transfer volume  |
| Data analytics            | Encoded comparisons and summaries                      | Reduced query I/O                               |
| Mathematical research     | Wheel masks, derived ledgers, owner fields             | Compact exact result storage                    |
| Distributed computation   | Exact integer reductions, deterministic data contracts | Reproducible aggregation                        |
| Databases                 | Block summaries, prefix ranks, indexed segments        | Faster targeted queries                         |
| Machine learning datasets | Exact tensor and metadata coding                       | Lower storage and reconstruction cost           |
| AI inference              | Field-direct compute, streaming, owner allocation      | Larger executable models on constrained systems |
| Edge devices              | Bounded memory, compact payloads                       | Storage-backed operation with controlled RAM    |

## 14. The complete 5UPC/5iBER coding principle

The combined research suggests a layered architecture:

```
Canonical source identity
          ↓
Mathematical representation
    Q/R, grids, fields,
    Rays, anchors, rules
          ↓
Structural coding
    delta, dictionary,
    wheel, predictor,
    range coder
          ↓
Physical storage
    Lighthouse frames,
    units, keeps, indexes
          ↓
Execution and query plan
    summary, generated,
    partial, full
          ↓
Exact memory ownership
    stream, warm,
    CPU, GPU
          ↓
Direct computation
          ↓
Reconstruction / result
```

This shows why the coding advances are so important to the AI project.

The most powerful aspect of 5UPC is its ability to preserve exact numerical meaning while changing the stored representation.

The most powerful aspect of the CL1–CL12 research is that it turns mathematical relationships into executable compression and query rules.

The most powerful aspect of Babel is that real BF16 weights can be consumed directly from an encoded field representation.

And the next major advancement is combining these into one coherent disk-native model-execution architecture.

\\[ \boxed{ \begin{aligned} \text{5UPC} &:\ \text{exact representation and reconstruction}\\\ \text{CL1--CL12} &:\ \text{native structural coding and encoded operations}\\\ \text{Babel} &:\ \text{exact field-level neural computation}\\\ \text{5iBER Wave} &:\ \text{disk-first scheduling and bounded-memory execution} \end{aligned} } \\]

The central research direction is to use mathematical descriptions, precise source dependencies, and native arithmetic execution to reduce the storage traffic and working memory needed for increasingly powerful computations.

Additional primary records: [5UPC RC6 Findings Index](https://drive.google.com/file/d/1GheluqH8I-mXmvJmP78PnrhgI4ZEiZ-N/view?utm_source=chatgpt.com) · [CL1 Encoded Operations](https://drive.google.com/file/d/1FiXVCEuSlbV0Q2u5yIce71qeCi8_5tIi/view?utm_source=chatgpt.com) · [CL10 Mathematical Coding Rules](https://drive.google.com/file/d/1F0Jkd6wdI4LyzueOtBitBgz5OjU9aP24/view?utm_source=chatgpt.com) · [CL11.1 Derived Rollups](https://drive.google.com/file/d/1bM4edNvSONHDRC1qTIHiSYJHMMAkDV8y/view?utm_source=chatgpt.com).
