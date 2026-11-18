# 5UP / 5iBER — Computing on the Stored Representation

Detailed mathematical and HPC reference · October 29, 2026

Computing on the Stored Representation is one of the most important developments in the 5UP/5UPC/5iBER research because it changes the role of encoded data from passive storage into an active computational representation.

The fundamental idea is:

\\[ \boxed{\text{Store data in coordinates that support the required arithmetic directly.}} \\]

A traditional processing pipeline often follows:

```
Compressed file
    ↓
Decode complete values
    ↓
Construct working arrays
    ↓
Perform computation
    ↓
Encode/store results
```

The 5UP approach introduces another path:

```
Encoded Q/R or field representation
    ↓
Read only required encoded fields
    ↓
Apply exact coordinate arithmetic
    ↓
Accumulate compact result state
    ↓
Reconstruct the result
```

For AI computation, the corresponding goal is to compute with individual encoded weight blocks as they pass through bounded execution buffers, rather than retaining complete weight matrices in memory.

The research has developed three complementary methods:

- Arithmetic on stored coordinates: exact integer addition, subtraction, multiplication, comparison, aggregation, and numerical moments.
- Queries on stored fields: quotient-first filtering, block summaries, prefix masks, rank queries, selective reads, and sparse corrections.
- Direct execution on encoded payloads: BF16 field-plane computation, bounded tensor GEMV, deterministic streaming, and memory-owner selection.

The following explanation uses the RC6 findings register, the Lean/HPC development materials, and the measured 5iBER AI Steps 8–15. Additional algebraic consequences and prospective applications are identified separately.

## 1. The mathematical foundation: Q/R as an arithmetic representation

### 1.1 Exact quotient/remainder coordinates

For any integer \\(X\\) and positive modulus \\(m\\), define

\\[ Q=\left\lfloor\frac Xm\right\rfloor,\qquad R=X-mQ. \\]

Then

\\[ \boxed{X=mQ+R,\qquad 0\le R\<m.} \\]

This representation is unique.

Status: universal exact identity. It holds for every integer \\(X\\) and every positive integer modulus \\(m\\), using Euclidean division.

The pair \\((Q,R)\\) simultaneously stores coarse and fine numerical information.

The quotient identifies the interval

\\[ mQ\le X\<m(Q+1), \\]

while the remainder specifies the exact position within that interval.

For fixed-precision data, suppose the physical value is

\\[ x=\frac{g}{D}X, \\]

where \\(g,D\\) are positive integer scale parameters.

The stored coordinate is still \\(X=mQ+R\\), and the exact value is

\\[ \boxed{x=\frac{g(mQ+R)}{D}.} \\]

All arithmetic can be performed on integer coordinates, followed by one final rational conversion.

### 1.2 Addition with a carry

Given

\\[ X=mQ_x+R_x,\qquad Y=mQ_y+R_y, \\]

write

\\[ S=R_x+R_y. \\]

Then

\\[ \boxed{ Q\_{X+Y} = Q_x+Q_y+\left\lfloor\frac Sm\right\rfloor } \\]

and

\\[ \boxed{R\_{X+Y}=S\bmod m.} \\]

Because \\(R_x,R_y\\) both lie between zero and \\(m-1\\), the carry is either zero or one.

For example, with \\(m=100\\):

\\[ X=347=(3,47),\qquad Y=286=(2,86). \\]

Adding the remainders:

\\[ 47+86=133=1(100)+33. \\]

Therefore

\\[ (3,47)+(2,86)=(6,33), \\]

representing

\\[ \boxed{633}. \\]

The operation is exact for arbitrarily large integers.

### 1.3 Subtraction with a borrow

For \\(X-Y\\), define

\\[ b= \begin{cases} 1,&R_x\<R_y,\\\ 0,&R_x\ge R_y. \end{cases} \\]

Then

\\[ \boxed{ Q\_{X-Y}=Q_x-Q_y-b } \\]

and

\\[ \boxed{ R\_{X-Y}=R_x-R_y+bm. } \\]

For example,

\\[ (5,12)-(2,47)=(2,65) \\]

at modulus 100, representing

\\[ 512-247=265. \\]

This remains an exact identity for signed results under the Euclidean quotient/remainder convention.

### 1.4 Multiplication directly in Q/R coordinates

Expanding

\\[ XY=(mQ_x+R_x)(mQ_y+R_y) \\]

gives

\\[ XY=m^2Q_xQ_y+mQ_xR_y+mQ_yR_x+R_xR_y. \\]

Therefore

\\[ \boxed{ Q\_{XY} = mQ_xQ_y+Q_xR_y+Q_yR_x+ \left\lfloor\frac{R_xR_y}{m}\right\rfloor } \\]

and

\\[ \boxed{ R\_{XY}=(R_xR_y)\bmod m. } \\]

The multiplication is performed using coordinate fields, with an exact carry from the remainder product.

The same procedure applies to arbitrary-precision integers. A fixed-width implementation selects sufficiently wide intermediates or checked multiplication.

### 1.5 Exact scalar multiplication

For an integer scalar \\(a\\),

\\[ aX=m(aQ)+aR. \\]

The normalized representation becomes

\\[ \boxed{ Q\_{aX}=aQ+\left\lfloor\frac{aR}{m}\right\rfloor, \qquad R\_{aX}=aR\bmod m. } \\]

The formula includes the necessary normalization for arbitrary signed scalars.

### 1.6 Comparison as an order-preserving coordinate operation

For canonical Q/R coordinates at a common modulus,

\\[ \boxed{ X\<Y \iff Q_x\<Q_y \quad\lor\quad (Q_x=Q_y\ \land\ R_x\<R_y). } \\]

Status: universal exact order identity.

This is the basis of one of RC6's most useful measured discoveries: for many comparisons, the quotient alone determines the answer.

The remainder is consulted only when the quotient values tie.

### 1.7 An important distinction: encoded values and compressed bytes

The mathematical coordinate representation is \\((Q,R)\\). The physical file may then compress those coordinates using delta coding, bit packing, or another entropy codec.

Thus there are two layers of work:

1. Field access: unpack the necessary stored Q/R fields.
2. Value reconstruction: combine those fields into the original numeric value.

Computing on stored representation can eliminate the second operation for many queries. It can also avoid expanding a complete array of reconstructed values.

The RC6 benchmark specifically found that field unpacking was a dominant cost of its original Python implementation, motivating native C or vectorized field decoders.

## 2. The quotient-first query method

### 2.1 How a threshold query works

Suppose we store four-decimal-place values using

\\[ D=10{,}000,\qquad m=1000. \\]

Consider:

\\[ x=1.2534,\quad y=1.4999,\quad z=1.3010. \\]

Their integer coordinates are:

| Value  | Integer \\(X\\) | Quotient \\(Q\\) | Remainder \\(R\\) |
| ------ | --------------- | ---------------- | ----------------- |
| 1.2534 | 12,534          | 12               | 534               |
| 1.4999 | 14,999          | 14               | 999               |
| 1.3010 | 13,010          | 13               | 10                |

Now ask:

\\[ x\ge1.3000? \\]

The threshold integer is 13,000, represented by \\((13,0)\\).

- The first value has \\(Q=12\\), so the comparison is resolved immediately.
- The second has \\(Q=14\\), so it is likewise resolved.
- The third has \\(Q=13\\), so its remainder is checked.

The exact comparison algorithm is:

```
def qr_ge(q, r, threshold_q, threshold_r):    if q > threshold_q:        return True    if q < threshold_q:        return False    return r >= threshold_r
```

### 2.2 Why this matters for disk I/O

The RC6 computing-on-stored-form test used 400,000 four-decimal-place values.

RC6 encoded column — physical storage

Quotient: 69,038 B

9.0%

Remainder: 699,635 B

90.9%

Total container: 769,475 bytes, including 802 bytes beyond the two encoded streams.

Across five tested thresholds, the remainder was consulted for between 0.05% and 0.93% of rows.

The recorded tie counts were 208, 1,246, 3,712, 1,696, and 193 rows.

Every comparison result matched the direct numerical reference.

The experiment read approximately 9.1% of the encoded container for the quotient-first query.

Status: finite exact query validation on 400,000 values, with universal comparison correctness.

Source: [RC6 Findings Index — C1–C6](https://drive.google.com/file/d/1GheluqH8I-mXmvJmP78PnrhgI4ZEiZ-N/view?utm_source=chatgpt.com).

### 2.3 Query selectivity determines the advantage

The key quantity is the number of quotient ties.

For a threshold \\(T\\), define

\\[ N\_{\rm tie}(T)=\\#\\{i:Q_i=Q_T\\}. \\]

Then a selective query requires the quotient stream and the remainder entries corresponding to those ties.

The resulting storage-access cost is approximately

\\[ \boxed{ B\_{\rm query}(T) = B_Q+B\_{\rm selectedR}(T)+B\_{\rm index}. } \\]

A threshold falling in a heavily populated quotient band may require many remainder values.

A threshold outside the common quotient bands may be answered almost entirely from the quotient.

This makes query-selective storage particularly useful for threshold searches, range predicates, min/max discovery, ordered filtering, and sorting.

For point queries, the file also needs a suitable seekable block index. RC6's delta-coded quotient stream was naturally efficient for scans, while a seekable block-index design supports direct ordinal lookup.

## 3. Exact sums performed on the encoded representation

This is RC6 finding C4 and one of the most important applications of the mathematical closure properties.

### 3.1 The direct sum identity

Suppose

\\[ X_i=mQ_i+R_i. \\]

For \\(N\\) values,

\\[ \sum\_{i=1}^{N}X_i = \sum\_{i=1}^{N}(mQ_i+R_i). \\]

By distributivity,

\\[ \boxed{ \sum\_{i=1}^{N}X_i = m\sum\_{i=1}^{N}Q_i+ \sum\_{i=1}^{N}R_i. } \\]

If the original values use a physical scale \\(g/D\\),

\\[ \boxed{ \sum\_{i=1}^{N}x_i = \frac gD \left( m\sum_iQ_i+\sum_iR_i \right). } \\]

This is exact integer/rational arithmetic.

Status: universal exact for every finite collection of values on the stated integer grid, of arbitrary length.

### 3.2 Worked example

Take the four-decimal-place values

\\[ x_1=1.2534,\quad x_2=1.4999,\quad x_3=1.3010. \\]

With \\(m=1000\\), their encoded coordinates are

\\[ (12,534),\qquad(14,999),\qquad(13,10). \\]

Sum the quotient column:

\\[ \sum Q_i=12+14+13=39. \\]

Sum the remainder column:

\\[ \sum R_i=534+999+10=1543. \\]

Combine:

\\[ \sum X_i=1000(39)+1543=40543. \\]

Apply the decimal scale:

\\[ \boxed{\sum x_i=4.0543.} \\]

Every intermediate operation is integral.

An implementation can retain only two accumulators while traversing the encoded streams.

### 3.3 Exact RC6 experimental result

The 400,000-value RC6 test recorded the exact total

\\[ \boxed{\frac{229864672319}{625}.} \\]

The comparison found:

| Method                                  | Recorded result                                         |
| --------------------------------------- | ------------------------------------------------------- |
| Encoded Q/R integer sum                 | Exact rational result                                   |
| Ordinary floating-point sum             | Absolute error approximately \\(7.58\times10^{-6}\\)    |
| Python `math.fsum`                      | Absolute error approximately \\(1.47\times10^{-8}\\)    |
| Direct Q/R versus ordinary float timing | Approximately 1.9× faster in the tested implementations |

The exactness result reproduced independently on the FX-8350.

The finite benchmark supports the general algebraic method and supplies evidence about the implementation's behavior.

The important property is that the answer is accumulated as a rational number, with rounding deferred until an output representation is requested.

### 3.4 Parallel sums and exact recombination

Suppose a dataset is partitioned into segments \\(D_1,\ldots,D_k\\).

Each worker returns

\\[ S_j=m\sum\_{i\in D_j}Q_i+\sum\_{i\in D_j}R_i. \\]

Then

\\[ \boxed{S=\sum\_{j=1}^{k}S_j.} \\]

Associativity and commutativity of integer addition permit workers to finish and merge in arbitrary order.

This is the same algebraic principle used in the HPC segment-fold and owner-reduction research.

The corresponding application is an exact distributed aggregate that is reproducible across different worker counts and segment boundaries.

## 4. Exact multiplication, products, and dot products

### 4.1 Products of encoded values

For two integer-grid values,

\\[ x=\frac{g_x}{D_x}X,\qquad y=\frac{g_y}{D_y}Y, \\]

their product is

\\[ \boxed{ xy=\frac{g_xg_y}{D_xD_y}XY. } \\]

The integer product \\(XY\\) can be computed directly from the Q/R fields using the multiplication rule in Section 1.

Thus the exact product remains rational.

### 4.2 Exact dot products

For two vectors,

\\[ \mathbf x=(x_1,\ldots,x_N),\qquad \mathbf y=(y_1,\ldots,y_N), \\]

with common grid scales,

\\[ x_i=\frac{g_x}{D_x}X_i,\qquad y_i=\frac{g_y}{D_y}Y_i, \\]

the dot product becomes

\\[ \boxed{ \mathbf x\cdot\mathbf y = \frac{g_xg_y}{D_xD_y} \sum\_{i=1}^{N}X_iY_i. } \\]

All products and the accumulator can be computed as integers.

For example,

\\[ \mathbf x=(1.25,2.50),\qquad \mathbf y=(3.00,4.00). \\]

Choose \\(D_x=D_y=100\\) and \\(g_x=g_y=1\\).

The integer vectors are

\\[ \mathbf X=(125,250),\qquad \mathbf Y=(300,400). \\]

Then

\\[ \mathbf X\cdot\mathbf Y = 125(300)+250(400) = 137500. \\]

Therefore

\\[ \boxed{\mathbf x\cdot\mathbf y=13.75.} \\]

Status: universal exact finite-vector identity.

### 4.3 Matrix-vector multiplication

The same construction extends to

\\[ \mathbf y=W\mathbf x. \\]

Suppose every weight and input value has a suitable exact integer-grid representation:

\\[ W\_{ij}=\alpha A\_{ij},\qquad x_j=\beta X_j. \\]

Then

\\[ \boxed{ y_i=\alpha\beta\sum_j A\_{ij}X_j. } \\]

This gives an exact integer-coordinate matrix-vector formulation with a rational output scale.

Its practical application depends on the numerical representations being used.

For fixed-grid scientific data, the operation can be carried out as exact integer accumulation.

For neural-network BF16 weights, the current 5iBER path performs direct reconstruction of the required BF16 values from field planes and uses the chosen floating-point arithmetic contract for accumulation.

A future integer-grid or quantized neural kernel could exploit the exact integer formulation more directly.

### 4.4 Summed products and cross-statistics

For two data columns, maintain the integer accumulators

\\[ S_x=\sum X_i,\qquad S_y=\sum Y_i, \\]

\\[ S\_{xx}=\sum X_i^2,\qquad S\_{yy}=\sum Y_i^2,\qquad S\_{xy}=\sum X_iY_i. \\]

These five quantities are sufficient for many common statistical operations.

They also support segment merging through componentwise integer addition.

This is an especially useful interface for large analytical systems: a segment returns five exact integers and a count rather than a reconstructed numerical array.

## 5. Exact variance, covariance, and correlation

This is the RC6 C7–C11 research line.

The experiments show why arithmetic on stored coordinates is valuable for numerical reliability as well as data movement.

### 5.1 Exact population variance

Let

\\[ x_i=\frac gD K_i \\]

for integer coordinates \\(K_i\\).

Define

\\[ S_1=\sum_iK_i,\qquad S_2=\sum_iK_i^2. \\]

The population mean is

\\[ \mu=\frac gD\frac{S_1}{N}. \\]

The population variance is

\\[ \boxed{ \operatorname{Var}(x) = \left(\frac gD\right)^2 \frac{NS_2-S_1^2}{N^2}. } \\]

The numerator

\\[ \boxed{V=NS_2-S_1^2} \\]

is an integer.

Status: universal exact identity for any finite nonempty integer-grid dataset.

This permits exact calculation even when the mean is very large relative to the spread.

### 5.2 Exact covariance

For

\\[ x_i=\alpha X_i,\qquad y_i=\beta Y_i, \\]

define

\\[ S_x=\sum_iX_i,\qquad S_y=\sum_iY_i,\qquad S\_{xy}=\sum_iX_iY_i. \\]

Then

\\[ \boxed{ \operatorname{Cov}(x,y) = \alpha\beta \frac{NS\_{xy}-S_xS_y}{N^2}. } \\]

The covariance numerator is integral.

Its sign is therefore determined by exact integer arithmetic.

### 5.3 Correlation

Define the integer centered moments

\\[ A=NS\_{xx}-S_x^2, \\]

\\[ B=NS\_{yy}-S_y^2, \\]

\\[ C=NS\_{xy}-S_xS_y. \\]

For nonzero variances and positive grid scales,

\\[ \boxed{ \rho=\frac{C}{\sqrt{AB}}. } \\]

The integers \\(A,B,C\\) can be accumulated exactly. The final square root can be evaluated at the requested numerical precision.

The covariance sign and correlation sign are exact consequences of \\(C\\).

### 5.4 Worked small example

Consider the exact values

\\[ x=(10,11,12). \\]

Here,

\\[ N=3,\quad S_1=33,\quad S_2=365. \\]

Therefore

\\[ V=3(365)-33^2=1095-1089=6. \\]

The population variance is

\\[ \boxed{\operatorname{Var}(x)=\frac69=\frac23.} \\]

The entire result is exact.

### 5.5 The high-dynamic-range RC6 test

The RC6 C8 experiment used 200,000 values per column, with numerical values near \\(10^9\\) and a spread on the order of 50.

The ratio of mean-squared to variance was approximately

\\[ \frac{\mu^2}{\sigma^2}\approx1.2\times10^{15}. \\]

This is a difficult case for floating-point evaluation of

\\[ E[x^2]-E[x]^2 \\]

because both terms are large and their difference is relatively small.

Recorded population variance

| Exact integer-coordinate calculation        | 833.701274186718 |
| ------------------------------------------- | ---------------- |
| Floating-point two-pass                     | 833.701274188305 |
| Floating-point Welford                      | 833.701273778979 |
| Floating-point one-pass \\(E[x^2]-E[x]^2\\) | 5,120            |

The exact coordinate calculation produced the reference rational result.

The corresponding covariance test recorded:

\\[ \boxed{\operatorname{Cov}\_{\rm exact}=+1667.039\ldots} \\]

while the one-pass floating-point expression returned \\(-5248\\) in the tested run.

This is a significant practical application of stored-form arithmetic: exact integer accumulation preserves the correct sign of the relationship.

### 5.6 Hardware performance

RC6 C9 also measured the computational cost.

| Hardware         | Exact integer moments | Welford float |
| ---------------- | --------------------- | ------------- |
| Modern cloud CPU | 11.9 ms               | 13.6 ms       |
| FX-8350          | 32.6 ms               | 26.9 ms       |

The exact method was faster in the first measurement and the floating-point Welford method was faster on the FX-8350.

The recorded integer coordinates reached approximately 44 bits, and squared products reached approximately 88 bits. Some intermediate moment expressions reached roughly 104 bits.

Thus a suitable native implementation uses at least 128-bit intermediate arithmetic for that measured range.

The universal mathematical identities apply to arbitrary integer magnitudes; the fixed-width implementation guarantees depend on its accumulator bounds.

## 6. General exact statistical reductions

The five-accumulator scheme naturally extends the stored-form method.

For example, exact sample variance is

\\[ \boxed{ s^2= \left(\frac gD\right)^2 \frac{NS_2-S_1^2}{N(N-1)} } \\]

for \\(N\ge2\\).

Exact weighted means follow from integer weights \\(w_i\ge0\\):

\\[ \boxed{ \mu_w = \frac gD \frac{\sum_iw_iK_i}{\sum_iw_i} } \\]

when the total weight is positive.

For polynomial moments,

\\[ \boxed{ M_k=\sum_iK_i^k. } \\]

Once \\(M_0,\ldots,M_k\\) are accumulated, raw and central moments through order \\(k\\) can be constructed using binomial expansions.

These are universal exact algebraic extensions of the RC6 method.

Additional applications include regression sufficient statistics, calibration, anomaly detection, exact histograms, reproducible batch analytics, and scientific measurements.

They are natural candidates for expanded native 5UPC query operators.

## 7. Aggregation and computation across independent segments

The stored-form arithmetic combines naturally with the FiberSpace HPC segment-fold machinery.

### 7.1 Segment summaries

For a segment \\(D_j\\), define the summary

\\[ \boxed{ F(D_j)= (N_j,S\_{x,j},S\_{y,j},S\_{xx,j},S\_{yy,j},S\_{xy,j}). } \\]

Two summaries are combined componentwise:

\\[ \boxed{F(A\cup B)=F(A)+F(B)} \\]

when \\(A\\) and \\(B\\) form a disjoint partition of the data.

Because the components are integer counts and sums, the merge is associative and commutative.

This yields a reproducible execution architecture:

```
Segment 0 → exact summary ──┐
Segment 1 → exact summary ──┤
Segment 2 → exact summary ──┼──► integer merge
Segment 3 → exact summary ──┘           ↓
                               exact final statistic
```

The reduction is mathematically exact for arbitrary finite segment partitions.

This is closely related to the Lean `SegmentFold`, `SegmentDecomposition`, and `ExecutionLaws` development.

### 7.2 Parallel reproducibility

RC6 C21 measured six-worker execution against one-worker execution on the FX-8350.

| Operation           | One worker | Six workers | Speedup |
| ------------------- | ---------- | ----------- | ------- |
| Corpus construction | 39.0 s     | 8.0 s       | 4.9×    |
| Gzip needle query   | 1.14 s     | 0.26 s      | 4.4×    |
| Column query        | 0.89 s     | 0.19 s      | 4.7×    |
| Folder sum          | 1.22 s     | 0.30 s      | 4.1×    |

The exact integer aggregates retained their values under the tested worker configurations.

The research also established that floating-point reductions are sensitive to the grouping structure of arithmetic operations. In one C22 test, changing the loop from a flat reduction to per-file partial reductions changed the floating-point error by roughly 125× while keeping the worker count fixed at one.

This reinforces the usefulness of exact summary objects: the mathematical output is independent of the scheduling and partition structure.

### 7.3 Streaming sufficient statistics

A major further application is maintaining a small persistent statistical state while scanning arbitrarily large datasets.

For covariance, the persistent state needs only a count and five sums.

Its size is determined by the integer precision of those accumulators.

The source dataset may contain millions or billions of entries, while the computational state contains a fixed number of exact integers.

The resulting approach is useful for low-RAM scientific computing, streaming data warehouses, distributed analytics, and large experimental ledgers.

## 8. Stored-form Boolean operations, modular queries, and bitmaps

The Q/R representation connects directly to the 5UP modular-signature and HPC PrefixMask research.

### 8.1 Exact divisibility predicates

For positive \\(d\\),

\\[ \boxed{d\mid X\iff X\bmod d=0.} \\]

If \\(X=mQ+R\\) and \\(d\mid m\\), then

\\[ X\bmod d=R\bmod d. \\]

Therefore

\\[ \boxed{ d\mid X\iff d\mid R \qquad(d\mid m). } \\]

Status: universal exact.

This permits divisibility queries to operate on the remainder coordinate for supported moduli.

### 8.2 Stored modular predicates

Let a predicate be defined by a residue class:

\\[ P(X)=[X\equiv a\pmod d]. \\]

When \\(d\mid m\\), it can be evaluated through

\\[ \boxed{P(X)=[R\equiv a\pmod d].} \\]

For example, a database can store integer coordinates under modulus 210 and evaluate divisibility by 2, 3, 5, or 7 through the local remainder.

A stored modular signature can support many such predicates using the same underlying integer.

### 8.3 Periodic masks

Suppose a Boolean predicate repeats with period \\(w\\):

\\[ b(n+w)=b(n). \\]

Define its one-period mass

\\[ \mu=\sum\_{r=0}^{w-1}b(r) \\]

and exclusive prefix count

\\[ P(r)=\sum\_{i=0}^{r-1}b(i). \\]

Then

\\[ \boxed{ \operatorname{rank}(n) = \left\lfloor\frac nw\right\rfloor\mu + P(n\bmod w). } \\]

This counts the qualifying positions before \\(n\\) using arithmetic and a one-period prefix table.

The count in any interval \\([a,b)\\) is

\\[ \boxed{ \operatorname{rank}(b)-\operatorname{rank}(a). } \\]

Status: universal exact for arbitrary positive periods and finite intervals.

The FiberSpace `MURHPCPeriodicMask`, `MURHPCPrefixMaskIndex`, and associated query modules formalize these periodic and interval-count relationships.

### 8.4 Exact selection by rank

For a Boolean mask, define

\\[ \operatorname{rank}(n)=\\#\\{i\<n:b(i)=1\\}. \\]

The selected position of ordinal \\(k\\) is

\\[ \boxed{ \operatorname{select}(k) = \min\\{n:\operatorname{rank}(n+1)>k\\}. } \\]

This provides a bridge between compact ordinal indexes and physical positions.

Its applications include sparse arrays, filtered datasets, compressed index structures, and packed model-block ownership.

### 8.5 Intersections and unions

For Boolean masks \\(A,B\\),

\\[ \boxed{|A\cup B|=|A|+|B|-|A\cap B|.} \\]

If both masks are periodic, their intersection is periodic with a period dividing

\\[ \operatorname{lcm}(w_A,w_B). \\]

This supplies a method for constructing a combined periodic mask.

For compatible residue classes, CRT or generalized congruence solving determines the intersection classes.

This is directly related to the MUR paired-Ray and modular obstruction calculations.

### 8.6 PrefixMask plus sparse corrections

The HPC research also uses a regular base mask with sparse exceptions.

For a base mask \\(B\\), addition set \\(E\_+\\), and removal set \\(E\_-\\),

\\[ \boxed{ H=(B\setminus E\_-)\cup E\_+. } \\]

An exact query can then combine the regular-prefix count with the corrected exceptional positions.

The computational advantage is that a mostly periodic state is represented by one reusable pattern and a small changing state.

The same concept can be applied to active tensor blocks, CPU/GPU owner schedules, and KV-page state.

## 9. Joins, sorting, and indexed searching

These are additional applications of the universal Q/R order and equality identities.

### 9.1 Equality and join keys

For canonical coordinates at a common modulus,

\\[ \boxed{ X=Y\iff(Q_x,R_x)=(Q_y,R_y). } \\]

This means an exact equality join can use the encoded pair as a key.

A database may compare the quotient first and the remainder only for matching quotient groups.

### 9.2 Sorting

Lexicographic sorting of canonical Q/R pairs produces the same order as sorting the underlying integers:

\\[ \boxed{ \operatorname{sort}(X_i) \equiv \operatorname{sort}\_{\rm lex}(Q_i,R_i). } \\]

This applies to signed integers under Euclidean division as well.

In columnar storage, quotient bands can be processed first, followed by remainder ordering within the bands.

### 9.3 Block-level pruning

For block \\(B_j\\), store exact summaries

\\[ L_j=\min\_{i\in B_j}X_i, \qquad U_j=\max\_{i\in B_j}X_i. \\]

For a threshold query \\(X\ge T\\):

- If \\(U_j\<T\\), the whole block is below the threshold.
- If \\(L_j\ge T\\), the whole block qualifies.
- Otherwise the block is examined using its encoded columns.

This is an exact block-pruning rule.

### 9.4 RC6 cold-storage benchmark

The RC6 C14–C16 research measured a folder query using block summaries and encoded columns.

Logical bytes required to answer the query

0350,000700,0001,050,0001,400,000Whole gzipColumnarPruned columnar

The pruned representation required approximately 59.9× fewer logical bytes than the whole-gzip reference.

The block-summary sidecar occupied approximately 0.39% of the store and eliminated 75% of the blocks for the tested query.

On the FX-8350, the recorded wall-clock results were approximately:

| Method          | Query time |
| --------------- | ---------- |
| Whole gzip      | 1.06 s     |
| Columnar        | 0.81 s     |
| Pruned columnar | 0.02 s     |

The findings also separated format-level bytes required from actual OS disk transfers.

Linux readahead affected physical reads, so both logical bytes and observed storage traffic are useful performance measurements.

The same principle is directly applicable to model-block queries and selective dataset reads.

## 10. Direct operations on IEEE BF16 field planes

The AI work adds a second, distinctly important form of stored-representation computation.

Here, the representation is the raw floating-point bit pattern divided into fields.

### 10.1 BF16 field identity

A BF16 value consists of:

\\[ S:1\text{ bit},\qquad E:8\text{ bits},\qquad M:7\text{ bits}. \\]

Its 16-bit word is

\\[ \boxed{ W=2^{15}S+2^7E+M. } \\]

For normal finite values,

\\[ \boxed{ x=(-1)^S2^{E-127} \left(1+\frac M{128}\right). } \\]

Subnormal values, signed zeros, infinities, and NaNs follow their respective BF16 exponent/field encodings.

The raw-bit reconstruction is exact for every 16-bit pattern.

### 10.2 Field-plane storage

The Babel implementation stores the fields separately:

```
BF16 words
     ↓
Sign plane
Exponent plane
Mantissa plane
     ↓
Independent encoded fields
```

Each field may be accessed according to the needs of the operation.

The full word can be reconstructed from the fields, including special-value bit patterns.

### 10.3 Exact absolute maximum

For finite BF16 values, the absolute magnitude order follows the sign-cleared BF16 word order.

Define

\\[ A=W\mathbin{\&}\texttt{0x7FFF}. \\]

The maximum absolute finite value can be identified by finding the maximum such magnitude word.

A numerical implementation additionally defines its NaN and special-value policy.

The Step 9 direct-field benchmark returned the same maximum-magnitude word as the raw reference:

\\[ \boxed{\texttt{0x4071}.} \\]

Measured throughput:

| Method                                    | Million values/s |
| ----------------------------------------- | ---------------- |
| Resident raw BF16 absolute maximum        | 3,733.90         |
| Block-zlib plus absolute maximum          | 86.39            |
| Babel direct field-plane absolute maximum | 102.45           |

The Babel direct field-plane operation was approximately 18.6% faster than the block-zlib path for this operation.

Measured Step 9 native result.&#x20;

field_compute.log

### 10.4 Dot product on encoded field planes

For a dot product

\\[ D=\sum_i w_ix_i, \\]

the native Babel path reconstructs each required \\(w_i\\) from its field representation at the point of computation.

The benchmark recorded:

\\[ D\_{\rm raw}=D\_{\rm Babel}=D\_{\rm blockz}=25.390934 \\]

at the reported precision, with zero maximum absolute difference.

Measured throughput:

| Method                    | Million values/s |
| ------------------------- | ---------------- |
| Resident raw BF16         | 730.64           |
| Block-zlib + dot          | 77.55            |
| Babel direct planes + dot | 83.38            |

This establishes a measured native performance benefit from direct consumption of encoded fields.

### 10.5 Full tensor GEMV

The same approach extends to matrix-vector multiplication:

\\[ y_i=\sum_jW\_{ij}x_j. \\]

Instead of constructing the entire raw BF16 matrix as a working array, the kernel consumes bounded encoded blocks.

For the actual 960×2560 MLP down-projection tensor:

| Method                      | GEMV latency |
| --------------------------- | ------------ |
| Resident raw BF16           | 15.097 ms    |
| Block-zlib                  | 43.849 ms    |
| Babel reconstructed staging | 37.284 ms    |
| Babel direct field planes   | 31.611 ms    |

The direct-field method was approximately 1.387× faster than the compressed block-zlib comparison, and all outputs passed exact agreement against the resident BF16 reference for the tested arithmetic path.&#x20;

mlp_down_proj_weight.log



Step 11 subsequently measured 21 projections across layers 0, 16, and 31:

\\[ T\_{\rm BabelDirect}=380.331\text{ ms}, \\]

\\[ T\_{\rm BlockZlib}=526.722\text{ ms}, \\]

a measured 1.3849× speedup for the bundle.&#x20;

STEP11_CHECKPOINT.md



### 10.6 Direct compute and bounded memory

The broader computational structure is:

\\[ \boxed{ \text{encoded block} \rightarrow \text{register-level value reconstruction} \rightarrow \text{arithmetic}. } \\]

Working memory depends on the block buffer, active vectors, and accumulation state.

The Step 12 implementation used fixed 64-byte runtime directory entries and maintained storage ownership separately from execution ownership.&#x20;

STEP12_CHECKPOINT.md



These design rules are foundational for the next disk-first 5iBER runtime.

## 11. Additional stored-form arithmetic rules

The Q/R framework supports a broader set of operations than those benchmarked in the initial RC6 experiments.

These rules are useful for designing a general-purpose encoded-computation API.

### 11.1 Modulus conversion

Suppose a value is represented in base \\(m\\):

\\[ X=mQ+R. \\]

To convert it to base \\(n>0\\), compute

\\[ \boxed{ Q'=\left\lfloor\frac{mQ+R}{n}\right\rfloor, \qquad R'=(mQ+R)\bmod n. } \\]

This is exact for all integer values and positive moduli.

When \\(n\mid m\\), more of the conversion can be derived directly from the existing quotient and remainder fields.

For example, if \\(m=1000\\) and \\(n=100\\),

\\[ Q'=10Q+\left\lfloor\frac R{100}\right\rfloor, \qquad R'=R\bmod100. \\]

This supports conversion between Lighthouse scales, storage blocks, and numerical precision bands.

### 11.2 Division and exact rational results

For integers \\(X,Y\\) with \\(Y\ne0\\),

\\[ \frac XY=\frac{mQ_x+R_x}{mQ_y+R_y}. \\]

The resulting value can be retained as a rational pair \\((N,D)\\).

It may be normalized by

\\[ g=\gcd(|N|,|D|), \\]

\\[ \boxed{ (N',D')= \left(\frac Ng,\frac Dg\right). } \\]

This extends exact stored-form computation to division, ratios, normalized statistics, and weighted quantities.

A Q/R-only implementation can normalize integer quotients when an integer result is required, while the rational representation carries arbitrary exact ratios.

### 11.3 Exact polynomial evaluation

For an integer polynomial

\\[ f(X)=a_0+a_1X+\cdots+a_kX^k, \\]

the addition and multiplication rules allow its evaluation through Q/R coordinates.

Horner's rule gives

\\[ f(X)=a_0+X(a_1+X(a_2+\cdots)). \\]

The arithmetic identity is universal and exact. The actual computational cost depends on integer magnitude, field packing, and the chosen operation sequence.

### 11.4 Minima, maxima, and extrema

Because canonical Q/R coordinates preserve numerical order,

\\[ \boxed{ \min(X_1,\ldots,X_N) = \operatorname{decode} \bigl(\min\_{\rm lex}(Q_i,R_i)\bigr). } \\]

The corresponding statement holds for maxima.

For field-separated floating-point data, sign-aware ordering and special-value policies provide the comparable operation.

### 11.5 Exact range counts and histograms

For a bin

\\[ [a,b), \\]

define

\\[ H[a,b)=\sum_i\mathbf1\_{a\le X_i\<b}. \\]

Each membership test can be performed through Q/R comparisons.

For repeated regular predicates, a periodic mask and prefix-rank index can replace repeated elementwise testing.

For an arbitrary finite integer-grid dataset, the exact histogram count is an integer.

### 11.6 Other proposed operators

The following operator table separates the mathematical foundation from the native implementation status.

| Operation                     | Mathematical basis                      | Project status                                                      |
| ----------------------------- | --------------------------------------- | ------------------------------------------------------------------- |
| Addition / subtraction        | Carry/borrow Q/R arithmetic             | Universal exact; RC6 tested                                         |
| Multiplication                | Q/R product normalization               | Universal exact; RC6 algebra                                        |
| Integer scalar multiplication | Remainder normalization                 | Universal exact                                                     |
| Division                      | Exact rational representation           | Universal exact; proposed generalized API                           |
| Comparison                    | Lexicographic Q/R order                 | Universal exact; RC6 tested                                         |
| Sum                           | \\(m\sum Q+\sum R\\)                    | Universal exact; RC6 tested                                         |
| Variance / covariance         | Integer moment numerators               | Universal exact; RC6 tested                                         |
| Correlation                   | Exact centered moments plus square root | Universal exact inputs; numerical final evaluation                  |
| Min/max                       | Q/R order or field-plane magnitude      | RC6 and Step 9 tested paths                                         |
| Range filtering               | Q-first comparison                      | RC6 tested                                                          |
| Group-by / equality joins     | Canonical encoded equality              | Universal exact; native expansion candidate                         |
| Histogram                     | Exact Boolean predicates and rank       | Mathematical foundation established; generalized operator candidate |
| Dot products                  | Integer products or BF16 field compute  | Mathematical identity; native Step 9–11 tested                      |
| Matrix-vector products        | Block reductions                        | Native Step 10–14 tested                                            |
| Polynomial evaluation         | Encoded addition/multiplication         | Universal exact; generalized API candidate                          |
| Modulus conversion            | Q/R re-encoding                         | Universal exact; runtime integration candidate                      |
| Sparse updates                | Prefix masks and owner-fold operations  | Lean/HPC source development                                         |
| Distributed summaries         | Associative integer reduction           | Universal exact; RC6 parallel tests                                 |

## 12. Important implementation rules

Several implementation rules follow from the research.

### 12.1 Keep the numerical coordinate canonical

For integer Q/R storage:

\\[ 0\le R\<m. \\]

For fixed-grid numerical storage, retain the scale and signed-value convention.

This ensures arithmetic, ordering, and reconstruction remain consistent.

### 12.2 Use wide-enough integer arithmetic

The required accumulator width depends on both data magnitude and record count.

For example, if

\\[ |K_i|\le B, \\]

then

\\[ \left|\sum_iK_i\right|\le NB \\]

and

\\[ \sum_iK_i^2\le NB^2. \\]

These bounds can be checked before allocating an accumulator representation.

For arbitrary-sized datasets, arbitrary-precision arithmetic supplies the general implementation.

### 12.3 Match the stored format to the operation

Comparisons may need mostly quotient data.

Sums require the relevant quotient and remainder contributions.

Statistics use exact aggregate accumulators.

BF16 dot products use full numerical values reconstructed directly from field planes.

Amax can use magnitude fields.

Periodic membership queries use masks and rank tables.

The objective is to move and reconstruct only the information required by the selected operation.

### 12.4 Preserve reproducible arithmetic order

For exact integer calculations, associative reductions permit flexible partitioning.

For floating-point neural kernels, the execution contract specifies accumulation ordering, intermediate precision, and special-value behavior.

Step 14's native test reported exact agreement between the raw and Babel execution paths for the final hidden state and persistent K/V cache across the 32-layer traversal, using deterministic synthetic input embeddings.&#x20;

STEP14_CHECKPOINT.md



### 12.5 Keep computation and confidentiality as separate layers

The Q/R representation is invertible and supports arithmetic transformations. It is therefore an effective computational representation.

Confidentiality can be provided independently through authenticated encryption of the stored fields or payload blocks.

This allows exact computational structure and storage security to be designed with separate, explicit contracts.

## 13. The direct connection to Lighthouse, Rays, Shears, and Flicker

This is the most valuable direction for the next 5iBER development.

The stored-representation arithmetic can extend from numerical values to the execution process itself.

Proposed Wave-Native compute pipeline

Canonical model file on SSD

Exact block identities and payload representations

Lighthouse + Shear

Exact physical addressing

Rays + PrefixMask

Execution traversal and block selection

Flicker + First Owner

Exact current execution state and memory-tier policy

Bounded RAM / VRAM + direct compute

Consume the necessary payload and reuse the allocation

### 13.1 Lighthouse as a physical execution anchor

Suppose a Lighthouse starts at byte address \\(A\_\ell\\), and a Ray uses stride \\(d\\).

Then regular block positions may be generated as

\\[ \boxed{ \operatorname{offset}(\ell,k)=A\_\ell+kd. } \\]

The arithmetic is exact for every legal block ordinal.

For variable-sized encoded blocks, the physical format can retain compact prefix offsets or exception records.

### 13.2 Shear as the address transform

Let

\\[ X=AQ+R. \\]

A logical-to-physical Shear maps the execution coordinate to an actual file offset.

This provides an exact alternative to large flat address lists when the layout has regular structure.

### 13.3 Rays as the compute schedule

A dense transformer already has a known order of mathematical operations.

Therefore its execution Rays can describe ordered streams of Q, K, V, O, gate, up, and down projection blocks.

The next read can be scheduled from the execution graph.

### 13.4 Flicker as compact state change

Let \\(S_t\\) be the base execution-owner state and \\(\Delta_t\\) the current update.

Then

\\[ \boxed{ S\_{t+1}=\operatorname{Apply}(S_t,\Delta_t). } \\]

A compact Flicker event system could track changes in active blocks, owner placements, prefetch windows, and KV-page state.

The mathematical foundation is exact finite-state transition and sparse-set algebra. Its native implementation belongs to the proposed Step 16–20 development.

### 13.5 The complete intended result

The computational goal becomes

\\[ \boxed{ \begin{aligned} \text{Disk payload} &\xrightarrow{\text{Lighthouse/Shear}} \text{exact address}\\\ &\xrightarrow{\text{Ray/PrefixMask}} \text{selected data}\\\ &\xrightarrow{\text{Flicker/Owner}} \text{bounded execution buffer}\\\ &\xrightarrow{\text{direct arithmetic}} \text{result}. \end{aligned} } \\]

This combines the two branches of the research: exact Q/R arithmetic and native encoded-field computation.

## 14. Arithmetic certainty and measured scope

The distinction between mathematical generality and implementation evidence can be stated affirmatively.

| Research result                           | Scope established                                                                     |
| ----------------------------------------- | ------------------------------------------------------------------------------------- |
| Canonical Q/R arithmetic                  | All integers and every positive modulus                                               |
| Carry/borrow, multiplication, comparison  | All canonical Q/R pairs                                                               |
| Exact integer-grid sums and products      | Arbitrary finite input lengths                                                        |
| Variance, covariance, rational reductions | Arbitrary finite integer-grid datasets satisfying the stated denominators             |
| Periodic rank/count formulas              | All periods and finite intervals                                                      |
| Exact segment merging                     | All finite partitions satisfying the aggregation contract                             |
| RC6 Q-first filtering                     | Five thresholds over 400,000 values, with exact answers                               |
| RC6 exact moments                         | Recorded 200,000-row-per-column tests, independently checked on the relevant hardware |
| RC6 parallel analytics                    | One-to-six-worker FX-8350 measurements                                                |
| Native BF16 direct dot and Amax           | Recorded Step 9 benchmark                                                             |
| Full-tensor Babel GEMV                    | Three Step 10 tensors and 21 Step 11 projection cases                                 |
| Full transformer traversal                | 32 layers, 224 projections, exact raw/Babel comparison in the tested configuration    |
| Lighthouse/Ray disk-native executor       | Formalized research design for the next implementation stages                         |

The universal identities apply at arbitrary integer magnitudes and to finite collections of arbitrary length. The documented numerical tests establish concrete execution results within their recorded dataset and hardware configurations.

## 15. Overall significance

The research has established three substantial computational capabilities.

First, numerical exactness can be carried inside an encoded representation. Addition, multiplication, sums, variance, covariance, and other statistics can be evaluated through integer-coordinate arithmetic with exact rational results.

Second, storage access can follow the structure of the query. Quotient-first comparisons, block summaries, periodic masks, and prefix ranks allow many operations to inspect a small portion of the stored information.

Third, model computation can consume encoded weight fields directly. The Babel experiments demonstrate real BF16 tensor computation with bounded reconstruction and tested advantages over comparable compressed-stream alternatives.

The next unifying development is to apply these ideas to the entire execution memory hierarchy.

\\[ \boxed{ \textbf{5UP/5iBER Computing on Stored Representation} = \text{Exact arithmetic} + \text{Selective access} + \text{Direct encoded compute} + \text{Bounded memory execution}. } \\]

For our AI project, the strongest opportunity is the fourth component: using the first three to support a disk-native execution engine whose memory requirements are explicitly planned and controlled.

That is how the existing mathematics can contribute to running substantially larger models on less-powerful machines, while measuring the corresponding latency and storage tradeoffs.

The primary detailed experimental record is the [5UPC RC6 Findings Index (C1–C22)](https://drive.google.com/file/d/1GheluqH8I-mXmvJmP78PnrhgI4ZEiZ-N/view?utm_source=chatgpt.com), together with the Step 9–15 native checkpoint results and the organized Lean/HPC source family.

5UP / 5UPC / 5iBER / FiberSpace HPC — Detailed Mathematical and Computational Reference

The research on Computing on the Stored Representation is one of the most important advances in the 5UPC and 5iBER program.

It changes the relationship between storage and computation. Instead of treating an encoded file as a passive object that must first be reconstructed into a conventional array, the stored coordinates themselves can support arithmetic, comparisons, statistics, modular queries, indexing, and selected numerical operations.

The fundamental objective is:
\[
\boxed{
\text{Stored mathematical representation}
\longrightarrow
\text{direct computation}
\longrightarrow
\text{exact result}
}
\]

The original RC6 research established the core arithmetic and measured its benefits. The CL1–CL12 laboratory extended this into exact mathematical rules, source-derived columns, block summaries, partial decoding, and physical disk containers. The AI work subsequently extended the principle to BF16 field-level computation and native GEMV.

These results now form the mathematical foundation of our proposed disk-first 5iBER execution subsystem.
1. Four levels of computation on stored data
The research distinguishes four increasingly sophisticated ways to obtain a result from an encoded dataset.
Summary

Read a stored sum, count, histogram, minimum, or maximum.

Example: return the sum of a 4,096-row block from its summary.


Generated

Evaluate a deterministic mathematical rule from source coordinates.

Example: compute \(v_i=u_i\bmod7\).


Partial

Read selected fields, rows, or blocks.

Example: inspect quotient ties in a threshold query.


Full

Process the entire encoded logical column through its exact representation.

Example: sum every quotient and remainder contribution.



These are the four answered_by classifications implemented in CL10 and carried forward into CL11–CL12.
A full operation can still be performed directly on encoded fields. The important distinction is between the amount of logical data involved, the encoded streams accessed, and the amount of conventional data reconstructed into memory.

The most valuable principle is:
\[
\boxed{
\text{Compute with the smallest sufficient mathematical state.}
}
\]

For example, a comparison can often be answered by the quotient alone, while a complete sum uses both quotient and remainder information.

2. The universal quotient–remainder arithmetic
2.1 Canonical representation
For every integer \(X\) and positive modulus \(m\), define
\[
Q=\left\lfloor\frac Xm\right\rfloor,
\qquad
R=X-mQ.
\]

Then
\[
\boxed{X=mQ+R,\qquad0\le R<m.}
\]

Arithmetic status: universal and exact for all integers and positive moduli.

This is the division-algorithm representation underlying DEC_QR, RAT_QR, grid, aligned, coprime, and several CL1 encoding families.

The quotient describes the coarse position and the remainder describes the local position.

For example, choose \(m=1000\).
\[
X=123456=123(1000)+456.
\]

The encoded coordinates are
\[
(Q,R)=(123,456).
\]

2.2 Exact addition with a carry
Let
\[
X=mQ_x+R_x,\qquad
Y=mQ_y+R_y.
\]

Set
\[
s=R_x+R_y.
\]

Then
\[
\boxed{
Q_{X+Y}=Q_x+Q_y+
\left\lfloor\frac{s}{m}\right\rfloor
}
\]

and
\[
\boxed{R_{X+Y}=s\bmod m.}
\]

Because both remainders are smaller than \(m\), the carry belongs to \(\{0,1\}\).

For example,
\[
X=123456,\qquad Y=28790.
\]

At modulus 1000,
\[
X=(123,456),\qquad Y=(28,790).
\]

The remainder sum is
\[
456+790=1246.
\]

The carry is one and the new remainder is 246.

Therefore,
\[
(Q,R)_{X+Y}=(152,246).
\]

Reconstruction gives
\[
152000+246=152246,
\]

exactly matching the ordinary sum.
2.3 Exact subtraction with a borrow
Define
\[
b=\mathbf1_{R_x<R_y}.
\]

Then
\[
\boxed{
Q_{X-Y}=Q_x-Q_y-b
}
\]

and
\[
\boxed{
R_{X-Y}=R_x-R_y+bm.
}
\]

This works for signed integer results under Euclidean quotient/remainder conventions.

For instance,
\[
123456-28790=94666.
\]

The quotient is
\[
123-28-1=94,
\]

and the remainder is
\[
456-790+1000=666.
\]

Hence
\[
94666=94(1000)+666.
\]

2.4 Exact multiplication
Expand the product:
\[
XY=(mQ_x+R_x)(mQ_y+R_y).
\]

Then
\[
XY=
m^2Q_xQ_y
+mQ_xR_y
+mQ_yR_x
+R_xR_y.
\]

Separating the quotient and remainder gives
\[
\boxed{
Q_{XY}
=
mQ_xQ_y+Q_xR_y+Q_yR_x+
\left\lfloor\frac{R_xR_y}{m}\right\rfloor
}
\]

and
\[
\boxed{
R_{XY}=R_xR_y\bmod m.
}
\]

Arithmetic status: universal exact.

This is especially useful because the only remainder reduction occurs on the product of two locally bounded values.

It gives a finite-width implementation a predictable bound for the local multiplication, while the full quotient arithmetic uses appropriately sized integer accumulators.
2.5 Exact ordering
For canonical coordinates at the same modulus,
\[
\boxed{
X<Y
\iff
Q_x<Q_y
\ \lor\
(Q_x=Q_y\land R_x<R_y).
}
\]

The same approach gives equality, greater-than comparison, and closed or half-open interval membership.

This makes the encoded representation order-preserving when compared lexicographically.

It is one of the strongest results of the RC6 computation experiments.
2.6 Additional exact arithmetic rules
The same representation supports several useful derived identities.

For an integer scalar \(c\),
\[
cX=m(cQ)+cR.
\]

Canonicalize the second term using Euclidean division:
\[
\boxed{
Q_{cX}=cQ+\left\lfloor\frac{cR}{m}\right\rfloor,
\qquad
R_{cX}=cR\bmod m.
}
\]

For division by a positive integer \(d\), define the Euclidean quotient of the represented value:
\[
\boxed{
\left\lfloor\frac Xd\right\rfloor
=
\left\lfloor\frac{mQ+R}{d}\right\rfloor.
}
\]

A corresponding canonical \((Q',R')\) can be obtained at any chosen output modulus.

For a polynomial
\[
P(X)=a_0+a_1X+\cdots+a_kX^k,
\]

the same integer-coordinate arithmetic can evaluate \(P\) using additions and multiplications.

This gives a direct route to exact integer polynomial evaluation, modular transformations, and certain scientific calculations.

3. Exact comparisons and threshold queries
This was the most compelling query-specific result in the original RC6 experiments.
3.1 Comparing using the quotient first
Suppose the threshold is
\[
T=mQ_T+R_T.
\]

For a stored value \(X=mQ_x+R_x\), comparison separates into three cases:
Condition	Comparison result
\(Q_x<Q_T\)	\(X<T\)
\(Q_x>Q_T\)	\(X>T\)
\(Q_x=Q_T\)	Compare \(R_x\) with \(R_T\)

Only quotient ties require the remainder.

This gives the exact count formula
\[
\boxed{
\#\{i:X_i<T\}
=
\#\{i:Q_i<Q_T\}
+
\#\{i:Q_i=Q_T,\ R_i<R_T\}.
}
\]

Arithmetic status: universal exact for every finite collection of canonical coordinates.
3.2 Example
Consider the stored data
\[
X=[1201,1250,1302,1399,1401,1520]
\]

with modulus 100.

The coordinates are:
\(X\)	\(Q\)	\(R\)
1201	12	1
1250	12	50
1302	13	2
1399	13	99
1401	14	1
1520	15	20

Take the threshold \(T=1350\), so
\[
(Q_T,R_T)=(13,50).
\]

The first two values satisfy \(Q<13\).

The last two satisfy \(Q>13\).

Only the two values in quotient band 13 require remainder comparisons:
\[
2<50,\qquad99>50.
\]

Therefore,
\[
\boxed{\#\{X<1350\}=3.}
\]

The complete answer follows from six quotient comparisons and two remainder comparisons.
3.3 Measured RC6 result
The source experiment used 400,000 four-decimal-place values.

The container had the following recorded sizes:
RC6 encoded field sizes




Quotient — 69,038 bytes (9.0%)


Remainder — 699,635 bytes (90.9%)


Total container: 769,475 bytes, including framing. The field percentages are rounded.
Across five tested thresholds, the remainder was consulted for only:
\[
208,\quad1246,\quad3712,\quad1696,\quad193
\]

out of 400,000 rows.

That corresponds to approximately 0.05%–0.93% of the rows.

The logical query footprint was approximately 9.1% of the encoded container.

Experimental status: measured and exactly matched to the direct threshold counts at all five tested thresholds.

The strongest gain occurs when quotient comparisons resolve nearly all rows. A threshold with many quotient ties produces a larger local remainder workload.
3.4 Generalization to range, sort, minimum, and joins
The same lexicographic identity supports exact interval selection.

For
\[
L\le X<U,
\]

evaluate the conjunction of two quotient-first comparisons.

For minimum and maximum queries, the minimum or maximum quotient determines the candidate band, and the remainder determines the final value within that band.

For sorting, the pair \((Q,R)\) is an exact sort key.

For equality joins at a shared modulus,
\[
\boxed{
X_i=Y_j
\iff
Q_i=Q_j\land R_i=R_j.
}
\]

These are universal mathematical consequences of canonical quotient/remainder coordinates.

The RC6 benchmark directly measured threshold counting. The broader operations are natural exact encoded-query extensions, with runtime behavior determined by indexing, packing, and data distribution.
4. Exact sums on stored quotient/remainder fields
An important discovery is that an entire column can be summed using its encoded integer streams.

Let
\[
X_i=mQ_i+R_i.
\]

Then
\[
\boxed{
\sum_{i=1}^{N}X_i
=
m\sum_{i=1}^{N}Q_i
+
\sum_{i=1}^{N}R_i.
}
\]

The runtime needs two integer accumulators:
\[
S_Q=\sum_iQ_i,
\qquad
S_R=\sum_iR_i.
\]

The exact result is
\[
S=mS_Q+S_R.
\]

This holds for every finite collection of integers and any common positive modulus.
4.1 Fixed-decimal sums
Suppose source values are represented by a common scale \(D\):
\[
x_i=\frac{K_i}{D}.
\]

Then
\[
\boxed{
\sum_i x_i=\frac{\sum_iK_i}{D}.
}
\]

If the codec removes a common factor \(g\), so that \(K_i=gJ_i\), then
\[
\boxed{
\sum_i x_i=\frac gD\sum_iJ_i.
}
\]

The accumulator operates on integers, and the final result can be retained as an exact rational number.
4.2 RC6 exact-sum measurement
The RC6/C4 experiment recorded an exact sum of
\[
\boxed{
\frac{229864672319}{625}
=
367783475.7104.
}
\]

The measured deviations of two floating-point aggregation methods were:
Method	Recorded absolute error
Ordinary float summation	\(7.584\times10^{-6}\)
Python math.fsum	\(1.469\times10^{-8}\)
Exact encoded integer sum	\(0\)

The encoded route was approximately 1.9× faster than the tested decoded float-sum path on the recorded workload.

On the FX-8350 test, the actual integer arithmetic accounted for approximately 9.19 ms of a 368.2 ms direct-path execution. Most of the time was spent unpacking and restoring the encoded streams using Python.

This is especially important for native development: the arithmetic was a small fraction of the measured runtime.
4.3 Segment-independent exact sums
Suppose the data is partitioned into disjoint subsets \(D_1,\ldots,D_k\).

Then
\[
\boxed{
\sum_{x\in D}x
=
\sum_{j=1}^{k}\sum_{x\in D_j}x.
}
\]

For integer or exact rational accumulation, the result is independent of segment processing order.

The same property allows parallel workers to compute independent partial sums and merge them afterward.

Status: Universal exact for arbitrary finite partitions, with sufficiently wide integer arithmetic.

This is useful in large-data analytics, scientific ledgers, financial aggregation, parallel database engines, and distributed computation.
5. Exact variance, covariance, and higher moments
The RC6/C7–C11 experiments extended encoded computation beyond sums.

This is one of the project's strongest numerical results.
5.1 Exact variance
Let
\[
x_i=\frac gD K_i
\]

for integers \(K_i\) and a common rational scale \(g/D\).

The population variance is
\[
\operatorname{Var}(x)
=
\frac1N\sum_i(x_i-\overline x)^2.
\]

Define the exact integer sums
\[
S_1=\sum_iK_i,
\qquad
S_2=\sum_iK_i^2.
\]

Then
\[
\boxed{
\operatorname{Var}(x)
=
\left(\frac gD\right)^2
\frac{NS_2-S_1^2}{N^2}.
}
\]

Every quantity in the numerator is integral.

Arithmetic status: universal exact for any finite rational-grid population.

This means a stored-form variance operation needs only the count, the first-moment sum, and the second-moment sum.
5.2 Exact covariance
For two columns
\[
x_i=\frac{g_x}{D_x}K_i,
\qquad
y_i=\frac{g_y}{D_y}L_i,
\]

define
\[
S_K=\sum_iK_i,
\quad
S_L=\sum_iL_i,
\quad
S_{KL}=\sum_iK_iL_i.
\]

Then
\[
\boxed{
\operatorname{Cov}(x,y)
=
\frac{g_xg_y}{D_xD_y}
\frac{NS_{KL}-S_KS_L}{N^2}.
}
\]

The result can be retained as an exact rational.
5.3 Why exact arithmetic matters for large-offset data
Consider a dataset concentrated near \(10^9\), with variation of only a few tens of units.

The variance is computed from two large quantities:
\[
E[x^2],\qquad E[x]^2.
\]

Both may be close to \(10^{18}\), even though their difference is only around \(10^3\).

The RC6 test measured:
Method	Variance
Exact Q/R integer route	833.701274186718
One-pass floating-point moment difference	5120
Two-pass floating-point computation	833.701274188305
Welford computation	833.701273778979

The exact route provided the reference mathematical value.

The measured covariance example was equally informative:
Method	Covariance
Exact Q/R route	+1667.03923363355
One-pass float on a modern core	−5248
One-pass float on FX-8350	+1664

The experiment demonstrates the significance of exact integer accumulation when the mean is much larger than the variation.

The exact result was identical on the two tested machines.
5.4 Intermediate-width requirements
Suppose each scaled integer \(K_i\) requires up to \(b\) signed bits.

A product \(K_i^2\) may require approximately \(2b\) bits, followed by additional bits for accumulation over \(N\) values.

Consequently, the accumulator width must be selected from the actual maximum magnitudes and sample count.

The RC6 experiments encountered intermediate values reaching approximately 104 bits, motivating 128-bit or multiprecision integer arithmetic.

For general-purpose implementation, a conservative bound for nonnegative \(b\)-bit magnitudes is
\[
\boxed{
\sum_{i=1}^{N}K_i^2
<
N2^{2b}.
}
\]

The machine-width decision can be made using this bound.
5.5 Parallel variance through mergeable summaries
A useful exact summary for a segment is
\[
\boxed{
\Sigma(D)=
\left(
N,\ \sum_iK_i,\ \sum_iK_i^2
\right).
}
\]

Two segment summaries merge by componentwise addition:
\[
\Sigma(D_1\sqcup D_2)
=
\Sigma(D_1)+\Sigma(D_2).
\]

The final variance follows from the combined summary.

For covariance, extend the summary to
\[
\boxed{
\Sigma_{xy}(D)=
(N,S_K,S_L,S_{KK},S_{LL},S_{KL}).
}
\]

This supports exact segment-parallel correlation and covariance calculations.
5.6 Higher moments
The same structure extends to raw integer moments:
\[
\boxed{S_k=\sum_iK_i^k.}
\]

Any fixed-degree polynomial statistic that can be expressed using these sums can be evaluated from encoded integer coordinates.

For example,
\[
\sum_i(aK_i^2+bK_i+c)
=
aS_2+bS_1+cN.
\]

This is exact for arbitrary integers \(a,b,c\).

Potential applications include higher-order sensor statistics, polynomial feature extraction, exact risk metrics, and scientific verification.

Research status: The first and second moments, variance, and covariance are directly supported by the RC6 implementation and measurements. Higher-degree moment summaries follow from universal polynomial identities and are natural extensions of the same system.

6. Modular computations directly on stored remainders
This part connects 5UPC coding directly to 5UP modular geometry.
6.1 Remainder-only modular queries
Suppose
\[
X=BQ+R
\]

and \(d\mid B\).

Then
\[
X\bmod d=R\bmod d.
\]

Therefore,
\[
\boxed{
\#\{i:X_i\bmod d=a\}
=
\#\{i:R_i\bmod d=a\}.
}
\]

Status: Universal exact.

The original values can remain encoded while the modular count is obtained from the remainder stream.

For example, let
\[
B=30,\qquad d=6.
\]

If
\[
X=30Q+17,
\]

then
\[
X\bmod6=17\bmod6=5.
\]

This relationship holds for every quotient value \(Q\).
6.2 Histograms of residue classes
Define a residue histogram for a selected modulus \(d\):
\[
H_d(a)=\#\{i:X_i\bmod d=a\}.
\]

Then
\[
\boxed{\sum_{a=0}^{d-1}H_d(a)=N.}
\]

If \(d\mid B\), the histogram can be constructed from the encoded \(R\) field.

For disjoint segments,
\[
\boxed{
H_{D_1\sqcup D_2}(a)=H_{D_1}(a)+H_{D_2}(a).
}
\]

These identities make residue histograms naturally parallel and mergeable.

CL1 implemented mod_count(d,a), and the later CL10–CL12 work used zoned residue histograms to answer selected modular queries through summaries.
6.3 Modular column rules
The CL7–CL12 implementation lineage contains several source-derived modular operations.
Rule	Mathematical operation	Recorded implementation
modc	\(v_i=u_i\bmod d\)	CL7 onward
modcol	\(v_i=u_i\bmod w_i\)	CL10 onward
powmod	\(v_i=K^{u_i}\bmod d\)	CL10 onward
powaff	\(v_i=M_iK^{e_i}+C_i\)	CL7 onward
owner	Canonical qualifying divisor owner	CL7 onward
signmap	\(v_i=M[\operatorname{sign}(u_i)]\)	CL8 onward

The source-derived rules are checked against the actual source columns before being selected for storage.
6.4 Modular exponentiation and periodic orbits
For positive modulus \(d\), consider
\[
a_n=K^n\bmod d.
\]

When
\[
\gcd(K,d)=1,
\]

the multiplicative order \(\operatorname{ord}_d(K)\) satisfies
\[
\boxed{
K^{n+\operatorname{ord}_d(K)}
\equiv K^n\pmod d.
}
\]

Status: Universal exact for units modulo \(d\).

The sequence therefore has a finite periodic representation.

For example, modulo 7,
\[
3^1,3^2,3^3,3^4,3^5,3^6
\equiv
3,2,6,4,5,1\pmod7.
\]

The cycle repeats every six exponents.

A stored column determined by such a sequence can be generated from the base, modulus, exponent coordinate, and orbit structure.

For general finite modular multiplication, eventual periodicity provides the corresponding finite-state description.

This suggests an application to periodic lookup tables, simulation sequences, modular transforms, and event generators.
6.5 Native source-derived arithmetic
The project also developed formula rules such as
\[
\boxed{v_i=sA_iB_i+k}
\]

and
\[
\boxed{v_i=A_iB_i\pm C_iD_i+k.}
\]

These appear in the prod and prodsum families.

The columns can be computed from referenced source coordinates rather than stored independently when the rules reproduce the original values.

For scientific ledgers, this can eliminate entire redundant columns while preserving source-level reconstruction.
7. Computing through mathematical source rules
The CL7–CL12 work expanded the original quotient/remainder idea into a more general principle:
\[
\boxed{
\text{A stored column may be represented by its exact construction rule.}
}
\]

This is particularly valuable when a large dataset contains columns that are deterministic functions of other columns.
7.1 Affine transformations
Suppose
\[
v_i=a u_i+b
\]

for fixed integers \(a,b\).

The complete column can be represented by its source reference and the two coefficients.

A sum can be answered directly:
\[
\boxed{
\sum_i v_i
=
a\sum_i u_i+Nb.
}
\]

For the minimum and maximum, the ordering of the source determines the result according to the sign of \(a\).

For \(a>0\),
\[
\min v=a\min u+b,
\qquad
\max v=a\max u+b.
\]

For \(a<0\), the source extrema exchange their respective roles.

Status: Universal exact integer arithmetic.
7.2 Residual coding
Suppose a source predictor is
\[
\widehat v_i=a u_i+b.
\]

Define the residual
\[
\varepsilon_i=v_i-\widehat v_i.
\]

Then
\[
\boxed{
v_i=a u_i+b+\varepsilon_i.
}
\]

The corresponding exact sum is
\[
\boxed{
\sum_i v_i
=
a\sum_i u_i+Nb+\sum_i\varepsilon_i.
}
\]

The residual is useful when it has a smaller range, fewer nonzero values, or stronger local structure than the original column.

The CL8–CL12 lineage includes residual forms with a preceding-row recurrence:
\[
\boxed{
v_i=v_{i-1}+s u_i+\varepsilon_i
}
\]

or
\[
\boxed{
v_i=v_{i-1}+s u_{i-1}+\varepsilon_i,
}
\]

with the initial state stored or generated according to the codec contract.

These are exact recurrence identities.

They are valuable for stage counters, cumulative ledgers, sensor histories, time series, and changes between successive computational states.
7.3 Difference and cumulative-sum duality
For a sequence \(v_0,\ldots,v_{N-1}\), define
\[
d_0=v_0,
\qquad
d_i=v_i-v_{i-1}.
\]

Then
\[
\boxed{
v_i=\sum_{j=0}^{i}d_j.
}
\]

The inverse relation is
\[
\boxed{d_i=v_i-v_{i-1}}
\]

for \(i>0\), with the declared initial convention.

These operations are exact for arbitrary integer sequences.

The CL7 laboratory includes cumsum and diff rules, and CL11 extends selected one-row reads through these dependencies.
7.4 Derived files and rollups
The same concept applies to an entire file.

Suppose a detailed dataset contains stage records grouped by a key \(g\).

Define
\[
R(g)=\sum_{i:\,k_i=g}v_i.
\]

A summary file containing \(R(g)\) can be regenerated from the detailed source file and a grouping rule.

CL10 introduced derived rollups; CL11 extended them to multiple grouping keys and dictionary-valued aggregates; CL11.1 refined the dependency order so that source files precede their derived summaries.

The stored representation becomes a dependency graph:
Detailed source ledger

Stage summary

Group and aggregate


Derived columns

Formula and residual



Reconstructed output bundle


The exact reconstruction contract includes the source dependencies, group ordering, aggregation operation, formatting, and numeric evaluation rules.

Implementation status: CL10–CL12 include derived-file and derived-column reconstruction with source-value verification.

This is potentially valuable for scientific archives containing many reports and intermediate tables generated from one authoritative dataset.

8. PrefixMask, block summaries, and selective queries
The next development connects the arithmetic representation to physical indexing.
8.1 Periodic prefix-rank queries
Let \(b(r)\in\{0,1\}\) be a periodic mask with period \(w>0\).

Define
\[
\mu=\sum_{r=0}^{w-1}b(r)
\]

and the exclusive prefix count
\[
P(t)=\sum_{r=0}^{t-1}b(r).
\]

Then the number of selected positions before \(n\) is
\[
\boxed{
\operatorname{rank}(n)
=
\left\lfloor\frac nw\right\rfloor\mu
+
P(n\bmod w).
}
\]

An interval count is
\[
\boxed{
\operatorname{count}[a,b)
=
\operatorname{rank}(b)-\operatorname{rank}(a).
}
\]

Status: Universal exact for every finite Boolean period and valid interval.

This is central to the MURHPCPrefixMaskIndex and periodic-mask research.

It allows a query to count or index a large recurring structure using a small period descriptor and arithmetic.
8.2 Sparse exception correction
Suppose \(B\) is a periodic base set, \(E_+\) is a finite set of additions, and \(E_-\) is a finite set of removals, with their membership contracts maintained.

Then
\[
H=(B\setminus E_-)\cup E_+.
\]

The interval population is
\[
\boxed{
|H\cap I|
=
|B\cap I|-|E_-\cap I|+|E_+\cap I|.
}
\]

This is an exact finite-set identity when the additions and removals are disjointly defined relative to the base.

It allows a regular base mask to be stored compactly while retaining exact local corrections.

This is useful for modular sieves, sparse owner fields, database indexes, memory residency plans, and event-driven schedules.
8.3 Per-block summaries
Suppose a block \(B_j\) contains values \(x_i\).

Store the summary
\[
\boxed{
S_j=
(n_j,\min_j,\max_j,\sum_j,H_j),
}
\]

where \(H_j\) is an optional residue histogram or other compact statistic.

For a threshold \(T\):
- A block with \(\max_j<T\) contributes its entire count.
- A block with \(\min_j\ge T\) contributes zero.
- A block whose range crosses \(T\) is evaluated at finer resolution.
This is exact.

The associated summary can also answer full-block sums or modular counts directly.

CL10's query-friendly zoned formats and CL12's physical containers carry forward this coarse-to-fine approach.
8.4 Measured cold-storage results
The RC6/C14 experiment compared three query strategies across 12 cold-storage files.
Minimum logical bytes required for the needle query
RC6/C14, 12-file benchmark


0350,000700,0001,050,0001,400,000Whole gzipColumn queryPruned column














Column query advantage
15.0×

Pruned query advantage
59.9×


Measured against the whole-gzip reference. The summary sidecar occupied about 0.39% of the stored dataset and eliminated 75% of the candidate blocks.
The larger 60-file experiment measured wall times of approximately:
Method	Time
Whole-gzip needle query	1.06 s
Column query	0.81 s
Pruned column query	0.02 s

These measurements show why query-aware physical storage is valuable.
8.5 Logical I/O versus delivered I/O
The RC6 research also developed an important instrumentation distinction.

Define
\[
B_{\rm logical}
=
\text{bytes required by the representation and query plan}.
\]

Define
\[
B_{\rm observed}
=
\text{bytes actually transferred through the measured storage interface}.
\]

Then the observed read amplification is
\[
\boxed{
A_{\rm read}
=
\frac{B_{\rm observed}}{B_{\rm logical}}.
}
\]

The 60-file benchmark recorded:
Strategy	Logical bytes	Observed bytes	Amplification
Whole gzip	18,743,795	18,923,520	1.01×
Column only	1,117,475	3,907,584	3.50×
Column + summaries	347,785	1,482,752	4.26×

The physical transfer reflected Linux filesystem and readahead behavior.

The data supports a further physical-layout improvement: grouping blocks by the columns or execution streams accessed together.

For the AI project, this translates directly into storing projection blocks in a read order that follows execution locality.
8.6 Point-query optimization
The same research measured point queries on small indexed containers.

At the 60-file scale, the selected 5UPC point query required approximately 30.4 ms, while the gzip reference required approximately 10.9 ms.

The identified engineering opportunity was to retain or directly address the parsed block directory rather than repeatedly processing the full directory.

This motivates fixed-width metadata, arithmetic offsets, persistent indexes, and compact Ray descriptors.

These have become central parts of the proposed Step 16 design.

9. First-owner computation on stored representations
This is the connection between the 5UPC compression work and the MUR/HPC owner architecture.

Suppose several stages nominate the same physical location.

Define the canonical first owner as the minimum qualifying stage:
\[
\boxed{
\operatorname{owner}(x)
=
\min\{p:\operatorname{hit}(p,x)\}.
}
\]

The merge operator on optional owner values uses the minimum for two present owners and treats an empty owner as the identity.

It is associative, commutative, and idempotent.

Therefore
\[
\boxed{
\operatorname{merge}(a,a)=a
}
\]

and
\[
\boxed{
\operatorname{merge}(a,b)
=
\operatorname{merge}(b,a).
}
\]

Status: Universal exact algebra for the owner-merge definition.
9.1 Computing owners from rules
CL7 introduced an owner rule reconstructing a qualifying first-prime-owner column from source and target coordinates.

In the documented complement-owner example, candidate owners satisfy divisibility and the relevant square bound.

Instead of storing a repeated owner value in every row, an exact source-derived plan can regenerate the owner.

The implementation verifies the generated owner column against the recorded source.
9.2 Owner-only versus full incidence
The HPC kernel distinguishes:
- Owner-only state: one canonical owner code.
- Incidence state: the collection or multiplicity of contributing stages.
An operation that uses only the first-owner projection can process the compact owner state.

A complete incidence operation can evaluate the fuller stage information.

This is useful for large sieves, parallel obstruction accounting, deterministic merge operations, and sparse owner buffers.
9.3 Application to AI memory ownership
The same algebra can support a different domain: memory placement.

A canonical weight BlockID may receive placement nominations from a periodic role policy, measured hotness, GPU affinity, and prefetch scheduling.

The runtime resolves those nominations through a deterministic policy.

The resulting execution owner is unique under the selected allocation contract.

The larger advantage is that owner decisions can be represented compactly and computed ahead of the token hot path.

Status: The owner algebra is exact; its application to the Wave-Native AI memory planner is a planned engineering development.

10. Direct numerical computation from encoded BF16
The AI branch took computing on the stored form beyond numerical ledgers and into matrix arithmetic.

For a BF16 word,
\[
W=2^{15}S+2^7E+M,
\]

where \(S\) is the sign bit, \(E\) is the exponent field, and \(M\) is the fraction field.

The Babel storage representation keeps these components in independently encoded planes.
10.1 Selective field computation
A query requiring only exponent information can access the exponent plane.

A magnitude comparison can use exponent and fraction fields.

A numerical multiplication reconstructs the required value directly into the arithmetic path.

The direct-compute kernel can therefore operate with a bounded working region.
10.2 Direct dot product
For weight vector \(w\) and activation vector \(x\),
\[
\boxed{
y=\sum_{i=1}^{N}w_ix_i.
}
\]

The Step 9 Babel implementation streams encoded weight fields, reconstructs values locally, and performs the arithmetic.

The measured comparison was:
Path	Throughput
Block-zlib then dot	101.99 million values/s
Babel direct-field dot	120.15 million values/s

The recorded speedup was 1.178×, with exact result agreement under the fixed computation order.
10.3 Direct GEMV
For a matrix \(W\),
\[
\boxed{y=Wx.}
\]

Partition the input dimension into blocks \(B_j\):
\[
y_i=\sum_j\sum_{k\in B_j}W_{ik}x_k.
\]

A bounded runtime can process each encoded block and add its contribution to the output.

The Step 10 real-tensor tests recorded approximately 1.388× faster compressed-path execution for Babel direct GEMV than the equal-granularity block-zlib reference.

Step 11 extended that result across 21 real projections, recording a 1.3849× aggregate speedup.

The Step 14–15 experiments carried this approach into 32-layer traversal and calibrated memory-resident execution owners.

Status: Finite exact-comparison and measured-performance results on the recorded SmolLM2 workloads.
10.4 Prospective direct operations
The same representation suggests additional operator classes:
Operator	Required stored information	Development role
Exponent histogram	Exponent plane	Selective field analytics
Absolute maximum	Exponent and fraction	Dynamic scaling
Threshold mask	Ordered numerical fields	Selective filtering
Dot product	Encoded weights and activations	Implemented native benchmark
GEMV	Encoded weight blocks	Implemented native benchmark
Block norms	Sums of squared reconstructed values	Candidate fused operator
Sparse row selection	Block index plus selected payload	Candidate targeted read
GPU staging	Encoded block plus target representation	Proposed heterogeneous runtime

For exact floating-point execution, the numerical contract specifies the BF16 reconstruction and accumulation order.

For exact rational or integer accumulation, the corresponding operator can instead use integer arithmetic and exact rational results.

11. The deeper topology: stored coordinates as a computational space
There is a useful mathematical interpretation of the entire framework.

Let
\[
\phi_m:\mathbb Z\to
\mathbb Z\times\{0,\ldots,m-1\}
\]

be defined by
\[
\boxed{
\phi_m(X)=
\left(
\left\lfloor X/m\right\rfloor,
X\bmod m
\right).
}
\]

Its inverse is
\[
\boxed{\phi_m^{-1}(Q,R)=mQ+R.}
\]

This is a bijection.

Status: Universal exact.

The integer line is therefore represented faithfully in a quotient/remainder coordinate space.

This representation carries several useful structures:
- Order: lexicographic ordering on \((Q,R)\).
- Arithmetic: transported addition and multiplication, including carry/reduction.
- Modular phase: projection of \(R\) to divisors of \(m\).
- Locality: quotient bands and their finite residual coordinates.
- Segmentation: unions of consecutive quotient bands.
- Periodic transformations: shifts by multiples of \(m\).
- Hierarchical refinement: compatible coordinates under nested moduli.
With the discrete topology on both spaces, the bijection is also a homeomorphism. Alternatively, transporting a chosen topology through \(\phi_m\) gives an exact coordinate realization of that topology.

For computing, the most useful structure is the combination of preserved order, arithmetic, and explicit locality.

This is why the Q/R representation can support a database index, a numerical operation, and a storage-address calculation using related mathematics.

It also explains why nested Lighthouse/Ray/Shear representations fit naturally into the same architecture.

12. Proposed next rules for stored-form computation
The current research provides a basis for several additional operations.
12.1 Exact prefix sums
Store or generate
\[
P(k)=\sum_{i=0}^{k-1}X_i.
\]

Then an interval sum is
\[
\boxed{
\sum_{i=a}^{b-1}X_i=P(b)-P(a).
}
\]

This is universally exact for integer or exact rational sums.

A block-level implementation could store sparse prefix checkpoints and compute small local corrections.
12.2 Polynomial summaries
For degree bound \(d\), store
\[
S_k=\sum_iX_i^k,\qquad 0\le k\le d.
\]

For a polynomial
\[
f(X)=\sum_{k=0}^{d}a_kX^k,
\]

the sum satisfies
\[
\boxed{
\sum_i f(X_i)=\sum_{k=0}^{d}a_kS_k.
}
\]

This supports fixed-degree numerical analytics through small summaries.
12.3 Encoded affine joins
For two datasets sharing a key \(K\), encode the key in a canonical Q/R representation.

An equality join uses
\[
(Q_A,R_A)=(Q_B,R_B).
\]

A range join uses lexicographic ordering.

An affine relationship
\[
Y=aX+b
\]

can be computed from the encoded coordinates using exact scalar multiplication and addition.

These are universal identities; the join-index architecture is a proposed extension.
12.4 Native sparse difference operations
For successive states \(S_t\) and \(S_{t+1}\), define the change set
\[
\Delta_t=
\{i:S_t(i)\ne S_{t+1}(i)\}.
\]

A runtime can store the base state and the changed coordinates.

This generalizes the CL8 residual approach and the HPC Flicker/PrefixMask exception architecture.

Potential applications include owner transitions, time-series snapshots, simulation updates, and incremental query maintenance.
12.5 Execution-aware block summaries
For a disk-resident model block, a future .5iber format could record a compact descriptor containing:
\[
\boxed{
(\operatorname{BlockID},
\operatorname{offset},
\operatorname{length},
\operatorname{codec},
\operatorname{owner},
\operatorname{nextUse}).
}
\]

The runtime can use that descriptor to schedule the next physical read, choose the target memory arena, and invoke the appropriate direct compute kernel.

Regular locations can be derived from Ray arithmetic; irregular locations can use prefix offsets and sparse exceptions.

This is the planned convergence of the coding and HPC branches.

13. Exactness and experimental-status summary
Result	Scope	Status
Q/R reconstruction and arithmetic	All integers, common positive modulus	Universal exact
Q/R lexicographic comparison	All canonical coordinate pairs	Universal exact
Threshold count decomposition	Every finite encoded column	Universal exact
Common-scale integer sum	Every finite rational-grid column	Universal exact
Exact variance/covariance formulas	Every finite rational-grid population	Universal exact
Residue-only queries for \(d\mid m\)	Every canonical Q/R representation	Universal exact
Modular exponent periodicity	Units modulo positive integer modulus	Universal exact
Affine, residual, product, difference, cumulative rules	Their specified integer/source contracts	Universal exact identities
Prefix-rank and segmented summary identities	Finite masks, valid partitions	Universal exact
CL1 encoded operations	480 tested comparisons	Measured exact agreement
RC6 threshold comparisons	400,000 values, five thresholds	Measured exact agreement
RC6 exact variance and covariance	200,000-value experimental populations	Measured exact agreement
RC6 query pruning	12-file and 60-file tests	Measured
CL7–CL12 source-generated operations	Implemented codec/rule families and self-tests	Implemented and tested
Babel direct dot/GEMV	Recorded real BF16 tensor benchmarks	Measured exact agreement
GPU fused operations and Wave-Native execution	Proposed memory and I/O architecture	Research-stage

The universal results cover arbitrarily large integers and every finite collection satisfying the relevant representation hypotheses. The measured results apply to their stated datasets, computation orders, and hardware configurations.
14. What this means for our disk-first AI project
The most important consequence is that storage, indexing, numerical representation, and execution can share one exact mathematical coordinate system.

For a large model, the proposed process becomes:
Canonical model on SSD
        ↓
Lighthouse / Ray address computation
        ↓
PrefixMask and owner selection
        ↓
Read only the current execution blocks
        ↓
Use encoded payload fields directly
        ↓
Accumulate numerical results
        ↓
Release or reuse bounded buffers
        ↓
Advance to the next execution Ray


The same system can choose among summary answers, generated values, selected-field access, and full block computation.

That leads to a more fundamental target than storage compression alone:
\[
\boxed{
\textbf{Reduce the amount of data that must be moved and materialized to perform a computation.}
}
\]

A larger disk-resident model can then trade additional I/O and arithmetic work for reduced persistent weight RAM, with an explicit performance curve.

The RC6 work established exact encoded arithmetic and selective numerical queries. CL1–CL12 developed these into native coding, source generation, zoned queries, and physical storage units. Steps 9–15 demonstrated direct encoded numerical computation on real neural-network weights.

The next research frontier is to combine these achievements into a Wave-Native 5iBER executor, where Lighthouse/Rays determine physical data movement, Shears compute addresses, PrefixMask/Flicker describes changing execution state, and exact owner allocations govern RAM and VRAM use.
