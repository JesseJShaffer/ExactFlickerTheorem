# 5iBER / 5UP Native AI Computing — Complete Technical Review of Steps 1–15

Mathematics · Arithmetic operations · Native execution · Storage · Memory · Applications · Research extensions

The first fifteen steps of the 5iBER AI project established a progression from exact numerical representation to native execution of transformer computations using alternative storage formats and selective memory residency.

The central objective is:

\\[ \boxed{ \text{Execute increasingly powerful AI models} \quad\text{using}\quad \text{smaller, explicitly controlled memory resources}. } \\]

The project investigates how arithmetic reconstruction, modular coordinates, structured storage, direct field computation, and precise memory ownership can exchange additional computational time for reduced RAM, VRAM, and storage demands.

The major accomplishment of Steps 1–15 is the development of an exact, measurable relationship between model representation, compute cost, and persistent weight memory.

That relationship now supplies the experimental foundation for the disk-first Lighthouse/Flicker/Shear/Ray architecture.

## 1. Executive summary of all fifteen steps

| Step | Research milestone    | Principal advancement                                                |
| ---- | --------------------- | -------------------------------------------------------------------- |
| 1    | CL12 Reference        | Exact BF16 coding baseline and model-data validation                 |
| 2    | DeepSeek Baseline     | CPU/Vulkan performance and memory characterization                   |
| 3    | TensorIO              | Exact physical tensor catalog, slicing, and reconstruction           |
| 4    | StructuralProfiler    | Cross-layer, cross-row, and paired-projection prediction             |
| 5    | FirstOwnerContainer   | Deterministic selection of exact storage representations             |
| 6    | RuntimeLayoutProfiler | Execution-order physical layout and indexed tensor access            |
| 7    | BabelFieldTower       | Hierarchical strong anchors, smaller parapets, and BF16 field planes |
| 8    | NativeBabelRuntime    | Native C reconstruction and selective field queries                  |
| 9    | FieldCompute          | Direct mathematical operations from encoded BF16 fields              |
| 10   | TensorGEMV            | Exact full-matrix/vector multiplication from encoded weights         |
| 11   | LayerBundleOwner      | Per-tensor measured execution-owner selection                        |
| 12   | StreamedLinearRuntime | Fixed-entry arithmetic directory and native projection streaming     |
| 13   | TransformerLayer      | Complete layer mathematics: attention, RoPE, normalization, MLP      |
| 14   | FullTraversalKV       | All 32 transformer layers and persistent K/V state                   |
| 15   | DecodeOwnerFrontier   | Measured tradeoff between persistent weight memory and token latency |

The project has established three complementary kinds of results.

Universal arithmetic identities hold for every input in their specified domains. Examples are integer quotient/remainder reconstruction, inverse residual transformations, index mapping, tensor partitioning, and the exact algebra of owner merging.

Exact native validation results concern implemented test cases. These include byte-identical reconstruction of BF16 data, exact tensor hashes, and matching numerical outputs among the tested execution policies.

Measured computing results concern specific workloads and hardware configurations. These include compression ratios, decode throughput, GEMV latency, prefill performance, K/V memory use, and the owner-budget frontier.

The complete interpretation keeps these categories explicit.

## 2. Mathematical foundation shared by Steps 1–15

### 2.1 Canonical integer representation

For an integer \\(X\\) and positive modulus \\(m\\), define the Euclidean coordinates

\\[ Q=\left\lfloor\frac Xm\right\rfloor,\qquad R=X\bmod m. \\]

They satisfy

\\[ \boxed{X=mQ+R,\qquad 0\le R\<m.} \\]

Status: universal exact, for all integers and positive moduli using Euclidean remainder.

This is the fundamental 5UP coordinate operation.

It has three direct computing interpretations:

| Mathematical coordinate | Storage interpretation      | Execution interpretation     |
| ----------------------- | --------------------------- | ---------------------------- |
| \\(Q\\)                 | Block or Lighthouse ordinal | Coarse execution position    |
| \\(R\\)                 | Offset within block         | Local computation coordinate |
| \\(m\\)                 | Block size or modulus       | Memory/I/O granularity       |

For a source byte address \\(X\\) and a 32 KiB physical block,

\\[ m=32768. \\]

Then:

\\[ Q=\left\lfloor X/32768\right\rfloor, \qquad R=X\bmod32768. \\]

With the first file payload beginning at byte \\(A\\), the physical address can be reconstructed as

\\[ \boxed{\operatorname{address}(Q,R)=A+32768Q+R.} \\]

The mathematical mapping works for arbitrary block counts. A concrete implementation uses an address width sufficient to represent the file range.

### 2.2 Exact reversible transformations

Steps 4–7 explored storing a residual relative to a predictor.

For integer words, two important transformations are:

Subtractive residual

\\[ D=(X-Y)\bmod2^{16}. \\]

Reconstruction:

\\[ \boxed{X=(Y+D)\bmod2^{16}.} \\]

XOR residual

\\[ D=X\oplus Y. \\]

Reconstruction:

\\[ \boxed{X=D\oplus Y.} \\]

Both identities hold for all 16-bit words.

For example, suppose a BF16 tensor contains raw words \\(X\\) and a previous-layer predictor supplies words \\(Y\\). The source may store \\(D\\) and reconstruct every original word using one corresponding predictor word.

That yields an exact representation whenever the predictor is available.

The same mechanism applies to activation checkpoints, numerical simulation states, database snapshots, and repeated scientific measurements.

### 2.3 IEEE BF16 reconstruction

BF16 has 16 bits arranged as:

BF16 bit-field layout

## 1

Sign

## 8

Exponent

## 7

Fraction

One sign bit, eight exponent bits, and seven fraction bits. The source format is preserved as raw words.

Given sign \\(S\\), stored exponent \\(E\\), and fraction \\(F\\),

\\[ \boxed{W=(S\ll15)\\;|\\;(E\ll7)\\;|\\;F.} \\]

This reconstructs the original 16-bit pattern exactly, including exceptional IEEE encodings.

For normalized finite BF16 numbers, numerical interpretation is

\\[ \boxed{ x=(-1)^S2^{E-127}\left(1+\frac F{128}\right). } \\]

For subnormal values, \\(E=0\\), and

\\[ x=(-1)^S2^{-126}\frac F{128}. \\]

Zero, infinities, and NaNs use their corresponding IEEE field rules.

Status: universal exact bit reconstruction for all BF16 words.

The distinction between bit reconstruction and floating-point arithmetic is important. Byte-level identity is verified through the original word patterns; numerical operations follow the chosen accumulator and rounding rules.

This field decomposition became the foundation of Babel, selective exponent queries, and direct encoded-domain computation.

# 3. Step 1 — CL12 Reference

## Objective

Establish a trusted, reproducible representation baseline using real model tensors before introducing additional 5UP arithmetic or execution machinery.

The control model was SmolLM2-360M.

The initial reference covered:

Model tensors

# 290

Values sampled

# 59.04M

Encoded size

# 10.66

bits/value, approximately

The sampling rule retained up to 262,144 values per tensor. This covered 65 tensors completely and 225 partially. All sampled material was reconstructed exactly.&#x20;

5iBER_Development_Review_2026-09-30.md



## Mathematical coding method

CL12 separated the BF16 fields and modeled their distributions contextually.

A useful abstraction is the conditional probability factorization

\\[ P(S,E,F) = P(E\mid C_E)\\, P(S,F\mid E,C\_{SF}). \\]

The exact contexts are defined by the codec; the early CL12 baseline used previous-exponent information and exponent-conditioned sign/fraction modeling.

The information-theoretic coding objective is to approach the entropy

\\[ H(X)=-\sum_xP(x)\log_2P(x) \\]

using short codewords for frequently occurring field patterns.

The measured result was approximately

\\[ \frac{10.66}{16}=0.66625. \\]

That corresponds to a roughly 33.4% reduction in bits per represented value.

The critical finding was that field statistics differ by tensor role. A layer-normalization weight tensor has different sign, exponent, and residual structure from a large attention or MLP projection.

Research outcome: representation decisions should be role-aware.

Status: exact sampled reconstruction and measured compression for the CL12 input population.

The same arithmetic supports future model checkpoints, training-state archives, and BF16 scientific datasets.

# 4. Step 2 — DeepSeek CPU/Vulkan Baseline

## Objective

Measure the unmodified model execution environment on the actual legacy machine.

This created an independent performance reference before changing storage or execution.

The test model was DeepSeek-R1-Distill-Qwen-1.5B, in Q4_K_M form, with a reported approximately 1.04 GiB model file.

### CPU threading

The CPU benchmark explored one, two, four, six, and eight threads.

The recorded results showed that four to six threads were the productive range on the tested FX-8350 configuration, with higher thread counts becoming more variable.

### GPU layer offload

The Radeon RX 470 provided 4 GiB physical VRAM and was also the display adapter, so memory headroom was monitored during every Vulkan experiment.

Vulkan GPU layer offload benchmark

DeepSeek 1.5B Q4_K_M, four CPU threads, RX 470

Token generationPrompt processing

0 tokens/s200 tokens/s400 tokens/s600 tokens/s800 tokens/s81216202830

At 30 offloaded layers, the reported peak VRAM allocation was 2.066 GiB, leaving 1.934 GiB free. The benchmark completed successfully.&#x20;

vulkan_ngl30_bench.txt

vulkan_ngl16_bench.txt



## Computing significance

These results established the hardware tradeoff

\\[ T=T(L\_{\rm GPU},N\_{\rm CPU},M\_{\rm VRAM},\text{workload}), \\]

where \\(L\_{\rm GPU}\\) is the number of offloaded layers and \\(N\_{\rm CPU}\\) is the thread count.

The actual measurements showed large sensitivity to layer placement.

The general experimental method is transferable to 5iBER: every future CPU, RAM, GPU, or streaming ownership policy should have a fixed baseline and measured resource envelope.

Status: finite hardware benchmark, with GPU display-memory headroom explicitly monitored.

The mathematical regression prompts also served as functional workloads; arithmetic answer accuracy and computational throughput were recorded as separate test dimensions.

# 5. Step 3 — Exact Tensor I/O

## Objective

Convert the source model into an exact, indexed collection of numerical tensors that subsequent 5iBER experiments can read and reconstruct independently.

The full source inventory contained:

BF16 tensors

# 290

Total raw tensor bytes

## 723,642,240

Verified sample slices

# 965

The sampled test stream contained 6,188,800 bytes, and the project established a SHA-256 reference for its identity:

`5d9979cd0c0e1f7245492051ecb70adae25d253611466827709dbbf9f51faa65`

This digest was used again in later steps to verify the reconstructed sample data. The full tensor catalog also retained per-tensor hashes, sizes, shapes, and physical offsets.&#x20;

tensor_catalog.json



## 5.1 Exact tensor addressing

Suppose tensor \\(i\\) begins at byte offset \\(A_i\\), has a row-major shape \\((r_i,c_i)\\), and each element occupies \\(b\\) bytes.

Then the absolute byte location of element \\((u,v)\\) is

\\[ \boxed{ \operatorname{addr}(i,u,v)=A_i+b(uc_i+v). } \\]

For BF16,

\\[ b=2. \\]

The formula is exact for

\\[ 0\le u\<r_i,\qquad 0\le v\<c_i. \\]

A bounded read covering \\(n\\) consecutive values begins at the corresponding address and reads \\(2n\\) bytes.

This becomes the fundamental tensor-local coordinate system. Higher-level 5UP mappings may later transform the physical layout while preserving this logical identity.

### 5.2 Two different exactness operations

Tensor identity verifies that all raw words of an entire tensor match their source.

Slice identity verifies that a selected range of words matches exactly.

The project uses both because a high-performance runtime must support selective reads and full reconstruction.

The relevant invariant is

\\[ \boxed{ \operatorname{decodeSlice}(E(X),a,n) = X[a:a+n]. } \\]

Here \\(E(X)\\) is the encoded representation and the slice boundaries follow the codec's element-coordinate convention.

Status: universal exact specification for a lossless indexed codec; verified on the recorded 965 sample slices and 290 complete source tensor identities.

### 5.3 Application

This step makes later computation independent of the original `safetensors` file traversal.

It also establishes a reusable model-conversion interface for Q/R indexes, Lighthouse framing, selective GPU staging, tensor streaming, and archival verification.

# 6. Step 4 — Structural Tensor Profiler

## Objective

Discover whether transformer weights contain exact, exploitable relationships between adjacent rows, corresponding layers, or related projections.

Three principal predictor families were investigated.

### 6.1 Previous-layer same-role residual

Let \\(W\_{\ell,\rho}[j]\\) be the 16-bit word at position \\(j\\) in role \\(\rho\\) of layer \\(\ell\\).

A previous-layer subtraction predictor defines

\\[ \boxed{ D\_{\ell,\rho}[j] = \bigl(W\_{\ell,\rho}[j]-W\_{\ell-1,\rho}[j]\bigr)\bmod2^{16}. } \\]

Reconstruction is

\\[ \boxed{ W\_{\ell,\rho}[j] = \bigl(W\_{\ell-1,\rho}[j]+D\_{\ell,\rho}[j]\bigr)\bmod2^{16}. } \\]

A second candidate uses XOR:

\\[ D\_{\ell,\rho}[j] = W\_{\ell,\rho}[j]\oplus W\_{\ell-1,\rho}[j]. \\]

Both are exact invertible transformations.

### 6.2 Previous-row residual

For matrix row \\(u\\),

\\[ \boxed{ D[u,v] = \bigl(W[u,v]-W[u-1,v]\bigr)\bmod2^{16}. } \\]

This captures local vertical relationships within a tensor.

The first row becomes an anchor, and subsequent rows are reconstructed from the preceding row and their residuals.

### 6.3 Paired-projection predictors

The profiler also investigated relationships among related transformer projections.

The candidate pairing is defined by the model's actual tensor geometry. Valid paired positions are aligned before forming arithmetic residuals.

Examples include structurally related attention projections and MLP projection roles.

### 6.4 Measured results

The recorded Step 4 sample profiler found:

| Predictor              | Tensor role               | Change in compressed payload |
| ---------------------- | ------------------------- | ---------------------------- |
| Previous-layer `sub16` | Post-attention layer norm | 21.33% smaller               |
| Previous-layer `xor16` | Post-attention layer norm | 11.28% smaller               |
| Previous-layer `sub16` | Input layer norm          | 6.01% smaller                |
| Previous-row `sub16`   | Token embeddings          | 2.58% smaller                |
| Previous-row `xor16`   | Token embeddings          | 1.27% smaller                |

These results were measured on the defined samples, with residual-transform round trips verified.&#x20;

STEP4_CHECKPOINT.md



The principal discovery was role-dependent predictability.

Layer-normalization tensors exhibited stronger cross-layer structure than the tested dense projections. This favored per-role codec competition.

### 6.5 HPC implications

Predictive storage can reduce the bytes that must be transferred if a nearby reconstruction anchor is already available.

It also introduces a dependency depth. If a tensor is represented relative to an earlier tensor, the runtime must have access to the required anchor.

This motivates the future Lighthouse policy:

\\[ \boxed{ \text{Strong independent anchor} + \text{bounded local residual chain}. } \\]

A system can trade reconstruction depth against storage cost and random-access latency.

# 7. Step 5 — First-Owner Container

## Objective

Move from statistical predictor exploration into a complete, self-contained, exact storage container with deterministic ownership.

A storage block can have several candidate representations:

\\[ C_b=\\{ \text{RAW},\text{XOR16},\text{SUB16},\ldots \\}. \\]

Each candidate has a complete physical cost

\\[ \boxed{ c(b,r)= \text{payload bytes} + \text{metadata bytes} + \text{dependency/locator bytes}. } \\]

The Step 5 storage rule selects the lowest complete encoded cost with a deterministic tie-break.

\\[ \boxed{ \operatorname{StorageOwner}(b) = \arg\min\_{r\in C_b}c(b,r). } \\]

This is an exact finite optimization over the enumerated candidate representations.

## 7.1 Why the first owner matters

Suppose three representations are available for a block:

| Representation          | Total bytes |
| ----------------------- | ----------- |
| Raw                     | 4,000       |
| Previous-layer XOR      | 3,750       |
| Previous-layer subtract | 3,600       |

The deterministic owner is the subtractive representation.

The complete choice remains associated with one canonical source block.

The selection can incorporate additional candidates without changing source identity.

## 7.2 Experimental result

For the 965 sampled blocks:

| Quantity                       | Recorded result |
| ------------------------------ | --------------- |
| Source bytes                   | 6,188,800       |
| Raw-owner container            | 4,960,109       |
| Optimized container            | 4,951,388       |
| Native improvement             | 8,721 bytes     |
| Native improvement (%)         | 0.1758%         |
| Raw owners                     | 921             |
| Previous-layer subtract owners | 44              |
| Metadata                       | 12,785 bytes    |

The resulting container reconstructed the source stream exactly.&#x20;

first_owner_summary.json



## 7.3 Mathematical properties

The owner selection is deterministic under a fixed candidate inventory, cost function, and tie-breaking order.

For complete candidates \\(r_1,\ldots,r_k\\), define

\\[ r^\star=\min\_{\prec}\\{r_1,\ldots,r_k\\}, \\]

where \\(\prec\\) is the total ordering induced by cost and tie-break.

This yields a unique owner for each block.

The optimization is compositional when block costs are independent. When dependencies are shared among blocks, the global selection problem incorporates those shared costs explicitly.

### 7.4 General applications

The same owner-selection mechanism can choose physical codecs, computation backends, memory placement policies, or recomputation strategies.

The research established an important discipline: the cheapest compressed payload and the cheapest complete executable representation may be different choices.

# 8. Step 6 — Runtime Layout Profiler

## Objective

Investigate how physical tensor order influences disk access, memory mapping, and the traversal of model layers.

The source model contained 290 BF16 tensors.

Although the source data is contiguous overall, the numerical layer traversal may cross large distances in the file.

The profiler found:

| Layout characteristic       | Recorded result     |
| --------------------------- | ------------------- |
| Nonzero inter-tensor gaps   | 7                   |
| Forward jumps               | 6                   |
| Backward jumps              | 1                   |
| Total absolute gap movement | 1,179,878,400 bytes |
| Largest single jump         | 589,939,200 bytes   |

The experiment created a dense numeric-layer execution pack of 723,642,240 bytes and verified its tensor identities.&#x20;

original_layout_report.json



## 8.1 The exact physical-layout problem

Let the logical execution order be

\\[ T_0,T_1,\ldots,T\_{n-1}. \\]

Let \\(A_i\\) and \\(L_i\\) be the physical start and byte length of tensor \\(T_i\\).

The signed movement between consecutive tensors is

\\[ \boxed{ G_i=A\_{i+1}-(A_i+L_i). } \\]

The total absolute gap movement is

\\[ \boxed{ G\_{\rm total}=\sum\_{i=0}^{n-2}|G_i|. } \\]

This quantity measures how much the physical cursor moves between desired tensor regions beyond their sequential boundaries.

It provides a reproducible measure of execution-order locality.

## 8.2 Dense repacking

A sequential packed layout can assign offsets recursively:

\\[ A_0'=0, \\]

\\[ \boxed{A\_{i+1}'=A_i'+L_i.} \\]

For alignment \\(a\\), the corresponding rule becomes

\\[ A\_{i+1}' = a\left\lceil\frac{A_i'+L_i}{a}\right\rceil. \\]

These are exact address-generation rules.

### 8.3 Runtime findings

The native benchmark compared original numerical tensor reads against the dense pack, including warm reads and `mmap` touch measurements.

The recorded warm sequential read throughput was approximately 305–307 MiB/s for both layouts.

The experiment therefore established a reproducible physical layout and a benchmark framework; the measured warm sequential read rates were closely matched.

The proposed advantage is strongest when future execution patterns benefit from larger contiguous prefetch regions, lower metadata overhead, or predictable Ray streams.

### 8.4 Connection to 5UP

This step is the direct predecessor of arithmetic-addressed Lighthouse and Ray storage.

Instead of storing every physical offset independently, a regular tensor region may be described by

\\[ \boxed{A_i=A_0+iS} \\]

for constant stride \\(S\\).

Variable-sized regions can use prefix offsets and explicit corrections.

Status: universal exact address arithmetic; finite physical-layout benchmarks; Lighthouse/Ray layout development remains an engineering extension.

# 9. Step 7 — Babel Field Tower

## Objective

Introduce hierarchical anchors and independently decodable regions into the BF16 storage representation.

This was the first major step toward the "castle wall" concept: strong anchors together with many smaller parapets.

### 9.1 Two-level decomposition

Let \\(K\\) be the strong keep size and \\(p\\) the smaller parapet size.

Write a source byte coordinate as

\\[ X=QK+R_K. \\]

Within the strong keep, write

\\[ R_K=qp+r, \\]

where

\\[ 0\le r\<p. \\]

Then

\\[ \boxed{X=QK+qp+r.} \\]

This is an exact nested coordinate for any positive \\(K,p\\), using valid local quotient/remainder ranges.

In the initial implementation:

\\[ p=2048\text{ bytes}. \\]

One frequently tested strong keep was

\\[ K=32768\text{ bytes}. \\]

Thus a 32 KiB strong keep contains sixteen 2 KiB parapets.

Nested anchor geometry

The separation lets the runtime reconstruct a selected local region while limiting the decoding dependency to its strong keep.

## 9.2 Babel BF16 field structure

The source BF16 word is represented as the three field planes:

\\[ S,\quad E,\quad F. \\]

The raw word is reconstructed using

\\[ W=(S\ll15)|(E\ll7)|F. \\]

Within each keep, these fields can be compressed independently.

This offers selective field access as well as complete reconstruction.

### 9.3 Keep-size sweep

The recorded Step 7 measurements were:

| Strong keep  | Container bytes | Saving vs whole zlib |
| ------------ | --------------- | -------------------- |
| 2 KiB        | 4,582,515       | −1.42%               |
| 8 KiB        | 4,412,811       | 2.34%                |
| 32 KiB       | 4,156,206       | 8.02%                |
| 128 KiB      | 4,025,798       | 10.90%               |
| 512 KiB      | 3,972,939       | 12.07%               |
| Whole sample | 3,959,052       | 12.38%               |

The conventional whole-stream zlib comparison was 4,518,478 bytes including the designated header.&#x20;

babel_layout_sweep.json



This reveals a fundamental compression/locality relationship.

Larger independently coded regions generally improve statistical coding efficiency because they offer more context and reduce per-region framing overhead.

Smaller regions improve random access because less data is reconstructed per selected query.

The optimal keep size is therefore an execution parameter.

## 9.4 Strong-role value anchors

Step 7 also tested fixed subtractive anchors for exponent and mantissa fields.

The measured results were:

| Field    | Raw zlib bytes | Anchored bytes |
| -------- | -------------- | -------------- |
| Exponent | 1,111,091      | 1,119,702      |
| Mantissa | 2,498,085      | 2,498,127      |

The results favored the original field representation for those particular constant-anchor candidates.&#x20;

value_anchor_evaluation.json



The hierarchical routing anchors remained valuable as an architectural concept.

### 9.5 Lighthouse and primorial parapets

The proposed expanded anchor family can be defined for an arbitrary coordinate \\(Y\\).

Let \\(P_n^\\#\\) and \\(P\_{n+1}^\\#\\) be consecutive primorials bounding \\(Y\\):

\\[ P_n^\\#\le Y\<P\_{n+1}^\\#. \\]

At the lower primorial scale, define

\\[ q=\left\lfloor\frac{Y}{P_n^\\#}\right\rfloor. \\]

Then the two adjacent parapet anchors are

\\[ \boxed{ A\_-=qP_n^\\#,\qquad A\_+=(q+1)P_n^\\#. } \\]

They satisfy

\\[ A\_-\le Y\<A\_+. \\]

The local coordinate is

\\[ \boxed{r=Y-A\_- .} \\]

This is a universal exact arithmetic construction for the selected primorial scale.

For binary memory addressing, power-of-two anchors remain natural physical frames. Primorial and factorial anchors can supply additional modular phase coordinates or structured index families.

Their relative performance is determined by actual reconstruction and I/O measurements.

Research-stage extension: a hybrid strong-anchor system combining physical alignment with modular Lighthouse structure.

# 10. Step 8 — Native Babel Runtime

## Objective

Transfer the field-tower design from the Python experiments into a native C implementation and measure real decode and query performance.

This is the point where 5iBER began moving from a storage-format investigation toward a computational runtime.

The native test used the same 6,188,800-byte BF16 sample and reconstructed it exactly.

## 10.1 Whole-stream reconstruction

| Method                   | Throughput     |
| ------------------------ | -------------- |
| Babel native field tower | 144.35 MiB/s   |
| Conventional whole zlib  | 172.97 MiB/s   |
| Resident memory copy     | 4,645.33 MiB/s |

The full-stream comparison favors conventional zlib on decode throughput.

However, the selective field queries exhibited a different result.

### 10.2 Random local parapet queries

For 5,000 random 2 KiB queries:

| Method                         | Mean latency | Queries/sec |
| ------------------------------ | ------------ | ----------- |
| Babel, 32 KiB keeps            | 212.90 μs    | 4,697       |
| Conventional 32 KiB block-zlib | 190.11 μs    | 5,260       |

This benchmark measures the cost of reconstructing a small requested source region through its independently compressed keep.

### 10.3 Exponent-only queries

When a computation requires the exponent field but can work directly on that field, Babel becomes more advantageous.

Step 8 exponent-plane query latency

0 μs50 μs100 μs150 μs200 μsBabel exponentBlock-zlib + extract

Babel: 2.35× higher query throughput

The raw resident BF16 field-extraction reference measured approximately 0.59 μs.

These results come from the native Step 8 benchmark.&#x20;

native_runtime.log



## 10.4 Why selective field reads matter mathematically

Let

\\[ W=(S\ll15)|(E\ll7)|F. \\]

A magnitude-related calculation may require \\(E,F\\) and the sign-independent ordering of finite values.

An exponent histogram requires only \\(E\\).

A sign count requires only \\(S\\).

A complete numerical dot product requires the value represented by all relevant fields.

Thus the required input representation depends on the operator:

\\[ \boxed{ \operatorname{RequiredFields}(\mathcal O) \subseteq\\{S,E,F\\}. } \\]

This is an operator-specific property.

The fields can be indexed and decoded independently, allowing the runtime to choose which parts of the source representation to access.

Status: exact BF16 field projection and reconstruction identities for all words; finite native benchmarks for the recorded sample and queries.

This leads directly to Step 9.

# 11. Step 9 — Direct Field Compute

## Objective

Execute mathematical operations directly from the encoded field-plane representation.

This is a foundational change:

\\[ \boxed{ \text{Stored representation} \longrightarrow \text{arithmetic} } \\]

rather than requiring the entire original tensor to be reconstructed first.

## 11.1 Dot product

For equal-length vectors \\(x,w\\),

\\[ \boxed{ d=\sum\_{i=0}^{n-1}x_iw_i. } \\]

The native experiment compared three execution paths:

Resident raw BF16: numerical words are already available.

Block-zlib: a compressed block is decoded to its BF16 values and then consumed by the dot-product kernel.

Babel-direct: the sign/exponent/mantissa streams are consumed in bounded chunks, with numerical values reconstructed as needed for accumulation.

The recorded repeated test gave:

| Compute path       | Throughput              |
| ------------------ | ----------------------- |
| Resident raw BF16  | 730.64 million values/s |
| Block-zlib + dot   | 77.55 million values/s  |
| Babel-direct + dot | 83.38 million values/s  |

The tested result was:

\\[ d\_{\rm raw}=d\_{\rm Babel}=d\_{\rm blockz} \\]

with displayed value approximately 25.390934 and maximum absolute difference zero.

The corresponding native output reports the equality and the throughput measurements.&#x20;

field_compute.log



### Arithmetic precision

The value of the dot product is mathematically

\\[ \sum_i x_iw_i. \\]

Its floating-point implementation also depends on the accumulator precision, instruction sequence, and summation order.

The test used the same reference arithmetic convention across the compared execution paths, obtaining exact numerical-output agreement.

For reproducibility, a future kernel can explicitly specify the accumulation sequence and precision.

## 11.2 Absolute maximum

The second operator was

\\[ \boxed{ \operatorname{amax}(x)=\max_i|x_i|. } \\]

For finite BF16 values, absolute magnitude is determined by the exponent and fraction fields.

The sign field can be omitted from the comparison.

For the nonnegative magnitude word,

\\[ M_i=W_i\mathbin{\&}0x7FFF, \\]

the finite-value exponent/fraction ordering provides the BF16 magnitude ordering.

The Step 9 implementation tested an exponent/mantissa-only path with the encoded operation matched against the native reference.

The result word was

\\[ \boxed{\texttt{0x4071}.} \\]

Measured throughput:

| Method                         | Throughput                |
| ------------------------------ | ------------------------- |
| Resident BF16                  | 3,733.90 million values/s |
| Block-zlib + amax              | 86.39 million values/s    |
| Babel exponent/mantissa + amax | 102.45 million values/s   |

The Babel implementation processed approximately 18.6% more values per second than the compressed block-zlib path in this test.

For general IEEE data, NaN handling is governed by the selected `amax` semantics. The physical field representation retains the complete original patterns.

## 11.3 The larger computational principle

A compressed field representation can be viewed as an input type for arithmetic.

Let

\\[ E:X\rightarrow C \\]

be an exact encoding and

\\[ D:C\rightarrow X \\]

its decoding function.

For an operation \\(f:X\rightarrow Y\\), a direct encoded-domain implementation \\(f_C:C\rightarrow Y\\) satisfies

\\[ \boxed{ f_C(E(x))=f(x). } \\]

For all inputs in the operation's supported domain, this equality is the desired mathematical specification.

Step 9 tested concrete instances for dot products and absolute maxima.

Other possible operations include extrema, histograms, threshold comparisons, norms, sparse filtering, and block statistics.

# 12. Step 10 — Full-Tensor GEMV

## Objective

Extend direct field computation from a sampled numerical stream to actual full transformer projection matrices.

This is important because matrix-vector multiplication is central to autoregressive transformer inference.

## 12.1 Matrix-vector multiplication

For a matrix \\(W\in\mathbb R^{m\times n}\\) and input \\(x\in\mathbb R^n\\),

\\[ \boxed{ y_i=\sum\_{j=0}^{n-1}W\_{ij}x_j. } \\]

The implementation processes BF16 source weights in their logical matrix order.

A matrix is partitioned into bounded compressed units \\(B_k\\), and the accumulated contribution is

\\[ y_i=\sum_k\sum\_{j\in B_k\cap\operatorname{row}(i)}W\_{ij}x_j. \\]

This is a universal exact finite-sum decomposition at the mathematical level.

The native implementation maintains its chosen floating-point operation order across the compared data representations.

## 12.2 Matrix geometry

Three full SmolLM2 tensors were selected:

| Tensor                 | Shape      | Number of weights |
| ---------------------- | ---------- | ----------------- |
| Attention Q projection | 960 × 960  | 921,600           |
| MLP Up projection      | 2560 × 960 | 2,457,600         |
| MLP Down projection    | 960 × 2560 | 2,457,600         |

These shapes test both square and rectangular matrices.

## 12.3 Actual native performance

Full-tensor GEMV latency

SmolLM2 CPU benchmark; lower is faster.

Block-zlib

Babel staged

Babel direct

Resident raw

0 ms15 ms30 ms45 ms60 msQUpDown

Every tested tensor produced an exact output match against the resident BF16 computation, with maximum absolute difference zero.&#x20;

STEP10_CHECKPOINT.md



The direct-Babel speedups over block-zlib were:

| Tensor | Direct-Babel speedup |
| ------ | -------------------- |
| Q      | 1.3899×              |
| Up     | 1.3885×              |
| Down   | 1.3871×              |

The gain over staged Babel was approximately 1.18–1.21×.

## 12.4 Why direct compute helps

Consider the working memory needed for a conventional staged path.

If a decoded block contains \\(B\\) BF16 weights, its raw staging footprint is

\\[ M\_{\rm staged}=2B\text{ bytes}. \\]

If the direct kernel consumes compressed streams into registers or a small temporary workspace, the separate full-BF16 staging block can be reduced or avoided.

Its working memory becomes a function of the field-decoding state, accumulator, and compute tile.

A direct encoded GEMV therefore changes both:

- reconstruction traffic;
- intermediate memory lifetime.

This is a fundamental direction for disk-native execution.

The optimization becomes more valuable when the requested model's weights exceed available memory and the system repeatedly streams them.

# 13. Step 11 — Layer Bundle and Execution Ownership

## Objective

Determine the best representation for actual computation, rather than selecting solely by storage size.

This step introduced a more complete owner policy.

For each tensor, it retained the candidate measurements for raw resident, block-zlib, Babel staged, and Babel direct.

The selection is based on the complete execution cost under a defined policy.

## 13.1 First-owner execution semantics

Let \\(C_t\\) be the candidate implementations for tensor \\(t\\).

Define the measured execution cost

\\[ T(t,c). \\]

Then the selected execution owner is

\\[ \boxed{ O\_{\rm exec}(t) = \arg\min\_{c\in C_t^{\rm eligible}}T(t,c). } \\]

The eligibility set may be constrained by the runtime's chosen storage or memory policy.

Storage ownership is a separate optimization:

\\[ \boxed{ O\_{\rm store}(t)= \arg\min\_{c\in C_t^{\rm storage}} S(t,c), } \\]

where \\(S(t,c)\\) is the complete physical storage cost.

This distinction became one of the most important 5iBER design rules.

The fastest executor and the smallest storage representation can differ while referring to the same tensor.

## 13.2 Experimental scope

The Step 11 bundle contained seven projection roles across three selected layers:

\\[ \ell\in\\{0,16,31\\}. \\]

Thus:

\\[ 3\cdot7=21\text{ projection cases}. \\]

The tested roles were Q, K, V, O, Gate, Up, and Down.

### Recorded aggregate performance

| Policy            | Total GEMV time |
| ----------------- | --------------- |
| Resident raw BF16 | 180.423 ms      |
| Block-zlib        | 526.722 ms      |
| Babel staged      | 449.216 ms      |
| Babel direct      | 380.331 ms      |

The Babel-direct compressed-stream path was 1.3849× faster than block-zlib and 1.1811× faster than staged Babel.&#x20;

STEP11_CHECKPOINT.md



The storage comparison was:

| Representation | Bytes      |
| -------------- | ---------- |
| Raw BF16       | 58,982,400 |
| Block-zlib     | 46,873,071 |
| Babel          | 41,642,946 |

The Babel representation saved 11.158% relative to the equal-granularity block-zlib payload.

## 13.3 Owner decisions

For all 21 tested tensors:

| Owner category              | Selected implementation |
| --------------------------- | ----------------------- |
| Resident execution          | Raw BF16                |
| Compressed-stream execution | Babel direct            |
| Storage representation      | Babel                   |

Status: measured finite winner set for the 21 tested cases, with deterministic owner selection and exact numerical-output comparisons.

The owner algorithm also passed duplicate-stage and permutation tests.

The corresponding abstract mathematical owner merge can use a total ordering, so the final result remains unique and independent of candidate enumeration order.

## 13.4 Connection to future 5UP owners

The owner-selection machinery is naturally compatible with PrefixMask and Flicker.

For example, the selected role ownership for a layer may be encoded as a compact seven-position pattern.

If that pattern repeats across many layers, a base owner schedule can be stored once with sparse deviations.

The user-specified model geometry, rather than an assumed prime pattern, supplies the actual repeating execution structure.

# 14. Step 12 — Streamed Linear Runtime

## Objective

Build a native execution path that connects a compact runtime directory to actual streamed GEMV computation.

This is a significant transition from independent tensor benchmarks to a reusable runtime interface.

## 14.1 Fixed-entry arithmetic directory

The binary directory uses fixed 64-byte records.

For tensor entry \\(i\\),

\\[ \boxed{ \operatorname{entryOffset}(i)=64+64i. } \\]

This formula allows direct indexing without a preceding variable-length metadata scan.

Status: exact arithmetic for every valid directory index under the format contract.

The directory contains the information required to locate and execute the corresponding tensor, while full candidate benchmark incidence remains in a sidecar.

The runtime resolves a tensor identifier, identifies the chosen execution representation, obtains its physical payload, and dispatches the corresponding native GEMV kernel.

## 14.2 Native execution result

The full 21-tensor run reported:

| Metric                  | Compressed runtime | Resident reference |
| ----------------------- | ------------------ | ------------------ |
| Total stream latency    | 400.753 ms         | 182.867 ms         |
| Compute latency         | 399.631 ms         | 181.891 ms         |
| Runtime stream overhead | 1.122 ms           | 0.976 ms           |

The selected runtime policy was Babel-direct for all 21 compressed-stream entries. The native execution retained exact GEMV agreement.&#x20;

STEP12_CHECKPOINT.md



### 14.3 Isolating the runtime directory overhead

The compressed stream total was

\\[ T\_{\rm stream}=400.753\text{ ms}. \\]

The compute sum was

\\[ T\_{\rm compute}=399.631\text{ ms}. \\]

The additional measured runtime overhead was

\\[ \boxed{ T\_{\rm overhead}=1.122\text{ ms}. } \\]

As a proportion of compute time,

\\[ \frac{1.122}{399.631}\approx0.281\\%. \\]

This indicates that the directory/dispatch/stream wrapper was relatively inexpensive in the measured warm run.

A separate seven-tensor subset from layer 16 measured 133.607 ms stream latency and 133.200 ms compute latency, with 0.407 ms wrapper overhead.

These are distinct workload scopes, and both are useful checkpoints.&#x20;

STEP12_CHECKPOINT.md



## 14.4 Engineering implications

Step 12 established a compact, arithmetic-addressed runtime directory with native compute dispatch.

For future model-scale files, the next extension can replace parts of the flat directory with hierarchical Lighthouse frames and Ray-generated offsets.

The useful principle is:

\\[ \boxed{ \text{Canonical tensor ID} \rightarrow \text{exact physical locator} \rightarrow \text{execution owner} \rightarrow \text{native compute}. } \\]

The directory is part of the computational architecture, not merely an archive index.

# 15. Step 13 — Native Transformer Layer

## Objective

Execute the complete mathematics of one real transformer layer while permitting its large projection weights to be supplied by different physical storage policies.

This step connected the Babel direct-compute path to attention, normalization, positional rotation, residual arithmetic, and the nonlinear MLP.

The reference layer was layer 16 of SmolLM2.

## 15.1 Model geometry

| Parameter                          | Value         |
| ---------------------------------- | ------------- |
| Hidden dimension \\(H\\)           | 960           |
| Intermediate MLP dimension \\(I\\) | 2560          |
| Query attention heads              | 15            |
| Key/value heads                    | 5             |
| Head dimension                     | 64            |
| RoPE base \\(\Theta\\)             | 100,000       |
| RMSNorm epsilon                    | \\(10^{-5}\\) |

These dimensions define several exact structural identities.

For example,

\\[ \boxed{15\cdot64=960} \\]

and

\\[ \boxed{5\cdot64=320.} \\]

Thus query projections have 960 output components, while key and value projections each have 320.

The number of query heads sharing each key/value head is

\\[ \boxed{15/5=3.} \\]

This is grouped-query attention (GQA).

The Step 13 checkpoint records these dimensions and the complete tested layer graph.&#x20;

STEP13_CHECKPOINT.md



## 15.2 RMS normalization

Given an activation vector \\(x\in\mathbb R^H\\),

\\[ \operatorname{RMS}(x) = \sqrt{\frac1H\sum\_{j=0}^{H-1}x_j^2+\varepsilon}. \\]

The normalized components are

\\[ \boxed{ \operatorname{RMSNorm}(x)\_i = \gamma_i\frac{x_i}{\operatorname{RMS}(x)}. } \\]

Here \\(\gamma_i\\) is the learned normalization weight.

In 5iBER, the \\(\gamma\\) tensor is stored as exact BF16 source data, while the implementation carries out its chosen numerical operations at runtime.

The Step 4 predictor work is relevant because normalization weights showed particularly strong cross-layer structural predictability.

## 15.3 Query, key, and value projections

After normalization, define

\\[ q=W_Qx,\qquad k=W_Kx,\qquad v=W_Vx. \\]

The computation uses the native GEMV machinery established in Step 10.

The resulting vectors are reshaped into their respective attention heads.

For each query head \\(h\\), the corresponding shared K/V head index is

\\[ \boxed{ h\_{\rm KV}=\left\lfloor\frac h3\right\rfloor. } \\]

This is an exact index identity for the model's 15-query-head/5-KV-head configuration.

## 15.4 Rotary positional embedding

RoPE applies a position-dependent rotation to pairs of query and key coordinates.

For a pair \\((a,b)\\), define

\\[ R\_\theta(a,b) = (a\cos\theta-b\sin\theta,\\, a\sin\theta+b\cos\theta). \\]

The usual position-frequency relationship is

\\[ \theta\_{t,j} = \frac{t}{\Theta^{2j/d}}, \\]

where \\(t\\) is the token position, \\(d=64\\), and \\(\Theta=100000\\).

The positional transform is an orthogonal rotation in real arithmetic, preserving Euclidean pair norm:

\\[ \boxed{ \\|R\_\theta(a,b)\\|\_2^2=a^2+b^2. } \\]

Status: universal exact real-number identity.

The native floating-point result follows the chosen trigonometric and rounding implementation.

This rotation is also an interesting possible interface for future 5UP angular/phase analysis, because it is an explicit transformation of coordinate pairs.

## 15.5 Causal grouped-query attention

For query \\(q_t^{(h)}\\) and retained key \\(k_s^{(g(h))}\\), the attention score is

\\[ a\_{t,s}^{(h)} = \frac{ \langle q_t^{(h)},k_s^{(g(h))}\rangle }{\sqrt{64}}, \qquad s\le t. \\]

The causal softmax weights are

\\[ \alpha\_{t,s}^{(h)} = \frac{\exp(a\_{t,s}^{(h)})} {\sum\_{u\le t}\exp(a\_{t,u}^{(h)})}. \\]

Then

\\[ \boxed{ z_t^{(h)} = \sum\_{s\le t} \alpha\_{t,s}^{(h)} v_s^{(g(h))}. } \\]

The grouped outputs are concatenated and passed through the O projection.

The query/key/value weight tensors can be supplied by the compressed-stream or resident-owner implementation while the attention mathematics remains the same.

## 15.6 Residual connection

If \\(z\\) is the attention output after the O projection, the residual update is

\\[ \boxed{x'=x+z.} \\]

This preserves the original input contribution alongside the attention correction.

## 15.7 Gated MLP

The model's feed-forward layer uses a SiLU gate.

Let

\\[ g=W_G\operatorname{RMSNorm}(x'), \\]

\\[ u=W_U\operatorname{RMSNorm}(x'). \\]

The SiLU function is

\\[ \operatorname{SiLU}(z)=\frac z{1+e^{-z}}. \\]

The gated intermediate activation is

\\[ m=\operatorname{SiLU}(g)\odot u. \\]

The down projection produces

\\[ d=W_Dm. \\]

The final residual is

\\[ \boxed{x\_{\rm out}=x'+d.} \\]

This is the complete mathematical structure of the tested transformer layer.

## 15.8 Exact execution comparison

The Step 13 tests compared six combinations of representation and I/O state.

For the 16-token layer test:

| Policy     | I/O state  | Total latency |
| ---------- | ---------- | ------------- |
| Compressed | Warm       | 1131.592 ms   |
| Compressed | Prefetch   | 1134.964 ms   |
| Compressed | Evict-hint | 1151.431 ms   |
| Resident   | Warm       | 1110.449 ms   |
| Resident   | Prefetch   | 1103.419 ms   |
| Resident   | Evict-hint | 1129.026 ms   |

All six produced an exact numerical match to the resident-warm reference, with reported maximum difference zero.&#x20;

STEP13_CHECKPOINT.md



The compressed-warm runtime was approximately 1.019× the resident-warm runtime.

The profile also showed that linear projections accounted for approximately 99.91% of compressed-warm time in this test.

This is a strong practical result for optimization planning: the dominant cost lies in the projection execution path.

# 16. Step 14 — Full 32-Layer Traversal and Persistent K/V

## Objective

Extend the one-layer runtime across the entire 32-layer transformer stack, preserving the actual K/V state across a prefill phase and subsequent decode events.

The experiment covered

\\[ \boxed{32\cdot7=224} \\]

projection tensors.

The total raw projection weight footprint was

\\[ \boxed{629{,}145{,}600\text{ bytes}.} \\]

## 16.1 Complete layer composition

Let \\(F\_\ell\\) be the exact implemented forward operation for layer \\(\ell\\).

Then the 32-layer transform is

\\[ \boxed{ F=F\_{31}\circ F\_{30}\circ\cdots\circ F_0. } \\]

Mathematically, function composition is associative.

Thus grouped execution must preserve the intended layer order while allowing different storage and memory representations for the weights.

The Step 14 reference compared resident and compressed execution throughout this stack.

## 16.2 Persistent K/V state

At every layer, keys and values generated for earlier tokens are retained for later attention.

For the implemented float32 K/V representation, the K/V bytes for \\(T\\) retained token positions are

\\[ M\_{\rm KV}(T) = L\cdot2\cdot H\_{\rm KV}\cdot d\cdot T\cdot b. \\]

Substituting the model geometry:

\\[ L=32,\quad H\_{\rm KV}=5,\quad d=64,\quad b=4, \\]

gives

\\[ \boxed{ M\_{\rm KV}(T)=81{,}920T\text{ bytes}. } \\]

Status: universal exact memory-size identity for this model geometry and the specified dense float32 K/V layout.

For nine token positions:

\\[ M\_{\rm KV}(9)=737{,}280\text{ bytes}. \\]

For eighteen positions:

\\[ M\_{\rm KV}(18)=1{,}474{,}560\text{ bytes}. \\]

These agree with the Step 14 records.

This formula is particularly important for future 5iBER memory planning because K/V state scales with sequence length.

## 16.3 Eight-token prefill, one-token decode

| Policy     | Prefill       | Decode       | K/V bytes |
| ---------- | ------------- | ------------ | --------- |
| Resident   | 10,969.882 ms | 1,962.801 ms | 737,280   |
| Compressed | 13,330.306 ms | 4,436.086 ms | 737,280   |

The compressed/resident latency ratios were 1.2152× during prefill and 2.2601× during single-token decode.&#x20;

STEP14_CHECKPOINT.md



## 16.4 Sixteen-token prefill, two-token decode

A separate extended checkpoint recorded:

| Policy     | Prefill       | Two-token decode |
| ---------- | ------------- | ---------------- |
| Resident   | 38,256.581 ms | 4,013.527 ms     |
| Compressed | 39,641.821 ms | 9,120.524 ms     |

The prefill ratio was 1.0362× and the decode ratio was 2.2724×.&#x20;

STEP14_CHECKPOINT.md



Both configurations reported exact final hidden-state agreement and exact complete K/V-state agreement between the tested resident and compressed policies.

The native 32-layer graph was exercised using deterministic synthetic input embeddings. The tokenizer, embedding lookup, final RMSNorm, LM head, and token-selection interface were identified as the subsequent complete-model integration stage.

## 16.5 What these results reveal

During prefill, the same weights are used across several input positions. This permits the cost of preparing or decoding a weight region to be amortized over more arithmetic work.

During single-token decode, each projection has fewer input positions to process. The cost of repeatedly decoding compressed weights therefore occupies a larger share of each token's total latency.

This provides the motivation for Step 15's owner frontier.

It also motivates future direct disk execution with asynchronous prefetch and selectively resident hot blocks.

# 17. Step 15 — Decode Owner Frontier

## Objective

Measure the relationship between persistent projection-weight memory and inference latency.

This is the strongest direct experimental connection between the initial AI work and the proposed disk-first 5iBER execution architecture.

The experiment treated each of the 224 projection tensors as a candidate for persistent raw residency.

The remaining tensors used the compressed Babel execution path.

## 17.1 Measured benefit per tensor

For tensor \\(i\\), define

\\[ T_i^{\rm resident} \\]

as its measured resident execution time and

\\[ T_i^{\rm Babel} \\]

as its measured compressed execution time.

The estimated saving from retaining tensor \\(i\\) in resident form is

\\[ \boxed{ \Delta T_i= T_i^{\rm Babel}-T_i^{\rm resident}. } \\]

Let \\(m_i\\) be the raw-memory cost of that tensor.

A useful benefit-density measure is

\\[ \boxed{ \rho_i=\frac{\Delta T_i}{m_i}. } \\]

This provides a way to rank candidate tensors by estimated time saved per byte of resident memory.

The project implemented a measured-benefit selector and tested it against fixed resident-memory budgets.

## 17.2 The owner-budget optimization

Let

\\[ x_i\in\\{0,1\\} \\]

indicate whether tensor \\(i\\) is selected for resident execution.

The simple additive planning model is

\\[ \boxed{ \max \sum_i\Delta T_i x_i } \\]

subject to

\\[ \boxed{ \sum_i m_i x_i\le B. } \\]

Here \\(B\\) is the persistent projection-memory budget.

This is a finite 0–1 selection problem closely related to knapsack optimization.

The additive cost model is exact as a definition of the estimated objective. The runtime benchmarks measure how closely the estimate predicts actual performance after memory-system interactions.

### 17.3 Measured frontier

The extended test used eight prefill tokens and one decode token.

Step 15 — decode latency as persistent weight memory increases

1.6K ms2.4K ms3.2K ms4K ms4.8K ms03264128256384Full

Horizontal labels are persistent projection-weight budget in MiB, with Full representing all 224 raw projection tensors.

| Budget  | Resident tensors | Decode time | Process RSS |
| ------- | ---------------- | ----------- | ----------- |
| 0 MiB   | 0                | 4545.231 ms | 14,520 KiB  |
| 32 MiB  | 41               | 4440.540 ms | 39,496 KiB  |
| 64 MiB  | 66               | 4289.003 ms | 72,680 KiB  |
| 128 MiB | 87               | 3996.491 ms | 138,040 KiB |
| 256 MiB | 123              | 3504.604 ms | 269,192 KiB |
| 384 MiB | 157              | 2852.351 ms | 399,472 KiB |
| Full    | 224              | 1949.062 ms | 622,256 KiB |

Every recorded budget in this run passed the native mixed-decode exact-state comparison.&#x20;

Pasted text.txt



The all-streaming-to-all-resident improvement was approximately

\\[ \frac{4545.231}{1949.062}\approx2.33. \\]

This result quantifies the exchange between persistent projection-weight memory and decode speed.

## 17.4 A subtle but important memory distinction

The experimental budget controls explicitly retained raw projection tensors.

The reported process RSS measures resident process pages.

Linux may also maintain file-backed weight data in its page cache, and the GPU has its own residency accounting.

A future fully instrumented storage-to-compute run should therefore account separately for:

\\[ \boxed{ M\_{\rm explicit\ weights},\quad M\_{\rm transient},\quad M\_{\rm KV},\quad M\_{\rm pagecache},\quad M\_{\rm VRAM}. } \\]

The Step 15 frontier already gives a useful explicit-residency experiment.

The next architecture extends the accounting to physical storage traffic and every memory tier.

## 17.5 Independent Hugging Face comparison

The later independent-framework diagnostic added a second validation channel.

It compared the native implementation against a float32 CPU Hugging Face reference.

The recorded diagnostic included:

| Quantity                                   | Reported difference       |
| ------------------------------------------ | ------------------------- |
| Prefill hidden maximum absolute difference | 1.96875                   |
| Decode hidden maximum absolute difference  | 0.0010986328125           |
| Layer 0 K maximum absolute difference      | \\(5.2452\times10^{-6}\\) |
| Layer 0 V maximum absolute difference      | \\(2.3842\times10^{-7}\\) |
| Worst recorded K layer maximum difference  | 0.0001373291              |
| Worst recorded V layer maximum difference  | 0.0001037121              |

The results are informative because they separate internal representation identity from independent execution comparison.

The native resident/Babel paths matched exactly under the recorded tests. The independent framework results measured the remaining cross-implementation numerical differences, including differences in operation order and floating-point behavior.

The independent comparison also identified the cache-interface changes associated with `transformers` 5.18.0, and a dedicated layer-by-layer K/V diagnostic was added.

This provides a concrete external reference lane for future complete-model execution.

# 18. The combined mathematics of all fifteen steps

The core architecture can be summarized as a composition of exact coordinate transforms and finite execution policies.

Let the original model weights be \\(W\\).

Define a canonical logical coordinate:

\\[ c=(\ell,\rho,k,j) \\]

where \\(\ell\\) is the layer, \\(\rho\\) the tensor role, \\(k\\) the block, and \\(j\\) its local element.

The system has an exact logical-to-physical mapping

\\[ P(c), \\]

a selected storage codec

\\[ E\_{s(c)}, \\]

and an execution owner

\\[ O(c). \\]

A native computation then evaluates a block operation through a selected implementation:

\\[ \boxed{ \operatorname{Compute}\_{O(c)} \left(E\_{s(c)}(W_c),x\right). } \\]

The fundamental correctness target is

\\[ \boxed{ \operatorname{Compute}\_{O(c)} \left(E\_{s(c)}(W_c),x\right) = \operatorname{Compute}\_{\rm reference}(W_c,x) } \\]

under the specified numerical comparison contract.

Steps 3–15 progressively tested parts of this relationship, from raw bit reconstruction to matrix computation, complete transformer layers, persistent attention state, and mixed execution ownership.

## 18.1 Exact arithmetic operations established or used

| Rule                         | Formula                      | Mathematical scope                                                                  |
| ---------------------------- | ---------------------------- | ----------------------------------------------------------------------------------- |
| QR reconstruction            | \\(X=mQ+R\\)                 | All integers, positive \\(m\\)                                                      |
| Nested block reconstruction  | \\(X=QK+qp+r\\)              | Valid hierarchical coordinates                                                      |
| Modular subtractive residual | \\(X=(Y+D)\bmod2^{16}\\)     | All 16-bit words                                                                    |
| XOR residual                 | \\(X=Y\oplus D\\)            | All 16-bit words                                                                    |
| BF16 bit reconstruction      | \\(W=(S\ll15)\|(E\ll7)\|F\\) | All 16-bit BF16 patterns                                                            |
| Matrix partition             | \\(Wx=\sum_bW\_{B_b}x\\)     | Any finite compatible partition, interpreted with the required accumulator contract |
| First-owner minimum          | \\(\min\_{\prec}C\\)         | Every finite nonempty candidate set with a total ordering                           |
| Fixed directory offset       | \\(A_i=64+64i\\)             | Valid Step 12 directory records                                                     |
| Tensor address               | \\(A_i+2(uc_i+v)\\)          | Valid BF16 matrix coordinates                                                       |
| KV memory size               | \\(81{,}920T\\)              | Step 14/15 geometry, float32 K/V layout                                             |
| Cache-budget constraint      | \\(\sum_i m_ix_i\le B\\)     | Every finite candidate selection                                                    |

The identities have universal mathematical scope under their stated assumptions. The native implementations have additional finite acceptance tests and hardware benchmark records.

# 19. Associated 5UP rules and future implementations

Steps 1–15 established the native foundation. The broader 5UP/FiberSpace research supplies additional mathematical tools for the next generation of execution.

## 19.1 Lighthouse and hierarchical anchoring

Given an anchor size \\(A\\),

\\[ X=QA+R. \\]

For an anchor divisible by modulus \\(m\\),

\\[ \boxed{(A+t)\bmod m=t\bmod m.} \\]

This is a universal exact modular identity.

Factorial, primorial, LCM, and power-of-two anchors offer different arithmetic alignments.

The proposed AI application is to use physically aligned strong frames together with modular subcoordinates and bounded local decoding regions.

## 19.2 Rays and execution order

A Ray is a progression

\\[ \boxed{X_k=a+kd.} \\]

For storage, it can represent regularly placed blocks or execution positions.

A model may have predictable sequences for Q/K/V projections and MLP operations.

The runtime may reconstruct the next address from the Ray descriptor rather than from a large flat address list.

The arithmetic is universal exact. The runtime performance is a target for the Wave-Native disk-format experiments.

## 19.3 Shear coordinate transformations

An additive shift \\(\delta\\) updates a quotient/remainder coordinate by

\\[ Q'=Q+\left\lfloor\frac{R+\delta}{m}\right\rfloor, \\]

\\[ R'=(R+\delta)\bmod m. \\]

This is exact for every integer displacement with Euclidean quotient/remainder.

In the AI branch, Shear can map between logical execution coordinates and physical storage regions.

## 19.4 Flicker: sparse execution-state changes

Let \\(S_t\\) be a memory-owner or execution-state map at event \\(t\\).

Define a compact transition \\(\Delta_t\\).

The intended update is

\\[ \boxed{ S\_{t+1}=\operatorname{Apply}(S_t,\Delta_t). } \\]

A base periodic schedule can be encoded once, while exceptional changes are carried by Flicker events.

This connects to the HPC PrefixMask and owner-buffer research.

Possible event types include K/V page creation, memory promotion, a new Lighthouse frame, or a transition from streamed to resident execution.

The finite-state transition identity is exact by definition of the update semantics; the proposed AI representation is an engineering extension.

## 19.5 First-owner memory hierarchy

The future owner system can assign blocks among:

\\[ \\{\text{STREAM},\text{WARM},\text{CPU},\text{GPU}\\}. \\]

With a total owner-priority ordering and a deterministic merge, assignment has a unique result.

The planner may compute nested eligibility sets

\\[ G\subseteq C\subseteq W\subseteq A. \\]

They yield a disjoint partition:

\\[ \boxed{ \begin{aligned} GPU&=G,\\\ CPU&=C\setminus G,\\\ WARM&=W\setminus C,\\\ STREAM&=A\setminus W. \end{aligned} } \\]

This set-partition identity is universally exact.

The runtime benefit comes from allocating each requested block to an appropriate tier under the actual memory and latency constraints.

## 19.6 Exact bounded-memory scheduling

The future memory planner can enforce

\\[ \boxed{ M\_{\rm cap} \ge M\_{\rm runtime} +M\_{\rm KV} +M\_{\rm activation} +M\_{\rm scratch} +M\_{\rm IO} +M\_{\rm resident}. } \\]

Memory ownership becomes a planned resource rather than a secondary observation.

This is especially important for running larger models on older systems.

## 19.7 Streamed computation from disk

Let the weight matrix be partitioned into executable blocks:

\\[ W=[W_1,\ldots,W_k] \\]

according to the chosen matrix orientation.

For a matrix-vector product, the runtime can compute the appropriate contributions one block at a time and accumulate into \\(y\\).

The required persistent weight residency can be set to zero, while transient buffers, activations, K/V state, and runtime metadata remain allocated.

The basic mathematical partition is exact. The SSD-based implementation and overlapping-I/O performance belong to the next experimental phase.

## 19.8 FiberSpace topology for AI execution

There is also a useful structural interpretation of the execution space as a collection of fibers.

Take a base coordinate space

\\[ B=\\{(\ell,\rho,k)\\} \\]

of canonical blocks.

Associate with each base coordinate a fiber of available physical representations:

\\[ \mathcal F_b= \\{\text{RAW},\text{BABEL},\text{Q8},\text{GPU-packed},\ldots\\}. \\]

The total representation space can be written as

\\[ \boxed{ \mathcal E= \coprod\_{b\in B}\mathcal F_b. } \\]

This is a well-defined disjoint union of fibers.

An owner-selection function chooses an admissible representative in each fiber.

Execution traversal gives an ordering or adjacency relation among base coordinates.

Lighthouse frames partition or group regions of the base, while Rays describe regular paths through it.

This is a useful mathematical model for type-safe runtime organization and exact logical/physical mapping. Additional topological structures may be introduced when needed for continuity, adjacency, neighborhood, or multiscale analysis.

# 20. Applications beyond language-model inference

The existing methods naturally support other computational systems.

| Application                      | Relevant 5iBER method                  | Mathematical advantage                              |
| -------------------------------- | -------------------------------------- | --------------------------------------------------- |
| Large language models            | Direct GEMV, disk-backed owner tiers   | Bounded persistent weight RAM                       |
| Transformer training checkpoints | BF16 field coding, exact residuals     | Reversible checkpoint storage                       |
| Embedded AI                      | Strong anchors and bounded keeps       | Small predictable working set                       |
| Scientific tensor archives       | Field-selective decoding               | Exact reconstruction and selective queries          |
| Time-series analytics            | Previous-state residual predictors     | Reduced repeated-state storage                      |
| Simulation                       | Incremental block reconstruction       | Reuse of common base states                         |
| Neural-network serving           | Measured resident-owner selection      | Latency optimization under memory budgets           |
| Edge computing                   | SSD/CPU/GPU owner hierarchy            | Adaptation to heterogeneous hardware                |
| Distributed model execution      | Canonical BlockID and segment folds    | Exact block addressing and deterministic assembly   |
| Quantized inference              | Payload-independent execution geometry | Independent optimization of storage and computation |

The common principle is that the logical computational object can remain stable while its physical representation and execution location change.

That is the key architectural insight connecting all fifteen steps.

# 21. Consolidated proof, verification, and implementation status

| Result                                  | Scope                                               | Status                                                           |
| --------------------------------------- | --------------------------------------------------- | ---------------------------------------------------------------- |
| Quotient/remainder reconstruction       | All integers, positive modulus                      | Universal exact                                                  |
| Modular residual and XOR reconstruction | All 16-bit words                                    | Universal exact                                                  |
| BF16 field reconstruction               | All BF16 bit patterns                               | Universal exact                                                  |
| Finite tensor index mapping             | Valid shapes and offsets                            | Universal exact                                                  |
| Fixed-entry directory addressing        | Valid Step 12 records                               | Universal exact                                                  |
| Deterministic first-owner selection     | Defined finite candidate inventory                  | Universal exact                                                  |
| Tensor partition into GEMV blocks       | Every valid finite partition                        | Universal mathematical identity                                  |
| KV size formula                         | Step 14/15 geometry and float32 cache layout        | Universal exact within the specified layout                      |
| CL12 BF16 coding                        | 59,044,800 sampled values                           | Exact sampled round-trip                                         |
| Step 3 TensorIO                         | 290 tensors, 965 slices                             | Exact verified data identity                                     |
| Step 4 predictors                       | Tested samples and predictor relationships          | Exact invertibility; measured compression                        |
| Step 5 container                        | 965 sampled blocks                                  | Exact reconstruction                                             |
| Step 7 Babel field tower                | 6,188,800 source bytes                              | Exact reconstruction; measured size/latency                      |
| Step 8 native Babel                     | Defined native workloads                            | Exact reconstruction and measured selective queries              |
| Steps 9–11 direct compute               | Tested dot products, maxima, and GEMVs              | Exact reference-output agreement                                 |
| Step 12 streaming runtime               | 7- and 21-tensor scopes                             | Exact GEMV agreement                                             |
| Step 13 transformer layer               | Layer 16, tested sequence lengths and policies      | Exact internal output agreement                                  |
| Step 14 full traversal                  | 32 layers, 224 projections                          | Exact internal hidden/KV agreement                               |
| Step 15 mixed ownership                 | Defined memory-budget ladder                        | Exact internal state agreement and measured performance frontier |
| Independent HF validation               | Recorded external diagnostic runs                   | Numerical differences measured at hidden/KV boundaries           |
| Full Wave-Native disk execution         | Next architecture                                   | Research and implementation design                               |
| Prime/factorial Lighthouse integration  | General 5UP identities and proposed storage mapping | Universal arithmetic, planned performance testing                |
| Full memory-budget enforcement          | Future allocation planner                           | Formal and engineering target                                    |

## 22. Final synthesis: what Steps 1–15 have accomplished

There is a clear progression.

The important quantitative results are:

- The exact BF16 field representation achieved approximately 10.66 bits per sampled value in the CL12 baseline.
- The native Babel representation reduced the 224 projection tensors from 629,145,600 bytes to 443,535,854 bytes.
- Direct Babel GEMV was consistently about 1.39× faster than the equal-granularity block-zlib computation on the selected real projections.
- The full 32-layer native traversal preserved exact internal hidden/KV agreement between the tested raw and compressed policies.
- Step 15 measured a continuous tradeoff from zero explicitly resident projection weights to full persistent raw projection residency.

The significance is that 5iBER has moved from representing model weights differently toward executing directly from alternative representations under explicit memory policies.

The next advancement combines this with the broader 5UP geometry:

\\[ \boxed{ \begin{aligned} \text{Lighthouse}&:\text{ physical execution anchors}\\\ \text{Ray}&:\text{ deterministic storage/compute traversal}\\\ \text{Shear}&:\text{ exact coordinate translation}\\\ \text{Flicker}&:\text{ compact execution-state changes}\\\ \text{First Owner}&:\text{ memory and compute placement}\\\ \text{Direct Compute}&:\text{ arithmetic using bounded representation state} \end{aligned} } \\]

The desired system is a model executor whose persistent weight storage lives primarily on disk, whose working memory is explicitly allocated, and whose performance can be tuned along a measured latency-versus-memory frontier.

That is the mathematical and engineering continuation of Steps 1–15, and it directly serves the project's objective: making more powerful AI computation accessible on machines with more modest hardware resources.
