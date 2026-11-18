# 5UP / 5iBER — Disk-First HPC Execution and Storage Architecture

Comprehensive mathematical and technical reference · October 29, 2026

Research scope: Native AI execution, Lighthouse anchors, SignedQR, Shears, Rays, Flicker, PrefixMask, owner accounting, exact memory allocation, disk I/O, CPU/GPU computation, and formal verification.

The disk-first 5iBER architecture represents a major development in the 5UP computing program. It combines the arithmetic geometry developed in FiberSpace/MUR with the practical computing results established during AI Steps 1–15.

The central objective is:

\\[ \boxed{ \text{Make model execution depend on an affordable working memory budget,} } \\]

\\[ \boxed{ \text{with persistent storage supplying the remaining model weights.} } \\]

In practical terms, a machine with limited RAM or VRAM should be able to execute a larger model by using deterministic disk access, small reusable buffers, direct arithmetic, and explicitly controlled memory ownership.

The governing principle is 5iBER as an execution/storage subsystem, with disk as the fundamental model layer.

This is the architecture defined in the October 6 [5iBER AI Execution & Storage Roadmap v3](https://drive.google.com/file/d/1bgiTcaJE5UiuUonJogX-DAgBwUulTTfQ/view?utm_source=chatgpt.com).

## 1. The complete architecture

Canonical `.5iber` model on disk

Weights, geometry, representations, integrity metadata

Lighthouse + SignedQR + Shear

Exact physical frame and coordinate mapping

Rays + PrefixMask + Flicker

Generated access order, recurring masks, sparse changes

First Owner + OwnerMerge

Unique execution tier and deterministic placement

I/O buffers

Bounded disk transfer

CPU RAM

Hot weights and compute

GPU VRAM

Optional acceleration

Direct native compute

GEMV, attention, MLP, persistent K/V, token generation

The architecture separates four concepts that were progressively developed during Steps 1–15:

| Coordinate             | What it controls                                    |
| ---------------------- | --------------------------------------------------- |
| Canonical identity     | Which mathematical weight block is being referenced |
| Storage representation | How the weight block is physically encoded          |
| Execution traversal    | When and in what order the block is consumed        |
| Execution ownership    | Which memory or computing tier supplies it          |

The distinction is essential because the same tensor can remain compact on disk, be reconstructed into a small CPU buffer, and later receive a different execution placement.

It also permits precise accounting of which weights are persistent, which are transient, and which are regenerated.

## 2. What is already established and what is being developed

The disk-first design builds on an extensive experimental and formal foundation.

| Component                                    | Research status                                               |
| -------------------------------------------- | ------------------------------------------------------------- |
| Exact BF16 bit reconstruction                | Universal arithmetic identity; native verification            |
| Tensor identity and physical offsets         | Verified on the SmolLM2 source tensors                        |
| Babel encoded-domain GEMV                    | Native measured, exact internal output agreement              |
| Full transformer-layer execution             | Native measured                                               |
| 32-layer traversal and persistent K/V        | Native measured                                               |
| Memory-budget owner frontier                 | Native measured across specified RAM budgets                  |
| SignedQR/Shear transport                     | Exact arithmetic; accepted Lean C4 checkpoint                 |
| Periodic masks, prefix rank, owner merge     | Exact finite mathematical constructions; HPC Lean development |
| Lighthouse/Ray disk-format integration       | Step 16 engineering design                                    |
| Fixed bounded-I/O executor                   | Step 17 implementation target                                 |
| Full allocation-budget enforcement           | Step 18 implementation target                                 |
| Flicker memory-owner scheduler               | Step 19 implementation target                                 |
| Keep-level ownership                         | Step 20 implementation target                                 |
| Complete disk-backed text-generation runtime | Steps 21–23 integration                                       |
| Unified CPU/GPU owner hierarchy              | Step 24 design                                                |
| Larger-model scaling                         | Step 25 experimental program                                  |

The accepted October C4 Lean material includes the signed quotient/residual, Shear, paired-owner coordinate, and inverse-transport components. The recorded C4 Fix2 acceptance compiled six modules and passed 2,970 live Shear checks, alongside the combined Lean and API audits.

The distinction between mathematical identity, kernel implementation, native execution, and measured hardware performance remains part of the research record.

# 3. Canonical model identity: the foundation of disk-first execution

Before addressing physical disk operations, we need one exact definition of what the runtime is executing.

A transformer model contains layers, tensor roles, and numerical elements.

For the SmolLM2 reference, one transformer layer has seven major projection roles:

\\[ \mathcal R= \\{Q,K,V,O,G,U,D\\}. \\]

These represent query, key, value, output, gate, up, and down projections.

Let

\\[ \ell\in\\{0,\ldots,31\\} \\]

be the layer number, and let

\\[ \rho\in\\{0,\ldots,6\\} \\]

be the role index.

A canonical tensor identifier can be generated as

\\[ \boxed{\operatorname{TensorID}(\ell,\rho)=7\ell+\rho.} \\]

For the 32-layer, seven-role model, this produces the 224 IDs

\\[ 0,\ldots,223. \\]

Its inverse is

\\[ \boxed{ \ell=\left\lfloor\frac{\operatorname{TensorID}}7\right\rfloor, \qquad \rho=\operatorname{TensorID}\bmod7. } \\]

Status: universal exact for every nonnegative ID, with the model's physical tensor domain restricted to IDs 0–223.

This is a particularly useful application of quotient/remainder arithmetic.

### 3.1 Extend the identity to blocks

A proposed block-level coordinate is

\\[ \boxed{b=(\ell,\rho,k)} \\]

where \\(k\\) is the logical block or keep index within the tensor.

For a tensor with \\(N\_{\ell,\rho}\\) bytes and a positive logical keep size \\(K\\), its block count is

\\[ \boxed{ n\_{\ell,\rho} = \left\lceil\frac{N\_{\ell,\rho}}K\right\rceil. } \\]

For a valid byte coordinate \\(j\\),

\\[ k=\left\lfloor\frac jK\right\rfloor,\qquad r=j\bmod K. \\]

Therefore the complete logical coordinate is

\\[ \boxed{(\ell,\rho,k,r).} \\]

It identifies one source byte independently of the compression algorithm or physical disk location.

### 3.2 Example with the 32 KiB keep geometry

A 960 × 960 BF16 Q matrix contains

\\[ 960^2=921{,}600 \\]

weights, occupying

\\[ 1{,}843{,}200\text{ bytes}. \\]

With

\\[ K=32{,}768\text{ bytes}, \\]

the number of logical keeps is

\\[ \left\lceil\frac{1{,}843{,}200}{32{,}768}\right\rceil=57. \\]

The tensor can therefore be referenced by 57 block identifiers, each of which uses the same canonical coordinate rule.

The physical length of the last block is determined by the remaining logical source bytes.

### 3.3 Canonical identity versus representation variants

For example:

```
CanonicalBlockID:
    layer = 16
    role  = Q
    keep  = 12

Available representations:
    RAW_BF16
    BABEL_BF16
    BLOCK_ZLIB_REFERENCE
    Future Q8
    Future GPU_PACKED
```

All representations refer to the same mathematical source block.

A selected exact codec \\(c\\) satisfies

\\[ \boxed{D_c(E_c(W_b))=W_b} \\]

for the source block \\(W_b\\).

This is the central codec-correctness identity.

Status: universal exact for codecs satisfying the round-trip contract. RAW and Babel have established exact native reconstruction results on the recorded source datasets.

This distinction also accommodates future quantized representations with separately defined numerical error bounds.

The canonical identity remains stable as encoding and execution policies evolve.

# 4. Lighthouse: exact physical execution anchors

The Lighthouse is the anchor structure that defines a physical execution frame.

For an anchor length \\(A>0\\), every nonnegative byte coordinate \\(X\\) has the unique decomposition

\\[ \boxed{X=QA+R,\qquad 0\le R\<A.} \\]

Here:

- \\(Q\\) is the Lighthouse ordinal.
- \\(QA\\) is the frame origin.
- \\(R\\) is the local physical offset.

The mapping is exact for arbitrary nonnegative \\(X\\) and positive \\(A\\).

## 4.1 Binary Lighthouse frames

For a 64 KiB frame,

\\[ A=65{,}536. \\]

A coordinate \\(X\\) belongs to frame

\\[ Q=\lfloor X/65{,}536\rfloor \\]

with local offset

\\[ R=X\bmod65{,}536. \\]

A native implementation can use binary shifts and masks:

```
uint64_t frame = offset >> 16;
uint64_t local = offset & 0xffff;
```

This makes the Lighthouse suitable for memory-page groups, disk-aligned read regions, and direct block-coordinate reconstruction.

## 4.2 Factorial, primorial, and LCM anchors

The broader 5UP research provides additional anchor classes.

If \\(m\mid A\\), then

\\[ \boxed{(A+t)\bmod m=t\bmod m.} \\]

This is exact for every integer offset \\(t\\).

Examples:

\\[ A=n!, \\]

which aligns all integer moduli through \\(n\\);

\\[ A=P_n^\\#, \\]

which aligns the selected prime moduli through \\(P_n\\);

and

\\[ A=\operatorname{lcm}(1,\ldots,n), \\]

which aligns all moduli through \\(n\\), including appropriate prime-power divisibility.

For AI storage, these provide mathematically structured alternatives for nested addressing and phase alignment.

The October roadmap retains these as arithmetic and structural tools, with physical layouts chosen by measured execution benefit.

## 4.3 Nested Lighthouse frames

Suppose

\\[ A_0\mid A_1. \\]

Then a coordinate can be decomposed first at scale \\(A_1\\) and then at scale \\(A_0\\).

The residual relationship is

\\[ \boxed{ X\bmod A_0=(X\bmod A_1)\bmod A_0. } \\]

This holds universally under the divisibility condition.

The runtime can use this to organize:

```
Model frame
   → Layer frame
      → Tensor frame
         → Keep frame
            → Local field
```

Each level provides a bounded local coordinate.

### 4.4 First-use and last-use horizons

A refinement identified in the recent Step 16 design review is to associate storage blocks with execution lifetimes.

For a block \\(b\\), let its finite set of execution-use events be

\\[ U_b=\\{t_1,t_2,\ldots,t_s\\}. \\]

Then

\\[ \boxed{ t\_{\rm first}(b)=\min U_b, \qquad t\_{\rm last}(b)=\max U_b. } \\]

These are exact finite-set definitions.

The runtime can use them to determine when a block should be requested, when it becomes eligible for retention, and when its transient buffer can be reused.

For a block that participates in every autoregressive token, the execution-use schedule repeats across tokens. For a prompt-local activation, the useful lifetime may end much earlier.

This is particularly relevant to reducing the memory occupied by intermediate computation.

# 5. SignedQR and Shear: exact logical-to-physical translation

SignedQR and Shear are among the most important mathematical components of the proposed runtime because they permit coordinate transformations using integer arithmetic.

The October C4 kernel checkpoint supplies a particularly useful formal basis.

## 5.1 Signed quotient/remainder

For any integer \\(X\\) and positive integer \\(q\\), there exist unique integers \\(Q,\rho\\) satisfying

\\[ \boxed{ X=qQ+\rho,\qquad 0\le\rho\<q. } \\]

This includes positive and negative physical displacements, logical offsets, and phase corrections.

For example, with \\(q=4096\\),

\\[ X=-100 = (-1)(4096)+3996. \\]

Thus

\\[ Q=-1,\qquad \rho=3996. \\]

The signed quotient identifies the frame displacement and the residual identifies the canonical local phase.

Status: universal exact for all integers \\(X\\) and positive moduli \\(q\\).

## 5.2 Elementary Shear transport

Suppose

\\[ X=qQ+\rho \\]

and a logical operation shifts the represented coordinate by \\(\delta\\).

Define

\\[ c=\left\lfloor\frac{\rho+\delta}{q}\right\rfloor. \\]

Then the transformed coordinates are

\\[ \boxed{ Q'=Q+c,\qquad \rho'=(\rho+\delta)\bmod q. } \\]

This handles carry and borrow across frame boundaries.

Applications include updating a file cursor, traversing blocks, translating local coordinates, and moving from one execution frame to another.

## 5.3 The C4 Wave coordinate

The more general accepted Shear development uses a Wave representation of the form

\\[ \boxed{ X=j\Gamma W+a+tW. } \\]

Here:

- \\(W\\) is a positive structural modulus or wave width.
- \\(\Gamma\\) is a segment scaling parameter.
- \\(j\\) is the segment coordinate.
- \\(a\\) is the base position.
- \\(t\\) is the local wave coordinate.

A segment Shear moves the coordinates according to

\\[ \boxed{ (j,t)\longmapsto(j+h,t-h\Gamma). } \\]

Substitution proves exact preservation:

\\[ \begin{aligned} X'&=(j+h)\Gamma W+a+(t-h\Gamma)W\\\ &=j\Gamma W+h\Gamma W+a+tW-h\Gamma W\\\ &=X. \end{aligned} \\]

Therefore

\\[ \boxed{X'=X.} \\]

Status: universal exact algebraic identity for integer coordinates. The specified signed coordinate and Shear structures are represented in the accepted C4 Lean kernel.

This is especially useful for changing the description of a physical execution position while retaining its canonical identity.

For a disk runtime, one possible interpretation is moving a block reference between two Lighthouse segment descriptions.

## 5.4 Modular inverse reconstruction

The C4 research also supplies an exact inverse construction.

Let

\\[ B=j\Gamma W+a,\qquad X=B+tW. \\]

Assume

\\[ \gcd(W,q)=1. \\]

By Bézout's identity, integers \\(u,v\\) exist such that

\\[ \boxed{Wu+qv=1.} \\]

Given the desired residual \\(\rho=X\bmod q\\), the local wave coordinate satisfies

\\[ tW\equiv\rho-B\pmod q. \\]

Multiplying by \\(u\\),

\\[ t\equiv u(\rho-B)\pmod q. \\]

Thus the canonical inverse phase is

\\[ \boxed{ t_0=\bigl(u(\rho-B)\bigr)\bmod q. } \\]

The corresponding quotient is

\\[ \boxed{ Q_0=\frac{B+t_0W-\rho}{q}. } \\]

Every integer solution in the same residual fiber has the form

\\[ \boxed{ t=t_0+kq,\qquad Q=Q_0+kW. } \\]

Status: universal exact modular-inverse construction under the coprimality condition. This inverse-fiber structure is part of the accepted C4 research.

For the execution system, the practical benefit is a mathematically defined inverse from transformed residual coordinates back to their canonical execution coordinates.

The implementation can use these identities for alignment, segment conversion, and arithmetic address validation.

# 6. Rays: generate storage access sequences arithmetically

A Ray is a deterministic arithmetic progression.

\\[ \boxed{R_k=a+kd,\qquad k\ge0.} \\]

The origin \\(a\\), stride \\(d\\), and ordinal \\(k\\) completely identify its members.

For physical storage, a Ray may describe:

- consecutive fixed-size keeps;
- repeated layer-role positions;
- locations at a fixed byte stride;
- recurring execution phases;
- a sequence of page or block requests;
- regularly spaced compressed payload regions.

## 6.1 Fixed-stride physical Rays

Suppose a series of 1,000 blocks each occupies a fixed 4 KiB physical slot, starting at byte 1,048,576.

Then

\\[ \boxed{ A_k=1{,}048{,}576+4096k. } \\]

For \\(k=137\\),

\\[ A\_{137}=1{,}609{,}728. \\]

The physical locator is reconstructed directly.

A descriptor can be:

```
struct RayDescriptor {
    uint64_t base_offset;
    uint64_t physical_stride;
    uint64_t logical_start;
    uint64_t logical_stride;
    uint64_t count;
    uint32_t codec_id;
    uint32_t owner_mask_id;
};
```

A single descriptor can generate the entire regular address sequence.

## 6.2 Variable-length compressed blocks

Compressed blocks may have different physical lengths.

Let the encoded length of keep \\(i\\) be \\(L_i\\).

Its physical offset is

\\[ \boxed{ A_k=A_0+\sum\_{i=0}^{k-1}L_i. } \\]

This is an exact prefix-offset rule.

If lengths repeat with period \\(p\\),

\\[ L\_{i+p}=L_i, \\]

let

\\[ \Lambda=\sum\_{i=0}^{p-1}L_i \\]

and

\\[ P(r)=\sum\_{i=0}^{r-1}L_i. \\]

Then

\\[ \boxed{ A_k = A_0+ \left\lfloor\frac kp\right\rfloor\Lambda+ P(k\bmod p). } \\]

This is universal exact for periodic length sequences.

It replaces the complete prefix sum over \\(k\\) blocks with a division, multiplication, remainder, and a small prefix-table lookup.

This generalizes the HPC PrefixMask rank principle from Boolean counts to weighted physical lengths.

## 6.3 Sparse length corrections

Suppose most encoded lengths follow a base periodic pattern, with exceptional corrections \\(\delta_i\\).

Then

\\[ L_i=L_i^{\rm base}+\delta_i. \\]

The corresponding physical address is

\\[ \boxed{ A_k = A_k^{\rm base} + \sum\_{i\<k}\delta_i. } \\]

Only exceptional positions require explicit correction records.

A sorted exception index with prefix sums permits efficient address reconstruction.

This is a natural physical application of Flicker.

## 6.4 Nested Rays

The recent Step 16 design refinement proposes a hierarchy:

```
Model Lighthouse
    Layer Ray
        Tensor-role Ray
            Keep Ray
                Field-plane Ray
```

A block is reached by composing the exact mappings at each level.

A conceptual mapping is

\\[ (\ell,\rho,k,f) \longmapsto (\text{frame},\text{local Ray},\text{field}) \longmapsto \operatorname{physicalOffset}. \\]

For a regular region, each coordinate contributes a known arithmetic term. For variable encoded regions, the relevant prefix-offset descriptor supplies the exact displacement.

## 6.5 Bounds and unique physical ownership

For a block with physical start \\(A_b\\), encoded length \\(L_b\\), and file size \\(F\\), the exact safety condition is

\\[ \boxed{ 0\le A_b,\qquad A_b+L_b\le F. } \\]

For distinct blocks occupying exclusive physical regions, their intervals satisfy

\\[ [A_b,A_b+L_b) \cap [A_c,A_c+L_c) = \varnothing. \\]

Shared payloads can be represented by explicit alias descriptors when appropriate.

The logical-to-physical mapping identifies an encoded block descriptor. The inverse mapping identifies the canonical logical block and its representation variant for each valid descriptor.

This is the appropriate interpretation of the Step 16 inverse-mapping acceptance requirement.

Mathematical status: the Ray, prefix-offset, and interval formulas are universally exact under their declared domains. Nested physical Ray representation is part of the Step 16 design refinement.

# 7. PrefixMask: a compact execution scheduler

A transformer has a recurring execution structure.

For each layer:

```
Q | K | V | O | Gate | Up | Down
```

This seven-role structure is a natural periodic base schedule.

A PrefixMask encodes a repeating selection pattern and allows the runtime to calculate membership and packed-array positions.

## 7.1 Periodic mask theorem

Let \\(b(i)\in\\{0,1\\}\\) be periodic with period \\(w>0\\).

Define the period mass

\\[ \mu=\sum\_{i=0}^{w-1}b(i) \\]

and the exclusive prefix function

\\[ P(r)=\sum\_{i=0}^{r-1}b(i). \\]

Then the number of selected positions preceding \\(n\\) is

\\[ \boxed{ \operatorname{rank}(n) = \left\lfloor\frac nw\right\rfloor\mu + P(n\bmod w). } \\]

Status: universal exact for every periodic Boolean mask and nonnegative index. The HPC PrefixMask source contains corresponding rank and interval-count theorem families.

The practical runtime uses this function to convert a logical tensor index into a packed resident-cache slot.

## 7.2 Example: K/V resident mask

Use the role order

\\[ (Q,K,V,O,G,U,D) \\]

and assign

\\[ b=(0,1,1,0,0,0,0). \\]

The period is

\\[ w=7 \\]

with mass

\\[ \mu=2. \\]

Across 32 layers,

\\[ \boxed{32\cdot2=64} \\]

tensors are selected.

An interactive example of the exact indexing is below.

Exact PrefixMask owner lookup

Layer

Layer 16

Tensor roleK

Tensor ID

## 113

K/V ownership

Resident

Packed slot

## 32

For a selected K/V tensor, its packed cache slot is the number of selected entries preceding its tensor ID. The example uses a fixed seven-role repeating mask.

For layer 16:

\\[ \operatorname{TensorID}(16,K)=113 \\]

and

\\[ \operatorname{TensorID}(16,V)=114. \\]

Their packed slots are 32 and 33 respectively.

The computation requires the role mask and rank arithmetic.

## 7.3 Owner storage improvement

The naive representation can store a complete owner entry for each tensor.

The PrefixMask representation stores the repeating base policy and a compact representation of its changes.

For large block/keep inventories, this can reduce owner metadata considerably.

A complete block-level implementation must also map the owner slot to the actual resident allocation.

Status: periodic rank and selected-slot identities are exact. The model-specific runtime scheduler and packed owner buffers are planned for Step 19 and Step 20.

# 8. Flicker: sparse changes to recurring execution states

Flicker is the mechanism for representing changes from an established base state.

In the mathematical research, a Flicker captures changes in modular or ownership structure as a stage or coordinate evolves.

The AI execution design translates this into event-driven memory and I/O scheduling.

## 8.1 Base state plus sparse corrections

Let \\(B(n)\\) be a periodic base ownership mask.

Let \\(E\_+\\) denote exceptional positions added to the selection and \\(E\_-\\) denote exceptional positions removed from it.

Then the actual selected set is

\\[ \boxed{ S=(B\setminus E\_-)\cup E\_+. } \\]

For a Boolean toggle representation, one may equivalently use

\\[ S(n)=B(n)\oplus E(n). \\]

The exact convention is defined by the container's correction type.

## 8.2 Example: the Step 15 adaptive selection

The recorded 128 MiB owner budget selected 87 tensors.

The research analysis identified all 64 K/V tensors within that selection, together with 23 additional selected projections.

That can be represented as:

```
Base owner pattern:
    Q  K  V  O  Gate  Up  Down
    0  1  1  0   0     0    0

Base selected tensors:
    64

Sparse additions:
    23

Final selected tensors:
    87
```

This is a particularly direct application of periodic structure plus sparse exceptions.

It preserves the exact measured selection while simplifying its representation.

At other RAM budgets, the base mask can change and the exception inventory can be regenerated.

## 8.3 Event-driven Flicker

A further refinement represents ownership changes as events.

Let \\(S_t\\) be the execution-owner state before event \\(t\\).

Define the event update

\\[ \boxed{ S\_{t+1}=\operatorname{Apply}(S_t,\Delta_t). } \\]

The runtime can store or generate the next boundary event instead of materializing the full owner schedule at every token.

Examples include:

- a new K/V page becoming active;
- a Ray entering a new Lighthouse frame;
- a weight block being promoted to CPU residency;
- a block being moved to a GPU execution tier;
- a memory-budget policy changing at a safe execution boundary;
- an existing transient buffer becoming available for reuse.

## 8.4 Example: K/V page boundaries

Suppose an execution policy uses pages of 64 token positions.

The page number is

\\[ \boxed{p(t)=\left\lfloor\frac t{64}\right\rfloor.} \\]

The local token position is

\\[ \boxed{r(t)=t\bmod64.} \\]

New pages begin at token positions

\\[ 0,64,128,192,\ldots \\]

under zero-based indexing.

A Flicker event can be associated with each page-boundary crossing.

The page-index arithmetic is universally exact. The proposed event scheduling and page allocation policy are engineering applications.

This idea extends beyond AI to streaming databases, sparse simulations, incremental graph algorithms, and event-sourced state machines.

# 9. First Owner: precise memory and compute placement

The first-owner principle resolves competing placement requests into one canonical execution decision.

Suppose a block is nominated by several policies:

```
Block 137:
    K/V periodic policy
    measured hotness
    lookahead prefetch
    GPU affinity
```

The owner machinery combines these nominations according to a defined total priority order and the active memory budgets.

## 9.1 OwnerMerge algebra

For optional owner codes \\(a,b\\), define the zero-aware minimum:

\\[ a\sqcap b= \begin{cases} b,&a=\varnothing,\\\ a,&b=\varnothing,\\\ \min(a,b),&a,b\text{ are present}. \end{cases} \\]

Then

\\[ \boxed{a\sqcap b=b\sqcap a} \\]

and

\\[ \boxed{(a\sqcap b)\sqcap c=a\sqcap(b\sqcap c)} \\]

and

\\[ \boxed{a\sqcap a=a.} \\]

These are commutativity, associativity, and idempotence.

Status: universal exact algebraic identities. The corresponding owner-merge properties are developed in the HPC Lean source.

For the AI runtime, the code order is a policy-defined ordering over valid placement candidates.

This permits multiple policy systems to nominate the same block while producing one final owner.

## 9.2 Storage owner versus execution owner

A block can have two conceptually separate owners.

Storage owner: chooses the persistent payload representation.

Execution owner: chooses the memory or compute path used for the current operation.

For example:

```
Storage owner:
    BABEL_BF16

Execution owner:
    CPU_RESIDENT

Decoded execution form:
    RAW_BF16
```

The persistent source remains in the Babel representation while the execution-ready form is retained in CPU RAM.

Alternatively:

```
Storage owner:
    BABEL_BF16

Execution owner:
    STREAM

Working form:
    bounded field decoder + registers
```

This is the central relationship proven useful in Steps 10–15.

## 9.3 Nested owner eligibility

The proposed memory planner can create nested eligibility sets

\\[ G\subseteq C\subseteq W\subseteq A. \\]

Here:

- \\(A\\): every logical block;
- \\(W\\): warm-eligible blocks;
- \\(C\\): CPU-resident-eligible blocks;
- \\(G\\): GPU-resident-eligible blocks.

The disjoint owner populations are

\\[ \boxed{ \begin{aligned} GPU&=G,\\\ CPU&=C\setminus G,\\\ WARM&=W\setminus C,\\\ STREAM&=A\setminus W. \end{aligned} } \\]

These sets form a partition of \\(A\\).

Status: universal exact finite-set identity for nested eligibility sets.

The policy that creates the eligibility sets is optimized experimentally.

For a strictly accounted runtime, an execution event has one authoritative supplier. Any intentionally shared host/GPU copy is represented as an explicit additional allocation with its own physical byte count.

# 10. Exact memory allocation: the core of the low-RAM objective

This is the part of the architecture most directly connected to your stated goal.

The memory budget must be an explicit input to execution planning.

Rather than allowing total model weight size to determine required resident memory, the planner chooses how much memory is assigned to each active component.

## 10.1 The memory ledger

The October roadmap proposes

\\[ M\_{\rm cap} = M\_{\rm runtime} +M\_{\rm KV} +M\_{\rm activation} +M\_{\rm scratch} +M\_{\rm IO} +M\_{\rm CPUhot} +M\_{\rm GPUhot}. \\]

For physical capacity enforcement, a useful refinement is to maintain separate host and device ledgers:

\\[ \boxed{ \begin{aligned} M\_{\rm host}^{\rm allocated} &= M\_{\rm metadata} +M\_{\rm KV,host} +M\_{\rm activation,host}\\\ &\quad+M\_{\rm scratch,host} +M\_{\rm IO,host} +M\_{\rm hot,CPU} +M\_{\rm overhead}, \\\\[3pt] M\_{\rm host}^{\rm allocated} &\le R\_{\rm cap}. \end{aligned} } \\]

For GPU memory:

\\[ \boxed{ \begin{aligned} M\_{\rm GPU}^{\rm allocated} &= M\_{\rm hot,GPU} +M\_{\rm KV,GPU} +M\_{\rm activation,GPU}\\\ &\quad+M\_{\rm scratch,GPU} +M\_{\rm staging,GPU} +M\_{\rm reserved,GPU}, \\\\[3pt] M\_{\rm GPU}^{\rm allocated} &\le V\_{\rm cap}. \end{aligned} } \\]

These are exact resource-accounting definitions and capacity constraints once the allocation units and ownership conventions are fixed.

The physical allocator will account for alignment, headers, allocation granularity, and any shared backing.

The memory ledger becomes a serialized execution artifact: the same model and budget can be assigned a reproducible set of allocations.

## 10.2 Stream-only execution

The `STREAM` policy gives a block transient residency during its compute operation.

The intended path is

```
SSD / model.5iber
      ↓
Bounded I/O buffer
      ↓
Encoded-field reconstruction
      ↓
CPU registers / compact scratch
      ↓
GEMV or other computation
      ↓
Reusable buffer
```

The important relationship is

\\[ \boxed{ M\_{\rm persistent\ weight}=0. } \\]

The weight-related working memory can instead be bounded by

\\[ \boxed{ M\_{\rm transient\ weight}\le B\_{\rm stream} } \\]

for a declared buffer budget \\(B\_{\rm stream}\\).

Activations, K/V state, runtime metadata, and other live execution state have their own explicit allocations.

### Example: an 8 GiB model

Consider a hypothetical model with an 8 GiB on-disk weight representation.

Choose:

\\[ B\_{\rm stream}=64\text{ MiB}. \\]

If the execution schedule reads the complete model in 64 MiB units, the number of units is

\\[ \frac{8\text{ GiB}}{64\text{ MiB}}=128. \\]

The complete weight file can be traversed as 128 successive bounded regions.

A runtime may use one, two, or three allocated buffers depending on its overlap policy. Their total memory is charged to the I/O budget.

The model file remains 8 GiB, while active weight buffering is determined by the selected allocation policy.

This is the intended memory-versus-time exchange.

The bandwidth cost of a complete pass remains part of the execution time, making efficient native I/O crucial.

## 10.3 Live intervals and buffer reuse

The first-use/last-use horizon refinement permits a more exact allocation scheme.

For each temporary block \\(b\\), define

\\[ I_b=[t\_{\rm first}(b),t\_{\rm release}(b)). \\]

At event \\(t\\), define the live set

\\[ L(t)=\\{b:t\in I_b\\}. \\]

If every live block has allocated size \\(m_b\\), then

\\[ \boxed{ M\_{\rm live}(t)=\sum\_{b\in L(t)}m_b. } \\]

The peak transient allocation requirement for a given schedule is related to

\\[ \boxed{ M\_{\rm peak} = \max_t M\_{\rm live}(t) } \\]

before accounting for allocator alignment and shared-buffer reuse.

Status: universal exact for the defined finite execution schedule and live allocations.

The allocator can arrange for blocks with nonoverlapping live intervals to reuse the same memory arena.

This is closely related to register allocation, interval scheduling, and memory planning in static computation graphs.

## 10.4 Fixed memory arenas

A proposed native runtime would allocate its working arenas before inference:

```
Arena 0: Runtime metadata
Arena 1: K/V cache
Arena 2: Activations
Arena 3: GEMV scratch
Arena 4: I/O ring
Arena 5: Persistent CPU-hot blocks
Arena 6: GPU staging and hot blocks
```

Each allocation has a declared base, length, alignment, and owner.

For two exclusive allocations \\(i,j\\), the intervals satisfy

\\[ [A_i,A_i+L_i) \cap [A_j,A_j+L_j) = \varnothing. \\]

Every allocated interval must also fit inside its arena:

\\[ \boxed{ 0\le A_i,\qquad A_i+L_i\le M\_{\rm arena}. } \\]

These are exact arithmetic properties suitable for Lean verification.

The proposed implementation uses preallocated buffers and deterministic slot reuse to keep the inference hot path predictable.

# 11. K/V memory is a separate scaling problem

The weight-storage architecture and the K/V architecture have different lifetimes.

Transformer weights are reused across generated tokens.

K/V state grows with the number of retained token positions.

For the Step 14/15 SmolLM2 model:

\\[ L=32,\quad H\_{\rm KV}=5,\quad d=64. \\]

With a dense float32 K/V cache, the memory requirement is

\\[ M\_{\rm KV}(T) = 2LH\_{\rm KV}dT\cdot4. \\]

Therefore

\\[ \boxed{M\_{\rm KV}(T)=81{,}920T\text{ bytes}.} \\]

Status: universal exact for this model geometry, number of retained token positions, and dense float32 layout.

SmolLM2-360M K/V memory by retained context

32 layers, five K/V heads, dimension 64, float32 cache.

0 MiB200 MiB400 MiB600 MiB800 MiB1285121024204840968192

This shows why moving the weight matrices to disk is only one part of the total memory problem.

A future 5iBER executor may also apply Lighthouse pages and owner policies to K/V storage.

Possible policies include fixed-size paged K/V, BF16 K/V where the model's numerical validation permits it, compressed older segments, CPU/GPU tiering, and disk-backed selected history regions.

The same canonical identity principle can describe a K/V element:

\\[ \boxed{ (\ell,\text{K or V},h,t,j) } \\]

where \\(h\\) is the head, \\(t\\) the retained position, and \\(j\\) the head-local coordinate.

The exact arithmetic and lifetime rules extend naturally to this additional state.

Implementation status: persistent K/V operation is present in Steps 13–15; hierarchical K/V storage and movement policies belong to the future execution architecture.

# 12. Native I/O: turn disk access into a scheduled operation

This is Step 17's central objective.

Step 16 provides a deterministic physical layout. Step 17 uses that layout to schedule physical reads and computations.

## 12.1 Deterministic execution trace

Let the required compute blocks be

\\[ b_0,b_1,\ldots,b\_{n-1}. \\]

Let \\(P(b_i)\\) be the exact physical locator produced by the Lighthouse/Ray/Shear mapping.

The runtime generates a read schedule:

\\[ \boxed{ \operatorname{ReadRequest}\_i = (P(b_i),L(b_i),\operatorname{bufferSlot}\_i). } \\]

This identifies the physical offset, encoded length, and assigned destination buffer.

A scheduled read can be issued as soon as its destination slot and dependencies are available.

## 12.2 Overlap I/O with compute

The October roadmap specifies several candidate mechanisms:

| I/O method          | Experimental purpose                              |
| ------------------- | ------------------------------------------------- |
| `mmap`              | File-backed mapped access                         |
| `pread`             | Explicit offset-based synchronous reads           |
| `io_uring`          | Asynchronous read submission/completion           |
| Double buffer       | Read one region while computing another           |
| Triple buffer       | Additional read/compute scheduling flexibility    |
| Lookahead           | Request a future Ray before immediate use         |
| Optional `O_DIRECT` | Compare direct-I/O behavior under alignment rules |

The main objective is to measure how much I/O time remains exposed to the critical execution path.

## 12.3 Ideal overlap mathematics

Suppose one execution pass requires:

\\[ T\_{\rm IO} \\]

seconds of data transfer and

\\[ T\_{\rm compute} \\]

seconds of computation.

Under ideal overlap and independent resources,

\\[ \boxed{ T\_{\rm ideal} \ge \max(T\_{\rm IO},T\_{\rm compute}). } \\]

A serial execution takes approximately

\\[ T\_{\rm serial} = T\_{\rm IO}+T\_{\rm compute} \\]

plus fixed orchestration costs.

The potential overlap saving is bounded by

\\[ \boxed{ T\_{\rm overlap}\le \min(T\_{\rm IO},T\_{\rm compute}). } \\]

The corresponding ideal exposed I/O portion can be estimated as

\\[ \boxed{ T\_{\rm IO,unhidden} = \max(0,T\_{\rm IO}-T\_{\rm compute}) } \\]

when the complete phases permit such overlap.

These are standard scheduling bounds. Real execution additionally follows dependency order and measures actual stalls.

### Example

Suppose an illustrative model pass takes 8 seconds of disk transfer and 11 seconds of compute.

Serial time:

\\[ 8+11=19\text{ seconds}. \\]

Ideal overlapped lower bound:

\\[ \max(8,11)=11\text{ seconds}. \\]

The 8-second overlap opportunity motivates an executor that prepares the next Ray while computing the current one.

The actual performance will depend on transfer granularity, decoding cost, CPU contention, and scheduling dependencies.

## 12.4 I/O ring design

Suppose a buffer ring has \\(N\\) slots and each slot is \\(K\\) bytes.

The reserved I/O buffer memory is

\\[ \boxed{ M\_{\rm IO}=NK. } \\]

For three 64 KiB buffers,

\\[ M\_{\rm IO}=192\text{ KiB}. \\]

Each slot progresses through defined states:

```
FREE
  ↓
READ_REQUESTED
  ↓
READY
  ↓
COMPUTING
  ↓
FREE
```

The scheduler uses the exact Ray sequence and event state to determine the next request.

A buffer is reused after its previous consumer has completed.

The ownership and lifetime rules are suitable for finite-state verification.

## 12.5 The most important I/O metrics

The research roadmap calls for distinct measurements of requested, useful, and physical bytes.

Define:

\\[ B\_{\rm requested} \\]

as the bytes requested by the runtime;

\\[ B\_{\rm physical} \\]

as bytes actually transferred from storage;

and

\\[ B\_{\rm useful} \\]

as the bytes contributing to the selected computation, under a documented byte convention.

Useful metrics include:

\\[ \boxed{ \operatorname{ReadAmplification} = \frac{B\_{\rm physical}}{B\_{\rm useful,encoded}} } \\]

and

\\[ \boxed{ \operatorname{IObandwidth} = \frac{B\_{\rm physical}}{T\_{\rm IO}}. } \\]

The measurements also record queue depth, page faults, buffer occupancy, useful decoded bytes, and unhidden I/O time.

The separation matters because Linux page caching can allow repeated logical reads while requiring fewer physical disk transfers.

The future executor should measure both physical storage activity and process-level memory allocation.

Status: the arithmetic and scheduling relationships are exact under their definitions. The I/O backend comparison and bounded disk-execution results are Step 17 research targets.

# 13. Computing directly from disk-supplied representations

Step 21 extends the already tested direct-Babel kernels to the disk-first execution system.

The mathematical operation remains the same.

For a weight matrix \\(W\\) and activation vector \\(x\\),

\\[ \boxed{y=Wx.} \\]

The matrix is divided into source blocks \\(W_b\\).

Each block can be supplied from a selected physical encoding, consumed, and released.

## 13.1 Exact GEMV decomposition

For row \\(i\\),

\\[ \boxed{ y_i=\sum_b\sum\_{j\in J\_{i,b}}W\_{ij}x_j, } \\]

where the \\(J\_{i,b}\\) are disjoint subsets that partition the complete row-index set.

This is an exact mathematical identity for every finite matrix and compatible partition.

To maintain the same floating-point output as a reference implementation, the native executor preserves the reference's accumulation order and numerical conversion rules.

Step 10 already measured direct encoded-domain GEMV on three full projection matrices, with exact internal numerical agreement and approximately 1.39× speedup versus block-zlib execution.

## 13.2 Native compute API

The proposed block-oriented interface is:

```
compute_block(payload, activation, accumulator);
```

The codec dispatch can select:

```
RAW_BF16_DIRECT
BABEL_BF16_DIRECT
BABEL_BF16_STAGED
BLOCK_ZLIB_STAGED
```

Future representations can add Q8, Q6, Q4, sparse formats, or GPU-packed formats.

The canonical logical computation remains associated with the same block identity.

## 13.3 Representation-aware computation

Suppose a BF16 source word is encoded by its fields:

\\[ (S,E,F). \\]

The direct implementation can reconstruct its numerical value into a register and immediately multiply it by the relevant activation.

A staged implementation first constructs a buffer of complete BF16 words.

The difference is the lifetime and volume of intermediate data.

This leads to a central execution rule:

\\[ \boxed{ \text{Decode only the portion required by the current operator.} } \\]

The rule applies to numerical comparisons, exponent histograms, norms, dot products, GEMV, and other operators whose required fields are known.

The exact operator result depends on the declared numerical semantics.

## 13.4 Regeneration

For an integer-coded predictor residual,

\\[ D=X-\widehat X, \\]

the exact reconstruction is

\\[ \boxed{X=\widehat X+D.} \\]

The same applies to modular word arithmetic when subtraction/addition are performed in the selected word ring.

This provides a second native computation path:

```
Lighthouse anchor
      +
bounded residual
      ↓
reconstructed source value
      ↓
direct arithmetic
```

The storage system can choose among field coding, residual coding, and future Wave-native representations on a block-by-block basis.

The source identity and execution coordinate remain stable.

# 14. Owner optimization: choosing the best use of limited RAM

The Step 15 results established that resident projection memory has measurable value.

The disk-first architecture extends this idea from tensor-level selection to individual blocks and keeps.

## 14.1 Exact finite optimization problem

Let \\(\mathcal B\\) be the set of canonical weight blocks.

For each block \\(b\\), define:

\\[ m_b=\text{resident memory cost} \\]

and

\\[ \Delta T_b = T\_{\rm streamed}(b)-T\_{\rm resident}(b). \\]

For a selection variable \\(x_b\in\\{0,1\\}\\), a basic planning objective is

\\[ \boxed{ \max\sum\_{b\in\mathcal B}\Delta T_bx_b } \\]

subject to

\\[ \boxed{ \sum\_{b\in\mathcal B}m_bx_b\le R\_{\rm hot}. } \\]

This is a finite knapsack-type optimization.

The objective uses the individual measured benefits as an additive planning estimate.

The actual combined runtime can then be measured using

\\[ \boxed{ G(S)=T(\varnothing)-T(S), } \\]

where \\(S\\) is the complete selected block set.

This captures interactions among resident blocks, decoding, cache behavior, and I/O overlap.

## 14.2 Reuse-adjusted residency benefit

For a block reused over \\(N\\) token computations, define:

\\[ T_s=\text{streamed cost per use}, \\]

\\[ T_r=\text{resident cost per use}, \\]

\\[ T_p=\text{one-time promotion cost}. \\]

The estimated net time saving from persistent residency is

\\[ \boxed{ G_b(N)=N(T_s-T_r)-T_p. } \\]

Under this cost model, residency becomes advantageous when

\\[ \boxed{ N(T_s-T_r)>T_p. } \\]

This identifies a reuse break-even point.

A block that is frequently reused may be worth retaining even if promotion is moderately expensive.

A block used once may be better served by a streamed execution path.

This principle applies to CPU and GPU residency.

## 14.3 K/V base ownership

The model geometry gives a useful exact memory calculation.

One K projection contains

\\[ 320\cdot960=307{,}200 \\]

BF16 weights.

At two bytes per value, one K tensor requires

\\[ 614{,}400\text{ bytes}. \\]

The same holds for V.

Across 32 layers, retaining all K and V projection weights requires

\\[ 32\cdot2\cdot614{,}400 = 39{,}321{,}600\text{ bytes}. \\]

Therefore,

\\[ \boxed{M\_{K/V}=37.5\text{ MiB}.} \\]

One Down projection occupies

\\[ 960\cdot2560\cdot2 = 4{,}915{,}200\text{ bytes}. \\]

Across 32 layers,

\\[ M_D=150\text{ MiB}. \\]

Thus:

\\[ \boxed{ M\_{K/V/D}=37.5+150=187.5\text{ MiB}. } \\]

These are exact memory-size identities for the source BF16 projection geometry.

They give two particularly useful owner-policy controls:

| Ownership policy          | Persistent raw projection memory |
| ------------------------- | -------------------------------- |
| All stream                | 0 MiB                            |
| All K/V resident          | 37.5 MiB                         |
| All K/V/Down resident     | 187.5 MiB                        |
| Full projection residency | 600 MiB                          |

The Step 15 measurements also provide adaptive owner sets for intermediate budgets.

The next native experiments can directly compare these mathematically structured ownership policies against the measured adaptive selections.

## 14.4 Keep-level ownership

Step 20 moves the decision from entire tensors to smaller keeps.

For a tensor with keeps

\\[ b_0,b_1,\ldots,b_n, \\]

the policy might be:

```
Keep 0   CPU_RESIDENT
Keep 1   STREAM
Keep 2   BABEL_DIRECT
Keep 3   GPU_RESIDENT
Keep 4   STREAM
...
```

The planned granularity sweep is 16, 32, 64, and 128 KiB.

This permits a model to retain just the portions whose measured residency benefit justifies their memory cost.

The source tensor remains reconstructable from its complete ordered set of keeps.

Status: the finite selection mathematics is exact; whole-tensor residency has native measurements; keep-level residency is a planned Step 20 implementation.

# 15. CPU/GPU unified ownership

Step 24 extends the same ownership system to heterogeneous computing.

The runtime can choose among CPU streaming, CPU residency, and GPU residency.

For a particular block, define the estimated CPU execution cost

\\[ T_C \\]

and GPU path cost

\\[ \boxed{ T_G= T\_{\rm read} +T\_{\rm decode} +T\_{\rm transfer} +T\_{\rm GPUcompute}. } \\]

The owner planner evaluates the complete path, including transfer and preparation.

## 15.1 GPU promotion break-even

Suppose moving a block into VRAM costs \\(T_p\\).

Let its resident GPU execution cost per use be \\(T_g\\), and the alternative CPU execution cost per use be \\(T_c\\).

For \\(N\\) uses:

\\[ T\_{\rm GPUtotal}=T_p+NT_g, \\]

\\[ T\_{\rm CPUtotal}=NT_c. \\]

GPU promotion is advantageous under this model when

\\[ \boxed{ T_p\<N(T_c-T_g). } \\]

This is an exact algebraic comparison of the defined costs.

The hardware measurements supply the actual values.

## 15.2 Legacy GPU considerations

The tested Radeon RX 470 has 4 GiB VRAM and serves as the system's display device.

The original Vulkan benchmark established that model-layer offloading could be accelerated substantially while maintaining display-memory headroom.

For a disk-first implementation, the GPU policy should explicitly reserve display and driver memory, then select execution blocks within the remaining VRAM budget.

The original device report also identified its available native arithmetic features. A GPU execution representation can therefore be chosen according to the supported format and desired numerical precision.

GPU ownership may eventually become a per-block choice rather than an entire-layer choice.

That is especially valuable when model size greatly exceeds VRAM.

# 16. Canonical `.5iber` physical file format

The next major deliverable is the Step 16 Wave-Native disk format.

The October roadmap specifies a single file whose layout and metadata directly support execution.

The more recent design refinement adds canonical block identity, nested Rays, first-use/release horizons, and explicit representation variants.

## 16.1 Proposed physical structure

```
model.5iber
│
├── SuperHeader
│   ├── Format version
│   ├── Model identity
│   ├── Geometry descriptor
│   ├── Offset widths
│   └── Integrity metadata
│
├── CanonicalBlockSpace
│   ├── Layer/role/keep coordinates
│   ├── Logical tensor dimensions
│   ├── BlockID map
│   └── Inverse map
│
├── LighthouseTable
│   ├── Physical frame bases
│   ├── Frame lengths
│   ├── Alignment
│   └── Execution horizons
│
├── RayTable
│   ├── Base offsets
│   ├── Strides and counts
│   ├── Nested Ray descriptors
│   └── Variable-length prefix offsets
│
├── PrefixMaskTable
│   ├── Repeating owner masks
│   ├── Read/availability masks
│   └── Rank indexes
│
├── FlickerEventTable
│   ├── Sparse exceptions
│   ├── Boundary events
│   └── Owner transitions
│
├── RepresentationTable
│   ├── RAW_BF16
│   ├── BABEL_BF16
│   ├── BLOCK_ZLIB_REFERENCE
│   └── Future codec descriptors
│
├── OwnerPlan
│   ├── Base owner schedule
│   ├── Packed cache slots
│   ├── CPU/GPU priorities
│   └── Memory policy identifier
│
├── IntegrityTable
│   ├── Source hashes
│   ├── Block hashes
│   └── Reconstruction checks
│
└── Payloads
    ├── Transformer projections
    ├── Layer-normalization weights
    ├── Token embeddings
    ├── Final norm
    └── LM head / shared-weight descriptor
```

The initial Step 16 implementation scope centers on the exact projection tensors, with the complete-model components integrated through the later execution stages.

For tied model weights, an explicit shared-weight descriptor can preserve the single canonical source identity.

## 16.2 Core native API

The baseline roadmap specifies:

```
lookup_block();
next_ray_block();
owner_of();
read_block();
compute_block();
```

The refined design can extend these with:

```
logical_to_physical();
physical_to_logical();

ray_offset();
ray_count();
ray_next();

first_use();
last_use();
next_use();

owner_eligibility();
owner_rank();

next_flicker_event();

variant_of();
read_span();
```

Each operation has a mathematical contract.

For instance, if `logical_to_physical` returns a valid encoded block descriptor, `physical_to_logical` can recover the canonical block identity and representation variant.

For an exact codec, `read_span` returns the corresponding source slice.

For an owner policy, `owner_rank` returns the packed memory-slot ordinal associated with a selected block.

## 16.3 Step 16 acceptance identities

The important mathematical acceptance conditions are:

| Identity or invariant | Required property                                         |
| --------------------- | --------------------------------------------------------- |
| Canonical identity    | Every logical block has one unique BlockID                |
| Exact round trip      | Reconstructed source bytes equal original source bytes    |
| Coordinate inverse    | Valid logical/physical descriptors round-trip exactly     |
| Ray addressing        | Generated offsets equal explicit reference offsets        |
| Physical bounds       | Every payload lies within the file                        |
| Exclusive layout      | Independently stored payload intervals are disjoint       |
| PrefixMask rank       | Selected slot equals reference prefix count               |
| Owner uniqueness      | One authoritative execution supplier per block event      |
| OwnerMerge            | Deterministic and idempotent arbitration                  |
| Flicker replay        | Event reconstruction equals explicit reference schedule   |
| Memory budget         | Every allocation satisfies its assigned capacity          |
| Tensor computation    | Selected execution result matches its numerical reference |

These properties are suitable for finite exhaustive tests, randomized tests, and targeted Lean formalization.

The universal arithmetic portions also admit proofs over arbitrary valid file-coordinate and domain sizes.

# 17. The Lean formal verification path

The 5UP/FiberSpace kernel provides a way to express storage/runtime correctness as precise mathematics.

The important distinction is between the abstract theorem and the concrete machine implementation that refines it.

## 17.1 SignedQR and Shear

Core theorem:

\\[ \boxed{ \operatorname{decodeQR} (\operatorname{encodeQR}(X,q))=X. } \\]

Scope: every integer \\(X\\) and positive modulus \\(q\\).

Associated properties include uniqueness, signed normalization, Shear preservation, and inverse modular reconstruction.

The accepted C4 checkpoint provides relevant formal work in this area.

## 17.2 Ray indexing and bounded traversal

For a finite Ray descriptor, prove:

\\[ \operatorname{ray}(k)=a+kd. \\]

For every valid index,

\\[ 0\le k\<n, \\]

the generated physical interval is within its parent frame.

A further theorem can equate a generated sequence with the explicit reference list.

## 17.3 Exact PrefixMask rank

For periodic mask \\(b\\),

\\[ \operatorname{rank}(n) = \left\lfloor\frac nw\right\rfloor\mu + P(n\bmod w). \\]

Scope: arbitrary positive period and finite nonnegative query index.

The HPC PrefixMask work already contains exact mathematical rank/query interfaces.

## 17.4 Unique owner and idempotent merge

Let \\(C_b\\) be the set of candidates for block \\(b\\).

For a nonempty candidate set equipped with a total ordering,

\\[ \boxed{ \operatorname{owner}(b)=\min C_b. } \\]

The merge operation is associative, commutative, and idempotent.

These properties allow deterministic results when owner candidates arrive through different worker schedules or overlapping policies.

## 17.5 Segmented execution

Suppose a logical domain is partitioned:

\\[ D=D_1\sqcup\cdots\sqcup D_n. \\]

For compatible mathematical reductions,

\\[ \boxed{ F(D)=F(D_1)\oplus\cdots\oplus F(D_n). } \\]

The HPC segment-fold research develops exact whole-domain versus segmented-domain equality for its defined summary and owner operations.

In AI execution, the corresponding formal application is to show that streamed matrix blocks reconstruct the same ordered mathematical computation as the canonical tensor.

The floating-point implementation follows a specified accumulation and rounding contract.

## 17.6 Exact codec reconstruction

For codec \\(c\\),

\\[ \boxed{D_c(E_c(x))=x.} \\]

For selected reads,

\\[ \boxed{ \operatorname{readSlice}(E_c(x),a,n) = x[a:a+n]. } \\]

Scope: every valid source, codec configuration, and slice satisfying the codec contract.

The proof architecture can connect an abstract specification to native C implementation through testable refinement interfaces.

## 17.7 Allocator safety

An exact arena allocator can prove that every active allocation is within bounds and that simultaneously exclusive allocations occupy distinct intervals.

For a fixed execution schedule,

\\[ \boxed{ \max_t M\_{\rm live}(t)\le M\_{\rm cap}. } \\]

This becomes a formal memory-capacity certificate.

Status: arithmetic identities and established HPC theorem families form the foundation; the AI-specific `.5iber` parser, allocation and native-execution refinement proofs are planned applications.

# 18. Model scaling and capability analysis

The roadmap's larger-model program asks how performance changes as model size and machine resources vary.

A useful performance function is

\\[ \boxed{ T=T(S,R,V,D,C), } \\]

where:

- \\(S\\): model size and physical representation;
- \\(R\\): available host RAM;
- \\(V\\): available VRAM;
- \\(D\\): storage performance;
- \\(C\\): compute characteristics and execution policy.

The principal experimental outputs are prefill latency, decode latency, and peak memory use.

## 18.1 A storage bandwidth lower bound

If each token requires physically reading \\(B\_{\rm disk}\\) bytes and sustained bandwidth is \\(D\_{\rm bandwidth}\\), then

\\[ \boxed{ T\_{\rm read}\ge \frac{B\_{\rm disk}}{D\_{\rm bandwidth}}. } \\]

For illustration, the full Step 14 Babel projection payload is approximately 423 MiB.

At a hypothetical sustained transfer rate of 500 MiB/s, a complete cold read of this payload has an ideal transfer-time floor of approximately

\\[ \frac{423}{500}=0.846\text{ seconds}. \\]

The actual Step 15 compressed execution time was approximately 4.545 seconds for the recorded one-token case.

This comparison shows why the next research should measure the physical disk-transfer stage and the decode/compute stage separately: both are available for scheduling improvements.

The Step 15 record reports logical compressed bytes processed per token; Step 17 will add the corresponding physical disk-read measurements.

## 18.2 Larger models

The proposed scale ladder is:

| Model class   | Research objective                     |
| ------------- | -------------------------------------- |
| SmolLM2-360M  | Exact reference and regression control |
| \~1.5B        | First substantial scaling test         |
| \~3B          | Constrained-memory execution           |
| \~7B          | Larger disk-backed model test          |
| Larger models | Capacity frontier exploration          |

For each model, the experiments can sweep explicit RAM and VRAM allocations.

The result is a capability surface showing which combinations of model size, storage bandwidth, memory, and compute produce a practical execution rate.

## 18.3 Optional quantization

Step 26 introduces Q8, Q6, Q4, mixed precision, and structured sparsity as optional representation layers.

A conventional affine scalar quantizer has the form

\\[ \widehat w=s(q-z), \\]

where \\(s>0\\) is the scale and \\(z\\) is the integer zero point.

Under nearest-grid rounding within the supported representable range,

\\[ \boxed{ |w-\widehat w|\le\frac s2. } \\]

This is an exact real-arithmetic error bound under the stated quantization rule.

For block quantization, the parameters can be defined at the block or group level.

The execution geometry remains:

\\[ \text{canonical block} \rightarrow \text{physical representation} \rightarrow \text{owner} \rightarrow \text{compute}. \\]

The quantization study then measures output quality, numerical error, storage size, decode cost, and complete inference speed.

# 19. Other HPC applications

The disk-first design provides reusable machinery beyond language models.

| Application               | Relevant 5iBER components                    | Potential use                                       |
| ------------------------- | -------------------------------------------- | --------------------------------------------------- |
| Large scientific matrices | Rays, block GEMV, bounded buffers            | Matrix operations with constrained RAM              |
| Graph analytics           | PrefixMask, sparse exceptions, OwnerMerge    | Compact edge/vertex state and scheduled traversal   |
| Scientific simulation     | Exact residuals, Lighthouse snapshots        | Incremental state reconstruction                    |
| Sparse linear algebra     | Block ownership, direct encoded compute      | Selective matrix-block processing                   |
| Database engines          | Prefix rank, selective reads, I/O scheduling | Large compressed indexes and queries                |
| Time-series systems       | Delta transforms, Flicker events             | Incremental storage and reconstruction              |
| Edge inference            | Fixed arenas, CPU/GPU owners                 | Predictable memory allocation                       |
| Embedded systems          | Generated addresses, compact metadata        | Low-memory computation                              |
| Distributed computing     | Canonical identity, segment fold             | Deterministic partitioned execution                 |
| Model serving             | Reuse-aware owner selection                  | Sharing limited hot-memory capacity among workloads |

The same structure can also support verifiable, reproducible numerical pipelines, since the index and ownership operations have clear integer semantics.

# 20. Exactness and research-status register

The architecture combines several kinds of mathematical and engineering results.

| Result                               | Mathematical scope                       | Current status                             |
| ------------------------------------ | ---------------------------------------- | ------------------------------------------ |
| Signed quotient/remainder            | All integers and positive moduli         | Universal exact                            |
| Lighthouse frame decomposition       | All valid integer coordinates            | Universal exact                            |
| Factorial/primorial reset            | Every divisor of the anchor              | Universal exact                            |
| Basic Ray generation                 | Every valid arithmetic progression       | Universal exact                            |
| Periodic variable-length offset      | Every periodic length sequence           | Universal exact                            |
| Sparse prefix corrections            | Every finite correction inventory        | Universal exact                            |
| C4 Shear preservation                | Integer Wave coordinates                 | Exact arithmetic; accepted Lean checkpoint |
| C4 modular inverse fiber             | Coprime modulus/stride parameters        | Exact arithmetic; accepted Lean checkpoint |
| Periodic PrefixMask rank             | Every finite query and positive period   | Universal exact; HPC kernel development    |
| OwnerMerge algebra                   | Ordered optional-owner representation    | Universal exact; HPC kernel development    |
| Nested eligibility partition         | Every valid nested family of sets        | Universal exact                            |
| Live-interval accounting             | Every finite execution schedule          | Universal exact                            |
| GEMV block decomposition             | Every finite compatible matrix partition | Universal mathematical identity            |
| Exact BF16 reconstruction            | Every 16-bit BF16 pattern                | Universal exact; native tests              |
| Direct Babel GEMV                    | Tested projection tensors                | Native exact internal agreement            |
| Complete 32-layer traversal          | Tested SmolLM2 configurations            | Native exact internal agreement            |
| RAM/runtime owner frontier           | Recorded Step 15 configurations          | Native measured                            |
| Wave-native `.5iber` format          | Proposed Step 16 specification           | Implementation target                      |
| Fixed bounded I/O executor           | Step 17 design                           | Implementation target                      |
| Memory planner and Flicker scheduler | Steps 18–20                              | Implementation targets                     |
| Full disk-backed text generation     | Steps 21–23                              | Integration target                         |
| GPU tiering and larger models        | Steps 24–25                              | Benchmark program                          |
| Optional precision and sparsity      | Step 26                                  | Research program                           |

The exact arithmetic identities hold over their specified integer and finite-set domains, including arbitrary magnitudes where the hypotheses hold.

The native measurements apply to the recorded model, source tensors, hardware, execution policies, and workloads.

The planned stages connect those two levels through executable file formats, APIs, allocator contracts, and performance tests.

# 21. The resulting execution philosophy

The architecture is organized around three complementary kinds of ownership.

Mathematical ownership identifies the canonical tensor and its coordinates.

Storage ownership identifies the representation used to preserve the model on persistent storage.

Execution ownership identifies the memory and computing resource used to perform the requested operation.

They are linked by exact coordinate maps and explicit policies.

The result is the following pipeline:

\\[ \boxed{ \begin{aligned} \text{Canonical model}&\\\ \downarrow&\\\ \text{Lighthouse physical frame}&\\\ \downarrow&\\\ \text{SignedQR/Shear map}&\\\ \downarrow&\\\ \text{Ray execution schedule}&\\\ \downarrow&\\\ \text{PrefixMask/Flicker state}&\\\ \downarrow&\\\ \text{Unique owner}&\\\ \downarrow&\\\ \text{Bounded allocation}&\\\ \downarrow&\\\ \text{Direct numerical computation}& \end{aligned} } \\]

The mathematical components are reusable over arbitrary valid coordinate domains. The native implementation combines them into an execution system with explicit memory and I/O budgets.

## 22. Principal research conclusion

The biggest advancement represented by the disk-first approach is the separation of model capacity from persistent weight-memory capacity.

The project has already measured that compressed model projections can be executed through bounded reconstruction and direct computing kernels. It has also measured a substantial runtime tradeoff as persistent weight RAM changes.

The next developments make the physical I/O and memory allocation fully native to 5UP/FiberSpace.

The long-term target can be summarized as:

\\[ \boxed{ \begin{gathered} \textbf{Exact mathematical coordinates}\\\ +\\\ \textbf{Generated physical storage access}\\\ +\\\ \textbf{Deterministic memory ownership}\\\ +\\\ \textbf{Bounded native computation}\\\\[3pt] \Downarrow\\\\[3pt] \textbf{Larger executable models on smaller systems} \end{gathered} } \\]

The most important immediate work remains Step 16: the canonical Wave-Native `.5iber` model, followed by Step 17: the bounded, measured SSD-to-compute executor and Step 18: the exact memory-budget planner.

Together, those three stages turn the arithmetic and compression discoveries of Steps 1–15 into the foundational disk-first execution subsystem envisioned in the roadmap.

### Primary research references

The central architecture is documented in the [5iBER AI Execution & Storage Roadmap v3](https://drive.google.com/file/d/1bgiTcaJE5UiuUonJogX-DAgBwUulTTfQ/view?utm_source=chatgpt.com), with the [accepted HPC C4 checkpoint](https://drive.google.com/file/d/1AT-lTJ6qQ5kaPwthlmYL_hGbhaLc3giC/view?utm_source=chatgpt.com) supplying the signed arithmetic and Shear lineage. The native measurement foundation comes from the Step 12 streamed-runtime, Step 14 full-traversal, and Step 15 owner-frontier records reviewed above.
