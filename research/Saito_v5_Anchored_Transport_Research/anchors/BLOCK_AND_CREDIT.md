# What stabilizes the Exact Species triple credit?

## The quantity whose limit is being taken

Use β=9/8 for the receipts and any fixed 9/8≤β<8/7 in the paper derivations. In the shell m in (n²,U], U=n²+2n, write m=jq with 6|j, q>n^β, q=abc, a<b<c prime, j a⁴>U. Let D(n) be the sum of log q over these distinct placed triprimes and C(n;t) the subsum with j a⁴≤tU. The cap studied in v4 is exactly

    L(n;t) = [ B₆(n) − 6(D(n)−C(n;t)) ] / n.

The individual measured marginals in the original cap are part of its definition. This equality follows from M₀−M₁+M₂−K = 1 precisely on the squarefree triprime species in the cleared rail, zero elsewhere. Uncredited mass has a definite sign, even though the full phase score is signed. Credit, normalized credit, and the resulting floor are three different quantities.

At the following shells the minimum integer threshold is determined by the complete sorted physical event list. Both rational log bounds give the same first passing integer for each benchmark. The near-equalities have not been resolved using floating-point logarithms.

| n | L(n;16), approximately | C(n;16)/n, approximately | Least integer t for log 2 | Least integer t for 1 |
|---:|---:|---:|---:|---:|
|10,000|1.68247|0.21541|2|3|
|48,925|1.53805|0.25277|3|5|
|100,000|1.37725|0.27406|4|7|
|250,000|1.21304|0.29355|6|11|
|1,000,000|0.97546|0.31712|10|17|
|2,000,000|0.82311|0.32741|13|24|
|4,000,000|0.66910|0.33792|17|31|
|8,000,000|0.52489|0.34534|22|41|
|16,000,000|0.37607|0.35194|29|54|
|64,000,000|0.04938|0.36521|50|96|
|128,000,000|−0.10580|0.37076|65|127|

At the last shell B₆/n is enclosed in [2.000017,2.000020]. The decline comes from the omitted species. The finite census also includes 7!,8!,9!. It factors benchmark anchors. Its use of their actual marginal information is separate from the moment-only target computation. There is an exact adjacent reversal on the physical shells. Bisection between the opposite signs at 64 and 128 million gives L(81,000,068;16) in [0.00246393,0.00246548] and L(81,000,069;16) in [−0.00152597,−0.00152441]. At each split only the signs of the two retained endpoints matter. The replay recomputes both adjacent values from the shell factors; crossing.py --discover also repeats the complete search. These are one witnessed transition. We did not scan every earlier index, and the argument permits subsequent sign changes.

## A whole-block calculation of the missing mass

For fixed λ>1 put H_X=Σ_{X≤n<λX} n. All limits here concern Σ C(n;t)/H_X or Σ nL(n;t)/H_X. A block limit alone does not give a pointwise limit. Write l=log X and denote log q/l by σ. Up to O(X) boundary displacement in the physical number line, the block is (X²,λ²X²). Integer squares omitted by the intersquare shells cause no loss of qualifying marks: squarefree q dividing m=k² must divide k, whereas q>X^β>λX for large X. One may take integer index bounds and use their exact squared endpoints in the following estimates.

For fixed q the number of allowed j divisible by 6 across the block before the phase and species cuts is (λ²−1)X²/(6q)+O_λ(1). For q≤O_λ(X²) it is always bounded above by O_λ(X²/q). The ratio between j a⁴/U and a³/(bc) is m/U=1+O(1/X). The lower cutoff q>n^β varies only by a fixed multiplicative factor within a block. These observations justify replacing the physical cuts in the interior of the logarithmic domains; boundary terms are treated below.

### Fixed or logarithmically growing t

For each fixed t≥1 the **PNT-assisted** block limit is

    lim Σ C(n;t)/H_X = (4/9) log 2 · log(2/β) · log t.

For β=9/8 and t=16 this equals approximately 0.49144078. To see the coefficient, use x=log a, y=log b, z=log c and u=3x−y−z in [0,log t]. Except at the thin boundary collars, βl/4≤x≤l/2 and x<y<3x/2. At fixed a,b, the c interval is multiplicative of fixed ratio t. PNT and partial summation replace its log-q-weighted reciprocal sum by (4x/(3x−y)) log t+o(1), uniformly in these boxes as the smallest relevant prime tends to infinity. The harmonic measure of a and b is dx/x and dy/y. The b integral is ∫₁^(3/2) 4/[v(3−v)] dv=(4/3)log 2, and the a integral is log(2/β). The density of 6|j and H_X∼(λ²−1)X²/2 give the final factor 1/3.

Here are the error controls for that substitution. For Q<q≤2Q with 0≤u≤log t, a lies in a fixed-ratio interval at Q^(1/4), so its reciprocal prime mass is O_t(1/log Q). The b weights have bounded sum, and the clipped c window of bounded multiplicative ratio has O_t(1) log-weighted reciprocal mass. Thus Σ_{Q<q≤2Q} log(q)/q on the selected triples is O_t(1/log Q). Summing over dyadic bands bounds the O(1)-per-q error from counting j by O_t(X²/log X), and also handles either physical q-endpoint collar. Bounded shifts of the x,y boundaries have vanishing harmonic measure. Replacing the u edges by edges widened or shrunk by an arbitrarily small constant and taking this constant to zero treats m/U without a prime-gap assumption.

For t=(log n)^d, fixed d>0, the same mean is asymptotic to (4/9)log 2 log(2/β) · d log log X. Partition u into intervals of length one. On u=o(l) the preceding c estimate is uniform for the full unit slices, because each starts at a growing power of X, log q=4x−u, and the fixed-ratio PNT estimate has a uniform o(1) error there. The x,y collars have relative width O((1+log t)/l); each unit-u slice restricts a for a fixed dyadic q to a bounded multiplicative interval, with the implied constants uniform while u=o(l). Sum the errors across the O(log t) slices and bound the final partial slice by O(1) in the normalized mass. This is an asymptotic for selected credit. Unselected credit grows faster.

### Every fixed power below 2/3 fails as a uniform floor

Suppose t(n)≤n^γ eventually for some γ<2/3. Choose small disjoint intervals of exponents for a,b,c around a common exponent v with max(γ,β/3)<v<2/3. Order the intervals strictly. For their sums σ, require β<σ<2 and 4 log(a)/l−σ>γ with a positive margin; continuity gives such bands. Every such triple is fourth-root clear and misses the credit throughout a fixed-ratio block. Each has ≫_λ X²/q admissible multiples j divisible by 6. Each prime band has harmonic mass tending to its positive logarithmic ratio by the elementary Mertens estimate. Since log q≫log X, the omitted log mass is ≫_{λ,γ} X² log X. The project receiver and elementary shell upper capacity give B₆(n)=O(n). Therefore the weighted mean floor is at most −c_γ log X+O(1), with c_γ>0. The exact receiver B₆ remains bounded relative to n.

In particular fixed 16 and every fixed polylogarithm fail on arbitrarily large shells. The liminf of the individual floors is −∞. This conclusion about failure needs no PNT. A positive constant limit of L(n;16) is excluded. Whether L(n;16) tends pointwise to −∞, and whether every shell after some explicit index has a negative floor, are stronger assertions.

### A sharper transition at near-complete credit

For s=s(X)→∞ with s=o(l), set t≈X^(2/3) exp(−s). For t(n)=n^(2/3) exp(−k(log n)^(2/3)), k>0, replacing t(n) by this expression at X changes log t by O_λ(1), absorbed in the boundary estimate below. Write

    log a=(2/3)l+s x,    log b=(2/3)l+s y,    log c=(2/3)l+s z.

The missed triples lie, up to boundary o(1), in the bounded polytope

    x<y<z,    x+y+z<0,    3x−y−z>−1.

Indeed q≤λ²X²/6 and a³/(bc)>t up to the original physical endpoint factor. Since a³/(bc)≤a, all scaled coordinates stay in a fixed bounded region. In its interior q≫X^β and each eligible j count equals ((λ²−1)/6+o(1))X²/q because q/X²→0. Near x+y+z=0 use the uniform upper bound O_λ(X²/q). On bounded rescaled boxes the elementary reciprocal-prime estimate gives measure (3s/(2l))(dx+o(1)) in each coordinate; the O(1/l) endpoint error is o(s/l). Products converge on boxes. Finite mesh approximation handles the polytope because its boundary planes have volume zero. This also handles the condition m/U=1+O(1/X) and the variation of t(n) just described. Throughout these boxes log q∼2l.

For the volume write y=x+d, z=x+d+e with d,e≥0 and let b′=2d+e. Then 0≤b′<3/4, −1+b′<x<−b′/3, and the gap coordinates contribute (b′/2)db′. The volume is ∫₀^(3/4) (b′/2)(1−4b′/3) db′=3/64. Consequently

    Σ [D(n)−C(n;t)] / H_X ∼ (27/256) s³/(log X)².

The coefficient is (1/3)·2·(3/2)³·(3/64). The factor 6 in the actual receiver is essential. The exact block mean of B₆ is 2+o(1) after normalizing by H_X, using the project receiver and PNT at the two endpoints. Hence for fixed k>0,

    lim Σ nL(n;t(n))/H_X = 2 − (81/128) k³.

The mean crosses 1 at k=(128/81)^(1/3)≈1.16477 and log 2 at k=[128(2−log 2)/81]^(1/3)≈1.27346. These are thresholds for the **block mean of this cap**. The prime-distribution input used to state the limiting baseline 2 is distinct from the zero-PNT sign obstruction above. A mean below a proposed pointwise floor rules it out. A mean above it does not prove it everywhere. The exponent geometry of the lost species remains valid independently of a pointwise square-shell prime bound.

For every individual shell, complete credit is guaranteed already when t≥(U/6)^(1/3): j≥6 and j a⁴/U≤a≤(U/j)^(1/3). At that saturation the floor equals B₆(n)/n itself. A uniform positive lower certificate even with all these credits would therefore address the original all-shell arithmetic frontier.

## What block frequencies guarantee about spacing

Let a run of m shell indices contain at least k successful anchors at the **required** strength. The largest possible distance of any one index from its nearest anchor, allowing anchors only from that run, is m−k. This is sharp by concentrating all anchors at one end. Centered, two-sided coverage of an internal gap of b bad indices needs only ⌈b/2⌉ if both neighboring anchors are usable. End effects and any direction restrictions must be stated.

At c=1.00040, the v4 proof guarantees a limiting lower fraction above 0.033968 for B₆≥n log 2. Its proof actually counts θ≥0.7n, giving an eventual positive safety margin in B₆ via its o(n) remainder. For n inside the block a worst-case sufficient radius is asymptotically at most (1−0.033968)·0.0004X, up to rounding. Positive-density averages and lower supply of *strict full native surplus* are different inputs. A supplied good B₆ anchor need not have the same lower certificate from the fixed partial triple cap.

Järviniemi's Theorem 3.2 bounds the number of disjoint weak square-root intervals with small prime count by O_ν(x^(7/100+ν)) in a physical dyadic band. Set x≈X² and use disjoint [n²,n²+n]. Across the two necessary dyadic bands the theorem gives O_ε(X^(7/50+ε)) failures of a positive prime-mass floor d_ε n. The fixed B₆ receiver transfers this to B₆(n)≥c_ε n for some positive c_ε. A one-sided reach of X^(7/50+2ε) ultimately crosses a full exceptional run for **this weaker level**, given a provider with adequate loss. The theorem does not specify c_ε≥log 2, a C₆(16) anchor, or a head/energy bound within the run. Its sieve input is separate from the zero-PNT fixed-ratio certificate. [Theorem 3.2, equation (3.6)](https://arxiv.org/pdf/2212.10965#page=11)

All arithmetic rows replay via run.py and a C++17 compiler with 128-bit integer support. The checked numerical range of this accelerator is separate from every quantified mathematical statement above.
