# Step 2 capacity review: canonical ray obstruction

The Step 1 consolidation compiled. Step 2's exact base-safe/fresh-tail
partition is valid as a theorem target, but its strict lower/upper
certificate still requires independent estimates. I tested the separate
Track B proposal that compares a **single selected canonical CRT ray**
with the tail-slot capacity under a cube cutoff.

## A concrete obstruction

Take `M=1000`, `E=2000`. The least integer cutoff satisfying
`E < (N+1)^3` is `N=12`: `2000 < 13^3=2197`, while
`2000 >= 12^3=1728`.

The base primes through 12 are `2,3,5,7,11), with primorial
`P_12# = 2310 > M`. The kernel's
`pairedPrimorialLocalResidue E p` chooses 2 only when an odd base
prime divides `E-1); otherwise it chooses 1 (and it always chooses
1 at 2). Here `E-1=1999` is prime: no integer from 2 through
`floor(sqrt(1999))=44` divides it. Every local choice through 12
is therefore 1. The selected CRT representative in `[0,2310)`
is 1. The canonical ray is

```text
x_k = 1 + 2310 k.
```

It has no point in the lower physical interval `[3,1000]`.
Therefore `antiShieldCanonicalCRTRayOffsets 1000 12` is empty,
and the strict inequality

```text
antiShieldCountercaseTailCapacity 1000 12
  < card (antiShieldCanonicalCRTRayOffsets 1000 12)
```

is impossible: its right side is zero and its left side is a natural
number. This does **not** challenge Goldbach; `2000=3+1997`, and
the finite prime-source audit finds 37 lower-endpoint pairs.

The same canonical ray is empty for **every cube-valid cutoff**
`N >= 12` at this midpoint:

1. For `12 <= N < 1999`, no selected prime divides `1999), so
   all local choices remain 1. The primorial is at least 2310.
2. For `N >= 1999`, any physical ray point would have to be the
   representative itself, since the period exceeds 1000. The
   congruence modulo 1999 forces a representative in `[3,1000]`
   to equal 2, while the modulo-2 choice forces it to be odd.

This is a mathematical refutation of a **cube-constrained global
strict-capacity theorem for this particular canonical ray**.
The case split above is written out here; the companion Lean module
formalizes the general empty-ray consequence when the phase is outside
`[3,M]` and the period exceeds `M`. A Lean proof of the concrete
all-cutoff arithmetic certificate has not yet been compiled.

## Scope of the finite audit

The companion script reproduces the kernel's local residue selector
and computes its unique representative below the primorial. For the
least cube cutoff at each `M=3,...,10000`, 9,262 of 9,998 selected
canonical rays contain no physical lower point. The first empty case
is `M=173, N=7, P_N#=210, residue=197`. This is a finite
diagnostic, not an asymptotic theorem.

## Corrected capacity target

Do not use one selected canonical residue as a uniform lower
population under the cube cutoff. The physical paired-safe base set
contains all surviving residue classes, including those the selected
ray misses. At `M=1000, N=12`, a direct integer count finds 77
odd lower points in `[3,1000]` avoiding both endpoint classes
for all five base primes, despite the empty canonical ray.

The useful next comparison is on the **whole physical base-safe
population** and its distinct fresh tail losses, with a noncircular
lower estimate for the former and an upper estimate for the latter.
For prime-source zero fibers, retain the Step 2 sets
`A = lowerPrimeCandidates \ baseZeroFamilyUnion` and
`F = A ∩ tailZeroFamilyUnion`; their exact partition is
`|A| = |goldbachSet| + |F|`. For Track B paired integer offsets,
use its own `antiShieldBaseOffsets` and tail-loss sets. These two
populations should not be silently identified.

The existing Track B theorem proves
`ray.card <= capacity` under an all-blocked hypothesis. Its
contradiction theorem assumes `capacity < ray.card`; the
M=1000 example shows why that strict premise cannot be supplied
by the cube-constrained selected-ray route.

## Run the diagnostic locally

```bash
python3 audit_mur_canonical_ray_step2_2026-09-26.py --self-test
python3 audit_mur_canonical_ray_step2_2026-09-26.py \
  --start 3 --stop 10000 --max-seconds 570 \
  --output-dir step2_runs --run-id canonical-ray-3-10000
bash run_mur_step2_ray_obstruction_2026-09-26.sh ~/Fork/FiberSpaceA
```

The Python run writes a CSV, manifest, progress log, and summary.
The Lean run logs its compiler result and `#print axioms` output.
The Lean diagnostic has not yet been compiled in this workspace.
