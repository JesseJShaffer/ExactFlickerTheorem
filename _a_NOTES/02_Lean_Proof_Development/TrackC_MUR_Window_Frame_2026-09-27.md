# Two meanings of a full MUR window

The September 27 v13 build failed at one LPF range proof (line 48); its
manifest reports status 1 and its axiom printouts include `sorryAx`.
`TrackC_SecondStrikeSquareThreshold_V2_2026-09-27.lean` makes the missing
transitive bound `q≤t≤2*M` explicit. It is awaiting a new Lean build.

## Complete modulus window

Suppose the prime-modulus wheel contains every prime through `p_n`, and
let `q=p_(n+1)`. If an integer `y≥2` has no divisor among those primes,
then `y` is prime whenever `y<q²`: a composite `y` would have a prime
divisor at most `sqrt(y)<q`, hence among the primes already tested.
At `y=q²`, the new prime `q` is necessary.

For the Goldbach lower-source candidates `p≥3`, the largest reflected
complement at even `E` is `E-3`. Therefore the fixed modulus wheel is
complete for **all** such candidates if `E-3<q²`. The first even target
where omission of `q` can falsely accept a composite is `E=q²+3`,
using the candidate `3+q²`. One cannot skip `q` while maintaining this
global completeness property.

The wheel through `p_n` has minimal period `W=∏_(p≤p_n) p`. After
adding `q`, the minimal period is `qW`. It contains exactly `q` old
periods, covering the `q` residue phases modulo `q`. Merely moving
through or multiplying old `W` periods does not encode the missing
`q` divisibility test.

For example, the wheel through `3` has period `6`. The next prime `5`
enters at the reflected complement `25`, or `E=28` with source `3`.
The new wheel period is `30`, which consists of five old periods.

For a finite upper even target `X`, a sufficient complete divisor
window includes every prime through `floor(sqrt(X-3))`. If starting
from `p_n`, the count of new primes needed is
`π(floor(sqrt(X-3))) - π(p_n)` when this is positive.

## Fixed source-prime window

If “3 to `p_n`” instead means the **allowed lower prime sources**, the
above square threshold tests their reflected complements but does not
guarantee one prime complement. There is no fixed finite set of source
primes that represents every sufficiently large even target: choose a
distinct odd prime `r_p` for each allowed source `p`, and use CRT to
choose arbitrarily large even `E` with `E≡p (mod r_p)` for every `p`.
Then each `E-p>r_p` is composite. A growing source window is therefore
needed for coverage; the number of sources that must be added before
a particular new solution appears is a separate placement question.

The current Track C coset and overlap theorems use the **prime-modulus
window** to classify obstructions on the physical source set. The next
counting target remains the exact identity relating the sum of physical
coset sizes to the fresh-loss count plus the distinct second strikes.
