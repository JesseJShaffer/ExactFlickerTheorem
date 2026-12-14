# Does the larger prime-product cutoff improve the GAP-L1 transport floor?

On this particular Exact Species correction, the reciprocal clip already stops before the first rough square of the remaining cofactor. This holds for every physical cofactor window. Let z=⌊(U/j)^(1/4)⌋, let P be the first unsifted prime greater than z, and let P′ be its successor. A candidate v=u²b has u≥P, so

    b ≤ U/(ju²) < P⁴/u² ≤ P².

Thus there are zero b=P² points to delete and zero b in (P²,PP′) to test. Testing b below P² for divisibility by the primes through z recovers its prime status on b>z from the ordinary cutoff. This proves the resulting square-mark sum equals the actual repeated-triprime correction Q whenever b≠u. The conclusion also uses b>z, the same original j-window and log(u²b) weight. Different carriers can have different upper clips.

The matched ablation takes the original 6-wheel square cap and applies successively the interval restriction on the first two possible prime cofactors, the ordinary square-gate clearance on b<P², the b=P² singleton deletion, and clearance on P²<b<PP′. The source uses the same treatment as the target. The first four comparisons use the computed charge as a one-sided upper bound and retain zero as its lower bound.

| Source → target | Original 6-wheel floor | After first-prime gap | Ordinary square gate | Additional floor gain from P² through PP′−1 |
|---|---:|---:|---:|---:|
| 10,000 → 10,018 | 1.067203 | 1.067971 | 1.142392 | 0 |
| 10,000 → 10,037 | 1.059220 | 1.061723 | 1.131481 | 0 |
| 1,000,000 → 1,000,455 | 0.784885 | 0.784932 | 0.825391 | 0 |

All entries are rigorous lower bounds per target n. At 1,000,455, the original 6-wheel energy-radius upper bound was 0.171523n, falling to 0.132510n after the square gate. The first-prime gap alone removed 16 square-progression incidences on that target and 14 at its source. Ordinary head clearance below P² removed another 5,043 and 5,068, respectively. All subsequent seam bands were empty. The independently clipped counts and log enclosures exactly agree with the original exact-Q channel on every source/target, residue and head/tail. Treating that equality as two-sided yields the exact-square certificates in the JSON. The resulting floors are 1.239369 at 10,018, 1.242786 at 10,037 and 0.848938 at 1,000,455. Each agrees with the independently evaluated native exact-square receiver. These extra gains arise from proving the lower endpoint of the omitted correction, with no extension of the physical b-range.

Run python3 -B seam_ablation.py to replay the five tracks at identical finite endpoints. Both directions of the LPF relation between u and b are included.
