# Phase-keyed FTDM for Gaussian Exact Species

Updated November 29, 2026. Use the **change in strike position between physical rows** as the phase key for a Gaussian source. Keep one entry per source and exact exponent at each FTDM address. The split primes of norm five demonstrate why this works and when a measurement loses information. [Python verifier](check_phase_keyed_ftdm.py) · [Numeric receipt](phase_keyed_ftdm_receipt.json)

## What the Python replay found

| Threshold depth $e$ | Horizontal period | Phase of $1+2i$ on $y=1$ | Phase of $2+i$ on $y=1$ |
| ---: | ---: | ---: | ---: |
| 1 | 5 | 3 | 2 |
| 2 | 25 | 18 | 7 |
| 3 | 125 | 68 | 57 |
| 4 | 625 | 443 | 182 |
| 5 | 3,125 | 1,068 | 2,057 |

At depth one, the two sources strike together at slot 0 on $y=0$. I tested all four ways of enabling or muting the two sources and gave the decoder only their summed pulse counts. The full real-axis period produced **three** distinguishable signals because either source alone produced the same signal. The full period on $y=1$ recovered **all four** configurations by reading slots 3 and 2. Clipping that row to slots 0 and 1 made all four signals identical. One translated row suffices for this pair when the distinguishing slots are observed.

Across **178,552** signed-address comparisons, the phase rule agreed with the existing Gaussian floor-difference pulse. These checks covered both split sources above 5 and 13, the ramified source $1+i$, and the inert source 3, over 28 source–depth cases. [Native pulse](../../C4_Gamorial_LowFreq_v2/v2_common.py#L157)

## Row rule and exact depth

For the threshold $\delta=\pi^e=A+iB$, write $g=\gcd(|A|,|B|)$, $u=A/g$, $v=B/g$, and $Q=u^2+v^2$. Its horizontal period on an active row is $H=gQ$. For $Q>1$, take $s=u v^{-1}\pmod Q$. For $Q=1$, take $s=0$. The complete rule for the physical address $x+iy$ is

$$
\delta\mid x+iy\quad\Longleftrightarrow\quad g\mid y
\quad\text{and}\quad x\equiv s y\pmod H .
$$

To see this, divisibility first requires $g\mid x,y$. Write $x=gX,\ y=gY$. Dividing by $u+iv$ requires both $uX+vY$ and $uY-vX$ to vanish modulo $Q$. Since $u,v$ are coprime, $v$ is invertible modulo $Q>1$. The second congruence gives $X=sY\pmod Q$, which also satisfies the first because $u^2+v^2=Q$. When $Q=1$, the primitive divisor is a unit. This derivation covers signed rows and associates. For example, the source 3 has period 3 on rows divisible by 3 and is silent on $y=1$.

For a clipped scan starting at $x_0$ on an active row, the first possible hit is $x_0+((s y-x_0)\bmod H)$. Emit it only if it lies inside the clip. For each nonzero address, the largest firing threshold for a source is its exact depth once the next threshold clears or exceeds the address norm. At the origin every threshold fires, so the finite-exponent decoder excludes that address.

## What to carry into FTDM

The disk replay took the **1,232** physical Gaussian prime IDs from the existing C4 producer and used the row rule to place their **1,280** admissible prime-power clocks. Over all **7,854** nonzero primary addresses through norm 10,000, the resulting **17,856** exact source–depth labels matched the factorization ledger at every address. All 14 fine species matched. **6,573** addresses carried two or more distinct sources. For example, $5+0i$ retains both norm-five labels at depth one. Every threshold strike reconstructed the same physical point from both the anchor quotient/slot and the source quotient/remainder. [FTDM witness](../../../RiemannHypothesis/Research/ImaginaryCoordinateGridAndWaveShearBridge.lean#L104)

Keep the **source ID, depth, anchor and physical address** through decoding. Form the radial sum after that check. The hemisphere can display each source $a+bi$ as direction $[a:b:1]$ on the shell of radius $e$. Exact direction ratios and squared radius recovered all 17,856 labels without floating point. This display uses an already decoded label. Recovery from a summed waveform was tested separately for the two norm-five sources above.

The implementation point is the Gaussian placement row, with the existing FTDM phase-slot and shear rules as the reference. The proposed acceptance test swaps the two split keys, requires the real-axis control to stay equal, and requires the translated-row decoder to detect the swap. The clipped control must report ambiguity when its observed slots cannot distinguish the sources. [Gaussian placement](../../../RiemannHypothesis/Research/ImaginaryCubePhaseFTDMAndExactFlickerBridge.lean#L341) · [FTDM shear](../../../FTDM_Orthogonal_WaveModulator/OrthogonalFrequencyTDMmultiplexor.lean#L37)

Run the verifier from this directory.

~~~sh
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B check_phase_keyed_ftdm.py
~~~
