# SGCounter imaginary Native Omega and species flattening

2026-11-29. All five probes passed. Two fresh interpreter processes produced the same receipt in 2.37 and 2.34 seconds wall time, including interpreter startup. Python 3.12.3, mpmath 1.3.0. Receipt SHA-256 `231e64e8ec1c3f2b09abb0b002e31e4581c6b84a2f2c19a401fbaf0143ff0966`. [Machine receipt](io_probe_receipt.json)

## Reproduction and provenance

From this directory run the following commands in order.

```sh
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B run_io_probes.py
/home/nothideokuze/VirtualFiles/venv/bin/python3 -B run_io_probes.py --check
```

The first command writes the JSON atomically after the assertions pass. The second recomputes and compares its bytes. The receipt fingerprints the seven local scripts and the existing SGCounter reference used to cross-check the census. Wall times are recorded here so that they do not affect the JSON. The work uses an isolated snapshot of the pulse, factorization and HNF helpers and the initial IO1 axis tests from the parallel research folder. Reproduction reads the stable parent SGCounter norm-profile reference. Execution is Python-only. [Snapshot source](../../ImaginaryNativeOmegaFlattening/io_common.py) · [SGCounter reference](../check_gaussian_species.py) · [Runner](run_io_probes.py)

## Coverage

| Probe | Carrier and independent check | Result |
|---|---|---|
| IO1 | Positive rational axes, with square-cutoff factorization on the actual axis input and reconstruction of the rational integer | All 1,000 positive odd Gaussian inputs through 1,999 and all 667 positive Eisenstein inputs coprime to 3 through 1,000 obeyed the character locks. All 7,853 nonunit Gaussian primary addresses passed the LPF inverse-turn check. Negative-unit and ramified controls passed. |
| IO2 | Gaussian prime-ideal prefixes, local Euler peels, paired rotor, Liouville series and four-source Gamorial | All 302 Gaussian primes through norm 2,000 gave strictly decreasing positive Dedekind bias. The historical rational twisted scan reproduced its 20 sign changes, including the transition from the initial ramified step. All 81 square-extension divisor profiles were included in the three coefficient checks through norm 10,000. |
| IO3 | Gaussian Q1 disk through norm 10,000, checked against independent rational norm splittings | 7,854 distinct flattened addresses, 60,857 ordered products in the disk, 18,108 positive quarter-turn carries and 62,832 two-grid reconstructions. Every one of the 2,943 occupied norm/species/phase cells agreed with the independent SGCounter count. |
| IO4 | Eisenstein sector through norm 3,000 and all integral HNFs for discriminant -23 through ideal norm 2,000 | 1,815 distinct Eisenstein primaries, 9,775 ordered products, 3,931 ideals, and zero discrepancies with the independent divisor-character count at any norm. All 200 principal rational ideals reconstructed, including the eight ramified controls. |
| IO5 | Deliberate carry, decoder, unit, source-list and analytic failure cases | The naive product landed in the wrong quadrant for 287,065 of 619,369 ordered pairs with each factor of norm at most 1,000. Five squarefree composites occupied the prime rotor phase; the physical split-prime mutation and the inert-prime deletion were both detected. |

The three independent norm counts use the coefficient sum of the quadratic character over the positive divisors of each norm, including empty shells. For the Gaussian disk the SGCounter reference also distributes each rational prime exponent among the primes above it, recovers species from those exponents, and compares each occupied cell with physical pulse placement.

## Findings for the kernel and related probes

**Coarse species correction.** The initial helper gave ten distinct coarse labels because it separated single and multiple pure-cube contributors. The owning Lean declaration maps both to `PS_C`. The SGCounter copy follows its nine constructors. The corrected Gaussian census has 11 `PS_C` addresses, eight in Q4 and three in Q3. The fine census retains its separate `C_A` and `C_C` classifications. [Lean classification](../../../ExactSpecies/PseudoExactSpeciesDefinitions.lean#L22) · [Corrected helper](io_common.py)

**Prime decoding.** Q2 contains 1,829 addresses. Of these, 1,232 are prime, 592 have a repeated prime factor, and five are squarefree with Omega equal to five. Their primaries are (15,75), (75,15), (45,75), (75,45) and (65,65). Their norms are 5,850, 5,850, 7,650, 7,650 and 8,450. The quarter-turn and squarefree tests accept all five. The full address recovers the primary, and its exact factor count distinguishes the PA channel. The norm-25 witnesses 5 and 3+4i illustrate co-occupancy at equal norm; the norm-32 test with 4+4i shares only the quadrant with a prime. [Countercases](probe_io5.py)

**Two-grid transport.** For W = -5+5i, the Gaussian addresses 5 and 5i have the same canonical slot 5 and wave quotients 0 and 1. Per-address checks used the four sources 1+i, 1+2i, 2+i and 3, preserving both the wave reconstruction and the physical divisor quotient/remainder. At 3+4i the linear and square pulses of 2+i are both one; those of 1+2i are both zero. Duplicating 1+2i in place of 2+i preserves the entire ordered list of source norms and changes the decoded flattened address from (-3,-4) to (-4,3). The off-lattice theta prefix difference at 1.3+0.7i was approximately 7.50566. Dropping the inert source 3 erased the square-cutoff owner of the rational address 9. [Physical placement](probe_io3.py) · [Mutation checks](probe_io5.py)

**Ideal register.** The nonprincipal norm-two prime ideal with HNF (2,0,1) cubes to (8,6,1), the principal ideal generated by eta-2, with eta squared equal to eta-6. The proof that the first ideal has no generator uses the positive norm form: four times its norm would be eight, whereas (2a+b) squared plus 23b squared cannot equal eight for integers a,b. Every unit acts trivially on the ideal address. Retaining an Omega phase on an ideal therefore requires a separate register. [HNF checks](probe_io4.py)

**Analytic scope.** At s = -1,-2,-3,-4 the two-sided numerical evaluations of the Liouville quotient agreed with its removable limits from the derivative ratio. At -1 the value is approximately -0.626595472248394. At one half the two sides gave scaled values consistent with residue -0.402740931452961. In the convergent region the receipt separates finite products, norm-clipped sums and full zeta ratios. Complex paired products evaluate the two opposite rotors at the same s. Numerical residuals use ordinary or multiprecision arithmetic as indicated in the code.

The Gamorial computes the odd channel directly from the physical depth registers and independently from odd subsets in the Euler moments. It compares the coefficient identity at every norm, then continues three even moments of the tail at R = 2 and 4. For each channel the analytic truncation bound is 16 R⁸/(7 U⁷), U = 10,000, from the Gaussian primary counting bound A(x) ≤ 2x. This bound concerns truncation; mpmath rounding is separate. These are finite generator checks and numerical analytic comparisons. The run supplies no uniform lower bound on cancellation or zero-free region. [Euler and Gamorial checks](probe_io2.py)
