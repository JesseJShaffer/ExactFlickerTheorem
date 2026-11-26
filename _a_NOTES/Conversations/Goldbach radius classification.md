# **Goldbach radius classification across the six mod-12 even families**

I reviewed the current [ExactFlickerTheorem kernel](https://drive.google.com/drive/folders/15MnxxOqjNJIRSuLfOpWMr7LoC0EbPsnR?utm_source=chatgpt.com), particularly `SixRail_EvenSpecies.lean`, `FourRailPrimeSpecies.lean`, `EvenToMidpointRelationships.lean`, `MURsummation.lean`, and the Goldbach modules.

The important result is that **your six even families have different, exact radius lattices**. The distinctions arise from the mod-12 prime rails and the mirrored relationship between the two endpoints.

This is stronger than merely saying that some targets favor Midpoint or Extremis: it specifies which radius positions can contain prime pairs before checking the individual primes.

## **1. The six-family radius table**

For an even target \\(E=2M\\), write a Goldbach pair as

\\[ p=M-r,\qquad q=M+r,\qquad p\le q. \\]

Here \\(r\\) is the midpoint radius. The following table applies when both endpoints are primes at least 5 (or, more generally, integers coprime to 6).

| Even family                      | Midpoint \\(M\bmod6\\) | Allowed \\(r\bmod12\\) | Allowed \\(r\bmod6\\) |
| -------------------------------- | ---------------------- | ---------------------- | --------------------- |
| **E02** (\\(E\bmod12=2\\))       | 1                      | 0, 6                   | 0                     |
| **E04** (\\(E\bmod12=4\\))       | 2                      | 3, 9                   | 3                     |
| **E06** (\\(E\bmod12=6\\))       | 3                      | 2, 4, 8, 10            | 2, 4                  |
| **E08** (\\(E\bmod12=8\\))       | 4                      | 3, 9                   | 3                     |
| **E10** (\\(E\bmod12=10\\))      | 5                      | 0, 6                   | 0                     |
| **E12 / E00** (\\(E\bmod12=0\\)) | 0                      | 1, 5, 7, 11            | 1, 5                  |

Source: `EvenToMidpointRelationships.lean`, theorem `midpoint_mod6_lighthouse_radius_lattice_and_frozen_strikers`. The file uses `E_R0`, `E_R2`, …, `E_R10` for these families.

Notice the symmetry:

- E02 and E10 share the same radius lattice.
- E04 and E08 share the same radius lattice.
- E06 and E12 have four residue positions modulo 12, rather than two.

That does **not** make paired families mathematically identical. They have different prime-rail couplings and different midpoint species possibilities.

## **2. Why these radius rules arise**

Two independent conditions determine the admissible radius.

First, both endpoints must be odd. Therefore, \\(r\\) must have parity opposite to \\(M\\).

Second, for primes larger than 3, neither endpoint can be divisible by 3.

If \\(3\mid M\\), the radius must avoid multiples of 3. If \\(3\nmid M\\), the radius must be divisible by 3.

Combining parity and the mod-3 condition produces exactly the six-family table above.

A particularly useful consequence is:

**For E02, E04, E08 and E10, every prime-pair radius with endpoints greater than 3 is a multiple of 3. For E06 and E12, none of those radii is divisible by 3.**

The exceptional prime endpoint \\(p=3\\), and the small target \\(E=4\\), must be handled separately. I'll do that below.

## **3. Prime-rail couplings and exact admissible radius counts**

The kernel's `admissibleUnorderedRailPairs` gives a second, finer classification. Its four prime rails are:

\\[ R_1,\ R_5,\ R_7,\ R\_{11}, \\]

representing primes with those residues modulo 12, with the small primes 2, 3 and 5 separately classified as `P_Lower`.

For \\(E=12k+c\\), the source defines `closedFormChordCountGe7 E`. This counts admissible unordered pairs with lower endpoint at least 7 and both endpoints coprime to 6.

| Family | Allowed prime-rail combinations | Admissible chord count \\(A\_{\ge7}(E)\\) |
| ------ | ------------------------------- | ----------------------------------------- |
| E02    | R1 + R1, R7 + R7                | \\(k\\)                                   |
| E04    | R5 + R11                        | \\(k-1\\)                                 |
| E06    | R1 + R5, R7 + R11               | \\(2k-1\\)                                |
| E08    | R1 + R7                         | \\(k\\)                                   |
| E10    | R5 + R5, R11 + R11              | \\(k\\)                                   |
| E12    | R1 + R11, R5 + R7               | \\(2(k-1)\\)                              |

These formulas apply on their supported physical ranges, with the source returning zero below \\(E=14\\).

**These are exact admissible chord counts, not counts of Goldbach prime pairs.** Composite endpoints such as 25 or 35 may satisfy the coprimality conditions. The actual Goldbach count requires both endpoints to be prime.

The source has two particularly interesting identities for \\(k\ge2\\):

\\[ A\_{\ge7}(12k)=2A\_{\ge7}(12k+4) \\]

\\[ A\_{\ge7}(12k+6)+1=2A\_{\ge7}(12k+8). \\]

Thus E12 and E06 have a larger modular *candidate supply* than their respective comparison families at the same \\(k\\). The formulas alone do not establish an analogous doubling of actual prime-pair counts.

These results appear in `SixRail_EvenSpecies.lean`, including `card_admissibleChordsGe7_eq_closedForm` and `closedFormChordCountGe7_pos_and_threeven_doubling`, and are connected to the MUR radius carrier by `FubiniCellTranspose6dPlacement.lean`.

## **4. The six families individually**

### **E02 — Homo-rail, radius multiples of 6**

The midpoint is \\(M=6k+1\\). All prime pairs with endpoints greater than 3 have \\(r\equiv0\pmod6\\), from R1+R1 or R7+R7.

Radius zero is permitted, so a prime midpoint gives a diagonal pair. The first positive admissible radius is 6, if it fits the physical interval. This family also contains the special square-onset targets \\(E=p^2+1\\) for primes \\(p\ge5\\), as recorded in `EvenToMidpointRelationships.lean`.

### **E04 — Single cross-rail, radius 3 modulo 6**

Here \\(M=6k+2\\), with high-scale pairing R5+R11. Every corresponding radius lies at \\(r\equiv3\pmod6\\).

The first admissible radius is 3, when physically available with endpoints at least 7. There is no diagonal prime pair because the midpoint is even and greater than 2.

### **E06 — Threeven, two nonzero mod-3 radius directions**

Here \\(M=6k+3\\), with R1+R5 or R7+R11. Its high-scale radii satisfy \\(r\equiv2,4\pmod6\\).

The first admissible radius is 2. The midpoint is divisible by 3, so a diagonal Goldbach pair is possible only at \\(E=6=3+3\\). The kernel separately identifies this exceptional odd-core singleton.

### **E08 — Single cross-rail, radius 3 modulo 6**

Here \\(M=6k+4\\), with high-scale pairing R1+R7. The radius lattice is the same as E04, although the prime rails differ.

The kernel also gives a special dyadic result for \\(E=2^{2m+1}\\), \\(m\ge1\\), with midpoint \\(M=4^m\\) and admissible chord count \\((4^m-4)/6\\). This is a family-specific geometric/counting theorem, not a general prime-pair existence theorem.

### **E10 — Homo-rail, radius multiples of 6**

Here \\(M=6k+5\\), and the permitted combinations are R5+R5 or R11+R11.

Like E02, this permits radius zero. If \\(M\\) is prime, the diagonal pair \\(M+M\\) exists. Distinct high-scale pairs begin at radius 6 or greater.

### **E12 — Threeven, four odd radius residues**

Here \\(M=6k\\), and the rail pairings are R1+R11 or R5+R7.

The radius must be odd and not divisible by 3, giving \\(r\equiv1,5\pmod6\\). Its first admissible radius can be 1. This family has the \\(2(k-1)\\) candidate-count formula and no prime diagonal.

## **5. The small-prime Extremis exceptions**

This is critical when connecting the six families to your earlier midpoint-versus-Extremis experiment.

The modular radius table applies to endpoints coprime to 6. A true Goldbach pair using the prime 3 can fall outside that lattice. Prime 5 is also separately classified in `P_Lower`, although it still lies in residue rail R5.

| Family | \\(3+(E-3)\\) possible?      | \\(5+(E-5)\\) possible?                    |
| ------ | ---------------------------- | ------------------------------------------ |
| E02    | Yes, when \\(E-3\\) is prime | No                                         |
| E04    | Yes, when \\(E-3\\) is prime | Yes, when \\(E-5\\) is prime               |
| E06    | Only \\(3+3=6\\)             | Yes                                        |
| E08    | Yes                          | Only the reversed \\(3+5=8\\) special case |
| E10    | Yes                          | Yes                                        |
| E12    | No                           | Yes                                        |

The entries refer to unordered pairs and assume the smaller endpoint is eligible. A “yes” still requires primality of the complement.

There is one historical source correction worth preserving: `PrimeEvenSubfamilies.MD` says E02 has no lower-prime boundary pairing above 10. That is incorrect, as \\(14=3+11\\) demonstrates. The current `ValidGoldbachEvenRules.lean` explicitly includes this pair in its finite-prefix proof.

More generally, for even \\(E\ge6\\), the complete unordered Goldbach population decomposes into the disjoint high-scale and boundary contributions:

\\[ G(E)=G\_{\ge7}(E) +\mathbf1\_{\substack{E-3\ \mathrm{prime}}} +\mathbf1\_{\substack{E\ge10\\\E-5\ \mathrm{prime}}}. \\]

Here the 3-term is understood within \\(E\ge6\\); \\(E=4\\) is the separate \\(2+2\\) case.

This is useful because it prevents a family-specific radius analysis from losing the very Extremis witnesses that may make one search direction advantageous.

## **6. Concrete examples: six successive families**

To make the distinction between admissible and actual prime radii explicit, I independently enumerated the unordered prime pairs for six nearby targets.

| E  | Family | \\(M\\) | \\(A\_{\ge7}\\) | Actual Goldbach radii, ascending |
| -- | ------ | ------- | --------------- | -------------------------------- |
| 72 | E12    | 36      | 10              | 5, 7, 17, 23, 25, 31             |
| 74 | E02    | 37      | 6               | 0, 6, 24, 30, 34                 |
| 76 | E04    | 38      | 5               | 9, 15, 21, 33, 35                |
| 78 | E06    | 39      | 11              | 2, 8, 20, 22, 28, 32, 34         |
| 80 | E08    | 40      | 6               | 3, 21, 27, 33                    |
| 82 | E10    | 41      | 6               | 0, 12, 18, 30, 38                |

The actual radii include any qualifying small-prime boundary pairs. For example, \\(E=74\\) has radius 34 from \\(3+71\\); that radius is outside E02's high-scale \\(r\equiv0\pmod6\\) lattice.

Goldbach radius placement for these six targets

Each dot is one actual unordered prime pair. Horizontal position is normalized radius \\(r/M\\), from midpoint (0) to Extremis (1).

Illustrative exact finite enumeration — not evidence that every member of a family has the same distribution.

Notice how differently these neighboring targets populate their radii despite being close in magnitude. E74 and E82 have diagonal witnesses at \\(r=0\\), while E72 and E78 occupy several outer positions as well as nearer-midpoint positions.

## **7. What this tells us about Midpoint versus Extremis**

The six-family classification supplies an exact *permitted-position lattice*. Our older Step 24 research measured which direction reaches a prime pair first. These are related, but a permitted radius is not guaranteed to contain two primes.

A productive next mathematical comparison would be to cross-tabulate the Step 24 orientation labels against the six E-families, retaining \\(K\_{\min}\\), \\(K\_{\max}\\), the first Extremis rank, the small-prime boundary flags, and the complete radial occupancy. That would test whether some even families are genuinely more midpoint- or Extremis-friendly **after accounting for their different admissible radius populations**.

We already have two especially useful structural distinctions: E06 and E12 have the two-sided threeven radius pattern, while E02/E10 and E04/E08 form paired lattice types with different prime-rail contents.

**One boundary on verification:** I inspected the current Lean theorem statements and proof bodies directly, but did not run a fresh Lean build of this newly supplied kernel snapshot. The results above distinguish source-stated theorems from my separately calculated finite examples.

The most interesting question now is whether the **residue-lattice structure predicts where the first successful Goldbach radius appears**, rather than merely where one is allowed. That is a natural connection between the six even families and the original Midpoint–Extremis research.You are actualy HIGHLITING THE PROBLEM) you see you are Lean blind. meaning you have a "
