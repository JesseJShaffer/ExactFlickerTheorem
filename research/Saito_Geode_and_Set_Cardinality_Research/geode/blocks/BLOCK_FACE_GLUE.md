# Joining common CRT faces before taking crest extrema

The earlier set test made all endpoints cover the true primorial register, but could use incompatible minimizing addresses in different divisor groups. A ternary join that retains the shared physical residue removes a measurable part of this error. On 23# it strengthens the direct and full-net bounds and reduces the number of affine cells evaluated.

## Exact operation on arithmetic faces

The prior 30-head construction writes the integer numerator height as
\[
 W h(j)=\sum_{b\mid W/30}Q_b(r,u_b),\qquad r=j\bmod 30,\quad u_b=j\bmod b,
 \qquad Q_b(r,u)=\phi_b((r-u)\bmod30)-s_bu .
\]
The function \(\phi_b\) here already incorporates the inverse of \(b\bmod 30\); \(s_b\) is the corresponding integral slope. The prior receipt derives these objects exactly from the original signed Schur weights.

At fixed \(r\), the face for \(b\) is the graph of \(Q_b(r,\cdot)\) on the admissible residues modulo \(b\). **Adding a component face** means joining on matching residues modulo the gcd of its modulus and the previous joint modulus. Each compatible tuple contributes the sum of its signed values and lives over one residue modulo their lcm. CRT proves coverage in both directions. With disjoint sets of component indices and their full scope retained, this join is associative. Different parenthesizations describe the same reachable address and summed value. Early projection to unconditional intervals is the step that can discard compatibility. The modulus may be an ordinary integer of any size. **Updating a face value** means retaining its original residue and the new signed value for that component, so all dependents must be joined before the minimum is taken. This is an operation on the physical functions. Missing or disjoint owner cells may be assigned a zero contribution only when the native signed sum itself prescribes that zero.

For distinct tail primes \(p,q\) and \(c\mid W/(30pq)\), the ternary join groups the three components \(c,pc,qc\). Write \(z=j\bmod c\). Representatives of the two larger residues are \(z+cv_p,\ z+cv_q\), where \(0\le v_p<p,\ 0\le v_q<q\). All such pairs are compatible, by CRT at the shared face \(z\). Thus at each actual \(z\), each child lift can be minimized independently, and their values can then be added to the central component. Minimization over \(z\) comes last. This order excludes incompatible local witnesses. The \(pqc\) group stays a singleton in this ternary test, so every original weight is counted once.

A four-component join includes \(pqc\) itself. With a single \(0\le v<pq\), the four lifted residues are \(z,\ z+c(v\bmod p),\ z+c(v\bmod q),\ z+cv\). The program may also pass the residue \(j\bmod7\) between clusters. For a cluster of moduli \(cd_i\), put \(m=\operatorname{lcm}(d_i)\), \(g=\gcd(P,cm)\) for the chosen global separator \(P\). Cluster values are first bounded conditionally on \(j\bmod g\); they enter a global branch \(s\bmod P\) only if \(j\bmod g=s\bmod g\). Different clusters can still share unpinned phases.

The extent of \(c\) does not require iterating \(z=0,\ldots,c-1\). At fixed \(z\bmod 30g\), fixed \(v\), and fixed \(r\), the total is affine in \(z\). Its exact extrema on this class occur at its first or last representative in \([0,c)\). For fixed \(r-z\bmod30\) and \(cv\bmod g\), the non-affine terms can be projected over \(v\) before processing those endpoints. All extrema and all dual prices in the receipts use integers or directed rationals.

## One explicit failed independent witness

At \(j\equiv0\bmod30\), the separate minima of the components \(13,91,143\) require \(j\bmod13\) to be \(1,2,6\), respectively. Their intersection is empty. The joined minimum is attained at residue 1 and exceeds the sum of separate minima by exactly
\[
 \frac{11297316101702339}{434533008739414585}
\]
in normalized height units. This identifies an actual arithmetic incompatibility in the old envelope.

## Exact finite certificates and the block receiver

| 23# projection, head 30 | Affine cells | Conditional kernel evaluations | Height enclosure, directed at six decimals | Direct lower ticks at 1.009 | Full-net lower ticks at 1.017 |
|---|---:|---:|---:|---:|---:|
| Separate groups | 54,030 | 1,920 | [−2.976040, 5.663837] | 9,832,809 | 2,059,908 |
| Ternary join | 26,490 | 9,600 | [−2.805523, 5.493320] | 9,903,090 | 2,152,485 |
| Four-component join with a shared 7-phase | 500,430 | 36,960 | [−2.575160, 5.262957] | 9,998,036 | 2,277,552 |

A kernel evaluation and an affine cell perform different arithmetic work. These are structural event counts and are not runtime ratios. Every displayed reprice uses the same certified prefix, original weights, 53,760-slot quotient resolution, species charge and endpoint conventions. Ticks are \(10^{-10}\) in the original direct and net normalizations. Forty-eight small exhaustive tests validate inclusive residues and signs, including comparison to exact period extrema when all shared coordinates have been retained. They also verify 11,472 conditional lower/upper pairs individually against the reachable physical sets. The asymptotic inference for each positive receiver is the existing fixed-bank block theorem. Individual-shell GAP-L1 remains open.

At 53#, the same face test changes the sign of actual block certificates. The 65,536 rational coefficients, directed drift and certified prefix are identical for all three methods. A negative lower certificate leaves the sign of the physical objective open.

| Objective | Separate | Ternary | Four-component |
|---|---:|---:|---:|
| Direct at 1.0042 | −102,422 | **214,608** | **384,632** |
| Full net at 1.0092 | −492,217 | −75,862 | **147,431** |
| Full net at 1.00921 | −339,001 | **77,357** | **300,653** |

At 1.0092 the four-component direct lower and upper ticks are 94,309,564 and 306,967,017. Subtracting the directed 1227/4000 species debit yields the reported positive net. At 1.0041 direct and 1.0091 net, all three runs leave negative lower certificates. The 53# four-component test in this table shares the central divisor within each cluster; it uses no extra global 7-phase separator.

The ternary topology can index this operation in a mixed binary/ternary tree. The gain shown here comes from equal physical residues. In the Wildberger–Rubine series, decorated formal tree types carry their own combinatorial multiplicities. This computation counts each divisor contribution once and takes the extrema after gluing. Multiplying its physical mass by a Catalan or Geode coefficient would violate its defining signed floor identity. [Wildberger and Rubine, *A Hyper-Catalan Series Solution to Polynomial Equations, and the Geode*](https://doi.org/10.1080/00029890.2025.2460966)

## Replay

The option `--sets` specifies the previous set-cardinality release's extracted `blocks/` directory, including its `receiver/` and its two fixed-bank pricing receipts.

~~~sh
python -B check_faces.py --sets "$SETS" --output face_receipt.json
python -B price_faces.py --sets "$SETS" --faces face_receipt.json --output price_receipt.json
python -B wide_faces.py --sets "$SETS" --output wide_faces_receipt.json
~~~
