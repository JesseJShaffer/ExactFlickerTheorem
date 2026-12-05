# The signed-wave verifier as cardinalities of finite sets

The v2 wave test materialized every physical integer in each quotient window, ran every eligible owner on those integers, and added a rounded log at each surviving prime. Its separate cube-count script already avoided the prime-position scan but imported a basis fixed at \(N=10{,}000,\ j=31,\ldots,60\). The replacement evaluates all three stages as set cardinalities. The default output reproduces every prior value for the five banks on the full wave and its two pronic halves, including each owner's independent, shared and original-phase debit and both signed log endpoints.

## Endpoints, parameters and first ownership

For an input \(N\), exact rational \(\beta\), physical interval \((X,Y]\) and cofactor \(j\), put
\[
 A=\max(\lfloor N^\beta\rfloor,\lfloor X/j\rfloor)+1,\qquad B=\lfloor Y/j\rfloor .
\]
An integer root gives the strict-cutoff floor, including the case where \(N^\beta\) is an integer. If \(A>B\), the set is empty. The prime basis extends through \(\lfloor\sqrt{\lfloor (N^2+2N)/j_{\min}\rfloor}\rfloor\). Head or stage labels beyond that bound have empty proper strikes and are omitted. The cofactor range, cutoff, head and stage are independent inputs. The named reference banks keep their own periods; the wave API also accepts a mapping of bank names to integer-valued jumps and a common positive weight denominator.

Write \(P_h\) for the product of the first \(h\) primes. In a fibre modulo \(m\) coprime to \(P_h\), define
\[
 C_h(A,B;m,r)=\#\{z\in[A,B]\colon z\equiv r\bmod m,\ (z,P_h)=1\}.
\]
Choose a smaller wheel head \(a\le h\). Removing the first active owner in increasing order gives
\[
 C_h(A,B;m,r)=C_a(A,B;m,r)
   -\sum_{i=a+1}^{h} C_{i-1}
       \left(\lceil A/p_i\rceil,\lfloor B/p_i\rfloor;\ m,\ r p_i^{-1}\bmod m\right).
\]
The inverse is used only on a unit fibre; modulus one is a separate prefix count. Each debit has a unique earlier-head-clear cofactor. The squarefree 210 wheel supplies \(C_a\) for its four primes by Euclidean division and a 48-residue rank table. A complete interval of \(P_h\) successive progression indices contains exactly \(\varphi(P_h)\) clears at *every* starting phase. The production code removes complete turns by division. It lazily extends the wheel only to the requested depth and only while that wheel fits inside the actual fibre. Other depths follow the same first-owner identity.

For proper head strikes, add the physical prime seeds in \([A,B]\) that lie inside the head. Equivalently any composite with a head divisor has a proper LPF strike. In a prospective next-owner fibre at \(p\), intersect with \(q\ge p^2\) first; every earlier head divisor is then automatically proper. Count these fibres for \(r=0,\ldots,p-1\). The minimum of the sums across disconnected cells and the sum at the original \(r=0\) retain their distinct meanings.

## Moments, prime ranks and weighted counts

For a tuple of distinct residual owners \(t_1<\cdots<t_k\), put \(d=\prod t_i\). The intersection size in a head-cleared cell is
\[
 C_h\left(\left\lceil\frac{\max(A,t_k^2)}{d}\right\rceil,
                 \left\lfloor\frac B d\right\rfloor;1,0\right).
\]
All residual owners are coprime to the head. At this square onset a potential head prime seed cannot belong to the intersection. Sum over increasing owner tuples for the four requested Bonferroni moments. Nested empty intersections and products exceeding \(B\) are pruned. This preserves proper square onsets, repeated physical prime factors, and signed orientation. The fourth-order bound remains an inequality on a higher-rank carrier. A separate regression at the singleton 30,030 gives moments \(1,6,15,20,15\), so four available orders cannot silently serve as an unconditional exactness assumption.

A second partition uses \(R=\lfloor B^{1/3}\rfloor\). Every composite surviving this head has precisely two factors counted with multiplicity. Subtract its unique proper smaller owner, including each square exactly once. This gives the prime rank \(K(A,B)\) from smaller-prime basis data and the same \(C_h\). General intervals include the seed correction and removal of 1. For \(\ell(q)=\lfloor256\log_2 q\rfloor\), each integer step of the logarithm cuts out another interval:
\[
 \sum_{A\le q\le B,\ q\ {\rm prime}}\ell(q)
   =\ell(A)K(A,B)+
    \sum_{t=\ell(A)+1}^{\ell(B)}
     K\bigl(\max(A,1+\lfloor(2^t-1)^{1/256}\rfloor),B\bigr).
\]
This recovers the original signed rounded log sums without storing or touching individual target primes. The endpoints inside each source window are evaluated using integers.

## Replay and boundary checks

Run these commands in this directory.

~~~sh
python3 -B test_wave_sets.py
python3 -B set_wave.py --N 250001 --j 10000 10001 --beta 9/8 --output custom_wave.json
~~~

The published five-bank, three-scope result object matches its frozen canonical JSON SHA-256. A separate twice-clipped wave at \(N=250{,}001\) (beyond the original C++ benchmark guard) derives a basis ceiling of 2,500 with largest input prime 2,477. Its six physical reference intervals were checked against a direct, intentionally small oracle. Seventy more reference intervals cross the smallest prime seeds, \(p^2\) thresholds, integer log steps and empty/singleton boundaries. A head-97 test counts an interval of width \(101\cdot 97\#\cdot10^{100}\) in each of four phase fibres with the common answer \(\varphi(97\#)\cdot10^{100}\). These cardinalities prove an exact large-period identity on the fixed-head carrier. They give no estimate for the distribution of late primes outside that carrier description.

The production loops over the requested \(j\) indices, generated prime basis, possible phases, affordable owner tuples and integer log levels. A sieve array extends only to the endpoint-derived prime basis. The 210 residue table is a base case, and the selected moment order controls the bound. The wheel cache contains no fixed maximum owner. Exact prime ranks and all-owner moments require a generated complete prime basis through the physical square-root horizon. In particular, attempting to count the singleton \(1801^2\) with the old cap 1796 raises an explicit basis error; the endpoint-derived basis includes 1801 and returns zero primes. Complexity can still rise substantially with the number of distinct prime owners or quotient windows. A uniform all-shell signed bound still requires new arithmetic control. No Lean formalization is asserted.
