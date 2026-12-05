"""Physical quotient transport, square-cutoff recovery and two-axis shell envelopes."""
import json
from collections import Counter
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path

from check_margin import crest, division, factorial_anchor, prime_sources, shell, source_cutoff, triangular


def reciprocal(x, d, anchor, ops):
    q, r = division(x, d, anchor)
    back, rem = division(x, q, anchor)
    carry, final = divmod(r, q)
    assert (back, rem) == (d + carry, final)
    assert d*d > x or carry == 0
    ops['EQ120_grid_reads'] += 1
    return q, r


def peel(lo, hi, cutoff, ops):
    """One quotient stream per prime. Initialize at the left endpoint and advance by a stride."""
    anchor = factorial_anchor(hi)
    marks = [[] for _ in range(hi-lo)]
    sources = prime_sources(cutoff)
    for p in sources:
        first, rem = division(lo, p, anchor)
        address, u = lo+p-rem, first+1
        wave, slot = divmod(address, anchor)
        while address <= hi:
            assert address == p*u == wave*anchor+slot
            cofactor, depth = u, 1
            while cofactor >= p:
                smaller, residue = division(cofactor, p, anchor)
                if residue:
                    break
                cofactor, depth = smaller, depth+1
            marks[address-lo-1].append((p, depth))
            carry, slot = divmod(slot+p, anchor)
            wave += carry
            address += p
            u += 1
            ops['carried_source_hits'] += 1
    result = []
    for x, factors in enumerate(marks, lo+1):
        removed = prod(p for p, e in factors for _ in range(e))
        residual, rem = reciprocal(x, removed, anchor, ops)
        assert rem == 0 and (residual == 1 or residual > cutoff)
        result.append((factors, residual))
    return result, sources


def fixed_prefix(ops):
    U = 100000
    rows, sources = peel(1, U, isqrt(U), ops)
    primes = set(sources)
    counts = Counter()
    ladder = {k: Counter() for k in range(2,7)}
    cutoffs = {}
    for k in ladder:
        z = 1
        while prod([z+1]*k) <= U:
            z += 1
        cutoffs[k] = z
    for x, (small, q) in enumerate(rows, 2):
        if q > 1:
            counts['large_GPF_addresses'] += 1
            if not small:
                primes.add(x)
                counts['large_primes'] += 1
            if sum(e for _,e in small) == 1:
                counts['one_step_semiprimes'] += 1
        full = small + ([(q,1)] if q>1 else [])
        for k,z in cutoffs.items():
            tail = [(p,e) for p,e in full if p>z]
            depth = sum(e for _,e in tail)
            assert max((e for _,e in tail), default=0) <= depth < k
            ladder[k][depth] += 1
    paired = [p for p in primes if 3 <= p <= U//2]
    winners = sum(U-p in primes for p in paired)
    assert (len(paired), winners) == (5132,810) and len(sources) == 65
    assert 7*winners > len(paired) > 6*winners
    assert [counts[key] for key in ('large_GPF_addresses','large_primes','one_step_semiprimes')] == [64181,9527,21233]
    return dict(cutoffs=cutoffs, counts=dict(counts), residual_Omega_histograms=ladder,
                prime_source_max=max(sources), goldbach=[winners,len(paired)])


def sixth_readout(ops):
    bases = (2,3,5,7)
    examples = []
    depths = (0,1,2,3,4,5,6,7,12,13,25)
    for e in depths:
        expected = (e, (2*e+1)%14, (e+5)%8, (3*e+2)%7)
        x = prod(p for p,k in zip(bases,expected) for _ in range(k))
        anchor = factorial_anchor(x)
        T,D = 1,1
        read = []
        for p,depth in zip(bases,expected):
            mark = 0
            groups = 0
            level = 1
            threshold = p
            while threshold<=x:
                q,_ = division(x,threshold,anchor)
                prev,_ = division(x-1,threshold,anchor)
                pulse = q-prev
                mark += pulse
                groups += (level%6==0)*pulse
                threshold += (p-1)*threshold
                level += 1
                ops['Newtonian_stride_pulses'] += 1
            remainder = mark-6*groups
            assert mark==depth and (groups,remainder)==divmod(depth,6)
            T *= prod([p]*groups)
            D *= prod([p]*remainder)
            read.append([p,groups,remainder])
        assert x==prod([T]*6)*D
        examples.append(dict(address=x,absorber=T,depth_five_part=D,sources=read))
    return examples


def centered_clip_examples(ops):
    examples = []
    for p in prime_sources(250):
        if p<5:
            continue
        for d in range(isqrt(p)+3):
            n = p+d
            L = 2*triangular(n-1)+n
            U = L+2*n
            anchor = factorial_anchor(U)
            low,_ = division(L,p,anchor)
            high,_ = division(U,p,anchor)
            assert low==p+2*d+(d*d)//p and high==p+2*d+2+(d*d+2*d)//p
            if d*d+2*d<p:
                assert high-low==2
            if high-low!=2 and len(examples)<5:
                examples.append(dict(p=p,N=n,offset=d,lo_quotient=low,hi_quotient=high))
            ops['centered_source_clip_reads'] += 1
    return examples


def shell_rows(n, ops):
    L = 2*triangular(n-1)+n
    U = L+2*n
    anchor = factorial_anchor(U)
    rows, sources = peel(L,U,n,ops)
    _, h, Y = source_cutoff(n)
    by_core, kinds, higher = {}, Counter(), Counter()
    for x,(small,q) in enumerate(rows,L+1):
        kind = ('smooth' if q==1 else 'prime' if not small else
                'P2_with_large_GPF' if sum(e for _,e in small)==1 else 'P3plus_with_large_GPF')
        kinds[kind] += 1
        if kind=='P3plus_with_large_GPF':
            higher['squarefree' if all(e==1 for _,e in small) else 'repeated'] += 1
        big = [p for p,e in small for _ in range(e) if p>Y]
        if q>1:
            big.append(q)
        assert len(big)<=2
        if len(big)==2:
            p,s = big
            t, rem = division(x,p*s,anchor)
            assert rem==0 and n*t<(n+2)*h*h
            jump = crest(t)-crest(t-1)
            assert all(crest(t*f)-crest(t*f-1)==jump for f in big)
            stat = by_core.setdefault(str(t),dict(distinct=0,square=0,jump=jump))
            stat['square' if p==s else 'distinct'] += 1
            ops['two_large_profiled_addresses'] += 1
    result = dict(N=n,Y=Y,source_count=len(sources),source_max=max(sources),
                  classes=dict(kinds),cores=by_core,higher_multiplicity_split=dict(higher))
    if n==1000:
        ledger = shell(n,sources,set(sources))
        assert ledger['P']==kinds['prime']
        result['receiver']={k:ledger[k] for k in ('T','D','Q','P','R','F','margin')}
    return result


def weights(bound):
    sources = prime_sources(bound)
    # F is the downward-closed set of squarefree prime subsets with product <= bound.
    family = {frozenset(): 1}
    for p in sources:
        family.update({s|{p}: d*p for s,d in family.items() if d*p<=bound})
    inv_phi = {s: Fraction(1,prod(p-1 for p in s)) for s in family}
    G = sum(inv_phi.values())
    lam = {s: (-1 if len(s)%2 else 1)*d*sum(v for a,v in inv_phi.items() if s<=a)/G
           for s,d in family.items()}
    union = Counter()
    for s,ls in lam.items():
        for t,lt in lam.items():
            union[prod(s|t)] += ls*lt
    assert lam[frozenset()]==1 and sum(c/d for d,c in union.items())==1/G
    return {family[s]:v for s,v in lam.items()},union


def flattened_debits(n, ops):
    """Locate addresses by inverting the additive cubic on ordered prime-gap charts."""
    z = isqrt(n)
    L = 2*triangular(n-1)+n
    U = L+2*n
    anchor = factorial_anchor(U)
    rows, sources = peel(L,U,n,ops)
    primes = set(sources)
    y = next((p for p in sources if p<=z and prod([p]*8)>=prod([n+1]*3)),z)
    physical = {key:set() for key in ('R','F','Q')}
    for x,(small,tail) in enumerate(rows,L+1):
        factors = [p for p,e in small for _ in range(e)] + ([tail] if tail>1 else [])
        if len(factors)==3 and factors[0]>z and len(set(factors))>=2:
            physical['R' if len(set(factors))==2 else 'F'].add(x)
        if len(factors)==4 and len(set(factors))==4 and y<factors[0] and factors[2]<=z<factors[3]:
            physical['Q'].add(x)
    predicted = {key:set() for key in physical}
    for t in [1]+[p for p in sources if y<p<=z]:
        low = z+1 if t==1 else t+1
        top = n if t==1 else z
        max_u = min(top-low,isqrt(U//(t*low))-low)
        for u in range(0,max_u+1,2):
            for v in range(u,U//(t*low*(low+u))-low+1,2):
                if (u==0 and v==0) or (t!=1 and (u==0 or v==u)):
                    continue
                b,c = u+v,u*v
                s,parity = divmod(c-b+1,2)
                def band(x):
                    a = triangular(x-1)+s
                    end = a+x+b-1
                    ops['oriented_Cardano_band_reads'] += 1
                    return t*((end-a+1)*(a+end)+parity*(x+b)-b*c)
                left,right = low, min(top-u,isqrt(U//(t*low)))+1
                stop = right
                while left<right:
                    mid = (left+right)//2
                    if band(mid)<=L:
                        left=mid+1
                    else:
                        right=mid
                for x in range(left,stop):
                    addr = band(x)
                    if addr>U:
                        break
                    factors = (x,x+u,x+v)
                    if t!=1 and x+v<=z:
                        continue
                    if all(p in primes for p in factors):
                        assert L<addr==t*prod(factors)<=U
                        key = 'Q' if t!=1 else 'R' if (u==0 or v==u) else 'F'
                        assert addr not in predicted[key]
                        predicted[key].add(addr)
    assert predicted==physical
    return {k:len(v) for k,v in predicted.items()}


def envelope_test(n, bound, ops):
    _,_,Y = source_cutoff(n)
    L = 2*triangular(n-1)+n
    U = L+2*n
    anchor = factorial_anchor(U)
    lam,union = weights(bound)
    def envelope(x):
        total = sum(v for d,v in lam.items() if division(x,d,anchor)[1]==0)
        return total*total
    direct_total, expanded_total = Fraction(), Fraction()
    for t in range(1, U//((Y+1)*(Y+1))+1):
        upper = U//(t*(Y+1))
        direct = Fraction()
        for p in range(Y+1,upper+1):
            low,_ = division(L,t*p,anchor)
            high,_ = division(U,t*p,anchor)
            for q in range(low+1,high+1):
                direct += envelope(p)*envelope(q)
        expanded = Fraction()
        for d,cd in union.items():
            for e,ce in union.items():
                count = 0
                for v in range(Y//d+1,upper//d+1):
                    modulus = t*d*e*v
                    low,_ = division(L,modulus,anchor)
                    high,_ = division(U,modulus,anchor)
                    count += high-low
                    ops['two_axis_clips'] += 1
                expanded += cd*ce*count
        assert direct == expanded
        direct_total += direct
        expanded_total += expanded
    assert direct_total==expanded_total
    return expanded_total


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for certificate generation.')
    ops = Counter()
    prefix = fixed_prefix(ops)
    stored = json.loads(Path(__file__).with_name('receipt_margin.json').read_text())
    reference = {s['N']:s['two_large_sources_by_cofactor'] for s in stored['pointwise_examples']
                 if 'two_large_sources_by_cofactor' in s}
    examples = []
    for n in sorted(set(reference)|{128,1000}):
        result = shell_rows(n,ops)
        cores = result.pop('cores')
        if n in reference:
            assert reference[n] == cores
        if n==1000:
            assert result['classes']==dict(prime=152,P2_with_large_GPF=397,P3plus_with_large_GPF=923,smooth=528)
        ordered = sum(2*r['distinct']+r['square'] for r in cores.values())
        result['two_large_ordered'] = ordered
        if n in (128,394):
            upper = envelope_test(n,5,ops)
            assert ordered<=upper
            result['ordered_envelope_at_5'] = [upper.numerator,upper.denominator]
        examples.append(result)
    for n in range(1,257):
        anchor = factorial_anchor(n)
        for d in range(1,n+1):
            reciprocal(n,d,anchor,ops)
    cubic = {n:flattened_debits(n,ops) for n in (23,394,1000)}
    sixth = sixth_readout(ops)
    centered = centered_clip_examples(ops)
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=dict(ops),prefix=prefix,
                          shells=examples,inverse_cubic_charts=cubic,sixth_absorbers=sixth,
                          centered_quotient_changes=centered),indent=2,sort_keys=True))


if __name__=='__main__':
    main()
