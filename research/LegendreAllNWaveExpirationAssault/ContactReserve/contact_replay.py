"""Two-direction clocks, parameterized to test the discrete identities below the analytic onset."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import sys
from frame_replay import families, expose, score_frame

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from replay import pulse, frozen, registers


def rung(n):
    # Largest integer y with y^9 <= n^4, a scaled proxy for the top cut only.
    goal = n*n*n*n
    lo, hi = 0, n+1
    for _ in range(n.bit_length()+1):
        if hi == lo+1:
            break
        v = (lo+hi)//2
        t = v*v*v
        if t*t*t <= goal:
            lo = v
        else:
            hi = v
    assert hi == lo+1
    return lo


def chi(x):
    assert x%2
    return 1 if x%4 == 1 else -1


def window(n, b, y, bank):
    """Square extension (#171), upper strike multiplicities and a second all-divisor read."""
    L, U = n*n, n*n+2*n
    head = [p for p in bank if p<=b]
    address = {x: [] for x in range(L+1+L%2,U+1,2)
               if all(not pulse(p,x) for p in head)}
    labels = [p for p in bank if b<p<=y]
    upper, pre = Counter(), Counter()
    for p in bank:
        if p<=b:
            continue
        u0 = L//p+1
        for u in range(u0+1-u0%2,U//p+1,2):
            x = p*u
            if x in address:
                assert pulse(p,x) and u>n
                if p>y:
                    upper[x] += 1
                else:
                    pre[p] += 1
                    address[x].append(p)
    credit = sum(h-1 for h in upper.values())
    strikes = sum(upper.values())
    total = len(address)
    # LPF on the full head-cleared physical carrier, independent of the
    # upper-strike deletion. Every smaller prime has already had its turn.
    owners = Counter(row[0] for row in address.values() if row)
    assert all(count <= pre[p] for p,count in owners.items())
    assert sum(pre.values()) == sum(map(len,address.values()))
    assert all(not row or row[0]==min(row) for row in address.values())
    for x in upper:
        del address[x]
    assert len(address)+strikes == total+credit

    # This independent check allows every odd divisor, even composite ones.
    # It has no input from the extension above b.
    struck = set()
    for d in range(3,n+1,2):
        u0 = L//d+1
        for u in range(u0+1-u0%2,U//d+1,2):
            struck.add(d*u)
    primes = set(range(L+1+L%2,U+1,2)).difference(struck)
    assert primes == {x for x,columns in address.items() if not columns}
    tags = {}
    lanes = Counter()
    rsc_hash = sha256()
    for x,columns in address.items():
        powers = {}
        v = x
        sig, den = 1, 1
        for p in columns:
            for _ in range(x.bit_length()):
                if not pulse(p,v):
                    break
                v //= p
                sig *= chi(p)
                den *= p*p
                powers[p] = powers.get(p,0)+1
            assert p in powers and not pulse(p,v)
        if v != 1:
            assert v>n
            powers[v] = 1
            sig *= chi(v)
            den *= v*v
        reg = registers(powers)
        tags[x] = reg
        assert reg[2]==reg[1]-reg[5] and reg[4]==reg[3]-reg[5]
        assert max(reg)<=sum(powers.values())
        assert reg[0]+reg[2]+reg[3] == len(powers)
        assert reg[0]+2*reg[-1]+3*reg[3] == sum(powers.values())
        assert sig == chi(x) and den == x*x
        layer = f'P-{reg[0]}' if not reg[1] and not reg[3] else f'RSC-{reg}'
        lanes[layer+'@'+str(x%4)] += sig*chi(x)*x*x//den
        rsc_hash.update(f'{x-L} {x} {powers} {reg} {sig} {den}\n'.encode())
    assert lanes['P-1@1']+lanes['P-1@3'] == len(primes)
    return address, primes, labels, pre, owners, tags, dict(rows=total,upper_hits=strikes,credit=credit,
        window=len(address),primes=len(primes),lanes=lanes,rsc_sha256=rsc_hash.hexdigest())


def tiles(n,W,labels,A,head):
    """#034 unit slots and #163 lift, then compare with an independent address transpose."""
    units = tuple(r for r in range(W)
                  if all(not (pulse(q,W) and pulse(q,r)) for q in head))
    L, U = n*n,n*n+2*n
    actual = {}
    for p in labels:
        for r in units:
            start = (L//p-r)//W + 1
            end = (U//p-r)//W
            col = []
            for t in range(start,end+1):
                x = p*(t*W+r)
                if x not in A:
                    continue
                assert L < x <= U and pulse(p,x)
                assert x%(W*p) == x%p + p*((x//p)%W) == p*r
                assert x//(W*p) == t
                col.append(x)
            if col:
                actual[p,r] = col
    check = defaultdict(list)
    for x,row in A.items():
        for p in row:
            check[p,x//p%W].append(x)
    assert actual == check
    return actual, len(units)


def profile(n, totals, H=6, bank_stop=7):
    b = min(bank_stop,n)
    H = min(H,b)
    Y = max(b,rung(n))
    K = max(b,Y//2)
    bank = frozen(n)
    head = [p for p in bank if p<=b]
    A,primes,labels,pre,owners,tags,report = window(n,b,Y,bank)
    high = {x for x,row in A.items() if any(p>K for p in row)}
    cases = (1,max(2,n//(16*Y)),max(3,n//(4*Y)))
    # Prices use only the pre-window head columns, before reading T or its rims.
    phis = [sum(all(not (pulse(q,W) and pulse(q,r)) for q in head)
                for r in range(W)) for W in range(1,H+1)]
    prices = {}
    for M in cases:
        prefix = 2*M*H*H*K
        suffix = sum(pre[p] for p in labels if p>K)
        all_rulers = 2*M*sum(phis)
        top = 2*M*sum(phis[H//2:])
        shared = 2*M+sum(2*M*v-2*M for v in phis[H//2:])
        prices[M] = (sum(min(owners[p],shared) for p in labels),
                     sum(min(pre[p],shared) for p in labels),prefix+suffix, sum(min(pre[p],all_rulers) for p in labels),
                     sum(min(pre[p],top) for p in labels),
                     sum(min(pre[p],2*M*v) for p in labels for v in phis))
    cuts = families(n,A,tags)
    marks = {name:[set() for _ in cases] for name in cuts}
    lift = [dict(exposed=set(),rims=set(),sum_rims=0,order=[],clipped=0)
            for _ in cases]
    by_ruler = {}
    example = None
    ordered = defaultdict(list)
    for x,row in A.items():
        for p in row:
            ordered[p].append(x)
    # The shared first and last M addresses are present even before slot splitting.
    fronts = [defaultdict(set) for _ in cases]
    for W in range(1,H+1):
        columns, phi = tiles(n,W,labels,A,head)
        totals['lifted_columns'] += len(columns)
        assert phi == phis[W-1]
        if W>H//2:
            for name,groups in cuts.items():
                expose(A,groups,columns,W,cases,marks[name])
        for M, record, front in zip(cases,lift,fronts,strict=True):
            interiors, full_rim, low_rim = set(),set(),set()
            clip = 0
            source = defaultdict(set)
            for (p,r), col in columns.items():
                rim = set(col[:M]+col[-M:])
                assert len(rim) == min(2*M,len(col))
                full_rim.update(rim)
                source[p].update(rim)
                if p<=K:
                    low_rim.update(rim)
                    clip += len(rim)
                interiors.update(col[M:-M])
                if W == H and M == 1 and len(col)>=3 and example is None:
                    a,x,c = col[:3]
                    example = dict(W=W,p=p,cofactor_slot=r,first_three=[a,x,c],
                        offsets=[z-n*n for z in (a,x,c)],cofactors=[z//p for z in (a,x,c)],
                        wave=x//W,slot=x%W,lifted_wave=x//(W*p),lifted_slot=p*r)
            for p,col in ordered.items():
                assert set(col[:M]+col[-M:]) <= source[p]
                if W>H//2:
                    front[p].update(source[p])
            E = set(A).difference(interiors)
            assert E == primes.union(full_rim.difference(interiors))
            assert len(primes)<=len(E)<=len(primes)+2*M*phi*len(labels)
            assert E.difference(primes).difference(high)<=low_rim
            if M*W<=n:
                assert M*W*len(A)<=(n+W)*len(E)
            # A mark exposed on W is exposed on each multiple of W.
            assert all(by_ruler[v,M]<=E for v in range(1,W) if pulse(v,W))
            by_ruler[W,M] = E
            record['exposed'].update(E)
            record['rims'].update(low_rim)
            record['sum_rims'] += len(low_rim)
            record['clipped'] += clip
            record['order'].append(len(E))
    tests = []
    for M, record, front in zip(cases,lift,fronts,strict=True):
        E = record['exposed']
        loss = high.union(record['rims'])
        assert E<=primes.union(loss)
        assert len(loss)<=len(high)+2*M*H*H*K
        on = len(E)-len(loss)
        once = len(E)-len(high)-record['sum_rims']
        off = len(E)-H*len(high)-record['sum_rims']
        assert off<=once<=on<=len(primes)
        assert E == set().union(*(by_ruler[W,M] for W in range(1+H//2,H+1)))
        own, shared, split, clipped, top, repeated = prices[M]
        spent = Counter()
        for x in E-primes:
            p=A[x][0]
            assert x in front[p]
            spent[p]+=1
        bound = 2*M+sum(2*M*v-2*M for v in phis[H//2:])
        assert all(len(col)<=bound for col in front.values())
        assert all(spent[p]<=min(owners[p],len(front[p])) for p in spent)
        assert len(E)-len(primes) <= own <= shared <= top <= clipped <= repeated
        assert len(loss) <= split
        frame_tests = {name:score_frame(A,E,marks[name][len(tests)],groups,owners,bound,primes)
                       for name,groups in cuts.items()}
        tests.append(dict(M=M,frame_tests=frame_tests,source_price=bound,prior_lpf=len(E)-own,prior_common=len(E)-shared,
                          prior_split=len(E)-split,prior_shared=len(E)-clipped,
                          prior_top=len(E)-top,prior_repeated=len(E)-repeated,per_ruler=record['order'],exposed=len(E),loss=len(loss),
            low_rims=len(record['rims']),rim_sum=record['sum_rims'],raw_clips=record['clipped'],
            EFT_ON=on,shared_high_only=once,EFT_OFF=off,exposed_above_primes=len(E)-len(primes),
            exposed_sha256=sha256(str(sorted(E)).encode()).hexdigest()))
    totals.update(shells=1,addresses=len(A),rulers=H,registered_rows=len(A),
                  independent_prime_count=len(primes),chiral_recoveries=len(A),
                  hit_rebate=report['credit'])
    return dict(n=n,b=b,Y=Y,K=K,H=H,high=len(high),example=example,tests=tests,**report)
