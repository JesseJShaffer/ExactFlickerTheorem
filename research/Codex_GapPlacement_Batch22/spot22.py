"""Post-run controls for short square-shell and Goldbach clips.

The prover may call SymPy to propose factors. The receipt verifier calls only
Python integer arithmetic. Neither route reads a source table or a prediction.
"""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from math import factorial, gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAME = HERE / "spot22.json"
ANCHORS = (210, 840, 2310, 4620, 30030, 60060)
SHELLS = tuple(10**k for k in range(7, 12))
WIDTH = 32


def insist(ok, message):
    if not ok:
        raise ValueError(message)


def integer_list(n, arr):
    return all(type(x) is int and x > 0 for x in [n, *(x for pe in arr for x in pe)])


def encoding(x):
    return (json.dumps(x, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()


def shells():
    for s in SHELLS:
        yield s, tuple(range(s*s+1, s*s+1+2*WIDTH, 2))


def banks():
    for k in (20, 21, 22):
        base = factorial(k)
        for native, origin, d in ((False, 10081, 2), (True, 3*base//8+1, 2310)):
            for rail in range(0, 12, 2):
                target = base + rail
                yield k, native, rail, origin, d, tuple(
                    (a, target-a, target+d-a) for a in range(origin, origin+2*WIDTH, 2))


def domain():
    numbers = {x for _, ns in shells() for x in ns}
    numbers.update(x for *_, triples in banks() for triple in triples for x in triple)
    return sorted(numbers)


def certificates(ns):
    from sympy import factorint
    found = {}
    proofs = {}

    def factor(n):
        if n not in found:
            found[n] = sorted((int(p), int(e)) for p, e in factorint(n).items())
        return found[n]

    def certify(p):
        if p in proofs:
            return
        if p == 2:
            proofs[p] = [p, 0, []]
            return
        factors = factor(p-1)
        for ell, _ in factors:
            certify(ell)
        for g in range(2, p):
            if pow(g, p-1, p) == 1 and all(
                gcd(pow(g, (p-1)//ell, p)-1, p) == 1 for ell, _ in factors
            ):
                proofs[p] = [p, g, factors]
                return
        raise ValueError(f'No Lucas witness at {p}')

    composites = []
    for n in ns:
        factors = factor(n)
        for p, _ in factors:
            certify(p)
        if factors != [(n, 1)]:
            composites.append([n, factors])
    return [proofs[p] for p in sorted(proofs)], composites


def verify_factors(n, factors, known):
    insist(integer_list(n, factors), 'nonpositive or noninteger factor')
    ps = [p for p, _ in factors]
    insist(sorted(set(ps)) == ps and all(p in known for p in ps), 'uncertified factor')
    insist(prod(p**e for p, e in factors) == n, 'factor product mismatch')


def read_certificates(primes, composites, ns):
    known = {}
    previous = 0
    for p, g, factors in primes:
        insist(type(p) is int and type(g) is int and p > previous, 'unordered certificate')
        previous = p
        if p == 2:
            insist(g == 0 and not factors, 'malformed base certificate')
        else:
            verify_factors(p-1, factors, known)
            insist(1 < g < p and pow(g, p-1, p) == 1, 'Lucas Fermat witness failed')
            for ell, _ in factors:
                insist(gcd(pow(g, (p-1)//ell, p)-1, p) == 1, 'Lucas order witness failed')
        known[p] = factors
    corpus = {p:[(p,1)] for p in ns if p in known}
    previous = 0
    nums = set(ns)
    for n, factors in composites:
        insist(n in nums and n > previous and n not in corpus, 'composite address mismatch')
        previous = n
        verify_factors(n, factors, known)
        insist(sum(e for _, e in factors) > 1, 'address misclassified as composite')
        corpus[n] = factors
    insist(set(corpus) == nums, 'incomplete address corpus')
    required = {p for factors in corpus.values() for p, _ in factors}
    for p in sorted(known, reverse=True):
        if p in required:
            required.update(ell for ell, _ in known[p])
    insist(required == set(known), 'unexpected proof nodes')
    return corpus


def factor_properties(n, factors):
    lpf = factors[0][0]
    if lpf == n:
        return (True, 0, 'P-A')
    insist(lpf*lpf <= n and n//lpf >= lpf, 'proper LPF missing')
    gpf = factors[-1][0]
    insist(n % gpf == 0 and n//gpf >= lpf, 'invalid extreme cofactor')
    species = 'SQ-A' if any(e > 1 for p, e in factors) else f'pure-P-{len(factors)}'
    return (False, lpf, species)


def check_grid(n, factors, anchor, digest):
    t, r = divmod(n, anchor)
    for p,e in factors:
        for k in range(1, e+1):
            mod = p**k
            u, rem = divmod(n, mod)
            insist(anchor*t+r == mod*u+rem and rem == 0, 'factor pulse quotient mismatch')
            g = gcd(anchor, mod)
            insist(r % g == 0, 'empty phase')
            period = mod//g
            first = ((-r//g)*pow(anchor//g, -1, period)) % period if period > 1 else 0
            insist((t-first) % period == 0, 'prime-power copy phase mismatch')
            digest.update(f'{n},{p},{k},{t},{r},{u},{rem};'.encode())
        insist(n % (p**(e+1)) != 0, 'incorrect pulse depth')


def count_mask(bits):
    return sum(1 << i for i, b in enumerate(bits) if b)


def omc(lower, upper):
    win = sum(l and u for l, u in zip(lower, upper))
    return [len(lower), sum(lower),sum(upper),sum(lower)-win,
            sum(not l and not u for l,u in zip(lower,upper)),win]


def chart_ledgers(s, ns, factors, prop):
    z = isqrt(s)
    owners = [[0]*5 for _ in range(2)]
    for n in ns:
        lane = (n%4)//2
        prime, owner, _ = prop[n]
        if prime:
            owners[lane][0] += 1
        else:
            insist(owner <= s, 'missed square cutoff')
            osign, usign = (owner%4)//2, ((n//owner)%4)//2
            insist(lane == (osign ^ usign), 'cofactor chirality failed')
            owners[lane][1+2*osign+usign] += 1
    charts = []
    for anchor in ANCHORS:
        digest = sha256()
        groups = defaultdict(list)
        for n in ns:
            check_grid(n, factors[n], anchor, digest)
            groups[n//anchor].append(n)
        sums = []
        for lane in (0,1):
            totals = [len(groups),0,0,0,0,0,0,0]
            for group in groups.values():
                local = [n for n in group if (n%4)//2 == lane]
                totals[1] += sum(prop[n][0] for n in local)
                for j, depth in enumerate((2*z,4*z)):
                    head = [n for n in local if prop[n][0] or prop[n][1] > depth]
                    offers = sum(sum(depth < p <= s for p, _ in factors[n]) for n in head)
                    totals[2+j] += max(0,len(head)-offers)
                    totals[4+2*j] += len(head)
                    totals[5+2*j] += offers
            insist(0 <= totals[2] <= totals[3] <= totals[1] == owners[lane][0],
                   'source offers exceed budget')
            sums.append(totals)
        charts.append([anchor,sums,digest.hexdigest()])
    return owners,charts


def bank_aggregate(triples, prop, factors, e, d):
    lb, old, new = [],[],[]
    held = released = reserve = 0
    chiral = [0,0]
    tensor = Counter()
    for a,v,w in triples:
        l, u0, u = prop[a][0], prop[v][0], prop[w][0]
        for t,b in ((e,v),(e+d,w)):
            insist(a+b==t and ((a%4==b%4) == (t%4==2)), 'arm phase mismatch')
        lb.append(l); old.append(u0); new.append(u)
        h = l and u0
        rel = l and not u0 and gcd(v,d)==1
        held += h
        released += rel
        reserve += (h or rel) and u
        if l and u:
            chiral[(a%4)//2] += 1
        tensor[prop[a][2],prop[v][2],prop[w][2],a%4,v%4,w%4] += 1
    before = omc(lb,old); after = omc(lb,new)
    insist(reserve==sum(chiral)==after[-1] and sum(tensor.values())==WIDTH,
           'inconsistent Goldbach reserve')
    hashes = []
    for anchor in (840,2310):
        digest = sha256()
        for triple in triples:
            for n in triple:
                check_grid(n,factors[n],anchor,digest)
        hashes.append(digest.hexdigest())
    masks = [count_mask(x) for x in (lb,old,new)]
    return dict(old_omc=before, new_omc=after, arm_masks=masks,
                chiral_winners=chiral, held_release_reserve=[held,released,reserve],
                pulse_copy_digests=hashes, species_chiral_sha256=sha256(
                    encoding(sorted([list(key)+[cnt] for key,cnt in tensor.items()]))).hexdigest())


def derive(ns, proofs, composites):
    factors = read_certificates(proofs,composites,ns)
    prop = {n:factor_properties(n,factors[n]) for n in ns}
    groups = []
    for s, window in shells():
        insist(all(s*s < n < (s+1)*(s+1) for n in window),'open-shell clipping')
        owner, charts = chart_ledgers(s,window,factors,prop)
        groups.append(dict(s=s,first=window[0],width=WIDTH,owners=owner,charts=charts,
                           prime_mask=count_mask([prop[n][0] for n in window])))
    bank_rows = []
    for k,native,rail,origin,d,triples in banks():
        e = factorial(k) + rail
        insist(all((4*a > e+d)==native and 2*a<=e for a,_,_ in triples), 'bank geometry')
        row = dict(n=k,native=native,rail=rail,origin=origin,d=d,width=WIDTH)
        row.update(bank_aggregate(triples,prop,factors,e,d))
        bank_rows.append(row)
    big = [n for n in ns if n>=2**64]
    return dict(shells=groups,banks=bank_rows,statistics=dict(
        unique_addresses=len(ns),prime_addresses=sum(v[0] for v in prop.values()),
        prime_proof_nodes=len(proofs),composite_addresses=len(composites),
        above_uint64=len(big),above_uint64_primes=sum(prop[n][0] for n in big),
        largest_address=max(ns),largest_prime_address=max(n for n in ns if prop[n][0])))


def verify(data):
    ns = domain()
    result = derive(ns, data['prime_proofs'],data['composite_factorizations'])
    insist(encoding(result)==encoding(data['observations']), 'observation disagrees with proofs')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--replay',action='store_true',help='regenerate all factorizations and proof data')
    mode.add_argument('--verify',action='store_true',help='verify saved certificates with Python integers')
    args=parser.parse_args()
    if args.verify:
        raw=NAME.read_bytes()
        observations=verify(json.loads(raw))
    else:
        ns = domain()
        proofs, composite = certificates(ns)
        data = dict(version=1,prime_proofs=proofs,composite_factorizations=composite,
                    observations=derive(ns,proofs,composite))
        raw=encoding(data)
        observations=verify(json.loads(raw))
        if args.replay:
            insist(NAME.read_bytes()==raw,'byte replay failed')
        else:
            NAME.write_bytes(raw)
    print(json.dumps(observations['statistics'],sort_keys=True))
    print(NAME.name, len(raw), sha256(raw).hexdigest())

if __name__=='__main__':
    main()
