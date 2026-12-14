"""Full-period #010/#016/#163 lifts. Histograms are outputs, never inputs."""
from collections import Counter
from functools import cache
from multiprocessing import Pool
from itertools import accumulate
from math import prod


def pulse(q, x):
    return x//q - (x-1)//q


def strike(q, k):
    return pulse(q, 6*k-1) or pulse(q, 6*k+1)


def stages(stop=41):
    bank, w = [2], 2
    while bank[-1] < stop:
        k = 2
        while any(pulse(q, k) for q in bank):
            k += 1
        assert k <= w+1
        bank.append(k)
        w *= k
    return bank[2:]


@cache
def rails(q):
    hits = frozenset(k for k in range(1,q+1) if strike(q,k))
    m = (q+1)//6
    assert hits == {m,q-m} and len(hits)==2
    assert all(strike(q,k)==int((6*k-1)%q==0 or (6*k+1)%q==0) for k in range(1,q+1))
    return hits


def classify(a,b):
    return 0 if not a+b else 1 if a+b==1 else 2 if a and b else 3


def lift(gaps, q):
    # Gaps start at center 0 and land on 1..W, including the closing seam W.
    live, lengths = bytearray(), bytearray()
    k = total = size = 0
    W = sum(gaps)
    for j in range(q):
        for g in gaps:
            k += g
            total += g
            size += 1
            if not strike(q,k):
                live.append(total)
                lengths.append(size)
                total = size = 0
        assert k == W*(j+1) and divmod(k-1,W)==(j,W-1)
    assert not size and len(live)==(q-2)*len(gaps) and sum(lengths)==q*len(gaps)
    return bytes(live),bytes(lengths)


def physical(gaps, lengths):
    """Read actual adjacent and lag-two pairs from child cuts."""
    c = [Counter() for _ in range(4)]
    b = [Counter() for _ in range(5)]
    x,y = gaps[-2:]
    a,m = lengths[-2:]
    for z,t in zip(gaps,lengths):
        c[classify(m-1,t-1)][y,z] += 1
        if a==t==1:
            j = 0 if m==1 else 1 if m==2 else 4
        elif m==1 and a+t==3:
            j = 2
        else:
            j = 3 if a>1 and t>1 else 4
        b[j][x,z] += 1
        x,y,a,m = y,z,m,t
    assert sum(b,Counter()) == Counter(zip(gaps,gaps[2:]+gaps[:2]))
    return c,b


def cross_lag(gaps, q, buckets):
    """Independent count on four lifted endpoints including multiplicity e4."""
    triples = Counter(zip(gaps,gaps[1:]+gaps[:1],gaps[2:]+gaps[:2]))
    W = sum(gaps)
    bank = [set(j for j in range(q) if strike(q, j*W+q+d)) for d in range(q)]
    assert all(len(mask)==2 for mask in bank)
    zero, mid = Counter(),Counter()
    for (x,y,z),count in triples.items():
        A,B,C,D = [bank[d%q] for d in (0,x,x+y,x+y+z)]
        excess = 8-len(A|B|C|D)
        assert 0<=excess<=6
        zero[x,z] += count*(q+excess-8)
    # Independently count lag-three sources becoming lag two by a middle deletion.
    words = Counter(zip(gaps,gaps[1:]+gaps[:1],gaps[2:]+gaps[:2],gaps[3:]+gaps[:3]))
    for (x,y,z,t),count in words.items():
        A,B,C,D,E = [bank[d%q] for d in (0,x,x+y,x+y+z,x+y+z+t)]
        mid[x,t] += count*len(C-A-B-D-E)
    assert zero==buckets[0] and mid==buckets[1]
    return len(triples),len(words)


def orbit_tables(W, qs):
    """Each bit is an actual lifted wave index. Both arms use the same index.
    Up to two prefix promotions occupy the first mask. The final lift uses
    a separate mask, cyclically permuted for each prefix by #163."""
    p = qs[-1]
    prefix = prod(qs[:-1])
    assert len({W*j%prefix for j in range(prefix)})==prefix
    assert len({W*prefix*j%p for j in range(p)})==p
    @cache
    def visible(d):
        return sum(1<<j for j in range(prefix)
                   if all(not strike(q,prefix+W*j+d) for q in qs[:-1]))
    taken = [sum(1<<j for j in range(p) if strike(p,p+W*prefix*j+d)) for d in range(p)]
    assert visible(0).bit_count()==prod(q-2 for q in qs[:-1])
    assert all(m.bit_count()==2 for m in taken)
    return visible, taken


_TAPE = b''
def init_tape(gaps):
    global _TAPE
    _TAPE = gaps


def part(job):
    """Disjoint phase rectangles, anchored at the first of three live sites.
    Every transition either hits in the prefix, hits at the last step, or
    reaches the next live endpoint. Keep separate left/right deletion counts.
    Five is only a memoization key length. Spill past it until the set is empty.
    """
    W, qs, lo, hi = job
    data = _TAPE
    p = qs[-1]
    visible, taken = orbit_tables(W,qs)
    cols = [Counter() for _ in range(4)]
    seed = [(visible(0),((1<<p)-1)^taken[0],0,0,0)]
    def advance(states,d,reps):
        ok = visible(d)
        gone = taken[d%p]
        out = []
        add = out.append
        for old,now,x,a,b in states:
            masked = old & ~ok
            if masked:
                add((masked,now,x,a,b))
            offered = old & ok
            if offered:
                struck = now & gone
                if struck:
                    add((offered,struck,x,a+1,b) if not x else (offered,struck,x,a,b+1))
                keep = now ^ struck
                if keep:
                    if x:
                        cols[classify(a,b)][x,d-x] += reps*offered.bit_count()*keep.bit_count()
                    else:
                        add((offered,keep,d,a,b))
        return out
    keys = Counter(data[i:i+5] for i in range(lo,hi))
    rem = {}
    for key,reps in keys.items():
        states = seed
        for d in accumulate(key):
            states = advance(states,d,reps)
            if not states:
                break
        if states:
            rem[key] = (d,states)
    spills = sum(keys[k] for k in rem)
    max_read = 5
    if spills:
        for i in range(lo,hi):
            rest = rem.get(data[i:i+5])
            if rest:
                d,states = rest
                at = i+5
                while states:
                    d += data[at%(len(data)-5)] if at>=len(data) else data[at]
                    at += 1
                    states = advance(states,d,1)
                max_read = max(max_read,at-i)
    return cols,spills,max_read


def promoted(gaps, qs, workers=6):
    n = len(gaps)
    tape = gaps+gaps[:5]
    W = sum(gaps)
    jobs = [(W,qs,n*i//workers,n*(i+1)//workers) for i in range(workers)]
    cols = [Counter() for _ in range(4)]
    with Pool(workers,initializer=init_tape,initargs=(tape,)) as pool:
        parts = pool.map(part,jobs)
    for channels,_,_ in parts:
        for target,source in zip(cols,channels):
            target.update(source)
    assert sum(sum(c.values()) for c in cols) == n*prod(p-2 for p in qs)
    return cols,dict(spills=sum(t[1] for t in parts),max_base_gaps_read=max(t[2] for t in parts))


def parent_reads(X,W,p):
    """Independent middle-residue and absolute left-copy counts, incl. p=41."""
    A = rails(p)
    a = 2*min(A)
    assert sorted((W*j)%p for j in range(p))==list(range(p))
    # Take k=p (one-based), unroll consecutive gaps across wave boundaries.
    cuts = [set(j for j in range(p) if strike(p, p+W*j+d)) for d in range(p)]
    assert all(len(s)==2 for s in cuts)
    c0,excess,c2,two = [Counter() for _ in range(4)]
    for (x,y),n in X.items():
        L,M,R = cuts[0],cuts[x%p],cuts[(x+y)%p]
        e = 6-len(L|M|R)
        assert 0<=e<=4
        i,j = len((L&R)-M),len(M-L-R)
        # A common outer strike has either identical or opposite arms.
        h = (x+y)%p
        assert len(L&R)==2*int(h==0)+int(h in (a,p-a))
        assert i==sum((r+x)%p not in A and (r+x+y)%p in A for r in A)
        assert j==sum((r-x)%p not in A and (r+y)%p not in A for r in A)
        assert 0<=i<=2 and 0<=j<=2
        c0[x,y] = n*(p+e-6)
        if e:
            excess[x,y] = n*e
        if i:
            c2[x,y] = n*i
        if j:
            two[x,y] = n*j
    return c0,excess,c2,two


def addressed_event(gaps,p):
    """One real incoming strike with exact lift, offsets and rail quotients."""
    W = sum(gaps)
    middle = 0
    turns = []
    for i,x in enumerate(gaps):
        middle += x
        y = gaps[(i+1)%len(gaps)]
        for j in range(1,p):
            center = middle+j*W
            points = (center-x,center,center+y)
            if [strike(p,k) for k in points] != [0,1,0]:
                continue
            assert divmod(center-1,W)==(j,middle-1)
            assert divmod(center-1,W*p)==(j//p,middle-1+W*(j%p))
            for k in points:
                assert not any(strike(q,k) for q in stages(p)[:-1])
                arms = [6*k-1,6*k+1]
                reads = [dict(address=v,quotient=v//p,remainder=v%p,pulse=pulse(p,v)) for v in arms]
                turns.append(dict(k=k,arms=reads))
            return dict(W=W,p=p,t_wave=j,r_slot=middle-1,i=i,x=x,y=y,points=turns)
    raise AssertionError("no isolated merge")

