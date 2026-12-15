"""Independent physical and transposed readings for the all-stage certificates."""
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt, prod
import json


def pulse(p, x):
    return x//p - (x-1)//p


def frozen(top):
    """#171 extendBankLead with a self-contained square horizon."""
    if top < 2:
        return []
    h = isqrt(top)
    prior = frozen(h)
    out = prior.copy()
    for x in range(h+1, top+1):
        for p in prior:
            if p*p > x:
                out.append(x)
                break
            if pulse(p, x):
                break
        else:
            out.append(x)
    return out


def cube_root(x):
    lo, hi = 0, isqrt(x)+1
    while lo+1 < hi:
        m = (lo+hi)//2
        if m*m*m <= x:
            lo = m
        else:
            hi = m
    assert lo*lo*lo <= x < hi*hi*hi
    return lo


def registers(hits):
    """#026 indexedRSC5Of and both clock readings, including repeated factors."""
    k = j = ell = shared = depth = 0
    for e in hits.values():
        c = min(e % 2, e//2)
        b = e//2-c
        k += e % 2-c
        j += min(1, b)
        ell += c
        shared += min(1, b)*c
        depth += b
    assert k+j+ell-shared == len(hits) and k+2*depth+3*ell == sum(hits.values())
    return k,j,j-shared,ell,ell-shared,shared,depth


class Stage:
    def __init__(self, n):
        self.n = n
        self.head = frozen(40)[:n+1]
        self.W = prod(self.head)
        self.q = frozen(40)[n+1]
        self.prev = max((9*self.head[-1]*self.W+3)//4,4483 if n==3 else 0)
        self.end = (9*self.q*self.q*self.W+3)//4
        self.top = (self.end+2)*self.W-1
        self.z = cube_root(self.top)
        self.y = cube_root(self.top//(self.z+1))
        self.ps = frozen(isqrt(self.top))
        self.bank = self.ps[n+1:bisect_right(self.ps,self.y)]
        self.members = set(self.ps)
        self.ratio = Q(prod(p-1 for p in self.bank),prod(self.bank))
        self.phi = prod(p-1 for p in self.head)
        self.slots, width = [0], 1
        for p in self.head:
            self.slots = [j*width+r for j in range(p) for r in self.slots
                          if not pulse(p,j*width+r)]
            width *= p
        assert width==self.W and len(self.slots)==self.phi
        self.units = set(self.slots)
        assert 2*self.W < (self.z+1)*(self.y+1)

    def fresh(self,t):
        if self.prev>=t*self.head[-1] or t>self.end:
            return False
        s = isqrt(t*self.W)
        return s*s<t*self.W and (t+2)*self.W<=(s+1)*(s+1)

    def grid(self,t):
        """#163 upper-endpoint lift at (a,p). No primality oracle on b."""
        W = self.W
        U = (t+2)*W-1
        rows = []
        for a in self.ps[bisect_right(self.ps,self.y):bisect_right(self.ps,isqrt(U//(self.z+1)))]:
            wave, slot = divmod(U,a)
            # Reverse traversal of the same hyperbola when b has the shorter range.
            upper = min(wave//a,isqrt(U//2))
            if upper<=self.z:
                continue
            if wave//(self.z+1)<upper-self.z:
                for b in range(max(a,(t*W-1)//(a*upper)+1),wave//(self.z+1)+1):
                    if b%W not in self.units:
                        continue
                    for p in range(max(self.z,(t*W-1)//(a*b))+1,min(wave//b,upper,a*b//2)+1):
                        if p in self.members:
                            assert b==wave//p and slot+a*(wave%p)<2*W
                            rows.append((a,p,b))
                continue
            for p in self.ps[bisect_right(self.ps,self.z):bisect_right(self.ps,upper)]:
                b, tail = divmod(wave,p)
                r = slot+a*tail
                assert p*a*b+r==U and b>=a
                if r<2*W and a*b>=2*p and b%W in self.units:
                    rows.append((a,p,b))
        return sorted(rows)

    def physical(self,t):
        """ExactFlicker on both waves, with all source depths and F47 labels."""
        W, L, U = self.W, t*self.W, (t+2)*self.W-1
        left = {i*W+r:i*W+r for i in (t,t+1) for r in self.slots}
        factors = {x:{} for x in left}
        for p in self.ps[len(self.head):bisect_right(self.ps,isqrt(U))]:
            for u in range((L-1)//p+1,U//p+1):
                x = p*u
                if x not in left:
                    continue
                rem = left[x]
                e, power = 0, 1
                while pulse(p,rem):
                    rem //= p
                    power *= p
                    e += 1
                assert e>0 and pulse(power,x) and not pulse(power*p,x)
                factors[x][p] = e
                left[x] = rem
        rows, leaks, tags = [], [], {}
        for x, rem in left.items():
            f = factors[x]
            if rem>1:
                assert rem*rem>U and rem not in f
                f[rem]=1
            assert prod(p for p,e in f.items() for _ in range(e))==x
            tags[x]=registers(f)
            for p in f:
                u = x//p
                if p<=self.z or u<2*p:
                    continue
                cof = f.copy()
                cof[p]-=1
                if not cof[p]:
                    del cof[p]
                if min(cof)>self.y and sum(cof.values())>=2:
                    leaks.append((p,u))
                for a in cof:
                    if self.y<a and a*a<=u:
                        rows.append((a,p,u//a))
        flow = Counter((tags[L+r],tags[L+W+r]) for r in self.slots)
        assert sum(flow.values())==self.phi
        P = sum(m*sum(i[0]==1 and i[1]==i[3]==0 for i in pair) for pair,m in flow.items())
        assert P==sum(x==v for x,v in left.items())
        return P,sorted(rows),sorted(leaks),flow


def profile(s,t):
    assert s.fresh(t)
    P,rows,leaks,flow = s.physical(t)
    assert rows==s.grid(t)
    C,R = len(rows),len(leaks)
    counts = defaultdict(list)
    label_hits = []
    for a,p,b in rows:
        assert s.y<b<(s.y+1)*(s.y+1)
        hits = [q for q in s.bank if pulse(q,b)]
        bit = int(not hits)
        if bit:
            label_hits.append((p,a*b))
        counts[a].append(bit)
    assert sorted(label_hits)==leaks
    lam = s.ratio
    M = C*lam
    mix = sum((Q(sum(L)*(len(L)-sum(L)),len(L)) for L in counts.values()),Q())
    dispersion = C*sum(((sum(L)-len(L)*lam)*(sum(L)-len(L)*lam)/len(L)
                         for L in counts.values()),Q())
    raw = C*sum(((b-lam)*(b-lam) for L in counts.values() for b in L),Q())
    assert dispersion==C*(R-mix)-2*M*R+M*M and raw==dispersion+C*mix
    assert sum((sum(L)-len(L)*lam for L in counts.values()),Q())==R-M
    gap = (P-M)*(P-M)
    assert (R-M)*(R-M)<=dispersion<=raw
    assert (dispersion<gap)==(C*(R-mix)+2*M*(P-R)<P*P)
    return dict(t=t,P=P,C=C,R=R,active=len(counts),margin=P-R,
                mixed=str(mix),dispersion=str(dispersion),main=str(M),
                eft_on=M<P and dispersion<gap,eft_off=M<P and raw<gap,
                F47=sha256(repr(sorted(flow.items())).encode()).hexdigest()),rows


def all_third(s):
    """Different evaluation at every start, by adding the actual p labels to each wave."""
    W = s.W
    comp, buckets = set(), defaultdict(list)
    for p in s.ps[len(s.head):]:
        for u in range(p,s.top//p+1):
            x = u*p
            if x%W not in s.units:
                continue
            comp.add(x)
            if p<=s.z or u<2*p:
                continue
            for a in s.ps[bisect_right(s.ps,s.y):bisect_right(s.ps,isqrt(u))]:
                if pulse(a,u):
                    buckets[x//W].append((a,p,u//a))
    primes = [sum(w*W+r not in comp for r in s.slots) for w in range(1,s.end+2)]
    P, debt, ledger = {}, {}, {}
    for t in range(1,s.end+1):
        if not s.fresh(t):
            continue
        rows = buckets[t]+buckets[t+1]
        C = len(rows)
        cols = defaultdict(list)
        for a,p,b in rows:
            cols[a].append(int(all(not pulse(q,b) for q in s.bank)))
        R = sum(map(sum,cols.values()))
        P[t] = primes[t-1]+primes[t]
        debt[t] = P[t]-R
        T = sum((Q(sum(xs)*sum(xs),len(xs)) for xs in cols.values()),Q())
        M = s.ratio*C
        vals = [P[t]*P[t]-2*M*debt[t]-C*term for term in (T,R)]
        D11 = sum(pulse(s.q,b) for a,p,b in rows)
        assert C-D11<P[t]
        ledger[t] = [P[t],C,R,P[t]>M and vals[0]>0,P[t]>M and vals[1]>0,*vals]
    def trough(t):
        return (t-1 not in debt or debt[t]<debt[t-1]) and (t+1 not in debt or debt[t]<=debt[t+1])
    cuts = [t for t in debt if trough(t)]
    worst = min(cuts,key=lambda t:ledger[t][5])
    witness = next((t for t in cuts if ledger[t][3] and not ledger[t][4]),None)
    misses = [t for t in cuts if not ledger[t][3]]
    chosen = sorted({min(cuts),max(cuts),min(debt,key=debt.get),worst,witness or worst,*misses})
    for t in chosen:
        e,_ = profile(s,t)
        assert ledger[t][:5]==[e[k] for k in ('P','C','R','eft_on','eft_off')]
    return dict(fresh=len(debt),troughs=len(cuts),on=sum(ledger[t][3] for t in cuts),
                off=sum(ledger[t][4] for t in cuts),min_margin=min(debt.values()),
                failed=misses,c11_pass=len(debt),worst=worst,worst_slack=str(ledger[worst][5]),paired_gain=witness),chosen


def support_sweep(s,t):
    """Every distinct legal cut including the terminal bank.
    Two computations use direct divisor weights and the signed lcm matrix.
    The latter is evaluated at the worst trough for all supports.
    """
    f,rows = profile(s,t)
    C,P = f['C'],f['P']
    neighbors = [(k,profile(s,k)[0]['margin']) for k in [t-1,t,t+1] if s.fresh(k)]
    assert all(f['margin']<v if k<t else f['margin']<=v for k,v in neighbors)
    parts = {1:(1,1)}
    for p in s.bank:
        parts.update({m*p:(a*(p-1),-mu) for m,(a,mu) in parts.items()})
    # All factors squarefree, no extra supports beyond the product.
    assert max(parts)==prod(s.bank) and len(parts)==256
    groups_for = {(d,e):prod(p for p in s.bank if pulse(p,d) or pulse(p,e))
                  for d in parts for e in parts} if t==53872 else {}
    G = Q()
    weights = Counter()
    V = prod(p-1 for p in s.bank)
    good,second,proof = [],[],[]
    label = Counter(a for a,p,b in rows)
    for c in sorted(parts):
        phi = parts[c][0]
        G += Q(1,phi)
        for d,(a,mu) in parts.items():
            if pulse(d,c):
                weights[d] += mu*d*(V//phi)
        H = weights[1]
        assert G*V==H
        cols = Counter()
        for a,p,b in rows:
            r = sum(w for d,w in weights.items() if pulse(d,b))
            cols[a] += r*r-H*V
        if t==53872:
            # Independently reconstruct this support and lcm fibers from scratch.
            K = {d:mu*d*sum(V//v for m,(v,_) in parts.items() if m<=c and pulse(d,m))
                 for d,(_,mu) in parts.items() if d<=c}
            assert K==weights
            groups = Counter()
            for d in K:
                for e in K:
                    u = groups_for[d,e]
                    groups[u] += K[d]*K[e]
            assert sum(Q(v,u) for u,v in groups.items())==V*H
            red = Counter({a:-V*H*m for a,m in label.items()})
            for a,p,b in rows:
                red[a]+=sum(v for u,v in groups.items() if pulse(u,b))
            assert red==cols
        square = Q(C,H*H*H*H)*sum(Q(v*v,label[a]) for a,v in cols.items())
        margin = P-Q(C,G)
        slack = margin*margin-square
        if margin>0:
            second.append((slack,c))
            if slack>0:
                good.append(c)
        proof.append((c,str(margin),str(slack)))
    return dict(t=t,P=P,C=C,neighbors=neighbors,rows=rows,passing=good,supports=len(parts),
                best_positive_room=str(max(second)[0]),best_cut=max(second)[1],
                digest=sha256(repr(proof).encode()).hexdigest())


def run():
    import short_column_replay,column_credit_replay,near_replay,remote_replay,fiber_replay,ray_gap_replay
    import grid_replay,transfer_replay,reference_replay,layer_replay
    import label_replay,gram_replay,phase_replay,moments_replay
    import prefix_replay,turn_replay,shift_replay,back_replay,product_replay,ramp_replay,octave_replay,ruler_replay,rank_replay,ray_replay
    backs=back_replay.run(frozen,turn_replay.crest)
    products=product_replay.run(backs,frozen,turn_replay.crest)
    ramps=ramp_replay.run(products,frozen,turn_replay.crest)
    octaves=octave_replay.run(products,frozen,turn_replay.crest)
    rulers=ruler_replay.run(products,frozen,turn_replay.crest)
    ranks=rank_replay.run(rulers,frozen,pulse,cube_root,registers,turn_replay.crest)
    short_cols=short_column_replay.run(frozen,pulse,registers)
    dividends=column_credit_replay.run(frozen,pulse,registers)
    near=near_replay.run(frozen,pulse,registers)
    far=remote_replay.run(frozen,pulse,registers)
    disp=ray_gap_replay.run(frozen,pulse,registers)
    fibers=fiber_replay.run(frozen,pulse,registers)
    layers=layer_replay.run(frozen,pulse,registers)
    grids=grid_replay.run(frozen,pulse,registers,turn_replay.crest)
    transfer=transfer_replay.run(frozen,pulse,registers,turn_replay.crest)
    refs=reference_replay.run(transfer,ranks,pulse,turn_replay.crest)
    moments=moments_replay.run(ranks,frozen,pulse,registers,turn_replay.crest)
    labels=label_replay.run(frozen,pulse,registers,turn_replay.crest)
    grams=gram_replay.run(labels,frozen,pulse,registers,turn_replay.crest)
    phases=phase_replay.run(frozen,pulse,registers,turn_replay.crest)
    rays=ray_replay.run(frozen,pulse,turn_replay.crest,ruler_replay.table())
    shifts=shift_replay.run(frozen,turn_replay.crest)
    prefix=prefix_replay.measure(frozen,pulse)
    turns=turn_replay.replay(pulse,frozen,cube_root,registers)
    report = {}
    for n in (3,4,5):
        s = Stage(n)
        result = dict(W=s.W,z=s.z,y=s.y,end=s.end,ratio=str(s.ratio))
        if n==3:
            result["sweep"], starts = all_third(s)
            result["every_cut"]=[support_sweep(s,t) for t in result["sweep"]["failed"]]
        else:
            starts = [next(t for t in range(i*s.end//32,0,-1) if s.fresh(t)) for i in range(1,33)]
        items = []
        for t in starts:
            row,rs = profile(s,t)
            items.append(row)
            if rs and 'address' not in result:
                a,p,b = rs[-1]
                U = (t+2)*s.W-1
                x = p*a*b
                result['address'] = dict(t=t,U=U,a=a,p=p,b=b,x=x,owner_wave=x//s.W,owner_slot=x%s.W,
                                         cofactor=a*b,U_wave=U//a,U_slot=U%a,phase=(U//a)%p,
                                         hits=[q for q in s.bank if pulse(q,b)])
        result.update(frames=items,on=sum(r['eft_on'] for r in items),off=sum(r['eft_off'] for r in items))
        report[n]=result
    print(json.dumps(dict(mission="P4-LEG-V358B-ALL-N-WAVE-EXPIRATION-OR-LEGENDRE",all_checks_ok=True,source_exchange=turns,cofactor_prefix=prefix,translated=shifts,backward=backs,product_grid=products,ramps=ramps,octaves=octaves,rulers=rulers,rank_matrix=ranks,ray_turns=rays,rank_moments=moments,label_crossings=labels,ordered_gram=grams,reciprocal_phases=phases,layer_reads=layers,short_columns=short_cols,dividends=dividends,near=near,remote=far,displacements=disp,fibers=fibers,grid_reads=grids,owner_transfer=transfer,centered_read=refs,
        native_operator_receipts=dict(short_transposes=len(short_cols["rows"]),equal_division=len(dividends["rows"]),near_matches=len(near["rows"]),far_matches=len(far["rows"]),displacement_pairs=sum(sum(r["counts"]) for r in disp["rows"]),cofactor_gram=len(fibers["rows"]),held_grid=len(grids["rows"]),priced_columns=sum(len(row["columns"]) for row in transfer["rows"]),reference_checks=refs["checked"],layer_checks=sum(len(row["layers"]) for row in layers["rows"].values()),rank_frames=len(moments["rows"]),paired_labels=sum(x["cuts"][1]["labels"] for x in labels["rows"].values()),matched_gram_rows=sum(x["total"]["rows"] for x in grams["rows"].values()),neighbors=sum(x["totals"]["pairs"] for x in phases["rows"].values()),rank_against_column=ranks["verified_earlier_bills"],ray_profiles=sum(map(len,rays["rows"].values())),ruler_rows=len(rulers["rows"]),ramp_cuts=ramps["total_cuts"],octave_shells=octaves["shells"],product_comparisons=products["contrasts"],dyadic_contrasts=backs["covered_contrasts"],dyadic_blocks=backs["tree_blocks"],frozen_origins=shifts["price_windows"],cofactor_prefix=prefix["shell_rows"],crest_height=sum(f["length"] for f in turns),extendBankLead=len(report),indexed_F47=sum(len(v['frames']) for v in report.values()),
            cap2_address_lift=sum(e['C'] for v in report.values() for e in v['frames'])),stages=report),indent=2,sort_keys=True))


if __name__=="__main__":
    assert __debug__
    run()
