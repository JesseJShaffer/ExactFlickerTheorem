"""Physical PrimeEX peel vs. reverse tiles, with a frozen #171 bank."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import isqrt, prod
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'ReciprocalBands'))
from signed_shell import frozen, pulse, cube_root, floor_root, collect, registers
from placed_replay import cross_read,placed
from board_replay import sweep,band,slide_check,tile_screen


def reverse(n, primes):
    """Return the distinct proper labels on the odd grid, by late-to-early placement."""
    L, U = n*n, n*n+2*n
    labels = [[] for _ in range(2*n)]
    for a in reversed(primes):
        if a == 2:
            continue
        top = U//a
        for d in range(top - (1-top%2), L//a, -2):
            labels[d*a-L-1].append(a)
    return labels


def reverse_price(n, W, b, w, z):
    # TurnReturn.lower_labels_from_head. Only the b-bank is supplied.
    early = frozen(b)
    lower = [p for p in range(w+1,z+1) if all(not pulse(r,p) for r in early)]
    assert W == prod(p for p in early if pulse(p,W))
    L,U=n*n,n*n+2*n
    out,split=set(),set()
    for a,c in combinations(lower,2):
        v=a*c
        d=U//v
        d-=1-d%2
        if d<(b+1)*(b+1) or d>w*w or d*v<=L:
            continue
        if any(pulse(p,d) for p in early):
            continue
        assert all(not pulse(p,d*v) for p in early if pulse(p,W))
        assert L//d < v <= U//d and L//v < d <= U//v
        assert v not in out
        out.add(v)
        # TurnSplit.properSplits on the decoded short coordinate.
        if any(pulse(i,d) for i in range(max(b+1,(d+w-1)//w),isqrt(d-1)+1)):
            split.add(v)
    return out,split


def profile(n, examples):
    L, U = n*n, n*n+2*n
    w, z, b = isqrt(n), cube_root(U), cube_root(n)
    primes = frozen(n)
    cols = reverse(n, primes)
    W = prod(p for p in primes if p <= min(7, b))
    orders = [(floor_root(n,k),floor_root(L,2*k-1)) for k in range(3,8)]
    assert all(h <= y <= w for h,y in orders)
    heads = [p for p in primes if b < p <= w]
    total, degree, single, paired, billed = Counter(),Counter(),Counter(),Counter(),Counter()
    charge = Counter()
    digest = sha256()
    price,split=reverse_price(n,W,b,w,z)
    forward,actual=set(),set()
    table = []
    lane = [Counter(),Counter()]
    for x,high,f in collect(n,primes,pulse):
        if not x%2:
            continue
        t,s = divmod(x,W)
        owners = cols[x-L-1]
        assert owners == [p for p in reversed(f) if p<=n]
        reg = registers(f)
        first = min(f)
        assert (sum(f.values()) == 1) == (not owners)
        Ls = [p for p in owners if w<p<=z]
        Ts = [p for p in owners if z<p]
        V = (1-len(Ls))*(1-len(Ts))
        D = prod(p for p,h in f.items() if p<=w for _ in range(h))
        v = x//D
        F = V if D<=n else 0
        assert D*v == x and V == F+int(D==x)
        assert (F>0) == (D<=n and high==v)
        assert (D<=n) == (n<v)
        if D<=n:
            assert (U//v) - (1-(U//v)%2) == D and L//D < v <= U//D
        R = sum(first>h and all(p<=y for p in owners) for h,y in orders)
        assert R == len(orders) if not owners else R<=1
        if R:
            assert F == 1
        total['root_reads'] += R
        total['root_union'] += int(R>0)
        total['prime'] += int(not owners)
        if first>w:
            assert F == int(not owners)
        if n==210 and first>5:
            table.append((x,f,V))
        if first<=b:
            continue
        # #126 occurrence order and #013/#163 two-way digits, including repeats.
        d,u = 1,x
        for p,a in sorted(f.items()):
            for _ in range(a):
                assert d*u == W*t+s and pulse(p,u)
                assert x%(d*p)==d*(u%p) and x%(u*p)==u*(d%p)
                assert (L%d+d*(L//d%p)+(x-L))%(d*p)==0
                assert all(pulse(m,d)==0 and pulse(m,u)==0 for m in (2,3,5,7) if W%m==0)
                d,u = d*p,u//p
                total['peel'] += 1
        assert d == x and u==1
        live = [p for p in owners if p<=w]
        h = len(live)
        assert h<=2 or not F
        degree[str(h)] += 1
        total['raw'] += V
        total['raw_linear'] += V*h
        if len(Ls)>=2:
            for a,c in combinations(Ls,2):
                dc=x//(a*c)
                if (b+1)*(b+1)<=dc<=w*w:
                    forward.add(a*c)
        total['smooth'] += int(D==x)
        total['smooth_linear'] += h*int(D==x)
        total['J'] += F
        total['active'] += 1
        total['rawquad'] += V*(h-1)*(h-2)//2
        if live:
            billed[min(live)] += F
        for p in live:
            single[p] += F
        for p,q in combinations(sorted(live),2):
            paired[p,q] += F
            if F:
                assert h==2 and D==p*q
                if F>0:
                    assert F==1 and v==high
                else:
                    assert v in price and v not in actual
                    actual.add(v)
                    assert F==-1 and len(Ls)==2 and v==prod(Ls) and not Ts
                name = 'pair_positive' if F>0 else 'pair_negative'
                total[name] += 1
                examples.setdefault(name, dict(n=n,W=W,t=t,r=s,x=x,prime_ex=f,
                    RSC=reg,p=p,q=q,d=D,u=v,rem=x-D*v,late_lower=Ls,late_upper=Ts))
        # Same physical carrier, both chiral rails. Exact Catalan meter loss is bounded
        # by one unit of 1/n² per absolute weight via the pronic square distance.
        j = (x%4)//2
        lane[j]['signed'] += F
        lane[j]['abs'] += abs(F)
        lane[j]['prime'] += int(not owners)
        assert n*n*(x-n*(n+1))*(x-n*(n+1))<=x*x
        digest.update(f'{t} {s} {x} {reg} {D} {v} {V} {F} {R}\n'.encode())

    J = total['J']
    for q in heads:
        raw = single[q]
        early = sum(paired[p,q] for p in heads if p<q)
        assert raw-early == billed[q]
        charge[q] = J-q*billed[q]
        J -= billed[q]
    off = total['J']-sum(single.values())
    on = off+sum(paired.values())
    assert total['prime'] == on == J
    assert total['raw'] == total['J']+total['smooth']
    assert total['root_reads']-total['root_union'] == (len(orders)-1)*on
    assert sum(l['signed'] for l in lane)==total['J']
    assert all(l['abs']<L for l in lane)
    assert forward==price and split==actual and len(actual)==total['pair_negative']
    floor=total['raw']-total['raw_linear']-len(price)
    assert floor<=on
    assert on-floor==total['pair_positive']+len(price)-len(actual)+total['smooth_linear'] - total['smooth']
    result = dict(reciprocal_floor=floor,split_floor=floor+len(price)-len(split),
        split_slots=len(split),return_slots=len(price),n=n,b=b,w=w,z=z,W=W,totals=total,degree=degree,
        EFT_OFF_missing_pairs=off,EFT_OFF_raw_quadratic=total['rawquad'],
        EFT_ON=on,net_pair=sum(paired.values()),first_owner=sum(billed.values()),
        compensation_negative=sum(c<0 for c in charge.values()),
        chiral_mod4_1_3=lane,sha256=digest.hexdigest())
    if table:
        trace = []
        for p in (7,11,13):
            q = 13
            j = sum(V for x,f,V in table)
            dp,dq,dpq = [sum(V*pulse(m,x) for x,f,V in table) for m in (p,q,p*q)]
            step = dict(p=p,J=j,rows=len(table),Dp=dp,D13=dq,C13=j-q*dq)
            if p != q:
                step['Dp13']=dpq
                step['shared']=[x for x,f,V in table if pulse(p*q,x)]
            table=[row for row in table if not pulse(p,row[0])]
            if p != q:
                assert sum(V*(1-q*pulse(q,x)) for x,f,V in table)==j-q*dq+q*dpq-dp
            trace.append(step)
        result['raw_trace']=trace
    cross_read(result)
    result['pronic']=slide_check(n,result['head_only'])
    return result


def run():
    examples = {}
    rows = [profile(n, examples) for n in (6,11,30,49,210,2310,10000,30030,100003,510510)]
    dense=sweep()
    reference={510510:rows[-1]['head_only'],510511:placed(510511)}
    bands=[band(n,shift,reference.get(n) if not shift else None)
           for n in (510510,510511,510512,510513) for shift in (0,n)]
    tiles=tile_screen(510510,13)
    return dict(all_checks_ok=True, dense=dense, section9=bands,tiles=tiles,native_operator_receipts={
        'tile_screen':tiles['both_clear'],
        'projected_sign':sum(r['head_only']['addresses'] for r in rows),
        'single_return_exact':sum(r['head_only']['projection']['credit'] for r in rows),
        'relative_rebound':sum(r['head_only']['projection']['relative']['reference_differences']
                               for r in rows),
        'turn_energy_contacts':sum(r['head_only']['gram']['pairs_single']+
                                r['head_only']['gram']['pairs_double'] for r in rows),
        'turn_energy_floor':len(rows)+dense['last']-dense['first']+1,
        'pronic_slides_and_correction':len(rows)+dense['last']-dense['first']+1,
        'prefix_choice':sum(len(r['head_only']['choice']['chosen']) for r in rows),
        'promotion_from_lower':sum(len(r['head_only']['promotion']) for r in rows),
        'lower_sign_exact':sum(r['head_only']['choice']['lower_sign_checks'] for r in rows),
        'raw_band_compensations':sum(len(r['rows']) for r in bands),
        'dense_shells':dense['last']-dense['first']+1,
        'recursive_tile_signatures':sum(r['totals']['peel'] for r in rows),
        'prime_ex_placements':sum(r['n'] for r in rows),
        'root_orders_3_to_7':len(rows),'compensation_step':2,
        'strike_joint_read':len(rows),
        'loss_injection':sum(r['totals'].get('pair_negative',0) for r in rows),
        'placed_score_exact':sum(r['head_only']['addresses'] for r in rows),
        'next_owner_rebound':sum(len(r['head_only']['head_steps']) for r in rows),
        'reciprocal_floor':len(rows),'split_loss_exact':len(rows)},rows=rows,examples=examples)


if __name__=='__main__':
    assert __debug__
    print(json.dumps(run(), sort_keys=True, indent=2))
