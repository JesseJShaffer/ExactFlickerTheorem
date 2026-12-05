"""Exact shell carrier, late-period fluctuations, pair clips, and cutoff transfer."""
import json
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path

from check_crest_energy import LOG_SCALE, fraction_pair, log_ticks, raster, series_ticks, signed_tick_box, ticks
from check_margin import division, factorial_anchor, prime_sources, shell, triangular
from check_reciprocal_shell import peel, weights
from crest_comparison import BANKS


def floor_root(x, degree):
    low, high = 0, 1
    while prod([high]*degree)<=x:
        high += high
    while low+1<high:
        mid = (low+high)//2
        if prod([mid]*degree)<=x:
            low = mid
        else:
            high = mid
    return low


def as_depth_list(small, residual):
    return tuple(p for p,e in small for _ in range(e)) + ((residual,) if residual>1 else ())


def proper_strike_cofactor(x, p, anchor):
    q,rem = division(x,p,anchor)
    before,_ = division(x-1,p,anchor)
    if p*p<=x and q-before==1:
        assert rem==0 and p<=q
        return q
    return None


def signed_geometry(x, d, q, anchor, ops):
    u,rem = division(x,d,anchor)
    assert (u,rem)==(q,0)
    wave,slot = divmod(x,anchor)
    assert wave*anchor+slot==x==d*q
    a = factorial_anchor(d)
    def quadrant(coords):
        t,r = coords
        points = [coords,(-t,-r)]
        if r:
            points.extend([(t+1,r-a),(-t-1,a-r)])
        assert [t0*a+r0 for t0,r0 in points] == ([t*a+r,-(t*a+r)]*(len(points)//2))
        return points
    d_grid = quadrant(divmod(d,a))
    q_grid = quadrant(divmod(q,a))
    for dt,dr in d_grid:
        for qt,qr in q_grid:
            assert abs((a*dt+dr)*(a*qt+qr))==x
    scale = a*a
    norm = d*d+q*q
    X,Y = Fraction(scale*d,norm),Fraction(scale*q,norm)
    roof = prod([d]*4)+x*x
    assert X==Fraction(scale*d*d*d,roof) and Y==Fraction(scale*x*d,roof)
    radius = X*X+Y*Y
    assert radius*radius==Fraction(scale*scale,x)*X*Y
    assert (scale*X/radius,scale*Y/radius)==(d,q)
    assert (radius>Fraction(scale*scale,1+x*x))==(d>1 and q>1)
    ops['lemniscate_quotient_pairs'] += 1
    ops['four_quadrant_pairs'] += len(d_grid)*len(q_grid)
    return dict(address=x,t_wave=wave,r_slot=slot,divisor=d,u_cof=q,rem=rem,axis_anchor=a,
                factor_grid=d_grid,cofactor_grid=q_grid,inverted=[fraction_pair(X),fraction_pair(Y)])


def shell_carrier(n, ops, detail=True):
    L = 2*triangular(n-1)+n
    U = L+2*n
    A = factorial_anchor(U)
    z = isqrt(n)
    b = floor_root(U,3)
    nominal = floor_root(L,3)
    late_threshold = floor_root(prod([n]*9),8)
    rows, sources = peel(L,U,n,ops)
    primes = set(sources)
    cut = Counter()
    losses = Counter()
    native_old = Counter()
    cofactor_logs = defaultdict(dict)
    f_rows = set()
    p3_samples = []
    nominal_cube = []
    second_pass = Counter()
    second_examples = {}
    moments = Counter()
    norm_examples = {}
    for x,(small,residual) in enumerate(rows,L+1):
        factors = as_depth_list(small,residual)
        owner = factors[0]
        depth = len(factors)
        if owner>z:
            kind = ('P' if depth==1 else 'P2' if depth==2 else
                    'cube' if len(set(factors))==1 else 'R' if len(set(factors))==2 else 'F')
            assert depth<=3
            native_old[kind] += 1
            if detail:
                exponents = small + ([(residual,1)] if residual>1 else [])
                assert len(exponents)==len(set(factors))
                tau = prod(e+1 for _,e in exponents)
                unitary = 1 << len(exponents)
                raw_moment = (tau-2)*(tau-4)
                unitary_moment = (unitary-2)*(unitary-4)
                assert unitary_moment==(24 if kind=='F' else 0)
                assert raw_moment==(24 if kind=='F' else 8 if kind=='R' else 0)
                moments['tau_moment'] += raw_moment
                moments['unitary_moment'] += unitary_moment
                # All sources on this head-clear carrier are odd.
                gaussian = prod(e+1 if p%4==1 else 1-e%2 for p,e in exponents)
                if kind=='F':
                    moments['triprimes_visible_to_norm'] += bool(gaussian)
                    moments['triprimes_invisible_to_norm'] += not gaussian
                label = f'{kind}_{"visible" if gaussian else "invisible"}'
                if n==1000 and label not in norm_examples:
                    pairs = []
                    for a in range(isqrt(x//2)+1):
                        b0 = isqrt(x-a*a)
                        if a*a+b0*b0==x:
                            pairs.append([a,b0])
                    assert sum(4 if a==0 or a==b0 else 8 for a,b0 in pairs)==4*gaussian
                    norm_examples[label] = dict(address=x,source_depths=exponents,
                                                r2_over_4=gaussian,pairs=pairs)
            if kind=='F':
                f_rows.add(x)
            if depth>1 and detail:
                assert small and small[0][0]==owner
                if small[0][1]>1:
                    second_pass['repeated_first_owner'] += 1
                    assert kind in ('cube','R')
                else:
                    c = proper_strike_cofactor(x,owner,A)
                    assert c is not None
                    root = isqrt(c)
                    first = next((a for a,_ in small[1:] if a<=root),None)
                    incomplete = root*root<c
                    assert (first is not None and incomplete)==(kind=='F')
                    if first is None:
                        assert kind=='P2'
                        second_pass['no_proper_second_strike'] += 1
                    else:
                        q = proper_strike_cofactor(c,first,A)
                        assert q is not None and owner<first<=q and (first<q)==incomplete
                        label = 'incomplete_with_strike' if incomplete else 'complete_root_with_strike'
                        second_pass[label] += 1
                        second_examples.setdefault(label,dict(address=x,owner=owner,cofactor=c,
                                cofactor_root=root,root_remainder=c-root*root,second_source=first,terminal=q))
            if owner<=b:
                d,rem = division(x,owner,A)
                assert not rem and d>=owner
                losses[owner] += 1
            else:
                assert depth in (1,2)
                cut['rotor_i' if depth==1 else 'rotor_minus_1'] += 1
                if depth==2:
                    assert b<owner<=n<residual
                    assert owner*residual==x
                    cut['late_outer' if residual>late_threshold else 'medium_outer'] += 1
            if depth>=3 and owner>nominal:
                assert len(set(factors))==1
                nominal_cube.append(x)
        if detail and residual>late_threshold:
            j,rem = division(x,residual,A)
            assert not rem and j<=n<residual
            point = signed_geometry(x,j,residual,A,ops)
            if j>1:
                if len(p3_samples)<3:
                    p3_samples.append(point)
                a,c = log_ticks(residual)
                clears_head = owner>z
                assert not clears_head or (depth==2 and owner==j)
                cell = cofactor_logs[j].setdefault((residual%4,clears_head),[0,0])
                cell[0] += a
                cell[1] += c
            else:
                cut['prime_trivial_lobe'] += 1
    ledger = shell(n,sources,primes)
    assert ledger['P']==native_old['P']==cut['rotor_i']
    assert (ledger['F'],ledger['R'])==(native_old['F'],native_old['R'])
    assert ledger['T']==sum(native_old.values())==sum(losses.values())+cut['rotor_i']+cut['rotor_minus_1']
    assert ledger['D']==native_old['P2']+native_old['cube']+2*native_old['R']+3*native_old['F']
    assert cut['rotor_minus_1']==cut['late_outer']+cut['medium_outer']
    gained = ledger['R']+2*ledger['F']+ledger['Q']
    assert ledger['margin']+gained==cut['rotor_i']
    if detail:
        assert moments['tau_moment']==24*ledger['F']+8*ledger['R']
        assert moments['unitary_moment']==24*ledger['F']
        assert (moments['triprimes_visible_to_norm']+moments['triprimes_invisible_to_norm'])==ledger['F']
    ops['first_owner_removal_rows'] += sum(losses.values())
    result = dict(N=n,top=U,anchor=A,cube_cutoff=b,nominal_cutoff=nominal,cutoff_cube_leaks=nominal_cube,
                  cutoff_loss=sum(losses.values()),cutoff_owner_count=len(losses),
                  old_counts=dict(native_old),raised_counts=dict(cut),
                  old_margin=ledger['margin'],new_margin=cut['rotor_i'],old_Q=ledger['Q'],
                  credit_recovered=gained,late_threshold=late_threshold,examples=p3_samples,
                  first_strike_cofactor=dict(second_pass),second_strike_examples=second_examples,
                  moments=dict(moments),gaussian_norm_examples=norm_examples)
    return result,cofactor_logs,sources,f_rows


def pair_clip_test(n, sources, true_addresses, level, ops):
    """Keep the first two prime labels and expand the last-coordinate square majorant."""
    L = 2*triangular(n-1)+n
    U = L+2*n
    A = factorial_anchor(U)
    z = isqrt(n)
    primes = set(sources)
    _,union = weights(level)
    exact_grid = Counter()
    per_owner = []
    seen = set()
    pair_choices = 0
    odd_slots = 0
    clipped_grid = Counter()
    material = []
    for p in sources[bisect_right(sources,z):bisect_right(sources,floor_root(U,3))]:
        start = bisect_right(sources,p)
        finish = bisect_right(sources,isqrt(U//p))
        sliced = Counter()
        smooth_lo = smooth_hi = 0
        for s in sources[start:finish]:
            t = p*s
            low,lrem = division(L,t,A)
            high,hrem = division(U,t,A)
            assert t*(high-low)-2*n==lrem-hrem
            pair_choices += 1
            for e in union:
                u,_ = division(U,e*t,A)
                v,_ = division(L,e*t,A)
                sliced[e] += u-v
            b,c = divmod(2*n*LOG_SCALE,t)
            smooth_lo += b
            smooth_hi += b+bool(c)
            clip_low,clip_high = max(s,low),min(n,high)
            if clip_low>=clip_high:
                continue
            assert n<t and 2*t>U-L
            q = 2*((clip_high-1)//2)+1
            if q<=clip_low:
                continue
            assert q-2<=clip_low
            odd_slots += 1
            for e in union:
                if e%2:
                    top,_ = division(clip_high,e,A)
                    bottom,_ = division(clip_low,e,A)
                    clipped_grid[e] += (top+1)//2-(bottom+1)//2
            if q in primes:
                x = t*q
                assert x not in seen and (q-s)%2==0
                seen.add(x)
                mid,radius = (s+q)//2,(q-s)//2
                assert mid*mid-radius*radius==s*q
                root = isqrt(s*q)
                assert s<=root and root*root<s*q
                u,v = s-p,q-p
                b,c = u+v,u*v
                shift,parity = divmod(c-b+1,2)
                a = triangular(p-1)+shift
                end = a+p+b-1
                assert (end-a+1)*(a+end)+parity*(p+b)-b*c==x
                ops['physical_MUR_triple_hits'] += 1
        exact_grid.update(sliced)
        if finish>start:
            per_owner.append((sliced[1]*LOG_SCALE-smooth_hi,sliced[1]*LOG_SCALE-smooth_lo))
            material.append([p,sliced[1]])
    assert seen==true_addresses
    bound = sum(union[e]*mass for e,mass in exact_grid.items())
    clipped_bound = sum(union[e]*mass for e,mass in clipped_grid.items())
    assert clipped_grid[1]==odd_slots and len(seen)<=clipped_bound<=bound
    ops['pair_clip_union_reads'] += pair_choices*len(union)
    net = [sum(box[i] for box in per_owner) for i in range(2)]
    absolute_upper = sum(max(abs(a),abs(b)) for a,b in per_owner)
    return dict(least_two_pairs=pair_choices,exact_F=len(seen),three_pair_incidences=3*len(seen),
                square_majorant=fraction_pair(bound),support_level=level,clipped_cofactor_count=exact_grid[1],
                distinct_ordered_odd_slots=odd_slots,clipped_square_majorant=fraction_pair(clipped_bound),
                signed_cross_slice_floor_error=ticks(net,LOG_SCALE),
                separate_absolute_floor_error_upper=ticks([absolute_upper]*2,LOG_SCALE)[1],
                first_slice_counts=material[:5])


def wave_projection(n, q0, cofactor_logs, W, bank, ops):
    den,entries = bank
    L,U = n*n,n*(n+2)
    low = floor_root(n,200)+1
    high = U//(q0+1)
    end_complete = min(high,L//q0)
    jumps = raster(entries,max(W,high))
    heights = [0]
    for a in jumps[1:W+1]:
        heights.append(heights[-1]+a)
    assert heights[-1]==0
    span = max(heights)-min(heights)
    boxes = defaultdict(lambda:[0,0,0,0])
    live = []
    channels = {k:[0,0] for k in ('split','inert','head_clear_P2','head_hit')}
    for j in range(low,high+1):
        weight = jumps[j]
        if not weight:
            continue
        wave,_ = divmod(j-1,W)
        mass = [0,0]
        for (residue,clears_head),logs in cofactor_logs.get(j,{}).items():
            a,b = signed_tick_box(weight,logs)
            assert residue in (1,3)
            chiral = channels['split' if residue==1 else 'inert']
            owner = channels['head_clear_P2' if clears_head else 'head_hit']
            for cell in (mass,chiral,owner):
                cell[0] += a
                cell[1] += b
        # The continuous shift is used only for the deterministic drift.
        length = max(0,Fraction(U,j)-max(q0,Fraction(L,j)))
        drift = length*weight*LOG_SCALE
        a,b = drift.__floor__(),drift.__ceil__()
        box = boxes[wave]
        box[0] += mass[0]
        box[1] += mass[1]
        box[2] += a
        box[3] += b
        live.append((weight,mass[1]))
    full_wave_ids = [t for t in range((high-1)//W+1) if low<=t*W+1 and (t+1)*W<=end_complete]
    full = set(full_wave_ids)
    for t in full_wave_ids:
        # Exact Abel telescope on a full period. The right endpoint height is zero.
        g = [Fraction(2*n,t*W+r) for r in range(1,W+2)]
        direct = sum(jumps[t*W+r]*g[r-1] for r in range(1,W+1))
        abel = sum(heights[r]*(g[r-1]-g[r]) for r in range(1,W+1))
        assert direct==abel and abs(direct)<=span*(g[0]-g[-1])
        assert boxes[t][2]<=direct*LOG_SCALE<=boxes[t][3]
        ops['complete_Abel_wave_slots'] += W
    signed = [sum(b[i] for b in boxes.values()) for i in (0,1)]
    assert signed==[channels['split'][i]+channels['inert'][i] for i in (0,1)]
    assert signed==[channels['head_clear_P2'][i]+channels['head_hit'][i] for i in (0,1)]
    deterministic = [sum(b[i] for b in boxes.values()) for i in (2,3)]
    tile_upper = deterministic[1]+sum(max(0,b[1]-b[2]) for b in boxes.values())
    position, pair_upper = 0,0
    while position<len(live):
        a,v = live[position]
        if position+1<len(live) and a*live[position+1][0]<0:
            pair_upper += max(0,v+live[position+1][1])
            position += 2
        else:
            pair_upper += max(0,v)
            position += 1
    assert signed[1]<=min(tile_upper,pair_upper)
    norm = n*den*LOG_SCALE
    ops['signed_late_cofactor_cells'] += len(live)
    data = []
    for t,box in sorted(boxes.items()):
        fluctuation = [box[0]-box[3],box[1]-box[2]]
        data.append([t,t in full,ticks(box[:2],norm),ticks(box[2:],norm),ticks(fluctuation,norm)])
    return dict(full_waves=len(full),all_waves=len(boxes),signed_ticks=ticks(signed,norm),
                smooth_ticks=ticks(deterministic,norm),wave_upper_ticks=ticks([tile_upper]*2,norm)[1],
                pair_upper_ticks=ticks([pair_upper]*2,norm)[1],segments=data,
                signed_channels={k:ticks(v,norm) for k,v in channels.items()})


def scale_defects(ops):
    sources = prime_sources(1400)
    frames = (11,23,89,113,293,523,887,1327)
    stats = []
    def defect(n, scale, row):
        low,high = log_ticks(row['top'])
        # Absolute deficit against the reference drift 2N, using the full species margin.
        lo = max(0,2*n*LOG_SCALE-row['old_margin']*high)
        hi = max(0,2*n*LOG_SCALE-row['old_margin']*low)
        return ticks([lo,hi],scale*LOG_SCALE)
    for p in frames:
        q = sources[bisect_right(sources,p)]
        bands = []
        for n in range(p,q):
            assert sources[bisect_right(sources,n)-1]==p
            row,_,_,_ = shell_carrier(n,ops,False)
            bands.append((n, defect(n,p,row),defect(n,factorial_anchor(p),row)))
        stats.append(dict(frame=[p,q],worst_frame_scale_ticks=[max(b[1][i] for b in bands) for i in (0,1)],
                          worst_factorial_scale_ticks=[max(b[2][i] for b in bands) for i in (0,1)],
                          checked_shells=len(bands)))
    rungs = []
    prior = 1
    for k in range(2,9):
        anchor = prior*k
        if k>=4:
            rows = []
            for n in range(anchor-2,anchor+3):
                row,_,_,_ = shell_carrier(n,ops,False)
                rows.append([n,factorial_anchor(n),defect(n,factorial_anchor(n),row)])
            rungs.append(dict(k=k,anchor=anchor,window=rows))
        prior = anchor
    assert any(a['worst_frame_scale_ticks'][1]<b['worst_frame_scale_ticks'][0]
               for a,b in zip(stats,stats[1:]))
    return dict(perfect_frames=stats,factorial_promotion_windows=rungs)


def smooth_density_model():
    # Directed rectangles of 4*log(u)/(1+u) on [1,2].
    cells = 4096
    lower = upper = 0
    for j in range(cells):
        lo,_ = series_ticks(j,2*cells+j)
        _,hi = series_ticks(j+1,2*cells+j+1)
        lower += (4*lo)//(2*cells+j+1)
        upper += -((-4*hi)//(2*cells+j))
    return dict(rectangles=cells,coefficient_ticks=ticks([lower,upper],LOG_SCALE))


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for certificate generation.')
    ops = Counter()
    receipt = Path(__file__).with_name('receipt_bareiss_crests.json')
    banks = dict(BANKS)
    variational_banks = json.loads(receipt.read_text())['banks']
    for label in ('30030_17','510510_19'):
        extra = variational_banks[label]
        banks[extra['period']] = (extra['coefficient_denominator'],
                                 {int(d):b for d,b in extra['coefficient_numerators'].items()})
    samples = {}
    for n in (1000,4000,14400,48925,100000):
        data,logs,sources,addresses = shell_carrier(n,ops)
        data['pair_cover'] = pair_clip_test(n,sources,addresses,11,ops)
        data['waves'] = {W:wave_projection(n,data['late_threshold'],logs,W,b,ops) for W,b in banks.items()}
        log_box = log_ticks(data['top'])
        debit = 2*data['old_counts'].get('F',0)+data['old_Q']
        clipped_debit = 2*Fraction(*data['pair_cover']['clipped_square_majorant'])+data['old_Q']
        data['log_weight_over_N'] = dict(original=ticks(signed_tick_box(debit,log_box),n*LOG_SCALE),
                raised_semiprime=ticks(signed_tick_box(data['raised_counts']['rotor_minus_1'],log_box),n*LOG_SCALE),
                clipped_pair_plus_exact_Q=ticks(signed_tick_box(clipped_debit,log_box),n*LOG_SCALE))
        samples[n] = data
    # 7^3 in the shell at N=18 exposes the distinction between the two cube cutoffs.
    guard,_,_,_ = shell_carrier(18,ops,False)
    assert guard['cutoff_cube_leaks']==[343]
    scale = scale_defects(ops)
    print(json.dumps(dict(all_checks_ok=True,native_operator_receipts=dict(ops),shells=samples,
                          nominal_cube_guard=guard,scale_defect=scale,
                          triprime_unit_density_model=smooth_density_model(),tick_denominator=1_000_000),
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
