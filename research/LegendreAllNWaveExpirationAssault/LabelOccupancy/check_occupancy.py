"""Compare the clipped signed windows with the exact ordered-pair reads."""
from collections import Counter
from fractions import Fraction as Q
import json
from math import isqrt
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"ComplementPressure"))
from physical import control, frozen, physical


def floor(supply, cost):
    assert cost >= 0
    return max(0, supply-isqrt(cost.numerator//cost.denominator))


def ppm(supply, cost):
    return int(1000000*cost/(supply*supply)) if supply else None


def tick_read(n, z, H, seqs, key_mass, phi):
    # E/2 changes by (u'-u)/2 on the same p. Opposite signs survive here.
    events = Counter()
    sizes = Counter()
    unsigned = Counter()
    diag = same = opposite = edges = 0
    for seq in seqs:
        for a, (l, f) in enumerate(seq):
            events[l] += f
            events[l+H] -= f
            sizes[l] += 1
            sizes[l+H] -= 1
            unsigned[l] += abs(f)
            unsigned[l+H] -= abs(f)
            diag += f*f
            for j in range(a+1,len(seq)):
                r, g = seq[j]
                assert r > l
                if r-l >= H:
                    break
                pair = (H+l-r)*f*g
                same += max(0,pair)
                opposite += max(0,-pair)
                edges += 1
    val = count = occ = abs_val = prev = energy = off = peak = 0
    abs_peak = sign_peak = raw = 0
    for key in sorted(sizes):
        width = key-prev
        raw += width*count*count
        energy += width*val*val
        off += width*abs_val*abs_val
        occ += width*(count>0)
        val += events[key]
        abs_val += unsigned[key]
        count += sizes[key]
        peak = max(peak, count)
        abs_peak = max(abs_peak,abs_val)
        sign_peak = max(sign_peak,abs(val))
        prev = key
    assert val == abs_val == count == 0
    assert H*diag+2*(same-opposite) == energy
    assert H*diag+2*(same+opposite) == off
    assert occ <= (n+H*z)*key_mass
    if phi is not None:
        assert peak <= phi
        assert occ*phi*phi >= off
    return dict(Q=energy,off=off,diagonal=diag,same=same,opposite=opposite,
                forward=same-opposite,edges=edges,occupied=occ,peak=peak,raw=raw,
                abs_peak=abs_peak,sign_peak=sign_peak)


def scaled_read(n,z,cols,seqs,w,supply,E):
    # Retain each signed local square. Shorter columns get shorter widths.
    out = {}
    for divisor in (2,4,8,16):
        tot = off = cuts = 0
        chosen = []
        for p,seq in zip(cols,seqs):
            H = max(1,n//(divisor*p))
            chosen.append(H)
            v = tick_read(n,z,H,[seq],Q(1,p-1),None)
            area = v["occupied"]*(p-1)
            assert area <= n+H*(p-1)
            tot += Q((n+H*(p-1))*v["Q"],H*H)
            off += Q((n+H*(p-1))*v["off"],H*H)
            cuts += Q(area*v["Q"],H*H)
        assert E <= cuts <= tot <= off
        out[str(divisor)] = dict(min_H=min(chosen,default=0),max_H=max(chosen,default=0),
            scaled_ppm=ppm(supply,w*tot),unsigned_ppm=ppm(supply,w*off),
            occupied_ppm=ppm(supply,w*cuts),floor=floor(supply,w*tot))
    return out


def evaluate(n,s,z,T,cols,early,upper,twin,K,widths,mode,tally):
    seqs = []
    charges = {}
    labels = []
    for p, col in cols.items():
        seq = []
        for u,i in col:
            if mode != "lifted" and i in early:
                continue
            e = p+u
            f = 1-upper[i]
            assert e%2 == 0 and abs(f) <= 1
            seq.append((e//2, f*(twin[i] if mode=="twin" else 1)))
            labels.append((e,p))
        charges[p] = sum(f for _,f in seq)
        seqs.append(seq)
    labels.sort()
    for (e,p),(g,r) in zip(labels,labels[1:]):
        assert e < g and ((g-e <= 2*s) == (p==r))
    tally["contact_injection"] += len(labels)
    D = sum(charges.values())
    E = sum((p-1)*c*c for p,c in charges.items())
    theta = max(sum((Q(1,p-1) for p,c in charges.items() if a*c>0),Q(0)) for a in (1,-1))
    assert theta <= K and D*D <= theta*E
    if mode=="twin":
        supply = T["parity_B"]
        assert D == supply
    elif mode=="fixed":
        supply = T["B"]
        assert D == supply-T["P"]
    else:
        supply = T["lift"]
        assert supply-T["P"] <= D
        assert max(0,supply-T["P"])**2 <= K*E
    w = K if mode=="lifted" else theta
    cap = floor(supply,w*E)
    assert cap <= (0 if mode=="twin" else T["P"])
    results = {}
    for H,phi in sorted(widths.items()):
        hphi = None if mode=="twin" else phi
        row = tick_read(n,z,H,seqs,K,hphi)
        if mode=="fixed":
            assert row["diagonal"] <= n
        num = n+H*z
        assert H*H*E <= num*row["Q"]
        if hphi is not None:
            row["slot_saving"] = hphi*hphi*row["occupied"] - row["Q"]
            assert H*H*E+num*row["slot_saving"] <= K*num*num*hphi*hphi
            if 2*H*z<=n and 3*K<=1:
                assert (2*H)**2*E <= 3*n*n*hphi*hphi
            tally["prefix_window_cost"] += 1
        cost = w*num*row["Q"]/(H*H)
        off = w*num*row["off"]/(H*H)
        assert off >= cost
        assert floor(supply,cost) <= cap
        if mode=="twin":
            assert cost >= supply*supply
        if 3*K<=1 and 2*H*z<=n and mode=="fixed":
            assert 2*(H*D)**2 <= n*(H*n+2*row["forward"])
        row.update(floor=floor(supply,cost),off_floor=floor(supply,off),
                   ppm=ppm(supply,cost),off_ppm=ppm(supply,off),
                   full_key_ppm=ppm(supply,K*num*row["Q"]/(H*H)))
        results[str(H)] = row
        tally.update(tent_split=1,short_window_bound=1,signed_mass_cs=1,
                     short_pairs=row["edges"])
    scaled = scaled_read(n,z,cols,seqs,w,supply,E) if n in (80,210,2310,10000,30030,100003,510510) else {}
    return dict(E=E,D=D,scaled=scaled,theta=str(theta),supply=supply,exact_floor=cap,
                exact_ppm=ppm(supply,w*E),windows=results)


def shell(n,tally):
    b,s,z,T,cols,early,upper,twin = physical(n,tally)
    T["lower"] = sum(map(len,early.values()))
    T["upper"] = sum(upper)
    T["mixed"] = sum(len(l)*upper[i] for i,l in early.items())
    T["linear"] = T["b_rows"]-T["lower"]-T["upper"]
    assert T["linear"] + T["mixed"] == T["lift"]
    ps = [p for p in frozen(z) if s<p]
    assert cols.keys() <= set(ps) and b*z <= n
    K = sum((Q(1,p-1) for p in ps),Q(0))
    if n>=256:
        a = s.bit_length()-1
        rate = Q(2,a)+sum(Q(1,a+i) for i in range((a+4)//3))
        assert s*K <= (s+1)*rate
        tally["key_octave_rate"] += 1
    widths = {h:None for h in [4,16,31,b//2,b,s+1] if 1<=h<=s+1}
    mark = phi = 1
    for prime in frozen(b):
        mark *= prime
        phi *= prime-1
        if mark > 2*(s+1):
            break
        widths[mark//2] = phi
    out = dict(n=n,s=s,z=z,b=b,T=T,K=str(K))
    for mode in ["twin","fixed","lifted"]:
        out[mode] = evaluate(n,s,z,T,cols,early,upper,twin,K,widths,mode,tally)
    if n==80:
        examples = []
        for u,i in cols[11]:
            x = n*n+i
            if x in [6457,6479,6523]:
                assert x == 11*u and i not in early
                examples.append(dict(wave=x//30,slot=x%30,x=x,p=11,u=u,
                    remainder=x%11,E=u+11,sign=1-upper[i],offset=i))
        assert [e["sign"] for e in examples] == [1,-1,1]
        out["addressed"] = examples
    return out


def main():
    assert __debug__
    prior = control()
    tally = Counter()
    results = [shell(n,tally) for n in [*range(64,1059),2310,10000,30030,100003,510510]]
    checks = {}
    for mode in ["twin","fixed","lifted"]:
        group = [r[mode] for r in results]
        windows = [g["windows"]["4"] for g in group]
        checks[mode] = dict(
            exact=sum(g["exact_floor"]>0 for g in group),
            signed_four=sum(w["floor"]>0 for w in windows),
            unsigned_four=sum(w["off_floor"]>0 for w in windows),
            best_signed=sum(any(w["floor"]>0 for w in g["windows"].values()) for g in group),
            worst_four=max((w["ppm"],r["n"]) for r,w in zip(results,windows) if w["ppm"] is not None))
    samples = [r for r in results if r["n"] in [64,80,210,2310,10000,30030,100003,510510]]
    print(json.dumps(dict(all_checks_ok=True,control=prior,native_operator_receipts=tally,
                          dense=[64,1058],count=len(results),summary=checks,samples=samples),
                     sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
