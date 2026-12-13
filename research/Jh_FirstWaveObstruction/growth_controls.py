"""Independent controls on tight partial heads, indexed F47, promotion and shell fit."""
from collections import Counter
from math import isqrt
import probe_native_wave_turnover as native


def trial_bank(limit):
    bank = []
    for x in range(2,limit+1):
        eligible = True
        for p in bank:
            if p*p > x:
                break
            if x % p == 0:
                eligible = False
                break
        if eligible:
            bank.append(x)
    return bank


def control_factors(x, bank):
    hits = []
    for p in bank:
        if p*p > x:
            break
        if x % p == 0:
            e = 0
            while x % p == 0:
                e += 1
                x //= p
            hits.append((p,e))
    if x > 1:
        hits.append((x,1))
    return hits


def delay(W,h):
    D = h*W//2
    return D*D//W+h*isqrt(W-1-(D*D)%W)+1


def geometry(W,h,T,q):
    # Independent shell-to-start direction. Every gap block belongs to one shell.
    first, gaps, selected = T+1, 0, 0
    for N in range(1,isqrt((T+h)*W-1)+1):
        m,a = divmod(N,W)
        start = N*N//W+1
        end = (N+1)*(N+1)//W
        height = max(0,end-start)
        assert height == max(0,2*m-1+(a*a%W+2*a+1)//W)
        assert height >= max(0,2*N//W-1)
        count = max(0,min(T,end-h)-start+1)
        gaps += count
        if count:
            first = min(first,start)
        if start <= T and (h+1)*W <= 2*N < (h+1)*q*W:
            assert count > 0
            selected += 1
    assert first == delay(W,h)
    return first,gaps,selected


def rsc_key(code):
    k,j,c,s,B = [(code >> shift) & 15 for shift in (0,4,8,12,16)]
    assert s <= min(j,c) and j <= B and code > 0
    return f"P-{k}" if not j and not c else f"P-{k}/SQ-{j}/C-{c}/shared-{s}/B-{B}"


def replay(W,h,t,z,bank):
    # Direct factorization of physical rows, independent of the tiling and u sweep.
    prefix,q = native.prefix(W,bank)
    slots = native.unit_slots(W,prefix)
    S = H = X = B = P = 0
    leaks = Counter()
    examples, columns = {}, []
    for j in range(t,t+h):
        col = []
        for r in slots:
            x = j*W+r
            hits = control_factors(x,bank)
            label = native.exact_species(hits)[0]
            col.append(label)
            P += label == "P-1"
            if isqrt(x)*isqrt(x) != x:
                S += 1
                d = sum(p <= z and p*p <= x for p,e in hits)
                H += d
                X += max(0,d-1)
            for p,e in hits:
                if p <= z or p*(p+2) > x:
                    continue
                u = x//p
                a = hits[0][0]
                if a == p:
                    assert label == "P-2"
                    B += 1
                else:
                    assert q <= a <= z
                    leaks[a] += 1
                    item = examples.setdefault(a,{}).setdefault(x,dict(
                        t_wave=j,r_slot=r,x=x,first=a,species=label,sources=hits,late=[]))
                    item["late"].append([p,u,x-p*u])
        columns.append(col)
    assert S+X == H+B+P
    starts = [a.count("P-1") for a in columns]
    assert sum(starts) == P
    return dict(S=S,H=H,X=X,B=B,P1=P,per_wave=starts), leaks, examples


def audit_tight(W,h,z,profile,bank,counts):
    heads = sorted(y for y in profile if y>0)
    y = next(y for y in heads if profile[y][1]>0)
    assert y > heads[0]
    prev = heads[heads.index(y)-1]
    picks = sorted({profile[j][2] for j in (prev,y,37,heads[-1])})
    details = []
    for t in picks:
        entry,leaks,ex = replay(W,h,t,z,bank)
        counts["control_unit_rows"] += entry["S"]
        for a in heads:
            m = entry["P1"]-sum(v for p,v in leaks.items() if p>a)
            assert m >= profile[a][1]
            if t == profile[a][2]:
                assert m == profile[a][1]
        if t==profile[prev][2]:
            before = profile[prev][1]
            assert before <= 0 < before+leaks[y]
            removed = list(ex[y].values())
            assert sum(len(v["late"]) for v in removed)==leaks[y]
            assert all(1 <= len(v["late"]) <= 2 for v in removed)
            ex1 = dict(removed[0])
            ex1["p"],ex1["u_cof"],ex1["rem"] = ex1.pop("late")[0]
            if W==2310 and h==2:
                q = native.prefix(W,bank)[1]
                row = native.read(W,W,ex1["t_wave"],ex1["r_slot"],q,bank,counts)
                assert list(row["sources"])==ex1["sources"] and row["species"]==ex1["species"]
                ex1["indexed"],ex1["RSC"] = row["indexed"],row["RSC"]
            entry.update(step=[prev,y],before=before,removed=leaks[y],after=before+leaks[y],
                         example=ex1,removed_by_slot=removed)
        if W in (210,2310):
            old,q = (30,7) if W==210 else (210,11)
            a,leaks0,_ = replay(old,h*q,t*q,z,bank)
            assert a["P1"] == entry["P1"]
            assert {p:k for p,k in leaks0.items() if p>q} == leaks
            counts["promoted_margin"] += 1
            entry.update(old_W=old,old_t=t*q,old_height=h*q,old_H=a["H"],old_X=a["X"],
                         old_S=a["S"],old_B=a["B"])
        details.append(dict(t=t,at_head=entry["P1"]-sum(c for a,c in leaks.items() if a>y),**entry))
    return details
