"""Physical M7A reads. Keep slot, wave, source and cofactor separate."""
from math import isqrt
from vertical_shield import clock_bank, root3
from probe_native_wave_turnover import pulse, independent_factors, exact_species


def addressed(W, p, u):
    x = p*u
    t,r = divmod(x,W)
    assert x == W*t+r and pulse(p,x) and divmod(x,p) == (u,0)
    factors = independent_factors(u)
    key, idx, (R,S,C) = exact_species(factors)
    assert u == R*S*S*C*C*C
    return dict(A=W,t_wave=t,r_slot=r,x=x,d=p,u_cof=u,rem=0,
                species_u=key, indexed_u=idx, factors_u=factors)


def read_cube(W,h,z,y,entry):
    t,p,u,a,b = entry
    if not p:
        return None
    row = addressed(W,p,u)
    top = (t+h)*W-1
    assert t*W <= row["x"] <= top < p*(y+1)*(y+1)*(y+1)
    assert z < p and y < a <= b and u == a*b and u >= 2*p
    assert row["factors_u"] == (((a,2),) if a == b else ((a,1),(b,1)))
    assert sum(e for _,e in row["factors_u"]) == 2
    assert independent_factors(p) == ((p,1),)
    return dict(start=t,top=top,hit=row)


def endpoints():
    # U=p*7*7 or p*7*7*7, with y=6 and W=6. Equality must be kept.
    result = []
    for p,u in ((11,49),(23,343)):
        row = addressed(6,p,u)
        top = (row["t_wave"]+1)*6-1
        assert p > root3(top) and top == row["x"] and u >= 2*p
        assert all(not pulse(d,u) for d in (2,3,5))
        assert row["factors_u"] == ((7,2 if p==11 else 3),)
        result.append(row)
    return result


def near_hits():
    """Transpose near columns at the true square endpoints on the unit lanes."""
    examples = {}
    columns = hits = rejected = bitmap = 0
    anchors = [(30,30),(210,210),(1000,210),(2310,2310),(30030,30030)]
    bank = clock_bank(anchors[-1][0])
    for N,W in anchors:
        L,U = N*N,N*N+2*N
        anchor = [a for a,_ in independent_factors(W)]
        for p in bank:
            if 2*p <= N or p > N:
                continue
            column = [u for u in range(L//p+1,U//p+1) if u%2]
            assert len(column) <= 2
            columns += 1
            for u in column:
                if u >= 2*p or any(pulse(d,p*u) for d in anchor):
                    continue
                hits += 1
                row = addressed(W,p,u)
                M, v = (p+u)//2, (u-p)//2
                assert N < M and 3*v < M and 3*v != M
                assert (M-v,M+v) == (p,u) and M*M == p*u+v*v
                assert L < row["x"] <= U
                head = isqrt(2*p-1)
                passed = all(not pulse(a,u) for a in bank if a <= head)
                assert passed == (row["species_u"] == "P-1")
                rejected += int(not passed)
                pivot = next((a for a,e in row["factors_u"] if e >= 2), None)
                label = "prime" if passed else "composite"
                row.update(N=N,delta=M-N,v=v,M=M,nearHead=head,oddColumn=column)
                if pivot:
                    bitmap += 1
                    label = "forced_repeat"
                    r = pivot*pivot
                    A = r+r
                    j = u//A
                    assert r+j*A == u and pulse(r,u) and not passed
                    assert sum(e-1 for _,e in row["factors_u"]) > 0
                    row.update(quotient_anchor=A,quotient_slot=r,quotient_wave=j)
                examples.setdefault(label,row)
    assert len(examples)==3 and 0 < bitmap <= rejected < hits
    return dict(anchors=anchors,columns=columns,hits=hits,rejected=rejected,
                forced_repeats=bitmap,examples=examples)
