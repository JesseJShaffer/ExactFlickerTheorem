"""Exact incremental factorial-bank and two-arm mod-3 transition receipts."""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def factors(n):
    answer = []
    d = 2
    while d*d <= n:
        while n % d == 0:
            answer.append(d)
            n //= d
        d += 1
    if n > 1:
        answer.append(n)
    return answer


def mobius(n):
    fs = factors(n)
    return (-1)**len(fs) if len(fs) == len(set(fs)) else 0


def bank(q):
    assert factors(q) == [q]
    p = next(i for i in range(q-1, 1, -1) if factors(i) == [i])
    co = {d:Fraction(mobius(d)) for d in range(1,q) if mobius(d)}
    s = next(i for i in range(q+1,2*p+1) if i%2 == 0 and mobius(i))
    mass = sum(b/d for d,b in co.items())
    co[s] = -s*mass
    assert sum(b/d for d,b in co.items()) == 0
    return co,s


def height(b,j):
    return sum((v*(j//d) for d,v in b.items()), Fraction(0))


def bank_chain():
    qs = (17,29,43)
    banks = [bank(q) for q in qs]
    stop = 400
    rows = []
    increments = []
    for i in range(2):
        q,t = qs[i:i+2]
        (old,s),(new,u) = banks[i:i+2]
        diff = {d:Fraction(mobius(d)) for d in range(q,t)}
        diff[s] = diff.get(s,0)-old[s]
        diff[u] = diff.get(u,0)+new[u]
        assert all(v == new.get(d,0)-old.get(d,0) for d,v in diff.items())
        incs = []
        counts = [0,0,0]
        worsening = None
        prefix_change = Fraction(0)
        for j in range(1,stop+1):
            a = height(old,j)
            b = height(new,j)
            inc = height(diff,j)
            assert a+inc == b
            if j<q: assert a == b == 1
            if j<t: assert b == 1
            delta = abs(1-b)-abs(1-a)
            counts[(delta>0)-(delta<0)+1] += 1
            if delta>0 and worsening is None:
                worsening = dict(j=j,old_error=str(abs(1-a)),new_error=str(abs(1-b)))
            prefix_change += delta/Fraction(j*(j+1))
            incs.append(inc)
        assert worsening is not None
        increments.append(incs)
        rows.append(dict(q=q,next=t,old_balance=s,new_balance=u,
                         old_balance_in_new_head=q<=s<t,
                         improved_equal_worsened=counts,first_worsening=worsening,
                         finite_norm_change=str(prefix_change)))
    assert all(a+b==height(banks[-1][0],j)-height(banks[0][0],j)
               for j,(a,b) in enumerate(zip(*increments),1))
    return dict(through=stop,heads=list(qs),transfers=rows)


def prime_flags(n):
    odds = bytearray([1])*((n+1)//2)
    odds[0] = 0
    for p in range(3,isqrt(n)+1,2):
        if odds[p//2]:
            i=p*p//2
            odds[i::p]=bytes((len(odds)-1-i)//p+1)
    return odds


def shear(m):
    assert m%3 == 1
    E = 2*m
    flag = prime_flags(E+2)
    def pairs(n):
        return {x for x in range(5,n,2) if flag[x//2] and flag[(2*n-x)//2]}
    old = pairs(m)
    new = pairs(m+1)
    assert all(x%3 == (E-x)%3 == 1 for x in old)
    assert all(x%3 == (E+2-x)%3 == 2 for x in new)
    minus = {x-2 for x in old} & new
    plus = {x+4 for x in old} & new
    children = minus | plus
    assert not old & new and not {E-x for x in old} & {E+2-y for y in new}
    assert len(children) == len(minus) + len(plus) - len(minus & plus)
    return dict(M=m,E=E,old_unit_pairs=len(old),next_unit_pairs=len(new),
                minus_two=len(minus),plus_four=len(plus),two_parents=len(minus&plus),
                distinct_children=len(children),unreached_next=len(new-children),
                parents_with_child=len(({x+2 for x in minus}|{x-4 for x in plus})),
                first_edge=next(([min(cell)-delta,E-min(cell)+delta,min(cell),E+2-min(cell)]
                                 for delta,cell in [(-2,minus),(4,plus)] if cell),None))


def species_anchor_transfer():
    base = HERE.parent
    shells = json.loads((base/'ratchet_shell'/'wave_ratchet.json').read_text())['ladders']
    caps = {r['N']:r['species_caps']['6']
            for r in json.loads((base/'tower'/'tower.json').read_text())['rows']}
    results = []
    for ladder in shells:
        anchor = ladder['anchor']
        cap = caps[anchor]
        with_credit = cap['partial_LPF_credits']['16']['B6_lower'][0]
        without_credit = cap['B6_lower_if_only_intersection_uses_species_cap'][0]
        step = ladder['cutoff_results']['6']['anchor_free_transfer_floor']
        recorded = {}
        for name, lower in [('without_partial_LPF',without_credit),('with_partial_LPF',with_credit)]:
            floors = [offset + lower*anchor//row['N']
                      for offset,row in zip(step,ladder['rows'])]
            assert len(floors) == 100
            recorded[name] = dict(anchor_floor_ticks=lower,minimum_ticks=min(floors),
                                  maximum_ticks=max(floors),count_above_seven_tenths=sum(x>700000 for x in floors))
        assert recorded['without_partial_LPF']['maximum_ticks'] < 500000
        assert recorded['with_partial_LPF']['count_above_seven_tenths'] == 100
        results.append(dict(anchor=anchor,cut=6,rows=recorded))
    return results


def main():
    p = ArgumentParser()
    p.add_argument('--write',action='store_true')
    opts = p.parse_args()
    data = dict(precision_per_unit=1000000,species_anchor_transfer=species_anchor_transfer(),sparse_bank=bank_chain(),shear=[shear(m) for m in (343,3319,2097154,37781386)])
    path = HERE/'extra.json'
    if opts.write:
        path.write_text(json.dumps(data,indent=2)+'\n')
    else:
        assert json.loads(path.read_text()) == data
        print('Replayed anchored sparse-bank transfers and two-arm renewal at all four phases.')


if __name__ == '__main__':
    main()
