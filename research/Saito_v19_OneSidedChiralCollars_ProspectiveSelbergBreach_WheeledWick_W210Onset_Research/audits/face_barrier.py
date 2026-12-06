"""Price a Gram-saturated equality face and a strictly better full-cone law."""
from fractions import Fraction
import gzip
import json
from math import lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'w2'))
from mixed import Mixed, QPRICE, ticks


def law(model, source, costs):
    denominator, coordinates = source[:2]
    assert denominator > 0
    masses = dict(coordinates)
    assert len(masses) == len(coordinates)
    assert all(0 <= i < len(model.cap) and 0 < z <= denominator * model.cap[i]
               for i, z in coordinates)
    for rhs, _, row in model.raw:
        assert sum(weight * masses.get(i, 0) for i, weight in row.items()) <= denominator * rhs
    x = {i: Fraction(z, denominator) for i, z in coordinates}
    residual_denominator, residuals = model.residuals(x)
    if len(source) == 2:
        assert all(value is None or value == 0 for R in residuals.values()
                   for row in R for value in row)
    else:
        rays = {}
        for i, vector, weight in source[2]:
            assert 0 <= i < len(model.blocklist) and weight > 0
            assert len(vector) == len(model.blocklist[i][2])
            rays.setdefault(i, []).append((vector, weight))
        for i, (modulus, residue, indices) in enumerate(model.blocklist):
            R = residuals[modulus, residue]
            for s, e in enumerate(indices):
                for t, f in enumerate(indices[:s + 1]):
                    entry = sum(weight * v[s] * v[t] for v, weight in rays.get(i, ()))
                    assert denominator * R[e][f] == residual_denominator * entry
    return Fraction(sum(costs[i] * z for i, z in coordinates), QPRICE * denominator)


def check(path):
    data = json.loads(gzip.decompress(path.read_bytes()))
    model = Mixed(data['N'], data['b'])
    low_cost, high_cost = model.costs(model.stdv)
    scale = 1 << data['bits']
    face_lower = law(model, data['saturated_law'], low_cost)
    full_lower = law(model, data['nonzero_law'], low_cost)
    payments = [Fraction() for _ in model.dr]
    total = Fraction()
    for i, weight in data['scalar_prices']:
        assert 0 <= i < len(model.raw) and weight >= 0
        rhs, _, row = model.raw[i]
        assert rhs > 0
        price = Fraction(weight, scale * rhs)
        total += price * rhs
        for j, value in row.items():
            payments[j] += price * value
    moments = {}
    for (m, r), (es, gram) in model.matrices.items():
        for i, e in enumerate(es):
            for k, f in enumerate(es[:i + 1]):
                value = gram[i][k]
                if value is None:
                    continue
                key = (m, r, lcm(e, f))
                assert key not in moments or moments[key] == value
                moments[key] = value
    # A mixed slot contributes its mass to this exact equality on the saturated face.
    # A signed price is legal because this is an equality, and every variable has a cap.
    for m, r, product, weight in data['equality_prices']:
        price = Fraction(weight, scale)
        total += price * moments[m, r, product]
        index = model.by if m == 1 else model.modby[m]
        for d in range(product, model.n + 1, product):
            for j in index.get(d if m == 1 else (d, r), ()):
                payments[j] += price
    face_upper = total + sum(cap * max(Fraction(), Fraction(c, QPRICE) - paid)
                             for cap, c, paid in zip(model.cap, high_cost, payments))
    assert face_lower <= face_upper < full_lower
    bracket = [ticks(face_lower), -ticks(-face_upper)]
    assert bracket[1] - bracket[0] <= 1
    return dict(N=model.n, base=model.b, evidence_class='PROSPECTIVE_SEALED',
                target_label_queries=0, saturated_support_ticks=bracket,
                full_support_lower_tick=ticks(full_lower),
                strict_improvement_lower_ticks=ticks(full_lower - face_upper),
                blocks_checked=len(model.blocklist), residual_rays=len(data['nonzero_law'][2]))


def run():
    proofs = sorted((HERE / 'face_proofs').glob('*.json.gz'))
    assert proofs
    return [check(path) for path in proofs]


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True))
