"""Exact pair counts and quarter-turn sums on the same physical address index."""

from packed_rows import eft


def registers(ring, data):
    norm, primary = ((eft.gauss_norm, eft.gauss_primary_decompose) if ring == "gauss"
                     else (eft.eisen_norm, eft.eisen_primary_decompose))
    records = []
    for y in range(-20, 21):
        for x in range(-60, 61):
            points = ((8-x, -3-y), (8+x, -3+y))
            if not all(2 <= norm(z) <= data["u_bound"] for z in points):
                continue
            pair = []
            for z in points:
                f = data["factors_map"][primary(z)[-1]]
                depths = [e for _, e in f]
                pair.append((eft.classify_exact_species_14(depths), sum(depths) % 4))
            records.append(tuple(pair))
    return records


def project(hist):
    return [sum(hist), hist[0]-hist[2], hist[1]-hist[3]]


def scalar_pairs(records):
    hist = {}
    for (sl, el), (su, eu) in records:
        key = (sl, su)
        if key not in hist:
            hist[key] = [0, 0, 0, 0]
        hist[key][(el-eu) % 4] += 1
    return {k: project(h) for k, h in hist.items()}


def build_banks(records):
    banks = [{}, {}]
    nbytes = (len(records)+7)//8
    for i, pair in enumerate(records):
        byte, offset = divmod(i, 8)
        bit = 1 << offset
        for bank, key in zip(banks, pair):
            if key not in bank:
                bank[key] = bytearray(nbytes)
            bank[key][byte] |= bit
    return [{k: int.from_bytes(v, "little") for k, v in b.items()} for b in banks]


def packed_pairs(banks):
    hist = {}
    for (sl, el), left in banks[0].items():
        for (su, eu), right in banks[1].items():
            count = (left & right).bit_count()
            if count:
                key = (sl, su)
                if key not in hist:
                    hist[key] = [0, 0, 0, 0]
                hist[key][(el-eu) % 4] += count
    return {k: project(h) for k, h in hist.items()}


def measure(ring, data, timer=None):
    records = registers(ring, data)
    banks = build_banks(records)
    actual = packed_pairs(banks)
    assert actual == scalar_pairs(records)
    assert sum(v[0] for v in actual.values()) == len(records)
    assert any(im for _, _, im in actual.values())
    result = dict(addresses=len(records), ordered_species_pairs=len(actual),
                  occupied_species_rotor_planes_per_arm=list(map(len, banks)),
                  packed_payload_bytes=sum(map(len, banks))*((len(records)+7)//8))
    if timer is not None:
        result.update(one_pass_scalar_ms=timer(lambda: scalar_pairs(records)),
                      warm_packed_ms=timer(lambda: packed_pairs(banks)),
                      prepare_both_banks_ms=timer(lambda: build_banks(records)))
    return result
