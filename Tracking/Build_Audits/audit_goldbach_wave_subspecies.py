"""Read each primorial boundary bank by actual donor and complement prime subfamilies."""

import argparse
from collections import Counter
from pathlib import Path

from audit_goldbach_gap_subspecies import RAILS, family, save, twin_role
from audit_goldbach_primorial_wave_steps import bits, masks_for_residues, odd_prime_sieve, primes_in, trial_prime


def branch_counts(base, width, flags, lower, depth, rail_masks, twin_signals):
    """For each ordered pair count available targets and targets first won by that pair."""
    full = (1 << (width // 2)) - 1
    won = 0
    first, available = {}, {}
    active = one_twin = lower_twins = upper_twins = mixed_twins = 0
    donors = primes_in(flags, max(3, base - depth), base)[::-1]
    for g in map(int, donors):
        d = base - g
        hits = (lower >> (d // 2)) & full
        fresh = hits & ~won
        won |= hits
        low = 0
        for seed in (3, 5):
            if d <= seed and seed - d < width:
                low |= 1 << ((seed - d) // 2)
        assert hits & low == low
        if g >= 7:
            active_hits = hits ^ low
            active |= active_hits
            shift = d//2
            lo = (twin_signals[0] >> shift) & full
            hi = (twin_signals[1] >> shift) & full
            g_lower, g_upper = flags[(g+2)//2], flags[(g-2)//2]
            one_twin |= active_hits if g_lower or g_upper else lo | hi
            if g_lower:
                lower_twins |= lo
                mixed_twins |= hi
            if g_upper:
                upper_twins |= hi
                mixed_twins |= lo
        # A low donor still needs its physical residue to recover its partner.
        # Disjoint groups within a donor may overlap after several donors.
        for key, subset in (((family(g), g % 12, True), low), ((family(g), g % 12, False), hits ^ low)):
            if subset:
                available[key] = available.get(key, 0) | subset
                first[key] = first.get(key, 0) | (fresh & subset)
    assert won == full
    totals = Counter()
    twins = Counter()
    for e in range(0, 12, 2):
        target_mask = rail_masks[(e - base) % 12 // 2]
        branches = {}
        for k, all_bits in available.items():
            donor, residue, low = k
            all_bits &= target_mask
            if not all_bits:
                continue
            comp_residue = (e - residue) % 12
            if low:
                assert comp_residue in (3, 5)
                partner = "P_Lower"
            else:
                assert comp_residue in RAILS
                partner = f"P_R{comp_residue}"
            pair = donor, partner
            branches[pair] = branches.get(pair, 0) | all_bits
            totals[e, pair, "first"] += (first[k] & target_mask).bit_count()
        union = 0
        for pair, mask in branches.items():
            union |= mask
            totals[e, pair, "available"] = mask.bit_count()
        assert union == target_mask
        assert sum(totals[e, pair, "first"] for pair in branches) == target_mask.bit_count()
        both = lower_twins | upper_twins | mixed_twins
        expected = {0: mixed_twins, 2: upper_twins, 4: lower_twins}[e % 6]
        assert (both & target_mask) == (expected & target_mask)
        for key, mask in (("all_targets", full), ("active_pair", active), ("at_least_one_twin", one_twin),
                          ("two_lower", lower_twins), ("two_upper", upper_twins), ("lower_and_upper", mixed_twins)):
            twins[e, key] = (mask & target_mask).bit_count()
    return totals, twins


def trial_copy(base, width, depth):
    """Independent uncompressed check including low donors, low partners and diagonal."""
    counts = Counter()
    twin_counts = Counter()
    donors = [g for g in range(base - 1, max(3, base - depth) - 1, -2) if trial_prime(g)]
    for e in range(base, base + width, 2):
        pairs = [(g, e-g) for g in donors if trial_prime(e-g)]
        present = [(family(g), family(a)) for g, a in pairs]
        counts[e % 12, present[0], "first"] += 1
        for pair in set(present):
            counts[e % 12, pair, "available"] += 1
        channels = {"all_targets"}
        for g, a in pairs:
            if min(g, a) < 7:
                continue
            channels.add("active_pair")
            gl, gu = trial_prime(g+2), trial_prime(g-2)
            al, au = trial_prime(a+2), trial_prime(a-2)
            if gl or gu or al or au:
                channels.add("at_least_one_twin")
            if gl and al:
                channels.add("two_lower")
            if gu and au:
                channels.add("two_upper")
            if (gl and au) or (gu and al):
                channels.add("lower_and_upper")
        twin_counts.update((e % 12, k) for k in channels)
    return counts, twin_counts


def wave_stages():
    flags = odd_prime_sieve(223092870)
    rows = []
    twin_rows = []
    width = 6
    for p, q in ((5, 7), (7, 11), (11, 13), (13, 17), (17, 19), (19, 23)):
        width *= p
        depth = min(4003, width)
        end = (width+depth)//2+1
        lower = bits(flags[:end])
        # Address t reads the odd integer 2t+1. A twin partner may itself
        # be a seed (7 is the upper member of (5,7)).
        active = lower & ~7
        neighborhood = bits(flags[:end+1])
        twin_signals = active & (neighborhood >> 1), active & (neighborhood << 1)
        rail_masks = masks_for_residues(width)
        aggregate = Counter()
        twin_counts = Counter()
        for j in range(1, q):
            current, twins = branch_counts(j*width, width, flags, lower, depth, rail_masks, twin_signals)
            if p <= 7:
                assert (current, twins) == trial_copy(j*width, width, depth)
            aggregate.update(current)
            twin_counts.update(twins)
        for e in range(0, 12, 2):
            twin_rows.append(dict(p=p, W=width, copies=q-1, depth=depth, target_rail=e,
                                  **{k: v for (r,k), v in twin_counts.items() if r == e}))
        for e, (donor, partner), stage in sorted(aggregate):
            if stage == "available":
                pair = donor, partner
                rows.append(dict(p=p, W=width, copies=q-1, depth=depth, target_rail=e,
                                 donor=donor, partner=partner, first=aggregate[e, pair, "first"],
                                 available=aggregate[e, pair, "available"]))
        assert sum(r["first"] for r in rows if r["p"] == p) == (q-1)*width//2
        print(f"{p}# subspecies coverage complete", flush=True)
    return rows, twin_rows


def held_out():
    base, depth = 223092870, 4003
    flags = odd_prime_sieve(base + 12000)
    lower = bits(flags)
    full = (1 << (base // 2)) - 1
    won = 0
    donors = list(map(int, primes_in(flags, base-12000, base)[::-1]))
    for g in donors:
        if base - g > depth:
            break
        won |= (lower >> ((base-g)//2)) & full
    missed = full ^ won
    assert missed.bit_count() == 9
    rows = []
    while missed:
        bit = missed & -missed
        missed ^= bit
        e = base + 2*(bit.bit_length()-1)
        anchor = next(p for p in range(e-3, 1, -2) if trial_prime(p))
        offset = e-anchor
        rank, g = next((j,p) for j,p in enumerate(donors,1) if trial_prime(e-p))
        # Check independently of the bitset that no earlier boundary donor won.
        assert base-g > depth and trial_prime(g)
        prev = (p for p in range(anchor, 1, -2) if trial_prime(p))
        index, u = next((j,p) for j,p in enumerate(prev) if trial_prime(e-p))
        direct = trial_prime(offset)
        assert direct == (index == 0)
        rows.append(dict(E=e, target_rail=e%12, anchor=anchor, offset=offset, direct=int(direct),
                         midpoint=int(trial_prime(e//2)), donor_rank=rank, distance=base-g,
                         boundary_donor=g, boundary_family=family(g), boundary_partner=e-g,
                         boundary_partner_family=family(e-g), predecessor_index=index,
                         moving_donor=u, moving_family=family(u), moving_partner=e-u,
                         moving_partner_family=family(e-u), moving_donor_twin=twin_role(u),
                         moving_partner_twin=twin_role(e-u)))
    assert max(r["distance"] for r in rows) == 4621
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    branch, twins = wave_stages()
    save(args.out / "Goldbach_Boundary_Subspecies_2026-11-21.csv", branch)
    save(args.out / "Goldbach_Boundary_Twin_Roles_2026-11-21.csv", twins)
    save(args.out / "Goldbach_Held_Out_Subspecies_2026-11-21.csv", held_out())
