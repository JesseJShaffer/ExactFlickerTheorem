"""M7A replay. Integer source, block, head and cofactor counts. No timing fields."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from vertical_shield import LAB, verify_vertical, root3
from cofactor_examples import read_cube, endpoints, near_hits
from m6_run import parameters

HERE = Path(__file__).resolve().parent
M6 = LAB / "receipt_m6.json"
TARGETS = ("scan_leaks", "reverse_check", "check_prefix")


def compile_binary(folder, target):
    exe = folder / target
    run(["g++", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-O3", "-I", LAB,
         HERE/(target+".cpp"), "-o", exe], check=True)
    return exe


def read_scan(exe, W, h, T, z, slices):
    records = check_output([exe, str(W), str(h), str(T), str(z)],
                           input="".join(f"{a} {b}\n" for a,b in slices), text=True)
    return [list(map(int,line.split())) for line in records.splitlines()]


def scan(record, spec, binaries):
    W,q,base,h,T,z,fresh,slices = spec
    assert [W,q,h,T,z,fresh] == [record[k] for k in ("W","q","h","T","z","fresh")]
    assert (T+h)*W-1 == record["U"] and root3(record["U"]) == z
    assert [list(s) for s in slices] == record["slices"]
    forward,reverse = [read_scan(exe,W,h,T,z,slices) for exe in binaries[:2]]
    blocks,late,wide,exact_wide,exact_near = forward[0]
    assert reverse == [[late,wide]] + [row[:3]+row[5:7] for row in forward[1:]]
    reference = record["groups"]["all"]
    old = reference["by_y"]
    assert blocks == reference["n"] == sum(b-a+1 for a,b in slices)
    assert exact_wide == old[str(z)]["wide"] and exact_near == old[str(z)]["curved"]
    assert [r[0] for r in forward[1:]] == sorted(map(int,old)) and forward[1][0] == base
    heads = {}
    for row,back in zip(forward[1:],reverse[1:],strict=True):
        y,keep,both,leaks,curved,cube,repeated,supported = row[:8]
        truth = old[str(y)]
        assert leaks+exact_wide == truth["wide"] and curved+exact_near == truth["curved"]
        assert 0 <= both <= min(keep,wide) and max(keep,wide) <= late
        assert 0 <= repeated <= cube <= leaks == supported
        redundant = (y+1)*(y+1) <= 2*(z+1)
        if redundant:
            assert both == wide
        d = dict(automatic_redundancy=redundant, square_only_removed=late-keep, EFT_ON_removed=late-both,
                 additional_removed=wide-both, active_after_both=both,
                 wide_leaks=leaks, above_cutoff=leaks-supported, near_removed=curved,
                 strict_cube_hits=cube, verified_two_factor=back[3],
                 distinct_P2=cube-repeated, prime_squares=repeated)
        for label,entry in (("P2_example",row[8:13]), ("square_example",row[13:18])):
            hit = read_cube(W,h,z,y,entry)
            expected = repeated if label=="square_example" else cube-repeated
            assert bool(hit)==bool(expected)
            if hit:
                d[label]=hit
        heads[str(y)]=d
    assert heads[str(z)]["active_after_both"] == 0
    return dict(W=W,h=h,T=T,scanCut=z,full_scan=blocks==T,slices=slices,blocks=blocks,
                late_source_starts=late, EFT_OFF_removed=late-wide,
                EFT_OFF_retained=wide, M6_y_min=reference["y_min"], by_y=heads,
                direct_wide_pairs=exact_wide,direct_near_pairs=exact_near,
                independent_head_matches=len(heads))


def main():
    assert __debug__
    source = json.loads(M6.read_text())
    assert source["all_checks_ok"]
    base = HERE / ".work" / ".lake"
    base.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(dir=base) as tmp, ThreadPoolExecutor(max_workers=4) as pool:
        executables = list(pool.map(lambda name: compile_binary(Path(tmp),name),TARGETS))
        pending = pool.submit(verify_vertical, source["vertical"], executables[2])
        jobs = [pool.submit(scan,record,spec,executables)
                for record,spec in zip(source["results"],parameters(),strict=True)]
        near = near_hits()
        scans = [f.result() for f in jobs]
        vertical = pending.result()
    full = sum(row["blocks"] for row in scans if row["full_scan"])
    sampled = sum(row["blocks"] for row in scans if not row["full_scan"])
    assert (full,sampled)==(2607939,30720)
    checks = dict(six_wave_partition=vertical["six_waves"],
                  SquareGap_checked_starts=vertical["eligible_prefix_starts"],
                  grid_column_hits=near["hits"], block_starts=full+sampled,
                  independent_scan_heads=sum(row["independent_head_matches"] for row in scans),
                  late_source_starts=sum(row["late_source_starts"] for row in scans))
    cases = [d for row in scans for d in row["by_y"].values()]
    checks["cube_source_start_cofactor_head_reads"] = sum(d["strict_cube_hits"] for d in cases)
    checks["square_source_start_cofactor_head_reads"] = sum(d["prime_squares"] for d in cases)
    assert checks["cube_source_start_cofactor_head_reads"] == sum(d["verified_two_factor"] for d in cases)
    paths = ("m6_run.py","m6_controls.py","m6_grid.hpp","growth_grid.hpp",
             "wide_clocks.py","probe_native_wave_turnover.py","receipt_m6.json")
    report = dict(mission="P4-LEG-M7A-BRIDGE", all_checks_ok=True,
                  native_operator_receipts=checks, scans=scans,
                  near_columns=near, cutoff_equality=endpoints(), vertical=vertical,
                  complete_starts=full, sampled_starts=sampled,
                  above_square_cutoff=sum(d["above_cutoff"] for d in cases),
                  m6_inputs={path:sha256((LAB/path).read_bytes()).hexdigest() for path in paths})
    print(json.dumps(report, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
