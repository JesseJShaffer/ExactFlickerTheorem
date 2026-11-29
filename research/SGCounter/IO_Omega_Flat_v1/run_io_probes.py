"""Run IO1–IO5 and write an atomic receipt, or --check an existing receipt."""
import argparse
import hashlib
import json
import sys
from pathlib import Path
from tempfile import NamedTemporaryFile
from time import perf_counter

import mpmath
import io_common
import probe_io1
import probe_io2
import probe_io3
import probe_io4
import probe_io5


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare fresh output byte-for-byte")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O so all assertions execute.")
    start = perf_counter()
    home = Path(__file__).resolve().parent
    dest = home / "io_probe_receipt.json"
    g = io_common.gauss_primes_and_factorizations(10000)
    e = io_common.eisen_primes_and_factorizations(3000)
    results = {"IO1": probe_io1.run_probe_io1(g,e), "IO2": probe_io2.run(g),
               "IO3": probe_io3.run(g), "IO4": probe_io4.run(e), "IO5": probe_io5.run(g)}
    receipt = {"suite": "SGCounter IO-Omega-Flat-v1", "all_checks_ok": all(r["ok"] for r in results.values()),
               "python": sys.version.split()[0], "mpmath": mpmath.__version__, "results": results,
               "source_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                 for p in [*sorted(home.glob("*.py")), home.parent / "check_gaussian_species.py"]}}
    assert receipt["all_checks_ok"]
    payload = (json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
    if args.check:
        if payload != dest.read_bytes():
            raise SystemExit("Receipt differs from the fresh run.")
    else:
        with NamedTemporaryFile(dir=home, delete=False) as temp:
            temp.write(payload)
        Path(temp.name).replace(dest)
    digest = hashlib.sha256(payload).hexdigest()
    print(f"{'Verified' if args.check else 'Wrote'} {dest.name}, sha256={digest}, elapsed={perf_counter()-start:.3f}s")


if __name__ == "__main__":
    main()
