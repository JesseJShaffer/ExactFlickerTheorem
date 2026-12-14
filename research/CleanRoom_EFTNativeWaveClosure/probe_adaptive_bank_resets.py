#!/usr/bin/env python3
"""Physical Flicker margin across selected active-prime bank resets."""

from __future__ import annotations

import json
from pathlib import Path

from probe_coupled_shell_cap import source_bank
from probe_scaled_cofactor_frontier import shell


ROOT = Path(__file__).resolve().parent
RESET_SHELLS = (7583, 15587, 64240)


def main() -> None:
    indices = [n + d for n in RESET_SHELLS for d in (-1, 0, 1)]
    bank = source_bank(max(indices))
    rows = []
    for n in indices:
        result = shell(n, bank)
        key = "adaptive_triprime_only"
        rows.append({
            "N": n,
            "K": result["frontiers"][key],
            "R_z": result["R_z"],
            "C_K": result["caps"][key],
            "margin": result["R_z"] - result["caps"][key],
        })
    for index in (1, 4, 7):
        assert rows[index]["K"] + 1 == rows[index - 1]["K"]
        assert rows[index]["K"] + 1 in bank
    receipt = {
        "all_checks_ok": all(row["margin"] > 0 for row in rows),
        "scope": "nine selected physical shells adjacent to three bank-prime reset events",
        "rows": rows,
    }
    (ROOT / "adaptive_bank_resets_receipt.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    for row in rows:
        print(row["N"], row["K"], row["margin"])


if __name__ == "__main__":
    main()
