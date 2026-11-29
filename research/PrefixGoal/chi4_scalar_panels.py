"""Reproduce the two fixed-point Simpson certificates used by the conductor-four degree-13 proof."""
import argparse
import ast
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT/"Python"/"grh_stage10_research"))
from emit_chi4_prefix_bands import build_tree_term, compute_band, eng
from emit_grh12_chi4_deg4to8_cert import check_sign_alt36


def render(bands):
    lines = ["""module

public import RiemannHypothesis.Research.Chi4P36NodeAndM4Engine
import all RiemannHypothesis.Research.Chi4Row0Deg9To12JensenTheorem

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.PrefixGoal
open ExactFlickerTheorem.RiemannHypothesis.Research
open FixedPoint36SimpsonEngine Chi4P36NodeAndM4Engine Chi4Row0Deg9To12JensenTheorem

@[expose] public section"""]
    for band in bands:
        k, n, step = band["kStart"], band["N"], band["hN"]
        source = f"chi4BandPacked36 {k} 1 0 {step} 1 1"
        lines.extend(["", f"-- Moment {k}, {n} Simpson panels on [0, 21/10].",
                      f"private abbrev samples{k} := {source}"])
        def emit(node):
            start, length, fuel = node["start"], node["len"], node["fuel"]
            if node["kind"] == "leaf":
                name = f"m{k}_L{node['leaf_idx']:02d}"
                term = "rfl"
            elif fuel == 8:
                name = f"m{k}_B{start}"
                term = build_tree_term(f"m{k}", node)+".trans rfl"
                for child in leaves(node):
                    emit(child)
            else:
                return f"(simpRangeVecSum_pair rfl rfl {emit(node['left'])} {emit(node['right'])})"
            lines.append(f"private theorem {name} : simpRangeVecSum {n} samples{k} "
                         f"{fuel} {start} {length} = {node['val']} := {term}")
            return name
        def leaves(node):
            if node["kind"] == "leaf":
                yield node
            else:
                yield from leaves(node["left"])
                yield from leaves(node["right"])
        term = emit(band["tree"])
        lines.extend([f"theorem chi4Simpson{k}Sum : simpRangeVecSum {n} ({source}) "
                      f"{band['fuel']} 0 {2*n+1} = {band['sumVec']} :=",
                      f"  {term}.trans rfl"])
    lines.extend(["", "end", "", "#print axioms chi4Simpson8Sum", "#print axioms chi4Simpson13Sum",
                  "", "end ExactFlickerTheorem.Research.PrefixGoal", ""])
    return "\n".join(lines)


def main():
    if not __debug__:
        raise RuntimeError("The upstream node and sign checks require assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    bands = [compute_band(f"moment{k}", k, k, 1, 1, 0, 210, n, (2*n).bit_length(), 5)
             for k, n in [(8, 3500), (13, 1500)]]
    src = ROOT/"RiemannHypothesis"/"Research"/"Chi4Row0Deg9To12JensenTheorem.lean"
    match = re.search(r"private def c4d12_moms13 .*? := (\[.*?\])", src.read_text(), re.S)
    moments = ast.literal_eval(match[1])+[(0, 0)]
    for band in bands:
        k, (ok, lo, hi) = band["kStart"], band["moms"][0]
        if not ok:
            raise ValueError(f"Failed to certify moment {k}")
        moments[k] = lo, hi
        print(f"k={k} raw numerator interval {lo}..{hi} over 10^36")
    data = json.loads((HERE/"finite_prefix_nodes.json").read_text())
    nodes = [(-p, q) for p, q in data["rows"]["chi4"]["13"]["nodes"]]
    check_sign_alt36(13, moments, nodes)
    text = render(bands)
    destination = HERE/"Chi4ScalarPanels.lean"
    if args.emit:
        destination.write_text(text)
    elif destination.read_text() != text:
        raise ValueError("The checked-in panel proofs differ from the replay")
    print("All fourteen degree-13 signed evaluations pass.")


if __name__ == "__main__":
    main()
