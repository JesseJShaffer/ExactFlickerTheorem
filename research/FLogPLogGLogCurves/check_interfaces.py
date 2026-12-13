"""Check the published scale interfaces against the untouched Jh and Goldbach consumers."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json
import re
import shutil
import probe_curves as probe


JH_USAGE = """
import ExtremisScales
import JhHeadTurnover
import JhOptionC
open ExactFlickerTheorem.Research.FirstWave
open ExactFlickerTheorem.Research.FLogPLogGLogCurves
open ExactFlickerTheorem.PrimePulseGenerator.RecursivePrimeWaveBankPromotion
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GCircuitDiodeAndRationalWeierstrassBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge

example {d n : ℕ} (hd : 0 < d) : StagePass d n ↔
    ∀ N, plog (2*N/d) = n+1 →
      markStart (genPrimorial n) N < JhSq (genPrimorial n) (markHeight (genPrimorial n) N) := by
  constructor
  · intro H N ha
    exact H N ((relay_stage_iff hd n N).mp ha).1 ((relay_stage_iff hd n N).mp ha).2
  · exact fun H N hl hu => H N ((relay_stage_iff hd n N).mpr ⟨hl,hu⟩)

example {n t h x k U : ℕ} (ht : 1 ≤ t) (hx : x ∈ board (generatedStage n).primorial t h)
    (hk : IsPurePk k x) (hu : x ≤ U) :
    k ≤ plog (genPrimorial n * U) - (n+1) :=
  (birth_ceiling_iff (lt_of_lt_of_le hk.1 hu) n k).mp ((pure_k_birth ht hx hk).trans hu)

example {n W t h y : ℕ} (hw : W = (generatedStage n).primorial) (ht : 1 ≤ t)
    (hy : y^3 ≤ (t+h)*W-1) :
    let z := icbrtNat ((t+h)*W-1)
    let q := genPrimeAt (n+1)
    headSupply W t h q z + headSpill W t h q z y = blockPure W t h + headBill W t h q z y := by
  obtain ⟨hc,hz⟩ := block_head_inputs W t h y hy
  exact cofactor_head_balance hw ht hc hz
"""

GOLD_READ = """
import ExtremisScales
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge

def harmonicParts (Q : Finset ℕ) : List ℕ :=
  let t := harmonicSumRat Q
  [t.num.toNat,t.den]

#eval IO.println (toString ((TARGETS : List ℕ).map fun E =>
  let S := extremisCarrierV E
  let Q := extremisLateUnshieldedBank E
  [[icbrtNat E,extremisP0 E],S.sort,Q.sort,harmonicParts S,harmonicParts Q]))
"""


def check_jh(work, env, run, log):
    src = Path(__file__).resolve().parent.parent / "Jh_FirstWaveObstruction"
    used = set()

    def compile_jh(name):
        if name in used:
            return
        path = src / (name + ".lean")
        for dep in re.findall(r"^public import (Jh\w+)", path.read_text(), re.M):
            compile_jh(dep)
        shutil.copyfile(path, work / path.name)
        out = Path(env["LEAN_PATH"]) / (name + ".olean")
        assert not out.exists() and not out.is_symlink()
        run(["lean", "-DwarningAsError=true", "-o", out, path.name], work, env)
        used.add(name)

    for target in ("JhHeadTurnover", "JhOptionC"):
        compile_jh(target)
    run(["lean", "-DwarningAsError=true", "--stdin"], work, env, JH_USAGE)
    log.append(f"Jh read-only integration PASS ({len(used)} copied into scratch) "
               "StagePass iff, pure_k_birth and cofactor_head_balance")


def test_cuts(rulers, counts):
    _, wheels, _, sq_wheels = rulers
    for i in range(1, 10):
        w, next_w = wheels[i:i+2]
        for d in (2, 3, 4):
            for endpoint in (d*w//2, d*next_w//2):
                for N in range(endpoint-2, endpoint+3):
                    if N <= 0:
                        continue
                    b = 2*N//d
                    if b == 0:
                        assert 2*N < d*w
                        continue
                    stage = d*w <= 2*N < d*next_w
                    assert stage == (probe.at(wheels, b)[0] == i)
                    assert stage == (probe.at(sq_wheels, 4*N*N//(d*d))[0] == i)
                    counts["relay_stage_iff"] += 1
    # Use a positive wave with the same two factors, 210*1+113 = 17*19.
    w, x = wheels[4], 323
    t, r = divmod(x, w)
    cells = []
    for p in (17, 19):
        u, rem = divmod(x, p)
        assert probe.selector(w, p, 1, t, r) == 1
        cells.append([p, u, rem])
    assert all(probe.selector(w, p, 0, t, r) for p in (2, 3, 5, 7))
    assert cells == [[17, 19, 0], [19, 17, 0]] and probe.at(wheels, w*x)[0]-4 == 2
    counts["wavesetExactSelector"] += 6
    return {"W": w, "x": x, "wave": t, "slot": r, "source_cofactor_remainder": cells,
            "P_k": 2, "birth_ceiling": 2}


def test_banks(work, env, run, log):
    targets = [50, 64, 124, 125, 126, 216, 342, 343, 344, 512, 729, 1000, 1331, 2310, 8000, 30030]
    source = GOLD_READ.replace("TARGETS", str(targets))
    reads = json.loads(run(["lean", "-DwarningAsError=true", "--stdin"], work, env, source))
    rulers, counts = probe.marks(42)
    facts, wheels = rulers[:2]
    primes = [b//a for a, b in zip(wheels, wheels[1:])]
    assert primes[-1] > isqrt(max(targets))
    example = test_cuts(rulers, counts)
    rows = []
    for E, ((z, p0), carrier, bank, mass_s, mass_q) in zip(targets, reads, strict=True):
        assert z*z*z <= E < (z+1)*(z+1)*(z+1)
        assert p0 == next(p for p in primes if p > z) and 2*p0*p0 <= E
        sliver = range(7, p0*p0)
        head = [p for p in primes if p <= z]

        def clear(x):
            counts["invFlickerZ"] += len(head)
            return all([1-probe.pulse(x, p) for p in head])

        assert carrier == [x for x in sliver if E-x >= 2 and clear(x) and clear(E-x)]
        assert bank == [q for q in primes if z < q <= isqrt(E) and 1-probe.pulse(E, q)]
        counts["invFlickerZ"] += sum(z < q <= isqrt(E) for q in primes)

        def bracket(xs):
            lo, exact, hi = Q(0), Q(0), Q(0)
            for x in xs:
                f, p = (probe.at(v, x)[0] for v in (facts, wheels))
                lo += max(Q(1, facts[f+1]), Q(1, wheels[p+1]))
                exact += Q(1, x)
                hi += min(Q(1, facts[f]), Q(1, wheels[p]))
            assert (lo < exact if xs else lo == exact) and exact <= hi
            counts["harmonic_ruler_bracket"] += 1
            return lo, exact, hi

        bracket(sliver)
        assert bracket(carrier)[1] == Q(*mass_s)
        triple = bracket(bank)
        assert triple[1] == Q(*mass_q)
        rows.append([E, z, p0, len(carrier), len(bank), *map(str, triple)])
    log.append(f"Exact paired tests PASS  {len(rows)} Goldbach targets, {counts['harmonic_ruler_bracket']} "
               f"harmonic brackets, {counts['relay_stage_iff']} relay checks")
    return {"native_operator_receipts": dict(counts), "all_checks_ok": True, "indexed_example": example,
            "columns": ["E", "z", "p0", "V_count", "Q_count", "Q_lower", "Lean_Q_mass", "Q_upper"],
            "rows": rows}
