# R007 — Lean integration and mathematical development handoff

**Evidence:** exact arithmetic derived and separately finite-tested; R007 Lean draft **not compiled** or installed. Native V71 C12 ProofFix1 host accepted in isolated stage with 214 core and five consumer axiom reports. V71 C13 ProofFix1 **awaits host replay**. KernelReview S02-08G3 is **static source review** only.

## Registry integrity first

Read `5UP_Goldbach_Living_Theorem_Registry_R006.json` and compare SHA256 `2f590628373223e6c51d3df7510e2e7a19f4462ac5fa9574e9df34c4b0dcea5d`. Check R001–R006 predecessor links and all 173 inherited objects. Only apply the R007 delta to append new stable records; never edit accepted predecessors.

## Ordered Lean contracts

1. Implement `oddSource` and `primeSource` with arithmetic [3,M] and native `goldbachSet`. Map x ↦ M−x onto `midpointParitySpace` with full proof of parity, endpoints, and the E=4 separate base case (R004/R005).
2. Implement `prefixWheel b` and `prefixSafe M b`, with explicit prime-self rescue, `primeSource ⊆ prefixSafe`, increasing-b nesting and b≥sqrt M equality. Source: R007-0006 to 0012.
3. Implement `upperOwnerHorizon`, `rawUpperHit`, `processedRaw`, and `primeSourceAfter`, retaining all upper q²≤2M−3 proper factor guards (R006).
4. Implement `upperCap`: q|2M ⇒ exact source singleton 0/1, otherwise count physically clipped odd Prefix rows not already hit. Preserve b,J, M and q in each statement; native modulus clips are not free CRT phases.
5. Prove the signed integer certificate `B_{b,J}≤card(goldbachSet M)`, monotonicity in b and J, and the positive-certificate conditional theorem. Leave the independent `B≥1` all-even premise **open**.
6. **Do not combine C13 J with R007 source-first count directly.** C13 J has composite lower and composite upper semiprimes, while R007 P has prime lower sources. Prove same-M same-z coordinate embedding first; partition the full odd source into prime/composite, and keep native K proper lower-composite resonance separate from q|E source singleton.
7. For R008 align exact physical lower L↦R=M−L with V71 C12 Raw/Qstar/K and C13 J, including cubic/frontier and prime-self boundaries. Derive signed composite cancellation and disjoint owner credit before transferring any numeric floor.

## Host gate (not executed here)

Place the standalone draft in a fresh staging module; resolve actual imports and custom source routing before `lake env lean`. Run two threads, ≤570 seconds, total PSS ≤7.5 GiB, host reserve ≥1 GiB. No `sorry`, custom axioms or main-chain source overwrite. The staging module currently contains only definitions and ten documented theorem specifications; it is **not** a completed proof implementation. Compile an importing consumer and replay `#print axioms` on subsequently implemented theorems, with source hash/compiled artifact/installed-status receipts.

## Remaining proof frontier

- Universal independent lower bound on source-prime reserve for a controlled proper Prefix cutoff b and incomplete owner stage J (R007-0028).
- Full odd-carrier signed Native Raw/Qstar/K/J correspondence, same target/cutoff and proper-owner convention (R007-0029).
- G1 shifted translated-phase/fixed-target `h_bridge` remains independent of the G3 unshifted telescope equality.

**R007 conclusion:** Exact finite-set proof scheme established; no unconditional Goldbach all-even result claimed.
