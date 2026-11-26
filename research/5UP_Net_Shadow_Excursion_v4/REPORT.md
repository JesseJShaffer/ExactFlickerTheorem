# 5UP — Net Shadow Excursion v4

## Scope
Reuses the exact donor carriers and phase masks in Compulsory Crossing Credit v3/credit.py and REPORT.md. Original (legacy) clip H=N!, Delta=H/N, lower bank primes Delta<a<=(H+2)/2. Broader (full) clip H/2<a<=3H/4, targets H+2..3H/2, both endpoints within old bitmap. The broader clip is a fixed ordered donor subcarrier, not the exact A.7 ratchet or a proof of its reset embedding. No Drive or Lean changes. Source bank from supplied native_v07_reference.py `wave_horizon_primes`. On each mod420 phase retain donor F whose complement clears 3,5,7, then use all tail prime sources >7 through sqrt(max upper endpoint). All 4 donor mod12 rails retained. Prefix membership varies across +2 targets but is constant within mod420. A donor belongs to one rail; each target's sum across donor rails is exact for ordered orientation, not necessarily unique unordered pairs in broader frame. All PA-PA survivors exact; raw multiplicity counts are NOT LPF disjoint counts.

## Exact quantities
For upper address b=E-a, m(b)=number of tail primes p dividing b with p²<=b. U=sum m; C=sum max(m-1,0); W=|F|-U+C. Define net shadow N_t=U_t-C_t. Initial reserve excursion L_t=(N_t-N_0)-(|F_t|-|F_0|)=W_0-W_t. Maximum L is W0-min W, with t=0 included. Separate pure net increase max(N_t-N0) and running peak drawdown max_{i<=j}(W_i-W_j). Do not confuse those with initial-reserve excursion. All integers. In fixed mod420 branches delta F=0, so cumulative loss is exactly delta U-delta C. For +2 full traversal donor capacity changes due to the frozen-prefix mask, so raw net shadow growth alone cannot characterize the reserve.

## Results
All even targets: 2520 legacy8, 20160 legacy9, 10080 full8, 90720 full9. 3456 selected legacy10 targets (phases 4,54,214,264 mod420, 864 each). Total 126936 target records, 3124 summary records including disjoint rail breakdowns and overlapping aggregate/phase/family summaries. Native source bank checked against independent Eratosthenes reference, every W checked against the prime complement bitmap, exact credit computed directly from guarded rays. All previously saved v3 donor counts and actual minimum values match on overlapping branches/rails. No upper bitmap is used to construct the raw strike and credit counts; separate reference only audits. This still enumerates finite targets; no uniform proof.

| clip | N | W0 | min W | initial reserve max loss | pure net max increase | peak-to-trough drawdown |
|---|---:|---:|---:|---:|---:|---:|
| legacy | 8 |194|182|12|671|592|
| legacy | 9 |1512|1218|294|5869|3744|
| full | 8 |128|94|34|435|406|
| full | 9 |967|701|266|3625|2484|

Full9 first target E=362882, F=2311,U=1732,C=388,W=967. Minimum at E=528686, F=2287,U=2302,C=716,W=701. Loss=570-328-(-24)=266. Largest pure net increase occurs at different target E=503160. Full9 peak drawdown 3185 at E=510510 to 701 at E=528686; this mixes six families and is not an excursion from E0. Within each fixed phase the largest full9 initial loss is 613 on phase210, E=363090 to 537390; F=7367, U=5657→7164, C=1301→2195, W=3011→2398. Largest relative initial loss across all full9 phase branches is 275/1004 at phase362, i.e. 27.39%; the maximum absolute and relative losses need not coincide. Maximum absolute same-phase drawdown across full9 is 879 on phase90. Full9 all 210 mod420 branches pass, including all six families, but measured and not prospective-uniform.

Max initial loss across fixed phases: legacy8 134, legacy9 750, full8 101, full9 613, selected legacy10 2206. Selected 10! worst E=3628854→3949314, phase54, U rises 6552, credit rises 4346, W=20729→18523. Existing synchronized v3 portfolio gives W>=15249 for that branch, hence measured initial W0 minus portfolio floor bounds loss by 5480. Portfolio lower bounds require finite synchronized lag evaluation; this is NOT a lag-independent symbolic producer. V3 independent resonance envelope remains weaker. Retain negative results from v3.

## Mathematical next step
For arbitrary branch, a certified initial W0 and prospective floor W>=L imply max initial loss<=W0-L. For a real continuation proof, derive a net excursion ceiling directly from time-coupled source transitions and entrant/exit corrections, uniformly on the prescribed J1 clip and reset. Mere exact evaluation of U,C over a whole finite frame does not establish this. A positive finite minimum, even across all phases at one factorial, cannot be extrapolated. Avoid requiring every prime rail individually positive when the legal coupling is a union of disjoint rails. Do not combine different phase starting reserves to form one invalid worst-case comparison.

## Reproduction
Run `python excursion.py` in this directory (NumPy). Includes previous v3 CSVs for cross-check, native reference, full per-target traces and aggregate/phase/rail summaries. For each row, `max_cumulative_loss = delta_U - delta_C - delta_F`; `max_net_increase` is separately recorded. `portfolio_margin` and `certified_loss_upper` are populated only where a prior v3 synchronized portfolio was available. No Lean compilation.
