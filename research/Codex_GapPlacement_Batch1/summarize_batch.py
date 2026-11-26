"""Assemble the report and cross-topic CSV from the immutable prospective receipts."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import isqrt
import hashlib
import json

import numpy as np

from batch_common import ROOT, COUPLINGS, SOURCE, donors, csv_write, json_bytes
from t1_wide_band_bipartite_scaling import METHODS


def receipt(topic):
    base=ROOT/f't{topic}_prospective.json'
    run=json.loads((ROOT/f't{topic}_run.json').read_text())
    audit=json.loads((ROOT/f't{topic}_audit.json').read_text())
    data=base.read_bytes()
    assert audit['byte_identical'] and audit['soundness_violations']==0
    assert run['prospective_sha256']==audit['prospective_sha256']==hashlib.sha256(data).hexdigest()
    return json.loads(data)['result'],run,audit


def source_model(r):
    # A fully-active complete-period ANOVA benchmark. Its diagonal is
    # compared with the observed signed margin, never used as a certificate.
    H=r['H']; delta=r['delta']; width=r['width']
    bank=donors(2*delta+1,width-delta-1)
    residue=int(r['family'][1:])
    selected=int(np.count_nonzero((residue-bank)%3!=0))
    ps=SOURCE(isqrt(r['upper_segment'][0]))
    z=r['z']; c=r['split']
    rho=Fraction(1)
    for p in ps:
        if 3<p<=z:
            rho*=Fraction(p-1,p)
    mid=1-sum((Fraction(1,p) for p in ps if z<p<=c),Fraction())
    high=1-sum((Fraction(1,p) for p in ps if p>c),Fraction())
    mu=selected*rho*mid*high
    var=Fraction(r['periodic_model_diagonal_variance'])
    rad=(r['count']-1)*var*mu.denominator**2
    diagnostic=-((isqrt(rad.numerator//rad.denominator)-mu.numerator)//mu.denominator)
    return {'factorial':r['factorial'],'delta':delta,'family':r['family'],'coupling':r['coupling'],
            'mean':str(mu),'lag_free_diagonal':str(var),'diagonal_only_floor_diagnostic':diagnostic}


def smooth_diagnostics(stencils):
    hi=max(r.get('max_lower',3) for r in stencils)
    out=[]
    for ps in [(2,3),(2,3,5),(2,3,5,7),(2,3,5,7,11)]:
        S={1}
        for p in ps:
            source=sorted(S)
            for x in source:
                while x*p<=hi:
                    x*=p; S.add(x)
        # Independent stripping validation on the complete bounded interval.
        strip=np.arange(1,hi+1,dtype=np.int64)
        for p in ps:
            while (mask:=strip%p==0).any():
                strip[mask]//=p
        assert set((np.flatnonzero(strip==1)+1).tolist())==S
        pairs={d:[x for x in sorted(S) if x%2 and x+d in S] for d in (2,4,6)}
        block=[x for x in sorted(S) if x%6==5 and all(x+d in S for d in (2,6,8))]
        for x in block:
            assert all(__import__('math').gcd(x+i,x+j)==1 for i,j in combinations((0,2,6,8),2))
        footprints=[]
        for record in stencils:
            if 'stencil' not in record:
                continue
            worst=[3+2*(record['worst_shift']+j) for j in record['stencil']]
            footprints.append({'gap':record['gap'],'sites':len(worst),'smooth':sum(x in S for x in worst)})
        out.append({'sources':ps,'bound':hi,'smooth_sites':len(S),
                    'odd_pair_counts':{d:len(v) for d,v in pairs.items()},
                    'odd_pair_last_starts':{d:max(v,default=None) for d,v in pairs.items()},
                    'centered_all_smooth':len(block),'worst_footprints':footprints})
    return out


def render():
    (a,ar,aa),(b,br,ba),(c,cr,ca)=[receipt(i) for i in (1,2,3)]
    models=[source_model(r) for r in a['resets']]
    (ROOT/'diagonal_model_diagnostics.json').write_bytes(json_bytes(models))
    smooth=smooth_diagnostics(b['stencil'])
    (ROOT/'bounded_smooth_diagnostics.json').write_bytes(json_bytes(smooth))
    yield_rows=ca['yield_audit_rows']
    csv_write(ROOT/'t3_yield_audit_summary.csv',yield_rows)
    cross=[]
    for r in a['resets']:
        cross.append({'experiment':'T1B','scale':f"{r['factorial']}!/{r['delta']}",
                      'family':r['family'],'coupling':r['coupling'],'exact_minimum':r['minimum'],
                      **{k:r[k] for k in ('ls2','m4','mod5_ls2','mod35_m4')}})
    for r in b['turnover']:
        cross.append({'experiment':'T2B','scale':f"{r['factorial']}!",
                      'family':r['family'],'coupling':r['coupling'],'exact_minimum':r['minimum_native'],
                      'max_distinct_new_owners':max(x['distinct_new_handoff_owners'] for x in r['transitions'].values())})
    for r in yield_rows:
        if r['domain']=='Goldbach':
            base=max(M for M in (100000,500000,1000000) if M<=r['pivot'])
            cross.append({'experiment':'T3A','scale':str(base),**r})
    for r in c['newton']:
        for fam,s in r['families'].items():
            if s.get('lags'):
                base=max(M for M in (10000,100000,1000000) if M<=r['base'])
                cross.append({'experiment':'T3B','scale':str(base),'family':fam,
                              'coupling':COUPLINGS[int(fam[1:])%6],
                              'stride_M':r['step'],'width':r['width'],**s})
    cross.extend(c['lighthouse']['counts'])
    groups=defaultdict(list)
    for r in cross:
        if r.get('coupling'):
            k=(r['experiment'],r.get('scale'),r.get('coupling'),r.get('wheel'),r.get('tiles'),r.get('stride_M'),r.get('width'))
            groups[k].append(r)
    for (exp,scale,coup,wh,tiles,step,width),rs in groups.items():
        row={'experiment':exp,'scale':scale,'family':'coupling aggregate','coupling':coup,
             'wheel':wh,'tiles':tiles,'stride_M':step,'width':width}
        for k in ('exact_minimum','ls2','m4','mod5_ls2','mod35_m4'):
            if k in rs[0]:
                row[k]=min(r[k] for r in rs)
        for k in ('witness_floor','actual_witnesses','lags','pairs','in_multi_run'):
            if any(k in r for r in rs):
                row[k]=sum(r.get(k,0) for r in rs)
        if 'max_distinct_new_owners' in rs[0]:
            row['max_distinct_new_owners']=max(r['max_distinct_new_owners'] for r in rs)
        cross.append(row)
    csv_write(ROOT/'batch1_rail_coupling_summary.csv',cross)

    def num(n):
        return '—' if n is None else f'{n:,}'
    def pct(x,y):
        return '—' if not y else f'{100*x/y:.3f}%'
    def table(headers,rows):
        return '\n'.join(['| '+' | '.join(headers)+' |','|'+'|'.join(['---']*len(headers))+'|',
                          *['| '+' | '.join(str(x) for x in row)+' |' for row in rows]])
    out=['# Codex Gap Placement Batch 1',
         'All three prospective receipts were frozen before the corresponding independent upper-prime audit. '
         'Each audit rebuilt the prospective object and matched its bytes before generating an upper-prime mask. '
         'All certified inequalities used integer arithmetic or exact rational bounds. Every audit reported zero soundness violations.',
         'The [arithmetic ledger](ARITHMETIC_IDENTITIES_Batch1.md) states the identities for all admissible parameters and the verified finite domains.',
         '## Reproduction and receipts']
    out.append(table(['Topic and script','Prospective build','Audit rebuild + verification','Artifacts'],
        [(i,f"{run['build_seconds']:.3f} s",f"{aud['build_seconds']:.3f} s + {aud['audit_seconds']:.3f} s",
          f"[Run](t{i[0]}_run.json) · [Prospective](t{i[0]}_prospective.json) · [Audit](t{i[0]}_audit.json) · [CSV](t{i[0]}_summary.csv)")
         for i,run,aud in [('1 [Gap and reset](t1_wide_band_bipartite_scaling.py)',ar,aa),
                           ('2 [Stencil and clock](t2_replay_stencil_and_clock_avoidance.py)',br,ba),
                           ('3 [Geometry and Lighthouse](t3_gap_placement_pincer_newton_lighthouse.py)',cr,ca)]]))
    out+=['Run each script from this directory with `python -B SCRIPT --prospective-only`, then '
          '`python -B SCRIPT --audit`. The workspace Python supplied NumPy. '
          'Run `python -B summarize_batch.py` after all three audits. The script regenerates the '
          '[rail and coupling CSV](batch1_rail_coupling_summary.csv), the [pincer yield audit CSV](t3_yield_audit_summary.csv), '
          'and the tables below from the linked receipts.',
          '## Topic 1 · Guarded bands and reset scaling',
          'The band construction takes the largest aligned band at the current right boundary, assigns its clipped portion once, '
          'and continues leftward. All adjoining positions and gaps are retained when reading the combined carrier. '
          'The sliding field is the proper-square-onset quantity `rough * (1 - a) * (1 - b)`. '
          f'The independent audit checked {num(aa["pointwise_site_comparisons"])} site inequalities and equality of the sliding field at every audited site. '
          'The v2 comparison searched widths through 2,048 slots. A dash marks an unresolved cap within that budget.',
          table(['X','Carrier','v2 cap','Global cap','Sliding cap = observed'],
                [(num(r['scale']),r['carrier'],*(num(r['caps'][m]['cap']) for m in METHODS)) for r in a['gaps']]),
          'Each sliding cap equals the audited maximum at all four scales and all seven carriers. '
          'The largest gap between the global and sliding ceilings occurs on R7 at the largest scale. The first-incidence counts below '
          'use identical proper-wheel endpoint candidates and sum over width/carrier tests. An interior exclusion proves a prime '
          'between the candidate endpoints. Remaining rows still need an endpoint or interior check.',
          table(['X','Earlier W30030 candidates','v2 remaining','Global remaining','Sliding remaining','Global active edges / eligible'],
                [(num(x),num(sum(r['earlier_w30030'] for r in a['gaps'] if r['scale']==x)),
                  *(num(sum(r['remaining'][m] for r in a['gaps'] if r['scale']==x)) for m in METHODS),
                  f"{num(e['active_edges'])} / {num(e['eligible_edges'])}")
                 for e in a['edge_cost'] for x in (e['scale'],)]),
          f'The three signed odd fields at the largest scale use {num(a["edge_cost"][-1]["raw_field_bytes"])} bytes. '
          f'Topic 1 peaked at {num(ar["peak_rss_kib"])} KiB including per-carrier prefix arrays. '
          'The [prospective receipt](t1_prospective.json) retains exact edge incidences, rough counts, and band coordinates.',
          'The reset width is clipped to the actual intersection with its theorem band, then aligned downward to a multiple of 12. '
          'The lower bank uses the strict common subclip from A.7. The arithmetic margin equals the independent witness count '
          f'at all {num(aa["exact_zero_slack_reset_targets"])} targets. The prospective per-target ledger retains all six OMC counts '
          'and the chiral witness sum on the same unconditioned odd carrier.',
          table(['Anchor','Δ','Physical sliver','Min exact','Min LS2','Min fourth','Min mod-5 LS2','Min mod-7 LS2','Min mod-11 LS2','Min mod-35 LS2'],
                [(f'{n}!',d,rs[0]['width'],*(min(r[k] for r in rs) for k in
                  ('minimum','ls2','m4','mod5_ls2','mod7_ls2','mod11_ls2','mod35_ls2')))
                 for n,d in sorted({(r['factorial'],r['delta']) for r in a['resets']})
                 for rs in ([r for r in a['resets'] if (r['factorial'],r['delta'])==(n,d)],)]),
          'Fourth-moment and source-phase floors carry the longer resets beyond the whole-family second-moment wall. '
          'At Δ=5,040 the 10! unpartitioned fourth-moment minimum is nonpositive. Some mod-7 and mod-11 second-moment '
          'floors are at most zero. Mod-5 supplies positive floors on every tested case. Mod-35 includes singleton children at Δ=120 and '
          'contains one- or two-target children at Δ=720, so those short-reset floors largely recover resolved lags.',
          'The MK.2 periodic component is computed from the square-free conductors giving at least two hits in a complete clipped '
          'residue class. On a stride-12 odd chart such conductors satisfy \\(d\\le 3(N-1)\\). Histograms on the physical lower donor '
          'bank provide their exact phase sums, with onset clipping as needed. The remaining signed field is \\(B=M-P\\).',
          table(['Anchor','Δ','Minimum ρ','Maximum ρ','Empirical / complete-ray diagonal range'],
                [(f'{n}!',d,f"{min(r['rho_display'] for r in rs):.4f}",f"{max(r['rho_display'] for r in rs):.4f}",
                  f"{min(r['empirical_to_ray_diagonal_display'] for r in rs):.4f}–{max(r['empirical_to_ray_diagonal_display'] for r in rs):.4f}")
                 for n,d in sorted({(r['factorial'],r['delta']) for r in a['resets']})
                 for rs in ([r for r in a['resets'] if (r['factorial'],r['delta'])==(n,d)],)]),
          'Signed cancellation is strong on every tested clip and weakens markedly as the lag interval grows to Δ=5,040. '
          'The [lag-free diagonal diagnostic](diagonal_model_diagnostics.json) computes the complete-period first-order mean, '
          'variance, and its implied floor from source histograms. It is a model benchmark. Shared-phase and clipped signed '
          'covariances remain necessary for a certified finite-interval floor.',
          '## Topic 2 · Backward stencils and ordered owner turnover']
    in_scope=[r for r in b['stencil'] if r['Q']<=10**9 and r.get('shifts')]
    ext=[r for r in b['stencil'] if r['Q']>10**9]
    out+=[f'The independent segmented audit found all {ba["exhaustive_records_verified"]} maximal records through \\(10^9\\), '
          'including the boundary gap \\(2\\to3\\). The stencil experiment covers the 29 odd-start records plus four supplemental '
          'widths (354, 464, 514, 652), whose published starts exceed the cutoff. '
          'The catalog provides frozen endpoint metadata. Stencil membership is established by the native guarded square-source '
          'exclusion before any upper-arm audit is generated. [Published maximal record catalog](https://t5k.org/notes/GapsTable.html)',
          f'All {sum(r["shifts"] for r in in_scope):,} in-scope even shifts and {sum(r["shifts"] for r in ext):,} supplemental shifts are covered. '
          f'A size is exact on {sum(r.get("exact_search",{}).get("status")=="optimal" for r in b["stencil"])} of the 33 odd-start pools. '
          'The other 16 carry an exact lower/upper size bracket with the search budget or pool-size wall exposed. '
          'The candidate pool extends to the largest of the four deterministic backward widths, clipped at 3.',
          table(['Gap','Starting prime','Proved size lower bound','Constructed size','Stencil span','Min overlap'],
                [(r['gap'],num(r['P']),r['exact_search']['lower_bound'],r['size'],num(r['span']),r['minimum'])
                 for r in b['stencil'] if r['gap'] in (154,210,282,354,464,514,652)]),
          'The \\(2g\\), \\(4g\\), and \\(\\lfloor g\\ln P\\rfloor\\) deterministic pools cover every tested odd-start record. '
          'The \\(\\lfloor\\sqrt P\\rfloor\\) pool has a hole at the record of width 8. '
          'Diameter, same-rail stride, exact-depth cofactor windows, and required distinct-owner counts are in the per-record receipt. '
          'The [bounded smooth-form diagnostics](bounded_smooth_diagnostics.json) enumerate the Størmer/Mahler patterns only through '
          'the largest actual stencil footprint and compare them with independent integer factor stripping.',
          table(['Anchor','E00','E02','E04','E06','E08','E10','Largest distinct new-owner load'],
                [(f'{n}!',*(r['minimum_native'] for r in rs),
                  max(t['distinct_new_handoff_owners'] for r in rs for t in r['transitions'].values()))
                 for n in (8,9,10,11) for rs in ([r for r in b['turnover'] if r['factorial']==n],)]),
          'At the worst lag of each family, the +2/+4/+6/+8/+12 transitions retain carried, released, newly blocked, old owner, '
          'and new owner counts. An external prime \\(q\\ge5\\) is coprime to each of these shifts. The audit confirms zero such '
          'same-owner returns on every inspected transition. The recorded finite handoff load grows with the donor bank and '
          'can use distinct owners. Probes just beyond a reset use the same lower bank and remain below its old upper bitmap ceiling.',
          table(['10! family','Coupling','Tile donors','Coset ceiling before overlap','Joint cap','Residual floor'],
                [(r['family'],r['coupling'],r['carrier_size'],r['K_coset'],r['K_joint'],r['floor']) for r in b['packing']]),
          'Here the joint cap uses the bipartite debit and the exact finite raw candidate union. The separately constructed LPF '
          'assignment attains the cap and respects the same-rail and pair-incidence constraints. This finite equality still '
          'requires the complete native source horizon. A scalable distinct-owner threshold remains open.',
          '## Topic 3 · Placements, Newton intervals, and Euclidean fractions']
    out+=['Goldbach uses the six consecutive midpoints at each requested base to cover all six even families. '
          'Each of the three wheel catalogs is tested at every requested tile count. Legendre uses all four rails plus the '
          'whole shell. The Ptolemy comparisons use integer outward enclosures at scale \\(2^{72}\\). The diminishing-capacity '
          'heap compares exact rational increments and certifies a lower witness cardinality.',
          table(['Domain and scale','Nonempty cells','Count-inconclusive','Geometry-union rescues','Gain over oldB'],
                [(f'Goldbach {num(M)}',*(sum(r.get(k,0) for r in c['pincer'] if r['domain']=='Goldbach' and M<=r['pivot']<M+6)
                 for k in ('cells','count_inconclusive','union_rescue','union_gain_over_oldB'))) for M in (100000,500000,1000000)]+
                [(f'Legendre {num(S)}',*(sum(r.get(k,0) for r in c['pincer'] if r['domain']=='Legendre' and r['pivot']==S)
                 for k in ('cells','count_inconclusive','union_rescue','union_gain_over_oldB'))) for S in (10000,50000,100000)]),
          'The rescue advantage is concentrated in the lowest Goldbach scale and the finer tiles. Higher scales have few or no '
          'count-inconclusive cells on these catalogs, so they offer little evidence for a systematic matched-count placement bias. '
          'The [yield audit](t3_yield_audit_summary.csv) retains the certified versus actual totals for every configuration, '
          'and the prospective CSV retains the exact matched-count energy ratios and center-of-mass sums.',
          f'Across {len(c["newton"])} Newton sequences of 100 steps, the longest stable run was '
          f'{max(r["longest_run"] for r in c["newton"])}. The offset controls for step 3 and 105 cover all three centered couplings. '
          'On frozen memberships the intrinsic degree-2 and anchored degree-4 differences terminate as predicted. '
          'Bernstein positivity certifies individual lag cells, with stable observed domains consisting of single lag cells '
          'on these tested clips. Every reported positive lag cell passed the independent upper-arm audit.',
          'For the Lighthouse calculation each pair retains its Euclidean quotient chain, eight mixed-radix digits per schedule, '
          'and exact full termination information from the factored reduced denominator. The Kempner depth uses the exact '
          'factorial valuation threshold. The harmonic denominator tracks the maximum exponent of the upper endpoint for the '
          'prime-conditioned lower bank. Cancellation changes Cayley slopes and circle denominators. The species-separation '
          'comparison across all five fraction readouts records these changes explicitly.',
          table(['Family','Coupling','Pairs','Reciprocal primorial','Reciprocal squarorial','Primary slope depth disagreements','Prime-pair pole events'],
                [(r['family'],r['coupling'],r['pairs'],r['signature0_primorial_terminates'],r['signature0_squarorial_terminates'],
                  r['signature1_depth_disagrees'],ca.get(r['family']+'_prime_pair_pole_events',0))
                 for r in c['lighthouse']['counts']]),
          f'The Gaussian mod-q pole relation was checked arithmetically. An audited prime pair has a pole at '
          f'`{ca["prime_pair_pole_counterexample"]}`, which gives an exact preservation condition for a Stage-1 pole-based filter. '
          f'The receipt also records a composite with Kempner depth larger than its largest factor '
          f'`{c["lighthouse"]["examples"].get("K_gt_gpf_ab")}` in the order M, a, b, depth, largest factor.',
          '## Lean hardening order',
          '**H1 first.** The physically clipped guarded-band cover remained exact on all seven carriers through 50 million and '
          'on every tested factorial-reset target. The principal finite theorem is the stitched cover with its boundary rows.',
          '**H4 next.** Preserve signed periodic/clipped covariance and the per-family phase floors. The wider resets show why '
          'a uniform grouped variance argument still needs the clipped term and a positive mean bound.',
          '**H3 stays a finite stencil and source-exclusion route.** The certified covers and zero persistence hold on their '
          'stated carriers. Distinct-owner handoffs remain and the larger stencil optima are bracketed.',
          '**H2 stays a placement portfolio.** Its extra rescues are few at the larger tested scales, and the moving catalog '
          'breaks at every sampled transition. Further hardening depends on a carrier with measurable multi-step stability.',
          'The verified domains are listed in the arithmetic ledger. The uniform J1 task is a positive floor on each admissible growing-frame family chart.']
    (ROOT/'REPORT_Codex_GapPlacement_Batch1.md').write_text('\n\n'.join(out)+'\n')


if __name__=='__main__':
    render()
