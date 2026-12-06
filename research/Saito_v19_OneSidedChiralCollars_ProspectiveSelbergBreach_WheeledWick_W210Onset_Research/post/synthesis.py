"""Gather independent controls after opening and price the six mission gates."""
from pathlib import Path
import json,sys
from guard import ROOT,check
sys.path.insert(0,str(ROOT))
from audits import axioms,face_barrier,forced_gram,gram_graph,logticks,parent_parity,prospective_summary
import static
def write(name,data):
    (ROOT/'receipts'/name).write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
def main():
    seal=check()
    read=lambda name:json.loads((ROOT/'receipts'/name).read_bytes())
    result=prospective_summary.summary(ROOT/'forecasts')
    write('forecasts_summary.json',result)
    f2=json.loads((ROOT/'forecasts/F2.json').read_bytes())['rows']
    from fractions import Fraction as F
    from forecast import hnorm,divisor_amp,directed
    from functools import cache
    @cache
    def norm(n,b):return hnorm(n,b,tuple(divisor_amp(n,b)[1].values()))
    f3=json.loads((ROOT/'forecasts/F3.json').read_bytes())['rows']
    joint={(r['N'],r['base']):r['combined_full_ticks'] for r in f3};ab=[]
    for b in f2:
        n,base=b['N'],b['base'];B0,B1=b['budget_abs_ticks'];g0,g1=joint[n,base]
        assert 0<g0<=g1 and b['max_period']<=2*n
        quotients=[F(v,g) for v in (B0,B1) for g in (g0,g1)]
        H=norm(n,base)
        ab.append(dict(N=n,base=base,collar=b['collar'],moduli=b['moduli'],B_over_H_ticks=b['ticks'],
          split_gap_over_H_ticks=directed(F(B0-g1,2**66)/H,F(B1-g0,2**66)/H),
          split_ratio_ticks=directed(min(quotients),max(quotients))))
    write('w2_split_standard_ablation.json',dict(evidence_class='CERTIFIED_FINITE',inputs='sealed F2 and F3 only',scale=66,rows=ab))
    proofs=face_barrier.run()
    for r in proofs:
        r['evidence_class']='CERTIFIED_FINITE'
    ints=dict(evidence_class='CERTIFIED_FINITE',seal=seal,radicals_and_quantiles=axioms.run(),unallocatable_gram_entry=forced_gram.run(),rail_graph=gram_graph.run(),directed_arithmetic=logticks.run(),parent=parent_parity.run(f2),gram_saturation=proofs)
    write('independent_audits.json',ints)
    blues=static.check();write('run36_static.json',dict(evidence_class='CERTIFIED_FINITE',blueprints=blues,elaboration='not run'))
    traps=[read(k) for k in ('w1_mutation.json','w2_mutations.json','w3_mutation.json','w4_mutation.json')]
    assert traps[0]['bounds_emitted']==0 and traps[0]['rejected']
    assert traps[1]['emitted_certificates']==0 and all(traps[1][k]=='rejected' for k in ['over_horizon','misnormalized','dropped_binding_gram'])
    assert traps[2]['wick_flip']['bounds_emitted']==0 and traps[2]['wick_flip']['candidate_value']>traps[2]['wick_flip']['allowed_indicator']
    assert traps[3]['bounds_emitted']==0 and traps[3]['rejected'] and ints['directed_arithmetic']['excess']==7134
    exact=(result['full_standard_one_tick']==36 and result['full_selected_one_tick']==32)
    wheel=read('w4_census.json');assert len(wheel['predetermined'])==32 and len(wheel['local_scan'])==50 and wheel['W210_checked']>=82
    write('gate_evidence.json',dict(evidence_class='CERTIFIED_FINITE',seal=seal,
        intake={'spec_and_archives':3,'companion_entries':32,'parent_entries':994},
        forecasts={'count':8,'queries':0},priority_precision={'met':exact,'budget':[204,204],'standard':[result['full_standard_one_tick'],36],'selected':[result['full_selected_one_tick'],32]},
        parity={'W2_direct_periods':traps[1]['direct_period_rows'],'W210_dual':wheel['W210_checked'],'packing_direct':result['CRT_checks'],'wick_maximum_cells':9},
        adversarial_families=5,mutant_bounds=0,blueprints=4,theorems=16,
        replay_check='Verifier measures the fresh extraction and compares the rebuilt bytes with the supplied ZIP.'))
if __name__=='__main__':main()
