"""Serialize the peer's exact key tree with this run's observed values and scopes."""
import json,re
from pathlib import Path
from intake import ROOT,check
def load(path):return json.loads((ROOT/path).read_bytes())
def keys(obj):
    return {k:keys(v) for k,v in obj.items()} if isinstance(obj,dict) else None
def render():
    from lean_check import scan
    check()
    expected=json.loads(re.search(r'```json\s*(\{.*?\})\s*```',(ROOT/'inputs/MISSION.md').read_text(),flags=re.S)[1])
    w1=load('w1/shared.json');w2=load('w2/shared.json');w3=load('w3/shared.json')
    r=load('w3_rank/RESULTS.json');t=r['million']['local']['24']
    w1.update(klein4_G_N8_wavelocal_g5_gain_units=t['G5_gain'],klein4_G_N8_wavelocal_g7_exact_shells=t['G7_exact'])
    sample=r['million']['N1000000']['first_W']
    g=next(x for x in load('w3_rank/gaussian_source_caps.json')['rows'] if x['N']==1000000 and x['segment']=='first_W')
    w1['geometric_obstruction_ratio_by_width']['klein4_G_N8_subsegment_N1000000']=(
        f"single-bank count {(sample['Dmed']+sample['split_tail_bank'])}/{sample['Phi']}; Gaussian source placement {g['upper_ratios'][0]}; "
        f"16 unlocated {g['upper_ratios'][-1]}; physical {(sample['Dmed']+sample['Dsingle'])}/{sample['Phi']}")
    w1['w1_guards']+=['The local G5 gain uses physical 24-blocks on the complete Gaussian fan. A narrow ordinary pronic window can contain no Gaussian prime.',
        'The cofactor head ladder and phase-placement holdouts were designed after the first opening. They use only source data on replay. All claimed lower counts concern the finite stated grids.']
    w3['G_N8_first_B6_ge_28_N_or_horizon']=r['first_B6']
    w3['masked_U6_width64_exact_past_1M']=r['independent_checks']['points'][str(r['first_rank9']['N'])]['uncorrected_false_units']==0
    w3['w3_guards']+=['The Boolean covers the full reported horizon including the first nine-source shell. Original masked U6 is exact through N=3387170 and has a one-unit overcharge at N=3387171.',
        'B6 first jumps to 29 at N=1475884. The two-million continuous scan is followed by two separate ten-thousand-shell bands.']
    fields=(w1,w2,w3,scan(ROOT))
    obj={'schema_id':expected['schema_id']}
    for key,val in zip(list(expected)[1:],fields,strict=True):obj[key]=val
    if keys(obj)!=keys(expected):raise ValueError('Peer keys mismatched')
    return (json.dumps(obj,indent=2,ensure_ascii=False)+'\n').encode()
if __name__=='__main__':
    (ROOT/'CROSSCHECK_R40A5_S24.json').write_bytes(render())
    print('Peer receipt regenerated and complete nested key tree compared with mission text.')
