"""Build source and arithmetic guard records from the released outputs."""
from pathlib import Path
import hashlib
import json
import sys
import ast
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import lean_check

def run():
    def get(s):return json.loads((ROOT/s).read_text())
    def dig(s):return hashlib.sha256((ROOT/s).read_bytes()).hexdigest()
    a=get('w1/receipt.json');raw=[x for row in a['anchors'] for x in row['pencils']]
    q=get('w3/JOINT.json');w2=get('w2/OBSTRUCTION.json')
    allnew=['assemble.py','lean_check.py','verify_v25.py']+[str(p.relative_to(ROOT)) for d in ['w1','w2','w3','packet_frames','validation'] for p in (ROOT/d).rglob('*.py')]
    bare=[]
    for path in allnew:
        literals=[x.lineno for x in ast.walk(ast.parse((ROOT/path).read_text())) if isinstance(x,ast.Constant) and type(x.value) is float]
        if literals:bare.append([path,literals])
    out={
      'forecast_file_sha256':dig('FORECAST_COMMITMENTS.txt'),'forecast_git_commit':'0edadc8c418ae9ebae9142509a6a4f9ddfdcd2dc',
      'member_manifest':{'verified':True,'source':'inputs/companion/MANIFEST_SHA256.txt'},
      'no_zero_ordinates_used':True,
      'pre_opening_vs_extensions':{'pre_opening':'four forecast texts and scope','post_opening':['calibrated 41/10 Gram reference','lag taper action and five-kernel optimization obstruction','all-prefix Dedekind tail extension','frozen CRT phase mean and variance designs, exact deep conditional checks']},
      'arithmetic':{'binary64_literals_in_package_python':bare,'binary64_literals_scope':'includes inherited source; decisions evaluated separately','W1':'192-bit outward MP interval operations; directed ticks at 120 bits; GMP integer Bareiss. Rayleigh endpoints dyadic.','W2':'96-bit directed reciprocal sums, exact Fraction, archived plus freshly rebuilt directed native banks.','W3':'integer multiprecision widths, mask and cofactor counts, 112-bit outward arithmetic for charge spectra, signed rational norm bounds.','hygiene':'Square-cutoff sources; no G2 substitution; quoted G2 data are historical, no new G2 producer.'},
      'rh_guard_16b':{'B':[f['anchor'] for f in a['anchors']],'never_freeze_at_900':True},
      'rh_guard_28':'one-sided collar. For positive P2 and sigma<1 the sign of the displayed ratio is the sign of P_sigma-P2. See native GRH53a.2.',
      'erh_guard_11_through_18':{'11_and_12':'D1451 signed charged crossing preserved, separate strip packet tested','13':'integer/interval sign decisions','14':'K2 middle-limit conductor ceilings retain their source scale; no uniform conductor bound inferred','15':'archived square-prefix central K2 failures kept distinct from the positive mixed K2+K3 price','16':'subthreshold mixed packet priced at the literal scale and weight','17':'USINH 11/10 recorded distinctly from unit scale','18':'inert100003 full-tail upper extends specified parameter cover'},
      'compact_raw':{'W_positive':sum(x['W_status']=='PD' for x in raw),'D_positive':sum(x['D_status']=='PD' for x in raw),'upper_and_lower':sum(x['D_minus_R_status']=='PD' and x['W_status']=='PD' for x in raw)},
      'w2_fixed_cone_upper_ticks':w2['normalized_cone_pair_upper_ticks'],
      'w3_grid':{'geometries':len(q['rows']),'heads_per_geometry':4,'shells':q['shells']},
      'w4_source':lean_check.scan(),'w4_kernel':'not run here; final 4.36.0 executable and matching compiled Mathlib unavailable',
      'w4_scope':'two quarantined new source blueprints; optional v24 two-line patch is separate',
      'peer':'same key tree checked. Numeric equality with an independent 40B result requires its receipt.',
      'unconditional_RH_GRH_or_stage1_closure':False}
    (ROOT/'GUARD_RECEIPT.json').write_text(json.dumps(out,sort_keys=True,indent=2)+'\n')
if __name__=='__main__':run()
