"""Assemble the neutral peer tree from producers; audit domains and arithmetic guards."""
import ast,hashlib,json,re
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def load(p):return json.loads((ROOT/p).read_text())
def emit(p,x):(ROOT/p).write_text(json.dumps(x,ensure_ascii=False,sort_keys=True,indent=2)+'\n')
def shape(s,v,path=''):
 if isinstance(s,dict):
  if not isinstance(v,dict) or set(s)!=set(v):raise ValueError('field mismatch at '+path)
  for k in s:shape(s[k],v[k],path+'.'+k)
 elif isinstance(s,list):
  if not isinstance(v,list):raise ValueError('expected list at '+path)
 elif s.startswith('<'):
  typ={'<int>':int,'<bool>':bool,'<str>':str}[s]
  if type(v) is not typ:raise ValueError('type mismatch at '+path)
 elif s!=v:raise ValueError('schema identifier mismatch')
def build():
 w1=load('w1/peer.json');w2=load('w2/peer.json');px=load('w3_primeex/peer.json');gt=load('gt/peer.json')
 w3={**px,**gt,'w3_guards':[
 'Fixed-field real-axis positivity and a two-field repulsion criterion have different domains. The finite signed L certificate uses [1/2,1].',
 'Five short split-prime bands are tagged; the native 19-M4 lower envelope decays with the conductor.',
 'OMC6, plus-two first owner, joint mod-12 cells, physical degree-seven prices and first-kill union events are tested on their specified finite carriers.',
 'Residue partition preserves the raw all-ones energy. Within-class centering changes the observable; width-six local twin or cousin rounding has one potential pair per family.'
 ]}
 s=load('validation/blueprints.json')['static'];w4={k+'_lines':v for k,v in s['blueprint_line_counts'].items()};w4['zero_forbidden_tokens']=(s['forbidden_source_tokens']==0)
 tree=dict(schema_id='CROSSCHECK_R41_S26',w1_native_eft_wave_segment_legendre=w1,w2_gap_r1_grh49b_grh50b_grh14_weil=w2,w3_gap_r2_primeex_split_desert_and_gt_native=w3,w4_lean_v436_blueprints=w4)
 shape(load('inputs/peer_schema.json'),tree)
 return tree
def guards():
 dirs=('w1','w2','w3_primeex','gt','validation')
 source=sorted(p for d in dirs for p in (ROOT/d).glob('*.py'))+[ROOT/n for n in ('assemble.py','verify_v26.py','lean_check.py')]
 literals={p.relative_to(ROOT).as_posix():[n.lineno for n in ast.walk(ast.parse(p.read_text())) if isinstance(n,ast.Constant) and type(n.value) is float] for p in source}
 literals={p:v for p,v in literals.items() if v}
 assert not literals,literals
 return {'prospective_forecasts':{'commit':'93414615c2b48a2e859c5ea18bd5844a2d52545e','seal_sha256':hashlib.sha256((ROOT/'FORECAST_COMMITMENTS.txt').read_bytes()).hexdigest()},
  'earlier_v25_archive_sha256':'c4304bbeda925b34210d9bfe3c0e624688129703f02932b36c544fa03cd16c6a',
  'arithmetic':{'new_python_binary64_literals':literals,'W1':'integer physical clocks, quotient and signed rational phase prices','W2':'directed arbitrary precision, integer lower/upper Gram tests and fraction-free minors','W3':'integer and outward interval tower, signed Abel cells, exact price and coalescence sums'},
  'gates':{'010_013_024':'physical quotient, remainder and wave coordinates; indexed RSC and A_sq,T from the original integer; weighted analytical receivers have their separately identified carrier','bisection':'admissible 4-divisible anchor and physical seam retained before character/kernel pricing','square_onset':'guarded prime power or bilateral composite strikes at physical q^2; T5 capacity endpoint q^3 is a support definition','Pvens_chiral':'odd first owners and both chiral classes; 2,3 ramification treated explicitly','G2':'signed odd Bonferroni degrees 5 and 7; normalized denominators 9 and 16; pointwise theorem in inputs/native/NonAdditive2DGeode.lean','G5':'fixed-origin waves [lo,lo+qW), quotient tests with onset inclusive','RH16b':'eight increasing cutoffs through 1441440, exponent groups p, even, odd>=3','RH28':'one-sided Mellin collar; independent real-axis Abel test','ERH13':'directed or exact sign tests'},
  'invariant_source':'inputs/v25/inputs/companion/01_framework_and_stage10_anchors/GEMINI.md','theorem_domains':'Scopes of pure receivers, measured certificates, finite-field continuum proofs and open uniform claims are in SOURCE_AND_CLAIM_LEDGER.md.',
  'zero_ordinates_used':False,'assumed_generalized_RH':False,'all_shell_or_all_conductor_closure':False,'r41_independent_peer_comparison':'requires external peer JSON','new_lean_compiler_status':load('validation/blueprints.json')['kernel_execution']}
if __name__=='__main__':emit('CROSSCHECK_R41_S26.json',build());emit('GUARD_RECEIPT.json',guards())
