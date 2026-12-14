"""Package guard audit, not a substitute for native semantic or Lean elaboration audit."""
import ast,json,re,hashlib,sys,zipfile
from pathlib import Path
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parent
def reject(x):raise ValueError('noninteger JSON numeric token: '+x)
def load(p):return json.loads(p.read_text(),parse_float=reject,parse_constant=reject)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run():
    jsons=sorted(ROOT.rglob('*.json'))
    for p in jsons:load(p)
    pya=sorted(ROOT.glob('*.py'));astnodes=0;bad=[]
    for p in pya:
        t=ast.parse(p.read_text());astnodes+=sum(1 for _ in ast.walk(t))
        for n in ast.walk(t):
            if isinstance(n,ast.Constant) and isinstance(n.value,float):bad.append([p.name,n.lineno,'float literal'])
            if isinstance(n,ast.Call):
                name=n.func.id if isinstance(n.func,ast.Name) else n.func.attr if isinstance(n.func,ast.Attribute) else ''
                if name in ('gcd','lcm','float','sqrt','log'):bad.append([p.name,n.lineno,name])
    for p in sorted(ROOT.glob('*.cpp'))+sorted(ROOT.glob('*.hpp')):
        if re.search(r'\b(?:gcd|lcm|sqrt|log)\s*\(|\b(?:float|double)\b',re.sub(r'//[^\n]*|/\*.*?\*/','',p.read_text(),flags=re.S)):bad.append([p.name,0,'C++ lexical operator'])
    assert not bad,bad
    drafts=[]
    for p in sorted((ROOT/'blueprints').rglob('*.lean')):
        s=p.read_text();a=len(s.splitlines());dis='RiemannHypothesis' not in str(p.relative_to(ROOT/'blueprints'))
        f=re.findall(r'\b(?:sorry|admit|omega|decide|native_decide|bv_decide|axiom|Classical|maxRecDepth|maxHeartbeats)\b',s)
        assert not f and a<450,(p,f,a)
        if dis:assert not re.search(r'ℝ|ℂ|\b(?:Real|Complex|MeasureTheory)\b|public import RiemannHypothesis',s),p
        drafts.append({'path':str(p.relative_to(ROOT)),'lines':a,'discrete':dis,'sha256':sha(p),'compiled':False})
    assert len(drafts)==4
    with zipfile.ZipFile(ROOT/'INPUT_TOOLKIT.zip') as z:
        m=z.read('Saito_v35_Toolkit/SHA256SUMS.txt').decode().splitlines()
        for l in m:
            h,p=l.split(maxsplit=1);assert hashlib.sha256(z.read('Saito_v35_Toolkit/'+p)).hexdigest()==h
    c=load(ROOT/'CROSSCHECK_S35_R50.json');assert c==load(ROOT/'receipts/CROSSCHECK_S35_R50.json')
    a=load(ROOT/'receipts/ALGEBRA_CONTROLS.json');t=load(ROOT/'receipts/TOOLKIT_SELFTEST.json');raw=load(ROOT/'NFF_EXPLORATORY_RAW.json')
    assert c['WP1']['positive_bernstein_cells']==1950 and c['WP1']['independent_quadrature_intersections']==2412 and c['WP1']['patch_cells']==1515
    assert c['WP3']['strict_aligned_2A_handoffs']==8 and c['WP4']['native_gaussian_clocks']==81
    assert t['c34_g9_signed_beltrami_indefinite_ok'] and t['c34_g3_closed_16_25_collision_ok']
    assert a['checks']['timed_surface_and_roundtrip']==1002 and c['WP1']['cosmic_finite_grid_negative_count']==0
    assert all(F(*r['trimmed_kappa'])<F(8,5) for h in c['WP2']['h1_diagnostic'] for r in h['rails'])
    assert all(v['rule']=='EXPLORATORY_RECEIPT_MISSING_METRICS' for v in raw['violations'])
    q=[]
    for N in (10000,100000,500000,1000000):
        z=load(ROOT/f'receipts/QUOTIENT_{N}.json');r=z['reference'][-1];assert r['omega_ge4']==r['species_split_violations']==r['gpf_gt_N_collisions']==0;assert r['prime_count']==z['forecasts'][-1]['prime_floor']
        q.append({'N':N,'omega2':r['omega2'],'omega3':r['omega3'],'multiplicity':r['multiplicity'],'decoder_checks':r['ratio_roundtrips']})
    # Evidence is scoped, never upgrade a paper guard or finite control to full semantic certification.
    guards=[('C34-G1','height normalization','60 exact pencil checks + toolkit cosmic height'),('C34-G2','nondegenerate scale','1002 timed roundtrips; explicit nonzero scale'),('C34-G3','open square shell','closed endpoint collision + full-shell ratio checks'),('C34-G4','source/physical/rank/depth separation','distinct bands, exact multiplicity, Ω and exponent records'),('C34-G5','actual signed carry','874 sampled carries; native aliases remain uncompiled'),('C34-G6','unit vs conjugate tie','81 clocks, 4225 conjugation comparisons; distinct phase'),('C34-G7','central orbit parity','10 exact multiplicity decompositions and root-sign correction'),('C34-G8','finite positivity not all-degree','cosmic and mixed synthetic separators; 147-digit sufficient elevation'),('C34-G9','signed aggregate not PSD','toolkit indefinite subtraction and exact negative control'),('C34-G10','local not uniform','1515 certified integer-grid disks; uniform false'),('C34-G11','signed overlap/truncation','nine degree-three floors independently verified; exact sqrt-cutoff special case'),('C34-G12','complete bank / #169','dynamic bank, square-onset upper N, exact cofactor contraction; no uniform claim')]
    return {'acceptance':'PARTIAL_ACCEPTANCE','toolkit_hashes_verified':len(m),'python_files':len(pya),'python_ast_nodes':astnodes,'explicit_forbidden_call_or_literal_findings':bad,'json_float_values':0,'explicit_carrier_gcd_calls':0,'library_fraction_normalization_used':True,'drafts':drafts,'lean_compiled':False,'olean_size_verified':False,'full_transitive_import_and_liveness_audit_verified':False,'native_operator_receipts':{'actual_completed_function_bernstein_cells':1950,'independent_quadrature_bracket_intersections':2412,'local_patch_grid':1515,'gaussian_grid_pulse_checks':c['WP4']['gaussian_checks']['grid_pulse_iff'],'aligned_handoff_count':8,'timed_surface_checks':1002},'guardrails':[{ 'id':i,'invariant':v,'evidence':e,'scope':'preserved by stated proof domain and finite controls; no full Lean certification'} for i,v,e in guards],'species_controls':q,'official_exploratory_audit_passed':raw['passed'],'official_raw_receipt_schema_findings':raw['violation_count'],'official_non_schema_findings':sum(v['rule']!='EXPLORATORY_RECEIPT_MISSING_METRICS' for v in raw['violations']),'full_peer_parity_verified':False,'open_producers':['all_degree_actual_prime_side_Bernstein_positivity','quantitative_native_compact_basis_and_PrimeEX_transfer','uniform_shell_capacity_and_full_cost_20x','prospective_original_H1_concentration_reconciliation','uniform_wave_handoff_and_independent_energy_producer','native_Lean_elaboration_and_full_Gaussian_adapter']}
if __name__=='__main__':
    from exact_io import dump
    dump(run(),sys.stdout)
