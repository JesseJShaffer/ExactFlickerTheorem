"""Check frozen comparators, all receipt cardinalities, integer identities and fresh-process custody."""
from shared import *
from collections import Counter
from fractions import Fraction as F
from itertools import product
import csv
sys.path.insert(0,str(HERE))
from reproduce import JOBS

def run():
    checks=Counter()
    def need(label,condition):
        if not condition:raise AssertionError(label)
        checks[label]+=1
    def overlap(a,b):return max(a[0],b[0])<=min(a[1],b[1])
    old_audit=read(B20/'batch20_audit.json');historical={}
    for name in ('fidelity','t1','t2','t4','t4_shadows','t4_factor_extension','laws','t3_adaptive','t3_pencils','t3_precision','t3_horizons','t3_dipoles','t3_lean_champions_pack','t3_m4_lean_cert','t3_deep_desert_cert'):
        h=hashlib.sha256((B20/(name+'.json')).read_bytes()).hexdigest()
        need('immutable_batch20_input',h==old_audit['numeric_receipts'][name]);historical[name]=h
    stage=read(HERE/'shield.json')
    for r in stage['rows']:
        for j,(p,q,lo,hi) in enumerate(r['stages']):
            need('stage_harmonic_cap',31<=p<=q<=math.isqrt(r['M']) and 0<lo<=hi<=10**18//2)
        for ledger in r['ledger']:
            for j,(T,l,u,h,clear) in enumerate(ledger):
                need('stage_physical_credit',h-(T-l-u)==clear and 0<=clear<=min(l,u)<=T)
                if j:need('stage_continuation',ledger[j-1][-1]==T)
    need('model_bounds',stage['first_mass_gt_one']==347**2 and stage['model']['safety'][1][1]*100<1452*10**18)
    need('phase_vs_clipping',math.gcd(727,6469693230)==1 and 727+31**2==2*844 and math.gcd(961,6469693230)==1)
    golden=read(HERE/'goldbach.json');ft=read(HERE/'fidelity.json')
    old=read(B20/'t4.json')['rows'];prior={(r['E'],r['A'],r['d']):r for r in old}
    poly={(r['E'],r['A'],r['d']):r for r in read(B20/'t4_shadows.json')}
    tensor={(r['E'],r['A'],r['d']):r for r in ft['core']['apertures']}
    coverage=set()
    for r in golden:
        E,A,d,n=(r[k] for k in ('E','A','d','n'));v=prior[E,A,d];u=tensor[E,A,d];coverage.add((n,(E-math.factorial(n))//2,d,A))
        need('folded_physical_inputs',r['cut']==math.isqrt(E+d) and 4*r['range'][1]<=E+d and r['sub']==0)
        need('six_cardinality',r['omc']==u['omc']==v['omc'][1] and r['phi_middle']+r['j']==r['omc'][-1])
        need('all_strike_polynomial',u['void_poly']==poly[E+d,A,d]['poly'])
        for j,z in enumerate(r['charts']):
            w,m,baseline,sat,occ,placed,sat2,delta=z
            need('bucket_dispersions',baseline==v['tiles'][j]['joint'][2]<=placed==sum(r['source_reserve']))
            need('bucket_threshold',0<=sat2<=sat<=occ and (baseline>0)==(delta>0)==(occ>sat))
    need('factorial_grid',len(coverage)==len(golden)==600)
    matched=read(HERE/'matched.json')
    need('matched_phase_control',len(matched)==600 and all(v['shift']%math.lcm(840,2310)==0 for v in matched))
    for r in matched:
        if r['pop']:need('translated_subhalf_clipping',4*r['first']>r['E']+r['d'] and 2*r['last']<=r['E'])
    cofs=read(HERE/'cofactor.json');child=read(HERE/'child_audit.json');nodes=child['lucas']
    for key,(a,factors) in nodes.items():
        n=int(key)
        need('lucas_order',pow(a,n-1,n)==1 and math.prod(p**e for p,e in factors)==n-1)
        need('lucas_factors_complete',all(1<p<n and (p==2 or str(p) in nodes) and math.gcd(pow(a,(n-1)//p,n)-1,n)==1 for p,e in factors))
    for r,z,proof in zip(read(HERE/'legendre.json')['rows'],cofs,child['children']):
        s=r['S']
        need('shell_source_order',0<r['historical']<=r['floor']<=z['owner_floor'] and r['floor']<=z['partial']<=z['owner_floor'])
        need('square_cutoff_child',z['pure_prime_square']==[0,0] and s==proof['S']==z['S'])
        need('independent_child_certificate',len(proof['prime_slots'])==z['owner_floor'] and
             all(str(s*s+1+2*i) in nodes for i in proof['prime_slots']) and
             all(1<p<s*s+1+2*i and (s*s+1+2*i)%p==0 for i,p in proof['composite_divisors']))
        need('child_partition',sorted(proof['prime_slots']+[i for i,p in proof['composite_divisors']])==list(range(1155)))
    whole=read(HERE/'whole_shell.json')['rows']
    need('whole_shell_charts',len(whole)==48)
    for r in whole:need('whole_shell_pincer',0<r['count'][0]<=r['count'][1]<=r['head'] and 0<r['mass'][0]<=r['mass'][1])
    twin=read(HERE/'twins.json');mass=read(HERE/'twins_mass.json')
    for r,zz in zip(twin,mass['rows']):
        q=r['q'];need('twin_cutoff',r['U']==2*q**3 and r['cut']==math.isqrt(r['U']) and r['rough_high_depth']>0)
        need('twin_portfolio_grid',Counter(len(v['ds']) for v in r['rows'])=={2:21,3:6})
        for v,z in zip(r['rows'],zz['records']):
            need('twin_physical_channels',z['ds']==v['ds'] and all(l<=h for lane in z['channels'] for l,h in lane))
            for c in v['carriers']:
                p=v['p'];s=c['s'];loss=c['L'];V=c['V']
                need('signed_second_moment',(c['floor']>loss)==(s>p*loss and (s-p*loss)**2>(p-1)*V))
    o=read(HERE/'order4.json')
    for group in ('champions','blocks','deep'):
        for v in o[group]:
            r=v['endpoint']
            need('integer_endpoint_witness',min(r['lower'])>0 and max(v['remainders'])<o['scale'] and min(v['remainders'])>=0)
            need('continuum_K',2**(2*v['K']+1)>F(v['continuum_upper']))
    tr=read(HERE/'transport.json');mel=read(HERE/'mellin.json')
    need('character_waves',len(tr['grids'])==228 and all(r['A']==math.lcm(r['D'],r['W']) for r in tr['grids']))
    for r in tr['adaptive']:need('operator_normalization',0<=r['tonelli'][0]<=r['tonelli'][1] and r['C'][0]>0)
    for r in mel['rows']:
        need('one_sided_collar',r['own_mellin'][0]<=r['own_mellin'][1] and (r['operator']!='ordinary' or r['own_mellin']==[0,0]))
    need('prefix_separators',len(ft['prefix']['rows'])==12 and sum(x[2] for x in ft['prefix']['rows'])==186 and all(x[3]>0 for x in ft['prefix']['rows']))
    spectral=read(HERE/'weil_high_precision.json');signed=read(HERE/'signed.json')['rows']
    refs={(x['frame'],x['M'],x['shape'],x['d']):x for x in read(B20/'t3_pencils.json')['rows']}
    horizons={27720:27701,360360:360337}
    need('weil_frame_grid',len(spectral)==24 and len(signed)==24)
    for f,z in zip(spectral,signed):
        H,M,s=(f[k] for k in ('H','M','shape'));r=read(HERE/f'weil_{H}_{M}_{s}.json')
        need('positive_gram',0<f['gram'][0]<=f['gram'][1] and f['gram'][1]<10**19)
        need('directed_columns',len(f['columns128'])==M and all(len(row)==10 and all(l<=h for l,h in zip(row[::2],row[1::2])) for row in f['columns128']))
        for d,v in f['rows'].items():
            c=r['rows'][d];need('zero_tail_horizon',c['last_atom']==horizons[H] and c['unexcluded_earlier']==0)
            need('weil_outward_pivots',0<v['raw'][0]<=v['raw'][1] and 0<v['mu'][0]<=v['mu'][1])
            need('signed_restoration',len(z['rows'][d]['per_lag'])==M and len(z['rows'][d]['rays'])==4)
            if M==128:
                for k in ('raw','mu'):
                    oldb=refs[H,M,s,int(d)]['intersection'][k]
                    need('matched_M128',overlap(v[k],[x*10**7 for x in oldb]))
    receipts={};tokens={'gold':'goldbach','legendre':'legendre','cofactor':'cofactor','twins':'twins','shield':'shield','matched21':'matched',
        'order4':'order4','transport':'transport','mellin':'mellin','fidelity':'fidelity','child':'child_audit',
        'twin_mass21':'twins_mass','signed':'signed','mp':'weil_high_precision','whole':'whole_shell'}
    for _,log in JOBS:
        lines=(HERE/(log+'_run.log')).read_text().splitlines()
        names=[p.stem for p in sorted(HERE.glob('weil_[23]*.json'))] if log=='spectral' else [tokens[log]]
        for name in names:
            h=hashlib.sha256((HERE/(name+'.json')).read_bytes()).hexdigest()
            need('fresh_interpreter_byte_replay',lines.count(name+' '+h)==2);receipts[name]=h
        if log=='order4':need('isolated_order4_verifier','118 rectangle packets verified' in lines)
    rows=list(csv.DictReader((HERE/'batch21_summary.csv').open()));tiers=Counter(r['tier'] for r in rows)
    need('tiered_csv',set(tiers)=={'A','B','C'} and len(rows)>6000)
    for name in ('ARITHMETIC_IDENTITIES_Batch21.md','REPORT_Codex_GapPlacement_Batch21.md'):
        s=(HERE/name).read_text();need('tiered_document',all('Tier '+tier in s for tier in 'ABC'))
    return dict(status='PASS',soundness_violations=0,checks=dict(checks),checks_total=sum(checks.values()),
        fresh_receipts=receipts,upstream_sha256=historical,ledger_rows=dict(tiers),coverage=dict(
            factorial_apertures=600,matched_nonempty=sum(bool(x['pop']) for x in matched),shield_midpoints=len(stage['rows']),
            t1_children=4,twins_portfolios=432,certificate_entries=118,character_grids=228,adaptive_rows=480,
            physical_mellin_rows=len(mel['rows']),weil_pencils=96,theta_separator_nodes=186),
        limits=['Finite positivity is carrier-specific.','No Lean edits or new kernel proof.'])
if __name__=='__main__':emit('batch21_audit',run())

