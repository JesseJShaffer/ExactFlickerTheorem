"""Open physical shells only after the eight-file seal has been independently verified."""
from pathlib import Path
from hashlib import sha256
from collections import Counter,defaultdict
from fractions import Fraction as F
import gzip,json,sys,math
from w1.model import matrix,objectives,validate
from w1.lift import exe
from w1_post.native_source import decompose_window_5iber
sys.set_int_max_str_digits(0)

def to_json(dest,name,data):
    (dest/(name+'.json')).write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
def pairsum(vals):
    vals=list(vals)
    while len(vals)>1:
        paired=[a+b for a,b in zip(vals[::2],vals[1::2])]
        if len(vals)%2:paired.append(vals[-1])
        vals=paired
    return vals[0] if vals else F()

def run(root):
    com=(root/'FORECAST_COMMITMENTS.txt').read_text().splitlines()
    assert len(com)==8
    for s in com:
        h,p=s.split();assert sha256((root/p).read_bytes()).hexdigest()==h
    receipt=root/'receipts'
    F1=json.loads((root/'forecasts/F1.json').read_bytes())
    F2=json.loads((root/'forecasts/F2.json').read_bytes())
    phy={};shells={};ratios={}; Nset=sorted(set(r['N'] for r in F1['grid']))
    for n in Nset:
        rs=decompose_window_5iber(n*n+1,n*n+2*n)
        ps=[r for r in rs if r.species_13=='P-A']
        totals=[len(ps),sum(r.n%4==1 for r in ps),sum(r.n%4==3 for r in ps)]
        masses=[pairsum(F(1,r.n*r.n) for r in ps if r.n%4==t) for t in (1,3)]
        phy[n]=(totals,masses)
        shells[n]=dict(primes=totals,catalan_unit='1/n^2',prime_lane_masses=list(map(str,masses)))
        for W in (2,6):
            smooth=[r for r in rs if r.gpf<=n and math.gcd(W,r.n)==1]
            cells=defaultdict(list)
            for r in smooth:
                label=('P^'+(str(r.k) if r.k<6 else '6+')) if r.species_13=='P-B' else r.species_13
                sign=r.chi4
                assert r.j0==r.j-r.s and sign in (-1,1)
                cells[(label,r.j,r.s,r.j0,sign)].append(F(1,r.n*r.n))
            ratios[f'{n}_{W}']={'cells':[[*key,len(vals),str(pairsum(vals))] for key,vals in sorted(cells.items())],
              'total_smooth':len(smooth),'physical_P3':sum(r.k==3 and r.species_13=='P-B' for r in smooth)}
        if n==128:
            tot=Counter(r.species_13 for r in rs)
            assert tot=={'P-A':24,'P-B':79,'P/SQ':21,'P/C':4}
            even=[r for r in rs if r.big_omega%2==0]
            assert sum(r.omega==r.big_omega==2 for r in rs)==52
            assert (len(even),sum(r.big_omega==r.omega for r in even))==(68,56)
            assert totals==[24,12,12]
    validations=0
    for r in F1['grid']:
        actual,m=phy[r['N']]
        for i,x in enumerate(r['optima']):
            if x is None:continue
            assert 0<=F(x)<=actual[i]
            if i:assert F(*r['catalan_lower'][i])<=m[i-1]
            validations+=1
    deltas=[]
    for row in F2['smooth_donor_laws']:
        n,w,*_=map(int,row['row'].split('_'))
        assert f'{n}_{w}' in ratios
        actual={tuple(cell[:5]):(F(cell[5]),F(cell[6])) for cell in ratios[f'{n}_{w}']['cells']}
        predict={tuple(cell[:5]):(F(*cell[5]),F(*cell[6])) for cell in row['cells']}
        mass_l1=sum(abs(predict.get(k,(0,0))[0]-actual.get(k,(0,0))[0]) for k in set(predict)|set(actual))
        # Every signed weight error per cell can be reconstructed from F2, the sign, and the measured rational above.
        deltas.append([row['row'],row['law'],str(mass_l1),sum(predict.get(k,(0,0))[1]==actual.get(k,(0,0))[1] for k in set(predict)|set(actual)),len(set(predict)|set(actual))])
    assert len(deltas)==len(F2['smooth_donor_laws'])
    arms={}
    for e in [60,62,64,66,30030]:
        rows={r.n:r for r in decompose_window_5iber(3,e-3)}
        pairs=[];up=0;owners=Counter();gold=0
        for a in range(3,e//2+1,2):
            lo,hi=rows[a],rows[e-a]
            if e!=30030 and lo.species_13=='SQ-A' and hi.omega==hi.big_omega==2:pairs.append([a,e-a])
            if hi.species_13=='P-A':
                up+=1
                if lo.species_13=='P-A':gold+=1
                else:owners[lo.species_13]+=1
        if e==30030:
            assert (up,gold,owners)==(1492,905,{'P-B':563,'SQ-A':13,'P/SQ':9,'C-A':2})
            arms[e]=dict(upper=up,gold=gold,owners=dict(owners))
        else:arms[e]=pairs
        if e==60:
            assert rows[25].factors==((5,2),) and rows[35].factors==((5,1),(7,1))
    assert [len(arms[e]) for e in (60,62,64,66)]==[2,0,2,1]
    for n,t,j in [(1215,'P/C',0),(4725,'P/SQ/C',1)]:
        r=decompose_window_5iber(n,n)[0];assert (r.species_13,r.j0)==(t,j)
    to_json(receipt,'w1_chiral_catalan',dict(evidence_class='POST_OPENING_PHYSICAL',shells=shells,
        validated_bounds=validations,violations=0))
    to_json(receipt,'w1_5up_species',dict(evidence_class='POST_OPENING_PHYSICAL',smooth_physical=ratios,
        projected_law_discrepancies=deltas,discrepancy_fields=['row','objective','head_smooth_species_count_l1','matching_rational_weight_cells','compared_cells'],
        E_arm_controls=arms,profile_25_35=[['L',5,2],['U',5,1],['U',7,1]],carbonized={'1215':['P/C',0],'4725':['P/SQ/C',1]},I128_checks='passed'))
    demo=next(r for r in F1['grid'] if r['mandatory'] and r['lane_witness'] and r['optima'][1] is not None)
    n,w,g,l,o,k=map(int,demo['row'].split('_'))
    data=matrix(exe('geometry'),n,w,g,l,o,k)
    xs,ys=json.loads(gzip.decompress((root/'w1/proposals'/demo['lane_witness']).read_bytes()))[1]
    for kind,idx,val in [('numerator',1,xs[0][1]+1),('negative_index',0,-1),('duplicate_index',0,xs[1][0])]:
        mut=[u[:] for u in xs];mut[0][idx]=val
        try:validate(data,objectives(data[3],data[4])[1],mut,ys)
        except ValueError:pass
        else:raise AssertionError(kind)
    to_json(receipt,'mutation_1_w1_witness',dict(rejected=['primal_numerator','negative_index','duplicate_index'],mutant_bounds_emitted=0))
    for ix,kw,n in [(6,dict(active_primes=[2,3,5]),49),(7,dict(anchor_A=120,filter_W=210),133)]:
        try:decompose_window_5iber(n,n,**kw)
        except ValueError as er:msg=str(er)
        else:raise AssertionError(ix)
        to_json(receipt,'mutation_'+str(ix)+'_w1_native_guard',dict(address=n,reason=msg,mutant_bounds_emitted=0))
    from w1_post.headcap_audit import run as audit_head_caps
    audit_head_caps(root)
    print('W1 physical, witness mutation, native bank, and slot guards validated.')
if __name__=='__main__':run(Path(__file__).resolve().parents[1])
