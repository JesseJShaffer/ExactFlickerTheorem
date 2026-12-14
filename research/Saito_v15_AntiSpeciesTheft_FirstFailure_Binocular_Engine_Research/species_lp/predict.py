"""Prospective release producer. Uses source-generated columns and exact basis labels only."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from hashlib import sha256
import json,os
from specmodel import SpecModel
from check import HERE,T,one,cert_ray,bounds
from legacy import audit
vals=['unit','105','110','115','125','150','200']
modes=['canonical','physical']
def inputs():
    mandatory={f'{n}_{mode}_{family}_{c}' for n in (128,256,512) for mode in modes for family in ('GlobalSpec','Dyad2Spec','Dyad5Spec','Heron3','Heron4') for c in (vals if family in ('GlobalSpec','Dyad5Spec') else ['unit'])}
    optional={f'1024_{mode}_{family}_unit' for mode in modes for family in ('GlobalSpec','Dyad2Spec')}
    paths=sorted((HERE/'witnesses').glob('*.json'))
    present={p.stem for p in paths}
    assert present==mandatory or present==mandatory|optional
    return paths

def assemble(rows):
    seps=[]
    for n in (64,128,256,512):
        p=HERE/'controls'/f'{n}_physical_T2b_PW.json';m=SpecModel(n,'physical','GlobalSpec',track='T2b')
        ray=cert_ray(m,json.loads(p.read_bytes()));assert not ray['uses_charge']
        whole=SpecModel(n,'physical','GlobalSpec')
        values=[0]*(n*(n+2)+1)
        for divisor,weight in ray['separator_rows']:
            for addr in range(divisor,len(values),divisor):values[addr]+=int(weight)
        assert max(values[addr] for addr in m.prof)<=0
        broken=[addr for addr in whole.prof if values[addr]>0]
        assert broken
        ray['first_counterprofile_on_T2']=[broken[0],values[broken[0]]]
        ray['T2_positive_price_profiles']=len(broken)
        seps.append(dict(N=n,support='T2b_shell_only',source_sha256=sha256(p.read_bytes()).hexdigest(),**ray))
    for mode in modes:
        p=HERE/'controls'/f'64_{mode}_T2_Theta.json';m=SpecModel(64,mode,'GlobalSpec')
        ray=cert_ray(m,json.loads(p.read_bytes()))
        for family in ('GlobalSpec','Dyad2Spec','Dyad5Spec'):
            for c in (vals if family!='Dyad2Spec' else ['unit']):
                rows.append(dict(N=64,moments=mode,family=family,fixed_other=None if c=='unit' else str(F(int(c),100)),divisor_rows=m.nb,smooth_profiles=len(m.prof),
                    zero_target=ray['zero_target'],Cstar=ray['Cstar'],gap_floor_ticks=ray['gap_floor_ticks'],uses_charge=ray['uses_charge']))
    rows.sort(key=lambda v:(v['N'],v['moments'],v['family'],F(0) if v['fixed_other'] is None else F(v['fixed_other'])))
    ref=json.loads((HERE/'controls/v14_reference.json').read_bytes())
    assert ref['source_sha256']=='bde569a637bef9da5533def5db69b76279dc36d1015f99f6c3fd616a9974a32c'
    lookup={(r['N'],r['moments'],r['cap']):r for r in ref['rows']}
    for r in rows:
        n=r['N']
        if 64<n<1024 and r['fixed_other'] is None:
            B=lookup[n,r['moments'],'Theta']['Cstar_ticks']
            PW=lookup[n,r['moments'],'PW']['Cstar_ticks']
            iv=r['Cstar_ticks'];assert iv[1]>=B[0] and iv[0]<=PW[1]
            r['v14_BH_ticks']=B;r['v14_T2_PW_ticks']=PW
        elif n==1024 and r['fixed_other'] is None:
            m=SpecModel(n,r['moments'],r['family'])
            r['charge_only_BH_ticks']=bounds((m.B-m.true_error)/sum(m.h),(m.B+m.true_error)/sum(m.h))
    for mode in modes:
        for n in (128,256,512):
            for family in ('GlobalSpec','Dyad5Spec'):
                chain=[v['Cstar_ticks']for v in rows if (v['N'],v['moments'],v['family'])==(n,mode,family) and v['fixed_other']]
                assert len(chain)==6 and all(a[1]>=b[0]for a,b in zip(chain,chain[1:]))
    payload=dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,denominator=T,rows=rows,t2b_farkas=seps,
                 legacy_pointwise=[audit(n)for n in (128,256,512)],v14_forecast_sha256=ref['source_sha256'])
    (HERE/'prospective.json').write_text(json.dumps(payload,sort_keys=True,separators=(',',':'))+'\n')
def main():
    paths=inputs()
    jobs=min(4,max(1,int(os.environ.get('SAITO_LP_WORKERS','3'))))
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        rows=list(pool.map(one,paths,chunksize=2))
    assemble(rows)
if __name__=='__main__':main()
