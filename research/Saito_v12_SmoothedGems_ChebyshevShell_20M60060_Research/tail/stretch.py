"""50M base shell, W=120120, C=421. The two stages have distinct entry points."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from math import isqrt

from allocations import NATIVE,PARITY,PROJECTIONS
from model import Chebyshev,small_mask
from predictors import source_bank
from prices import BITS,bit_table
from run import HERE,absolute_count,encode,native_output,parse_geometry,parse_physical,phase_tiles,save

N=50_000_000
W=120_120
C=421
P=431
LAYERS=('L0','L1','L2','L3')

def projections(bins,loss):
    """Price the retained part; each retained witness is a head survivor."""
    results={}
    for name,(nn,dd,bit) in PROJECTIONS.items():
        weights=[nn*a+dd*b for a,b in zip(NATIVE,PARITY)]
        den=(nn+dd)*(BITS if bit else 1)
        raw=sum(w*bins[i][bit] for i,w in enumerate(weights))-nn*loss[bit]-dd*loss[bit+2]
        lo=hi=raw
        if bit:
            lo+=sum(min(w,0)*bins[i][2] for i,w in enumerate(weights))
            hi+=sum(max(w,0)*bins[i][2] for i,w in enumerate(weights))
        results[name]={'surrogate':str(F(raw,den)),'outward':[str(F(lo,den)),str(F(hi,den))]}
    return results

def prospective(row):
    u=N*N+2*N
    assert source_bank(C)[1]==P
    assert N//P<W and W**3<N*N
    assert row['n']==N and row['W']==W and row['h']==u//(W+1)**2<P*P
    assert isqrt(row['max_target'])<=row['prime_bank_max']<P**2
    assert row['carrier_count']==sum(c[5] for c in row['co'].values())>0
    mask=small_mask(C,row['h'])
    loss=[0]*4;incidences=0
    for b,co in row['co'].items():
        if mask[b]:continue
        incidences+=co[5]
        for k in range(4):loss[k]+=co[k]
    count=absolute_count(row,C,P)
    assert count['fixed_prime_b_losses']==incidences and count['unknown_slots']==0
    scores=projections(row['bins'],loss)
    for value in scores.values():
        value['evidence_class']='CERTIFIED_FINITE'
        value['layers']={k:value['outward'] for k in LAYERS}
        value['unknown_label_dimensions']=0
    j,q,b=173188,120121,120172
    assert all(q%d for d in range(2,isqrt(q)+1))
    assert j>W and q>W and b>=q and N*N<j*q*b<=u
    return {'evidence_class':'CERTIFIED_FINITE','stage':'prospective_complete',
            'mission':'v12-W4-50M','N':N,'W':W,'known_sieve_max_source':C,'P':P,
            'h':row['h'],'first_unknown_square':P*P,'head_end_inclusive':W,
            'raw_incidences':row['carrier_count'],'geometry_prime_max':row['prime_bank_max'],
            'target_max':row['max_target'],'physical_periods':phase_tiles(N,W),
            'factor_checks_on_target_before_commitment':0,
            'absolute_count_lp':count,'single_shell_signed_LPs':scores,
            'pre_by_mod6':dict(row['bins']),'forced_signed_losses':loss,
            'raw_member':{'j':j,'q':q,'b':b,'m':j*q*b},
            'algebra':{'evidence_class':'PROVED_EXACT','criterion':'h<P^2 iff n+1<=(W+1)*P',
                       'numeric_witness':[N+1,(W+1)*P],'raw_scale':[W**3,N*N]}}

def post(doc,raw,table):
    assert sha256(encode(doc)).digest()==sha256(raw).digest()
    r=native_output('verify_physical.cpp',table,lambda f:parse_physical(f,1),
                    shell_indices=[N],stretch=True)[N,W]
    kept=sum(b[0] for b in r['truth'].values())
    assert r['owners'][1]==0 and sum(r['owners'])==doc['raw_incidences']
    assert r['even_owner']+sum(k for p,k in r['odd_owners'])==sum(r['owners'])
    assert doc['absolute_count_lp']['pre_head_survivors']-r['owners'][2]==kept
    assert all(bounds==[str(kept),str(kept)] for bounds in doc['absolute_count_lp']['source_valid_layers'].values())
    truth=projections(r['truth'],[0,0,0,0])
    for name,value in truth.items():
        a,b=map(F,value['outward']);lp=doc['single_shell_signed_LPs'][name]
        assert F(lp['surrogate'])==F(value['surrogate'])
        lo,hi=map(F,lp['outward']);assert lo<=a<=b<=hi
        if name.endswith('/unit'):assert a==b==lo==hi
    cheb=Chebyshev(doc['h'],table)
    assert cheb.bound==isqrt(doc['h'])<C
    assert sum(v[2] for v in r['physical_chirality'])==kept
    assert r['geometry_bank']==doc['geometry_prime_max']
    return {'mission':'v12-W4-50M','evidence_class':'CERTIFIED_FINITE','stage':'post_commitment',
            'prospective_sha256':sha256(raw).hexdigest(),'shell_index':N,
            'physical_square_cutoff':N,'case_chebyshev':{'h':doc['h'],'coverage':cheb.bound,'unseen_bands':[]},
            'physical_witnesses':kept,'direct_signed_scores':truth,'actual_carrier':r,
            'verdicts':{'zero_unseen_slots':'KEEP','raw_tail_populated':'KEEP','absolute_count_closed':'KEEP'},
            'scope':'Base square-shell receiver. The PA-PA midpoint OMC uses the separate bivariate carrier.'}

def check(p,r=None):
    assert p['stage']=='prospective_complete' and p['evidence_class']=='CERTIFIED_FINITE'
    assert (p['N'],p['W'],p['known_sieve_max_source'],p['P'])==(N,W,C,P)
    assert p['h']==173261 and p['first_unknown_square']==185761
    assert p['factor_checks_on_target_before_commitment']==0 and p['raw_incidences']>0
    assert p['absolute_count_lp']['unknown_slots']==0
    assert p['algebra']['numeric_witness']==[N+1,(W+1)*P]
    assert p['algebra']['raw_scale']==[W**3,N*N]
    assert set(p['single_shell_signed_LPs'])==set(PROJECTIONS)
    assert all(set(x['layers'])==set(LAYERS) and x['unknown_label_dimensions']==0 for x in p['single_shell_signed_LPs'].values())
    assert all(v['axis']=='physical_m' and v['phase']==(N*N+1)%v['period'] for v in p['physical_periods'])
    if r is None:return
    assert r['stage']=='post_commitment' and r['prospective_sha256']==sha256(encode(p)).hexdigest()
    assert all(v==[str(r['physical_witnesses'])]*2 for v in p['absolute_count_lp']['source_valid_layers'].values())
    a=r['actual_carrier'];assert a['even_owner']+sum(k for p,k in a['odd_owners'])==p['raw_incidences']
    assert a['owners'][1]==0 and len(a['cells'])==36 and len(a['physical_chirality'])==9
    assert r['physical_witnesses']==sum(v[2] for v in a['physical_chirality'])
    for name,score in r['direct_signed_scores'].items():
        assert score['surrogate']==p['single_shell_signed_LPs'][name]['surrogate']
        if name.endswith('/unit'):assert score['outward']==[score['surrogate']]*2

def main():
    parser=argparse.ArgumentParser();modes=parser.add_mutually_exclusive_group(required=True)
    for key in ('--prospective','--post','--write','--check'):modes.add_argument(key,action='store_true')
    a=parser.parse_args();pfile=HERE/'prospective50.json';rfile=HERE/'receipt50.json'
    if a.check:check(json.loads(pfile.read_bytes()),json.loads(rfile.read_bytes()));return
    table=bit_table()
    if a.write or a.prospective:
        row=native_output('geometry.cpp',table,lambda f:parse_geometry(f,1,P),
                          shell_indices=[N],stretch=True)[N,W]
        data=prospective(row);check(data)
        print('Committed the 50M source-only LPs:',save(pfile,data),flush=True)
    if a.write or a.post:
        raw=pfile.read_bytes();data=json.loads(raw);check(data)
        r=post(data,raw,table);check(data,r);save(rfile,r)
        print('Independent 50M physical census matches the committed LPs.',flush=True)

if __name__=='__main__':main()
