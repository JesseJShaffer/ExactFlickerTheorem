"""Common half-carrier S1/S2/S3 comparison and clipped Burau max gaps."""
from math import factorial, isqrt

import numpy as np

from b4_common import rail, run, packed, unpack
from b4_goldbach import (base_targets, conventional, cubic, field, growing, kernel,
                         ledger, native_bits, stats)

LENGTHS=(60,96)
ANCHORS=[10**6,factorial(10),10**7,factorial(11),5*10**7,10**8]
S1=(2,3,4)
SCHEMA=['E','W_win','P_low','P_up','A_miss','CC','W','chi4',
        'W_a1','W_a3','W_a5','W_a7','W_a9','W_a11']


def ratchet_index(E,base):
    n=(E-base)//2
    if n==0:
        return 0
    return n+(0,1,-1)[(n-1)%3]


def tiles(low,E,W):
    M=E//2
    n=(M-2+W-1)//W
    raw=np.zeros((n+1,6),dtype=np.int64)
    kernel().burau(low,E,isqrt(M),W,raw)
    global_r,global_s,energy=map(int,raw[-1,:3])
    local=raw[:-1]
    valid=(local[:,1]-local[:,0]==W)
    interior=(local[:,4]>0)
    passed=local[:,3]>local[:,2]
    return {'target':E,**rail(E%12),'tile_width':W,'tiles':len(local),
            'full_tiles':int(valid.sum()),'nonempty_R_tiles':int(interior.sum()),
            'pass_E07':int(passed.sum()),'pass_E07_full':int((passed&valid).sum()),
            'pass_E07_nonempty':int((passed&interior).sum()),
            'min_tile_margin':int(np.min(local[:,3]-local[:,2])),
            'D_R':global_r,'D_S':global_s,'E_R':energy,
            'global_E07':global_s>global_r,'global_E08':global_s**2>energy,
            'tile_columns':['lo','hi','D_R','D_S','R','S'],'tile_rows':packed(local)}


def build(config,cust):
    targets=base_targets(config['anchors'])
    extended=np.asarray([E+420*j for _,E in targets for j in range(config['len'])],dtype=np.int64)
    top=int(extended.max())
    roots,low,high=field(top)
    owners=cust.store('physical_owners',1,[('LPF',low),('GPF',high)])
    data=ledger(native_bits(low),extended)
    outcomes=[]; rows=[]; burau=[]
    for j,(scale,E) in enumerate(targets):
        seq=data[j*config['len']:(j+1)*config['len']]
        W=int(seq[0,6])
        assert E==seq[0,0]
        r=growing(roots,low,E,S1,a0=3)
        assert all(x['W']==W for x in r)
        s3=cubic(low,E)
        assert s3['canonical_margin']<=W and s3['PP']+s3['small_witness']==W
        base=scale//12*12
        ids=[ratchet_index(int(x),base) for x in seq[:,0]]
        for idx,x in zip(ids,seq[:,0]):
            assert base+(0 if idx==0 else 2*idx+(0,2,-2)[(idx-1)%3])==x
        A=6*((E+2)//6)
        s2=[{'L':L,'stride':420,**stats(seq[:L,6])}
            for L in LENGTHS if L<=config['len']]
        common={'scale':scale,'target':E,**rail(E%12),'W':W}
        rows.extend({'experiment':'B4-T3-S1',**common,**x} for x in r)
        rows.extend({'experiment':'B4-T3-S2',**common,**x} for x in s2)
        rows.append({'experiment':'B4-T3-S3',**common,**s3})
        outcomes.append({**common,'S1':r,'S2':s2,'S3':s3,'phase_anchor':A,'phase_role':E-A,
                         'ratchet_indices':ids,'OMC':packed(seq)})
        if scale in config['burau']:
            for width in (2310,30030):
                t=tiles(low,E,width)
                burau.append(t)
                rows.append({'experiment':'B4-T3-P3-E07','scale':scale,**{k:v for k,v in t.items() if k!='tile_rows'}})
        if j%6==5: print('Bake-off scale',scale,flush=True)
    return {'owner_map':owners,'upper_limit':top,'OMC_columns':SCHEMA,
            'lanes':outcomes,'burau':burau},rows,(low,high)


def audit(config,result,state):
    top=result['upper_limit']
    truth,roots,lp,gp=conventional(top,owners=True)
    low,high=state
    errors=int(np.count_nonzero(low!=lp))+int(np.count_nonzero(high!=gp))
    groups=0; lag_count=0; tile_count=0
    for row in result['lanes']:
        T=unpack(row['OMC'])
        actual=ledger(truth,T[:,0])
        errors+=int(np.count_nonzero(np.any(actual!=T,axis=1)))
        W=int(actual[0,6])
        for r in row['S1']:
            errors+=int(r['BS2_floor']>W)
        independently=growing(roots,lp,row['target'],S1,a0=3)
        errors+=sum(x!=y for x,y in zip(independently,row['S1']))
        rebuilt=cubic(lp,row['target'])
        errors+=int(rebuilt!=row['S3'] or rebuilt['canonical_margin']>W)
        for r in row['S2']:
            L=r['L']
            check=stats(actual[:L,6])
            errors+=int(check['LS2']>check['minimum'] or check['M4']>check['minimum'] or
                        any(r[k]!=v for k,v in check.items()))
        lag_count+=len(actual)
        groups+=1
    for row in result['burau']:
        fresh=tiles(lp,row['target'],row['tile_width'])
        errors+=int(fresh!=row)
        # Check a surviving guarded witness in every strict local crossing.
        M=row['target']//2
        p=isqrt(M)
        for l,h,dr,ds,rs,ss in unpack(row['tile_rows']):
            if ds<=dr:
                continue
            first=l+1
            if (M-first)%2==0: first+=1
            rr=np.arange(first,h,2,dtype=np.int64)
            a=M-rr
            b=M+rr
            good=truth[a//2]&truth[b//2]&(np.gcd(M,rr)==1)
            errors+=int(not good.any())
            tile_count+=1
    return {'audited_lane_targets':groups,'audited_moment_targets':lag_count,
            'audited_tile_cases':len(result['burau']),'audited_strict_max_gap_tiles':tile_count,
            'audited_owner_slots':len(lp),'soundness_violations':errors}


if __name__=='__main__':
    run('b4_t3',build,audit,{'anchors':ANCHORS,'len':96,'burau':[10**7,10**8]},
        {'anchors':[10**6],'len':8,'burau':[10**6]})
