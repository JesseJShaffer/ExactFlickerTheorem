"""Independent post-opening trial-factor check of all 127 consecutive integer inputs."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


def trial(m):
    n=m;d=2;f=[]
    while d*d<=n:
        while n%d==0:
            f.append(d);n//=d
        d=3 if d==2 else d+2
    if n>1:f.append(n)
    return f


def post_small(row):
    n=row['N'];L=n*n
    target=smooth=0;product=1;xs=Counter()
    for m in range(L+1,L+2*n+1):
        fs=trial(m)
        if len(fs)==1:target+=1
        elif fs[-1]<=n:smooth+=1;product*=m
        else:
            assert sum(p>n for p in fs)==1
            xs[m//fs[-1]]+=1
    assert target+smooth+sum(xs.values())==2*n
    cbytes=json.dumps([xs[d] for d in range(2,n+1)],separators=(',',':')).encode()
    assert sha256(cbytes).hexdigest()==row['slice_counts_sha256']
    assert sha256(product.to_bytes(max(1,(product.bit_length()+7)//8),'big')).hexdigest()==row['smooth_product_sha256']
    assert [target,smooth,sum(xs.values())]==[row['prime_count_recovered'],row['smooth_count_recovered'],row['mixed_count']]
    return {'N':n,'independent_target':target,'independent_smooth':smooth,'independent_mixed':sum(xs.values())}


def produce():
    path=HERE/'integer_recovery.json'
    source=json.loads(path.read_bytes());rows=source['all_integer_N_2_to_128']
    assert source['target_label_queries']==0 and [r['N'] for r in rows]==list(range(2,129))
    checks=[post_small(row) for row in rows]
    refpath=HERE.parent/'wick'/'prospective.json'
    wick=json.loads(refpath.read_bytes())
    published={r['n']:r['count_interval_exact_product'] for r in wick['source_only_dyadic']}
    assert set(published)=={1<<k for k in range(7,16)}
    results=[]
    for row in source['dyadic_N_32_to_32768']:
        n=row['N'];p=row['prime_count_recovered']
        if n in published:
            assert published[n]==[p,p];method='independent_W1_source_product_singleton'
        else:
            assert n in (32,64) and checks[n-2]['independent_target']==p
            method='independent_trial_factorization'
        results.append([n,p,method])
    assert (checks[0]['independent_target'],checks[1]['independent_target'])==(2,2)
    return {'evidence_class':'CERTIFIED_FINITE','input_sha256':sha256(path.read_bytes()).hexdigest(),
            'W1_reference_sha256':sha256(refpath.read_bytes()).hexdigest(),'rows':checks,'eleven_dyadic_crosschecks':results}


if __name__=='__main__':
    (HERE/'integer_recovery_check.json').write_text(json.dumps(produce(),sort_keys=True,separators=(',',':'))+'\n')
