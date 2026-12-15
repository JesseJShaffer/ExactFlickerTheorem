"""Dense signed control with the lower cutoff fixed at 8 so the head includes 2."""
from collections import Counter
from hashlib import sha256
import json
from check_pressure import frozen, pulse, cube, window, cell, Z
from signed_control import run


def prefix():
    passes=Counter()
    stats=Counter()
    rows=[]
    weakest=None
    for n in range(8,1025):
        t=run(n,frozen(n),frozen,pulse,cube,window,cell,Z)
        r=t['out']['real']
        p=r['primes']
        a=r['floors']['once_prior']
        stats.update(shells=1,marked_rows=t['checked'],all_rows=r['rows'],prime_rows=p,
                     twin_checks=1)
        passes.update(k for k,v in r['floors'].items() if v>0)
        assert max(t['out']['twin']['floors'].values())<=0
        assert 0<a<=p
        if weakest is None or a*weakest['primes']<weakest['floor']*p:
            weakest=dict(n=n,floor=a,primes=p)
        rows.append(t)
    return dict(all_checks_ok=True,native_operator_receipts=dict(stats),positive=dict(passes),
                inclusive=[8,1024],weakest=weakest,witness=rows[weakest['n']-8],
                rows_sha256=sha256(json.dumps(rows,sort_keys=True).encode()).hexdigest())


if __name__=='__main__':
    assert __debug__
    print(json.dumps(prefix(),sort_keys=True,indent=2))
