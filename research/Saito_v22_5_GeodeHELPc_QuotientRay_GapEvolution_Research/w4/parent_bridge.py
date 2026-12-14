"""Verify the finite no-wide-gap extension by integers alone, with no third-party packages.

For each node n, factor F | n-1 with certified prime factors and require F^2 > n.
For each distinct q | F the supplied base has Fermat residue 1 and coprime q-test
residue. For each prime divisor r of n, the orders modulo r imply F | r-1.
Thus r > sqrt(n), which proves n is prime. Internal seed primes use trial division.
"""
from argparse import ArgumentParser
from functools import lru_cache
from math import gcd,isqrt
from pathlib import Path
import hashlib, json

def require(x, detail):
    if not x:raise ValueError(detail)

def verify(path, horizon=10**20, width=1586, extension=10000000):
    raw=path.read_bytes(); d=json.loads(raw)
    require(int(d['reference_horizon'])==horizon and d['target_width']==width,'unexpected horizon or target')
    require(d['small_trial_cutoff']==1000000 and int(d['requested_extension'])>=extension,'unexpected design')
    proof={int(key):x for key,x in d['pocklington'].items()}
    seen=set()
    @lru_cache(maxsize=None)
    def prime(n):
        require(n>=2,'small invalid n')
        if n<=1000000:
            require(all(n%k for k in range(2,isqrt(n)+1)),'composite trial seed')
            return
        factors=proof[n];F=1;distinct=set()
        for s,e,a in factors:
            q=int(s)
            require(2<=q<n and q not in distinct and type(e) is int and 0<e<n.bit_length(),'invalid factors')
            require(type(a) is int and 1<a<n,'invalid witness')
            distinct.add(q);prime(q)
            F*=q**e
            require((n-1)%F==0,'F does not divide n-1')
            require(pow(a,n-1,n)==1,'Fermat witness failure')
            require(gcd(pow(a,(n-1)//q,n)-1,n)==1,'order witness failure')
        require(F*F>n,'F too small')
        seen.add(n)
    anchors=list(map(int,d['anchors']))
    require(anchors[0]+width<=horizon and anchors[-1]>=horizon+extension,'coverage endpoints')
    hops=[v-u for u,v in zip(anchors,anchors[1:])]
    require(hops and min(hops)>0 and max(hops)<width,'uncovered interval')
    for n in anchors:prime(n)
    require(seen==set(proof),'unused certificate nodes')
    return {'width':width,'historical_horizon':str(horizon),'anchors':len(anchors),'first_anchor':str(anchors[0]),
            'last_anchor':str(anchors[-1]),'extension_from_horizon':str(anchors[-1]-horizon),
            'min_hop':min(hops),'max_hop':max(hops),'Pocklington_nodes':len(seen),
            'trial_division_seed_count':prime.cache_info().currsize-len(seen),'certificate_sha256':hashlib.sha256(raw).hexdigest()}

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('certificate',type=Path);p.add_argument('--output',type=Path);a=p.parse_args()
    r=json.dumps(verify(a.certificate),indent=2,sort_keys=True)+'\n'
    print(r,end='')
    if a.output:a.output.write_text(r)
