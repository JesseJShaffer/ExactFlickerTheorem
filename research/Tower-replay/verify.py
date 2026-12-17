"""Independent quotient-state check. No interval traversal or target labels."""
import json,sys
from math import isqrt,comb
from collections import Counter
from pathlib import Path
sys.path.insert(0,str(Path(sys.argv[1])/'research/LegendreHardeningLab_v364'))
from eft_set_spec import recursive_prime_wave_bank
from functools import lru_cache
stats=Counter()
@lru_cache(None)
def prefix(X):
    # remove in increasing LPF order, retaining the source prime itself
    h=isqrt(X)
    V=[X//i for i in range(1,h+1)]+list(range(X//h-1,0,-1))
    G={x:x-1 for x in V}
    for p in recursive_prime_wave_bank(h):
        for x in V:
            if x<p*p:break
            G[x]-=G[x//p]-G[p-1]
            stats['reference_quotient_updates']+=1
    return G[X]

def choose(n,k):return comb(max(n,0),k)
for k in range(1,13):
    u=1
    for j in range(1,k+1):u*=2**j-1
    for w in range(1,101):
        z=1
        for j in range(1,k+1):z*=2**j-2**(w-1)
        assert (z-(u if w==1 else 0))%2**(k*(k+1)//2)==0
        stats['tower_checks']+=1
for m in range(0,70):
    for L in range(10):
        assert sum(max(0,m-d) for d in range(L+1,m))==choose(m-L,2)
        assert sum(max(0,i-L)*max(0,m-1-i-L) for i in range(m))==choose(m-2*L,3)
        stats['trim_checks']+=1
for line in open('replay.jsonl'):
    rec=json.loads(line)
    n=rec['N']
    for k,v in rec['work'].items():stats[k]+=v
    stats['source_primes_per_case']+=rec['bank_size']
    stats['endpoints']+=rec['endpoint_count']
    for f in rec['frames']:
        s,e=f['frame']
        mac=prefix(e-1)-prefix(s-1)
        assert f['residue64']==mac%64
        if 'residue1024' in f: assert f['residue1024']==mac%1024
        if s>7 and e-s<=210:assert mac==f['residue64']
        stats['frame_checks']+=1
        print(n,f['tag'],s,e,f['residue64'],mac,sep=',')
print(json.dumps(dict(stats),sort_keys=True),file=sys.stderr)
