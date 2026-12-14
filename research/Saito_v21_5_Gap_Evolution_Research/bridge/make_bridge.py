"""Find a chain of certified prime anchors across the 10^20 census boundary."""
import argparse, json
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
from sympy import factorint, isprime, prevprime, primerange

H=10**20
WIDTH=1586
SMALL=1000000
TRIAL=list(map(int,primerange(2,1001)))

def generate(extension):
    memo={}
    @lru_cache(maxsize=None)
    def certify(n,deep=False):
        if n<=SMALL: return isprime(n)
        if n in memo: return True
        if not isprime(n): return False
        rest=n-1; selected={}
        for p in TRIAL:
            if rest%p: continue
            e=0
            while rest%p==0: rest//=p; e+=1
            selected[p]=e
            if rest==1: break
        F=prod(p**e for p,e in selected.items())
        if F*F<=n and rest>1:
            extras={rest:1} if isprime(rest) else (factorint(rest) if deep else {})
            for p,e in sorted(extras.items(),reverse=True):
                p=int(p);e=int(e)
                if certify(p,deep):
                    selected[p]=selected.get(p,0)+e
                    F*=p**e
                if F*F>n: break
        if F*F<=n: return False
        # Drop redundant factors to reduce the exported certificate.
        for p in sorted(selected):
            while selected[p] and (F//p)**2>n: F//=p; selected[p]-=1
        proof=[]
        for p,e in sorted(selected.items()):
            if not e: continue
            a=2
            while pow(a,n-1,n)!=1 or gcd(pow(a,(n-1)//p,n)-1,n)!=1: a+=1
            proof.append([str(p),e,a])
        memo[n]=proof
        return True

    def pick(upper):
        first=int(prevprime(upper+1)); p=first
        while p>=upper-600:
            if certify(p): return p
            p=int(prevprime(p))
        if not certify(first,True): raise ArithmeticError(first)
        return first
    anchors=[pick(H-WIDTH)]
    while anchors[-1]<H+extension:
        anchors.append(pick(anchors[-1]+WIDTH-2))
    # Retain only nodes reachable from a published anchor.
    keep={}
    def harvest(p):
        if p<=SMALL or p in keep: return
        proof=memo[p];keep[p]=proof
        for q,e,a in proof:harvest(int(q))
    for p in anchors:harvest(p)
    return {'evidence_class':'EXACT_FINITE_PRIME_ANCHOR_BRIDGE','reference_horizon':str(H),
            'target_width':WIDTH,'requested_extension':str(extension),'small_trial_cutoff':SMALL,
            'anchors':list(map(str,anchors)), 'pocklington':{str(i):v for i,v in sorted(keep.items())}}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('--extension',type=int,default=10000000);a=p.parse_args()
    obj=generate(a.extension);a.output.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
    print('anchors',len(obj['anchors']),'nodes',len(obj['pocklington']),obj['anchors'][0],obj['anchors'][-1])
