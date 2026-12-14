"""Square-source strides and independent short-divisor reconstruction."""
from hashlib import sha256
from math import isqrt,prod
from struct import pack

def audit_sources(n,z,bank,expected):
    lower=n*n
    upper=lower+2*n
    addresses=set()
    for q in bank:
        step=q*q
        addresses.update(range((lower//step+1)*step,upper+1,step))
    tracks={m:sha256() for m in expected}
    for m in sorted(addresses):
        remaining=m
        primes=[]
        for q in bank:
            if q*q>remaining:break
            if remaining%q==0:
                primes.append(q)
                while remaining%q==0:remaining//=q
        if remaining>1:primes.append(remaining)
        for mode in tracks:
            if mode!='owner' and m%2==0:continue
            head=[p for p in primes if p<=(n if mode=='complete' else z) and (mode=='owner' or p>2)]
            owners=[q for q in primes if z<q<=n] if mode=='owner' else [1]
            val=0
            for q in owners:
                short={1:1}
                for p in head:
                    short.update({a*p:-s for a,s in short.items() if a*p*q<=2*n})
                val+=int(not head)-sum(short.values())
            if val:tracks[mode].update(pack('<Qq',m,val))
    for mode,h in tracks.items():assert expected[mode]==h.hexdigest()
    return dict(square_stride_candidates=len(addresses),track_digests={m:v.hexdigest() for m,v in tracks.items()})
