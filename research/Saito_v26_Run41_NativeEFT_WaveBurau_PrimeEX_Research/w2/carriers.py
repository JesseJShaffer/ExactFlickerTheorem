"""Lossless #010/#013/#024 prime-power addresses used by the physical Weil price."""
from base64 import b85encode
from hashlib import sha256
from math import gcd
from struct import Struct
from zlib import compress

FIELDS=('n','p','e','t_wave','r_slot','u_cof','rem','R','S','C','A_sq','T',
        'bisection_zone','p_mod4','grh14_layer')
PACK=Struct('<'+'I'*len(FIELDS))

def address(A,p,e,n):
    t,r=divmod(n,A);u,rem=divmod(n,p)
    # The canonical local RSC convention allows precisely one odd cube
    # contributor for e odd >=3; all remaining exponent pairs belong to S.
    R=p if e==1 else 1
    C=p if e>=3 and e%2 else 1
    sq_exp=(e-(1 if R!=1 else 0)-(3 if C!=1 else 0))//2
    S=p**sq_exp; a_sq=R*C;T=S*C
    assert rem==0 and p*u+rem==A*t+r==n==R*S*S*C**3==a_sq*T*T
    assert gcd(a_sq,T)==C and a_sq//C==R and T//C==S
    if e>1:assert p*p<=n
    zone=0 if n<A//2 else (1 if n<A else 2)
    layer=0 if e==1 else (2 if e%2 else 1)
    return (n,p,e,t,r,u,rem,R,S,C,a_sq,T,zone,p%4,layer)

def ledger(anchors,sieve):
    assert all(A%12==0 for A in anchors)
    raw=bytearray();summaries=[]
    for A in anchors:
        h=sha256();total=0;groups={}
        for p in sieve(A):
            n=p;e=1
            while n<=A:
                row=address(A,p,e,n);payload=PACK.pack(*row);h.update(payload)
                group=','.join(map(str,row[12:]));groups[group]=groups.get(group,0)+1
                if A==anchors[-1]:raw.extend(payload)
                n*=p;e+=1;total+=1
        summaries.append({'A':A,'count':total,'sha256':h.hexdigest(),'zone_prime_mod4_layer_counts':groups})
    return {'fields':FIELDS,'packed_format':'15 little-endian uint32 per row; zlib level 9; Python base85',
            'order':'prime ascending, then its exponent ascending','A_for_complete_packed_rows':anchors[-1],
            'zone':'0=[1,A/2), 1=[A/2,A), 2=boundary A','summaries':summaries,
            'larger_ledger_smaller_window_rule':'Keep n<=B, set A=B then recompute t_wave,r_slot,zone. Other coordinates are invariant.',
            'all_rows':b85encode(compress(raw,level=9)).decode('ascii')}
