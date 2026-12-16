"""Masked #051 cross and a quadratic lower read with the empty-cell term removed."""
from collections import Counter
from fold import UNIT, pulse


def quad_reads(n,b,z,raw,keys,keep,A,tally):
    pos=Counter()
    quad=Counter()
    high=[q for q in raw if q>z]
    low=[p for p in raw if p<=z]
    # Independent full product on small physical grids, including empty keys.
    if n<=118:
        signatures={p:[p*pulse(p,n*n+i)-1 for i in keep] for p in raw}
        for p in low:
            for q in high:
                X=sum(a*b for a,b in zip(signatures[p],signatures[q]))
                u=p*raw[p]+q*raw[q]
                assert X==A-u+p*q*int((p,q) in keys)
                assert (X-A)**2-u*u==p*q*(p*q-2*u)*int((p,q) in keys)
                tally['direct_tensor_cells']+=1
    for p in raw:
        assert 3*p*raw[p]<=2*n+4*p
    assert len(keys)<=3*A
    for p,q in keys:
        t=p*q
        u=p*raw[p]+q*raw[q]
        y=keys[p,q]
        assert y==t-u and y*y-u*u==t*(t-2*u)
        pos[p]+=UNIT*max(0,y)//t
        quad[p]+=UNIT*(y*y-u*u)//(t*t)
        for M in (2,4,8):
            if p<=2*M*b:
                continue
            assert 3*b*M*u<(2*b+6)*t and (b<6 or M*u<t)
            tally["kept_band_cross_checks"]+=1
    # A lower bound on a nonnegative integer can safely be rounded upwards.
    pc={p:max(0,(pos[p]+UNIT-1)//UNIT) for p in raw}
    qc={p:max(0,(quad[p]+UNIT-1)//UNIT) for p in raw}
    assert all(qc[p]<=pc[p] for p in raw)
    return pc,qc


def scale_check():
    # Maximum error in Q/A^2 using strip_column and cube_pair_floor.
    assert (1<<53)//64000000000000==140
    cost=5*2*2*7*3*8*5000000
    assert cost==16800000000 and cost*(1<<106)<1<<140
    return dict(onset_exponent=53,quota_log_floor=140,error_num=cost,error_den=1<<140)
