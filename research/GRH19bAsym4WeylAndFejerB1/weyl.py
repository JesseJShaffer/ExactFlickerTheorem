"""Composite midpoint moments, followed by exact degree-d arithmetic on a decimal rung."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from math import isqrt,comb
from build_grids import src
from check_v3_45A import midpoint_gamma_block, tsch_from_rats

SCALE=1000000000000000000000000
NANO=1000000000

def upper(q):
    return -(-q.numerator//q.denominator)

def jacobi_read(coeffs):
    """Stieltjes division with strictly positive off-diagonal squares."""
    p=list(map(Q,coeffs))
    d=len(p)-1
    p=[v/p[-1] for v in p]
    b=[p[i]*i/d for i in range(1,d+1)]
    diag,edges=[],[]
    for n in range(d,0,-1):
        a=(b[-2] if n>1 else 0)-p[-2]
        diag.append(a)
        if n==1:
            break
        rem=[-x-a*y+z for x,y,z in zip(p,b,[Q(0)]+b)]
        assert rem[-1]==0 and rem[-2]>0
        edges.append(rem[-2])
        p,b=b,[v/rem[-2] for v in rem[:-1]]
    return diag,edges[::-1]

def root_ticks(q):
    return isqrt((q.numerator*SCALE*SCALE)//q.denominator)

def bare_control(d,n,ratios):
    """Work in the bare coordinate before shifting and scaling."""
    a=D(n)+D('0.5')
    s=a/(a+1).sqrt()
    # P_{k+1} = (X+2k/s)P_k - k(a+k-1)/s² P_{k-1}.
    u,v=[D(1)],[D(0),D(1)]
    for k in range(1,d):
        t=[D(0)]+v
        for j,z in enumerate(v):
            t[j]+=z*(2*k)/s
        for j,z in enumerate(u):
            t[j]-=z*k*(a+k-1)/(s*s)
        u,v=v,t
    # Raw normalized Jensen roots in the identical factRead coordinate.
    scale=(a+1).sqrt()
    p=[D(comb(d,i))*ratios[i] for i in range(d+1)]
    roots=src.poly_roots_dec([z/p[-1] for z in p],55)
    raw=[(1+ratios[1]*r)*scale for r in roots]
    return max(abs(x-y) for x,y in zip(raw,src.poly_roots_dec(v,55)))

def cells(rows):
    out=[]
    cases=set()
    for rec in rows:
        n,d,k=rec['n'],rec['d'],rec['kernel']
        assert (d,k,n) not in cases
        cases.add((d,k,n))
        with localcontext() as ctx:
            ctx.prec=90
            ratios=midpoint_gamma_block(k,n,d,panels=220,prec=88)
            co=[int((z*SCALE).to_integral_value()) for z in tsch_from_rats(ratios,d,prec=84)]
            a,b=jacobi_read(co)
            R=upper(max(map(abs,a))*SCALE)
            S=1+max(abs(root_ticks(w)-root_ticks(Q(j))) for j,w in enumerate(b,1))
            assert abs(Q(R,SCALE)-Q(*rec['R_diag']))<Q(1,NANO)
            assert abs(Q(S,SCALE)-Q(*rec['S_off']))<Q(1,NANO)
            assert R*R*n<=(d-2)*(d-2)*SCALE*SCALE
            assert S*S*16*n*n<=d*d*d*SCALE*SCALE
            w=R+2*S
            passed=d*w*w<SCALE*SCALE
            if not passed:
                assert d*(w-6)*(w-6)>=SCALE*SCALE
            assert passed==rec['passes_jensen_of_weyl']
            if n>=d*d*d:
                assert passed
            off=None
            if n in (d*d*d,4*d*d*d):
                err=bare_control(d,n,ratios)
                off=round(err*NANO)
                assert abs(Q(off,NANO)-Q(*rec['eft_off_raw_fact_root_err']))<Q(3,NANO),(n,d,k,off)
                assert (off-1)*(off-1)*d>NANO*NANO
            out.append(dict(d=d,n=n,kernel=k,coef=co,R_up=R,S_up=S,weyl=passed,off_err_nano=off))
    assert len(cases)==147 and sum(row['off_err_nano'] is not None for row in out)==42
    return dict(scale=SCALE,cells=out,Weyl_pass=sum(x['weyl'] for x in out),
                bounds_pass=len(out),at_or_above_cubic=sum(i['n']>=i['d']*i['d']*i['d'] for i in out),
                bare_control_fail=42)
