"""Physical one-sided collar and adjacent-depth margin enclosures for Batch 23."""
from fractions import Fraction as F
import argparse
import hashlib
import json
import math
import sys

from verify_siegel23 import B22,W,baseline,sieve_rows,write
sys.path.insert(0,str(B22))
import siegel22 as kernel

CONDUCTORS=((1000003,105),(420128083,1478),(100000197763,25220),(2000000321587,105129))
SIGMAS=(F(11,20),F(13,20),F(3,4),F(17,20),F(19,20))
DEPTHS=(4,8,12,16)
SCALE=10**12
OPS=tuple(kernel.OP_WHEELS)


def direct_check(d):
    cap=5000
    raw=baseline.coeff(d,cap)
    channels=[raw.copy() for _ in OPS]
    for i,w in enumerate((1,30,210,0)):
        for p in baseline.primes(math.isqrt(cap)):
            if w%p:continue
            for n in range(cap//(p*p),0,-1):
                channels[i][n*p*p]-=channels[i][n]
    cases=0;borrows=0;digest=hashlib.sha256()
    orig=[sum(c[1:]) for c in channels]
    for tag,v in sieve_rows(d,cap,"weight"):
        if tag==b"O":continue
        if tag==b"H":
            count=v[:2]
            continue
        a,b,*weights=v
        exp=[0]*8
        for n in range(a,b+1):
            l=math.isqrt(W*W//n);u=l+(l*l*n!=W*W)
            for i,c in enumerate(channels):
                exp[2*i]+=c[n]*l;exp[2*i+1]+=c[n]*u
            if raw[n]:
                cases+=1
                for A in (210,math.lcm(d,210)):
                    F0=2*A+cap
                    m=F0-n;t,r=divmod(n,A);v_,r1=divmod(m,A)
                    b_=int(r>F0%A)
                    assert v_==F0//A-t-b_ and A*v_+r1==m
                    if A==210:borrows+=b_
                    for p in (2,3,5,7):
                        for q in (p,p*p):
                            u,z=divmod(n,q);v2,z2=divmod(m,q)
                            assert n==q*u+z and m==q*v2+z2
                            digest.update(f'{A},{t},{r},{v_},{r1},{q},{u},{z},{v2},{z2};'.encode())
        assert weights==exp
    assert count==[cases,borrows]
    return dict(cap=cap,coefficient_sums=orig,positive=cases,borrow=borrows,grid_sha256=digest.hexdigest())


def physical(d,h):
    x=2*kernel.iv.pi/kernel.iv.sqrt(kernel.I(d))
    N=math.ceil(kernel.ends(40/x)[1]);ss=kernel.S//W
    groups=[];owners=[];hdr=None
    for tag,v in sieve_rows(d,N,"weight"):
        if tag==b"H":hdr=v
        elif tag==b"B":
            a,b,*w=v
            assert a<=b and ((a<210)==(b<210))
            groups.append((a,b,[(ss*w[2*i],ss*w[2*i+1]) for i in range(4)]))
        else:owners.append(v)
    assert sum(r[3] for r in owners)==hdr[0] and sum(r[4] for r in owners)==hdr[1]
    key=hashlib.sha256(json.dumps(owners,separators=(',',':')).encode()).hexdigest()
    # Expose prefix/tail, chirality and composite roles separately before merging their mass.
    by_family={}
    for p,ch,tail,*v in owners:
        family="unit" if p==0 else "prime_self" if p==1 else "even_source" if p==2 else "proper_W"
        row=by_family.setdefault(f"{family}/{ch}/{tail}",[0]*6)
        for j,val in enumerate(v):row[j]+=val
    return (x,N,groups,h,d),dict(N=N,positive_grid=hdr,per_owner_sha256=key,
                        disjoint_chiral_prefix_tail=by_family,oracle=direct_check(d))


def run():
    if not __debug__:raise RuntimeError("Run with assertions")
    kernel.iv.prec=208
    data={};custody={}
    for d,h in CONDUCTORS:
        data[str(d)],custody[str(d)]=physical(d,h)
    tables,_=kernel.tables(2048,192,data,56)
    rows=[];deltas=[];all_depth=[]
    for d,h in CONDUCTORS:
        x=data[str(d)][0]; L=kernel.iv.pi*h/kernel.iv.sqrt(kernel.I(d))
        for sig in SIGMAS:
            alpha=sig-F(1,2)
            for op in OPS:
                p2=kernel.pole_factor(op,F(2));p=kernel.pole_factor(op,2*sig)
                pole=(p-p2)/((1-kernel.pt(sig))*p2)
                def collar(k):
                    if op=="ordinary":return kernel.I(0)
                    def tower(label):
                        return kernel.convolution(tables[str(d)][label],x,L,label,k,alpha)
                    return pole+tower(op)-p/p2*tower("ordinary")
                prev=None
                for k in DEPTHS:
                    C=collar(k)
                    vals=kernel.outer(C,SCALE)
                    rows.append(dict(D=d,sigma=str(sig),op=op,k=k,collar=vals,pole=kernel.outer(pole,SCALE)))
                    if prev is not None and op!="ordinary":
                        diff=kernel.outer(prev-C,SCALE)
                        deltas.append(dict(D=d,sigma=str(sig),op=op,k0=k-4,k1=k,margin_change=diff,
                          status="increase" if diff[0]>0 else "decrease" if diff[1]<0 else "unresolved"))
                    prev=C
                if op!="ordinary":
                    zeta=1/kernel.pole_factor("PX",F(3,2))
                    K=kernel.iv.sqrt(kernel.iv.pi)*zeta**2/(4*kernel.iv.sqrt(x)*L*p2)
                    cap=K/(1-kernel.pt(alpha))
                    cut=0
                    while kernel.ends(pole+cap/2**cut)[1]>=0:cut+=1
                    assert cut<=55
                    prefix=[[j,*kernel.outer(collar(j),SCALE)] for j in range(4,cut)]
                    tail=kernel.outer(pole+cap/2**cut,SCALE)
                    all_depth.append(dict(D=d,sigma=str(sig),op=op,k0=cut,
                        analytic_upper_at_k0=tail[1],fixed_depth_enclosures=prefix,
                        all_integer_depths_ge_4_negative=tail[1]<0 and all(v[2]<0 for v in prefix)))
    previous=json.loads((B22/'siegel22.json').read_bytes())
    legacy=next(r for r in previous["collars"] if r["D"]==1000003 and r["op"]=="PX"
                and r["k"]==8 and r["sigma"]=="3/4")
    present=next(r for r in rows if (r["D"],r["op"],r["k"],r["sigma"])==(1000003,"PX",8,"3/4"))
    left,right=legacy["192b_h2048"],present["collar"]
    assert max(left[0],right[0])<=min(left[1],right[1])
    nonordinary=[r for r in rows if r['op']!='ordinary']
    return dict(scale=SCALE,quadrature_bits=192,mesh=2048,last_order=56,physical_custody=custody,
                operators=list(OPS),depths=list(DEPTHS),sigmas=list(map(str,SIGMAS)),
                collars=rows,adjacent_depths=deltas,all_depth_sign=all_depth,
                counts={"nonordinary":len(nonordinary),"strictly_negative":sum(r["collar"][1]<0 for r in nonordinary),
                        "ordinary_zero":sum(r["op"]=="ordinary" and r["collar"]==[0,0] for r in rows),
                        "all_k_ge_4_negative":sum(v["all_integer_depths_ge_4_negative"] for v in all_depth),
                        **{t:sum(r["status"]==t for r in deltas) for t in ("increase","decrease","unresolved")}})


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--replay",action="store_true")
    args=parser.parse_args()
    write("siegel23_collars.json",run(),args.replay)
