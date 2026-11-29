"""Order-4/6 integer packets, highest-inert windows, and physical one-sided collars."""
import hashlib
import json
import math
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys

import gmpy2 as gp
import numpy as np
from verify_siegel22 import HERE, S, baseline, make

B20 = HERE.parent / 'Codex_GapPlacement_Batch20'
B21 = HERE.parent / 'Codex_GapPlacement_Batch21'
sys.path.insert(0,str(HERE.parent/'Codex_GapPlacement_Batch16'))
from balls16 import iv, I, pt, hull, ends, outer

UNIT = 1<<164
DISPLAY = 10**12
OP_WHEELS = {"ordinary":1, "W30":30, "W210":210, "PX":0}
SIGMAS = (F(11,20), F(13,20), F(3,4), F(17,20))


def read(path):
    return json.loads(path.read_bytes())


def bounded(pair, scale):
    return hull(F(pair[0],scale),F(pair[1],scale))


@lru_cache(None)
def pole_factor(op, s):
    if op == "PX":
        # MPFR zeta is decreasing for s>1. Both the rational input and zeta are rounded.
        with gp.context(precision=196, round=gp.RoundUp):
            high_s=gp.mpfr(s.numerator)/s.denominator
        with gp.context(precision=196, round=gp.RoundDown):
            lo=gp.zeta(high_s)
            low_s=gp.mpfr(s.numerator)/s.denominator
        with gp.context(precision=196, round=gp.RoundUp):
            hi=gp.zeta(low_s)
        return 1/hull(F(*lo.as_integer_ratio()),F(*hi.as_integer_ratio()))
    prod=I(1)
    for p in (2,3,5,7):
        if OP_WHEELS[op]%p==0:
            prod*=1-I(p)**-pt(s)
    return prod


def exp_erfc(index, mesh, bits, upper):
    with gp.context(precision=bits,round=gp.RoundDown if upper else gp.RoundUp):
        z=gp.exp(gp.mpfr(index)/(2*mesh)) # dyadic exact input
    with gp.context(precision=bits,round=gp.RoundUp if upper else gp.RoundDown):
        y=gp.erfc(z)*UNIT
    return int(math.ceil(y) if upper else math.floor(y))


def weights(d):
    x=2*iv.pi/iv.sqrt(I(d))
    N=math.ceil(ends(110/x)[1]); r=baseline.coeff(d,N)
    px=r[:]
    for p in baseline.primes(math.isqrt(N)):
        sq=p*p
        for i in range(N//sq,0,-1):
            px[i*sq]-=px[i]
    assert min(px) >= 0
    # Individual physical addresses for the disputed conductor.
    out=[]
    for n in range(1,N+1):
        if r[n] or px[n]:
            root=math.isqrt(S*S//n); up=baseline.up(baseline.ceil(S*S,n))
            out.append((n,n,((r[n]*root,r[n]*up),(px[n]*root,px[n]*up))))
    return x,N,out


def archived_target(d,h):
    """Rebuild the four operators on all n up to the physical exponential cutoff."""
    x=2*iv.pi/iv.sqrt(I(d))
    N=math.ceil(ends(40/x)[1])
    ordinary=np.array(baseline.coeff(d,N),dtype=np.int32)
    wheel=ordinary.copy()
    def remove_square(data,p):
        square=p*p
        data[square::square]-=data[1:N//square+1].copy()
    for p in (2,3,5):
        remove_square(wheel,p)
    w30=wheel.copy()
    remove_square(wheel,7)
    w210=wheel.copy()
    for p in baseline.primes(math.isqrt(N)):
        if p>7:
            remove_square(wheel,p)
    small=1<<26
    n=np.arange(1,N+1,dtype=np.int64)
    rad=small**2//n
    root=np.sqrt(rad).astype(np.int64)
    assert np.all(root*root<=rad) and np.all(rad<(root+1)*(root+1))
    starts=[];stops=[]
    n=1
    while n<=N:
        width=1<<max(0,n.bit_length()-8)
        starts.append(n);stops.append(min(N,n+width-1));n+=width
    ix=np.asarray(starts)-1
    arrays=[]
    for values in (ordinary,w30,w210,wheel):
        v=values[1:]
        assert int(v.min())>=0 and int(v.max())*N*(small+1)<2**63
        floor=np.add.reduceat(v*root,ix)
        ceil=floor+np.add.reduceat(v.astype(np.int64),ix)
        arrays.append([(int(l)*(S//small),int(u)*(S//small)) for l,u in zip(floor,ceil)])
    groups=[(a,b,[t[i] for t in arrays]) for i,(a,b) in enumerate(zip(starts,stops))
            if arrays[0][i][1]>0]
    return x,N,groups,h,d


def physical_custody(d,N,groups):
    """Project the coefficient carrying each physical coefficient row onto its first owner."""
    owners=[0]*(N+1)
    for p in baseline.primes(math.isqrt(N)):
        for n in range(p*p,N+1,p):
            if owners[n]==0:
                owners[n]=p
    anchor=math.lcm(210,d)
    channels={};digest=hashlib.sha256()
    for n,_,ww in groups:
        p=owners[n]
        family="unit" if n==1 else "prime_self" if p==0 else "even_source" if p==2 else f"W{p}"
        source=p or n
        t,r=divmod(n,anchor);u,rem=divmod(n,source)
        uq,rq=divmod(n,source*source)
        lane="even" if n%2==0 else "plus" if n%4==1 else "minus"
        assert n==t*anchor+r==source*u+rem and (not p or p*p<=n)
        rec=channels.setdefault((family,lane),[0,0,0])
        # ww stores coefficient times an exact, common lower 1/sqrt(n) unit.
        mass=math.isqrt(S*S//n)
        ro,rx=(pair[0]//mass for pair in ww)
        rec[0]+=1;rec[1]+=ro;rec[2]+=rx
        digest.update(f"{n},{t},{r},{source},{u},{rem},{uq},{rq},{ro},{rx}\n".encode())
    return dict(anchor=anchor,top=N,rows=len(groups),address_sha256=digest.hexdigest(),
                channels=[[owner,lane,*t] for (owner,lane),t in sorted(channels.items())],
                columns=["owner","lane","rows","ordinary_coefficient_sum","PrimeEX_coefficient_sum"])


def cells(interval,x,mesh):
    # Evaluate log[nx] once per physical bin endpoint. Interpolation uses 48-bit weights.
    loc={}
    for n in interval:
        lo,hi=ends(iv.ln(n*x)*mesh)
        i=math.floor(lo)
        if i != math.floor(hi):
            raise ValueError("A logarithm straddled a mesh boundary")
        loc[n]=(i+17*mesh,math.floor((lo-i)*2**48),math.ceil((hi-i)*2**48))
    return loc


def interpolate(lo,hi,second,i,a,b,mesh):
    # The normalized f_j is decreasing. Interpolation on the two rounded grid
    # vertices has absolute error <= max|f''|/(8 h^2), including for mid-cell copies.
    unit=2**48
    bound=(second if isinstance(second,int) else (second[i]+3)//4)
    err=baseline.ceil(bound,8*mesh**2)
    low=((unit-b)*lo[i]+b*lo[i+1])//unit-err
    high=baseline.ceil((unit-a)*hi[i]+a*hi[i+1],unit)+err
    return max(0,low),max(0,high)


def analytic_tail(x, op, L, k, last, alpha):
    """Bound 2 sum_(j>last) (2 alpha)^(j-k-1) L*_j/L, also at alpha=1/2."""
    zeta=1/pole_factor("PX",F(3,2))
    C=iv.sqrt(iv.pi)*zeta**2/(4*iv.sqrt(x)*L*pole_factor(op,F(2)))
    return 2*C*pt((2*alpha)**(last-k))/(2**(last+1)*(1-pt(alpha)))


def convolution(values,x,L,op,k,alpha):
    last=len(values)-1
    sm=2*sum((pt((2*alpha)**j)*values[k+j+1] for j in range(last-k)),I(0))
    return hull(ends(sm)[0],ends(sm+analytic_tail(x,op,L,k,last,alpha))[1])


def tables(mesh,bits,phys,kmax):
    data={};cuts={}
    for name,(x,N,groups,h,d) in phys.items():
        coords=cells({e for i,j,_ in groups for e in (i,j)},x,mesh)
        outgroups=[(coords[i],coords[j],w) for i,j,w in groups]
        cuts[name]=outgroups
        labels={1:("ordinary",),2:("ordinary","PX"),4:tuple(OP_WHEELS)}[len(groups[0][2])]
        data[name]={label:[] for label in labels}
    regs=list(range(-17*mesh,5*mesh+1))
    lo=[exp_erfc(i,mesh,bits,False) for i in regs]
    hi=[exp_erfc(i,mesh,bits,True) for i in regs]
    saved={};history=[]
    for k in range(kmax+1):
        second=2*UNIT if k==0 else UNIT if k==1 else history[0]
        if k in (4,6,8):
            saved[k]=(lo,hi,second)
        for name,parts in cuts.items():
            x,N,_,h,d=phys[name]
            labels=list(data[name]);acc=[[0,0] for _ in labels]
            for a,b,ww in parts:
                lower,upper=interpolate(lo,hi,second,*b,mesh)
                if a!=b:
                    upper=interpolate(lo,hi,second,*a,mesh)[1]
                for target,(wlo,whi) in zip(acc,ww):
                    target[0]+=lower*wlo
                    target[1]+=upper*whi
            # Same analytic tail inequality for the n*x>40 and n*x>110 cutoffs.
            power=155 if name=="disputed" else 56
            tail=2*(1+1/x)*pt(F(1,2**power))
            for op,(l,u) in zip(labels,acc):
                norm=iv.sqrt(iv.sqrt(I(d)))/(iv.sqrt(I(2))*h*pole_factor(op,F(2)))
                value=norm*(hull(F(l,S*UNIT),F(u,S*UNIT))+hull(0,ends(tail)[1]))
                data[name][op].append(value)
        if k==kmax:
            break
        # Trapezoidal suffix quadrature; errors accumulated outwards on every cell.
        lnext=[0]*len(lo);unext=[0]*(len(lo)-1)+[1]
        for i in range(len(lo)-2,-1,-1):
            dd=second if isinstance(second,int) else (second[i]+3)//4
            err=baseline.ceil(dd,24*mesh**3)
            lnext[i]=lnext[i+1]+max(0,(lo[i]+lo[i+1])//(4*mesh)-err)
            unext[i]=unext[i+1]+baseline.ceil(hi[i]+hi[i+1],4*mesh)+err
        history=(history+[hi])[-2:]
        lo,hi=lnext,unext
    def scalar(d,k):
        x=2*iv.pi/iv.sqrt(I(d));pos=cells((1,),x,mesh)[1]
        return interpolate(*saved[k],*pos,mesh)
    crossings={}
    for k,(left,right) in ((4,(10**11,2*10**12)),(6,(10**15,2*10**15))):
        def bounds(d):
            a,b=scalar(d,k);c,e=scalar(d,k+2)
            # The grid holds f_j=F_j/2**j, so the test is f_k - f_(k+2).
            return a-e,b-c
        assert bounds(left)[0]>0 and bounds(right)[1]<0
        # Keep one rigorously positive and one negative test; lo/hi after separate
        # bisections are certificates even if the enclosures do not vary monotonically.
        lo,hi=left,right
        while hi-lo>1:
            m=(lo+hi)//2
            if bounds(m)[0]>0:lo=m
            else:hi=m
        first=lo
        lo,hi=left,right
        while hi-lo>1:
            m=(lo+hi)//2
            if bounds(m)[1]<0:hi=m
            else:lo=m
        crossings[k]=[first,hi,list(bounds(first)),list(bounds(hi))]
    return data,crossings


def physical_data(ints):
    disputed=1000003
    x,N,out=weights(disputed)
    phys={"disputed":(x,N,out,baseline.classnumber(disputed),disputed)}
    for case in ints["cases"]:
        d=case["D"];cert=case["certificate"]
        parts=[(a,b,((l,u),)) for a,b,l,u in cert["physical_weights"]]
        phys[str(d)]=(2*iv.pi/iv.sqrt(I(d)),cert["N"],parts,case["h"],d)
    for old in read(B21/'mellin.json')['rows']:
        d=old["D"]
        name=f"prior_{d}"
        if name not in phys:
            phys[name]=archived_target(d,old["h"])
    return phys


def collars(data):
    m=read(B21/'mellin.json')
    rows=[]
    for old in m['rows']:
        d,k,op=old['D'],old['k'],old['operator'];L=iv.pi*old['h']/iv.sqrt(I(d))
        x=2*iv.pi/iv.sqrt(I(d)); p2=pole_factor(op,F(2))
        for sig in SIGMAS:
            t=sig-F(1,2); p=pole_factor(op,2*sig);pole=(p-p2)/((1-pt(sig))*p2)
            def tower(o):
                vv=data["192b_h2048"][f"prior_{d}"][o]
                return convolution(vv,x,L,o,k,t)
            collar=pole+tower(op)-p/p2*tower('ordinary') if op!='ordinary' else I(0)
            record=dict(D=d,k=k,target=old['threshold'],op=op,sigma=str(sig),
                        pole=outer(pole,DISPLAY),physical=outer(collar,DISPLAY))
            if d==1000003 and op=='PX' and k==8:
                for tag,tables_ in data.items():
                    zz=tables_["disputed"]
                    delta=convolution(zz["PX"],x,L,'PX',k,t)-p/p2*convolution(zz["ordinary"],x,L,'ordinary',k,t)
                    record[tag]=outer(pole+delta,DISPLAY)
                    assert max(record[tag][0],record["physical"][0])<=min(record[tag][1],record["physical"][1]),record
                assert max(record[tag][0] for tag in data)<=min(record[tag][1] for tag in data),record
            if sig==F(3,4):
                record["prior_B21"]=old["own_mellin"]
                record["prior_intersects"]=max(record['physical'][0],old['own_mellin'][0]*1000)<=min(record['physical'][1],old['own_mellin'][1]*1000)
            rows.append(record)
    return rows


def run():
    if not __debug__:
        raise RuntimeError("Historical integer checks require assertions")
    iv.prec=196
    ints=make();phys=physical_data(ints)
    coarse,br0=tables(512,128,{"disputed":phys["disputed"]},44)
    fine,br1=tables(2048,192,phys,48)
    cuts=read(B20/'laws.json')['high_depth_boundaries']
    adapt=[]
    for name,(x,N,_,h,d) in phys.items():
        if name=='disputed' or name.startswith('prior_'):
            continue
        for threshold,v in cuts.items():
            if threshold=='log':
                continue
            lo,hi=(pt(F(c))*iv.ln(I(d)) for c in v)
            k=math.ceil(ends(lo)[0]); assert k==math.ceil(ends(hi)[1])
            vals=fine[name]['ordinary'];L=iv.pi*h/iv.sqrt(I(d))
            deb=vals[k]*L;ton=convolution(vals,x,L,'ordinary',k,F(1,2))*L
            adapt.append(dict(D=d,target=threshold,k=k,debit=outer(deb,DISPLAY),
                              tonelli=outer(ton,DISPLAY),own_norm="ordinary"))
    raw=read(B20/'t3_adaptive.json')
    archived=next(row['critical'][0] for row in raw['rows'] if (row['D'],row["label"],row["medium"])==(1000003,"ordinary","physical"))
    ref=fine["disputed"]["ordinary"][0]*iv.pi*phys["disputed"][3]/iv.sqrt(I(1000003))
    repair=dict(D=1000003,order=0,B20_1e9=archived,physical_1e12=outer(ref,DISPLAY),
                mpfr_edge={"value":"1.55","int":int(gp.mpfr("1.55")),"floor":int(math.floor(gp.mpfr("1.55")))})
    assert repair["physical_1e12"][1]<1000*archived[0]
    return dict(scale=DISPLAY, integer=ints, historical_edge_repair=repair,
                crossings={"128b_h512":br0,"192b_h2048":br1},crossing_scale=UNIT,
                disputed_custody=physical_custody(1000003,phys["disputed"][1],phys["disputed"][2]),
                new_adaptive=adapt,collars=collars({"128b_h512":coarse,"192b_h2048":fine}),
                quadrature={"range_log_nx":[-17,5],"orders":[44,48],"cutoffs_nx":[40,110],
                            "disputed_D":1000003,"disputed_k":8})


if __name__=="__main__":
    payload=(json.dumps(run(),sort_keys=True,separators=(',',':'))+'\n').encode()
    dest=HERE/'siegel22.json'
    if '--replay' in sys.argv:
        if dest.read_bytes()!=payload:
            raise ValueError("Siegel receipt differs from independent-process replay")
    else:
        dest.with_suffix('.part').write_bytes(payload)
        dest.with_suffix('.part').replace(dest)
    print("siegel22",hashlib.sha256(payload).hexdigest(),flush=True)
