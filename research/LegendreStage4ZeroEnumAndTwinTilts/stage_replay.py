"""Stage 4. Keep the (a,p,b) rows distinct through the quotient and both LCM regimes."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod
from twin_replay import pulse


def tower(p,k):
    out=1
    for _ in range(k):
        out*=p
    return out


def root3(x):
    lo,hi=0,1
    while hi*hi*hi<=x:
        lo,hi=hi,hi+hi
    while lo+1<hi:
        m=(lo+hi)//2
        if m*m*m<=x:
            lo=m
        else:
            hi=m
    return lo


def bank(U):
    # A new source is the first unstruck candidate at the square horizon.
    out=[]
    for x in range(2,U+1):
        for p in out:
            if p*p>x:
                out.append(x)
                break
            if pulse(p,x):
                break
        else:
            out.append(x)
    return out


def placed(x,ps):
    """Peel the Newtonian tower at each contributing source. Preserve the shear remainder."""
    u=x
    sources=[]
    for p in ps:
        if p*p>u:
            break
        if not pulse(p,u):
            continue
        e=0
        while pulse(p,u):
            u//=p
            e+=1
        assert pulse(tower(p,e),x) and not pulse(tower(p,e+1),x)
        sources.append((p,e))
    if u>1:
        sources.append((u,1))
    assert prod(tower(p,e) for p,e in sources)==x
    return sources


def subsets(mid,k,U):
    return {prod(ps):ps for i in range(k+1) for ps in combinations(mid,i) if prod(ps)<=U}


def weights(D):
    parts={d:Q(1,prod(p-1 for p in row)) for d,row in D.items()}
    G=sum(parts.values())
    best={d:(-d if len(row)%2 else d)*sum(v for m,v in parts.items() if pulse(d,m))/G
          for d,row in D.items()}
    assert best[1]==1 and all(abs(x)<=1 for x in best.values())
    return G,best


def sw(w,b):
    return sum(x for d,x in w.items() if pulse(d,b))


def all_cuts(mid,y,z):
    tail=prod(mid[:4])
    limit=(y+1)*(y+1)
    assert tail==96577 and limit==13924 and tail>=limit
    D=subsets(mid,2,z)
    assert prod(mid[:3])>z and len(D)==81
    bs=subsets(mid,3,limit-1)
    keys=sorted(D)
    profile=[]
    bands=[]
    for c,end in zip(keys,keys[1:]+[z+1]):
        G,w=weights({d:row for d,row in D.items() if d<=c})
        assert G<2
        vals={b:sw(w,b) for b in bs}
        worst=max(bs,key=lambda b:abs(vals[b]))
        mx=vals[worst]*vals[worst]
        if not bands or bands[-1]["pass"]!=(mx<=1):
            bands.append({"lo":c,"pass":mx<=1,"supports":0})
        bands[-1].update(hi=end-1,last_support=c)
        bands[-1]["supports"]+=1
        profile.append(dict(lo=c,hi=end-1,totalG=G,card=len(w),worst_b=worst,
                            sw_sq=mx,weighted_pass=mx*G<=2))
    assert [(row['lo'],row['hi'],row['pass']) for row in bands]==[
        (1,18,True),(19,112,False),(113,220,True),(221,436,False),(437,1265,True)]
    assert [r["lo"] for r in profile if not r["weighted_pass"]]==[
        c for c in keys if 19<=c<=61 or c in (299,377,391,403)]
    D117={d:ps for d,ps in D.items() if d<=y}
    G,w=weights(D117)
    G19,w19=weights({d:ps for d,ps in D117.items() if d<=19})
    assert G==1+sum(Q(1,p-1) for p in mid)
    assert Q(1600695,1000000)<G<2 and sw(w19,4199)<-1
    assert all(w[p]*G==-Q(p,p-1) for p in mid)
    triplets=[b for b,row in bs.items() if len(row)==3]
    assert min(triplets,key=lambda b:sw(w,b))==4199
    assert sw(w,4199)==1-sum(Q(p,p-1) for p in mid[:3])/G > -1
    off,on=(dict(cut=c,totalG=g,amplitude=sw(v,4199),square=sw(v,4199)*sw(v,4199),
                 row_bound_pass=abs(sw(v,4199))<=1) for c,g,v in ((19,G19,w19),(117,G,w)))
    return dict(Bands=bands,profiles=profile,support_count=len(keys),
                distinct_radicals=len(bs),eligible=mid,three_strikes=len(triplets),
                EFT_OFF=off,EFT_ON=on,first_four=tail,square_limit=limit), G,w


def sample(t,ps,W,y,z,end,prev,mid,G,w):
    L,U=t*W,(t+2)*W-1
    n=isqrt(L)
    assert 1<=t<=end and t*11>prev and n*n<L and U<(n+1)*(n+1)
    rows=[]
    spill=[]
    primes=0
    conditioned=Counter()
    for x in range(L,U+1):
        if any(pulse(p,x) for p in ps[:5]):
            continue
        factors=placed(x,ps)
        k=sum(e for p,e in factors)
        conditioned[','.join(str(e) for p,e in factors)]+=1
        if k==1:
            primes+=1
        for p,_ in factors:
            if p<=z or p*p>U:
                continue
            u=x//p
            if 2*p>u:
                continue
            cof=placed(u,ps)
            if cof[0][0]>y and sum(e for _,e in cof)>1:
                spill.append((p,u))
            for a,_ in cof:
                if a>y and u>=a*a:
                    rows.append((a,p,u//a))
    assert sum(conditioned.values())==2*prod(q-1 for q in ps[:5])
    # Independent endpoint scan. Read b from #163, with upper-bound clipping.
    direct=[]
    for a in ps:
        if a*a*(z+1)>U:
            break
        if a<=y:
            continue
        wave,slot=divmod(U,a)
        for p in ps:
            if p*a*a>U or 2*p*p>U:
                break
            if p<=z:
                continue
            b,r=divmod(wave,p)
            if slot+a*r<2*W and a*b>=2*p and all(not pulse(q,b) for q in ps[:5]):
                direct.append((a,p,b))
    assert sorted(direct)==sorted(rows) and len(rows)==len(set(rows))
    owned=[(p,a*b) for a,p,b in rows if not any(pulse(q,b) for q in mid)]
    assert sorted(owned)==sorted(spill) and all(b in ps for a,p,b in rows if (p,a*b) in owned)
    # Independent LPF/GPF rank one check at the exact square horizon.
    bp=sum(not any(pulse(q,x) for q in ps if 11<q and q*q<=x)
           for x in range(L,U+1) if all(not pulse(q,x) for q in ps[:5]))
    assert bp==primes
    lams=Counter()
    for d,wd in w.items():
        for f,wf in w.items():
            m=d if f==d else d*f
            lams[m]+=wd*wf
    marks=Counter()
    per_a=Counter()
    errors=Counter()
    witness=[]
    modes=Counter()
    for a,p,b in rows:
        t_wave,r_slot=divmod(U,a)
        assert b==t_wave//p
        dep=sum(pulse(q,b) for q in mid)
        assert dep<=3
        modes[dep]+=1
        if dep==3:
            x=a*p*b
            witness.append(dict(a=a,p=p,b=b,x=x,block_wave=x//W,block_slot=x%W,
                endpoint_U=U,t_wave=t_wave,r_slot=r_slot,cofactor=b,rem=U-x,
                middle_sources=[q for q in mid if pulse(q,b)],powers=placed(x,ps)))
        per_a[a]+=1
        value=sw(w,b)
        assert abs(value)<=1
        errors[a]+=value*value-1/G
        for m in lams:
            hit=pulse(m,b)
            assert hit==(U%(m*p*a)==r_slot+a*(t_wave%p))
            marks[m]+=hit
    main=len(rows)/G
    small,large=[sum((v*(marks[m]-Q(len(rows),m)) for m,v in lams.items()
                      if (m<=y)==flag),Q(0)) for flag in (True,False)]
    assert small+large==sum(errors.values())<=main
    assert sum(v*marks[m] for m,v in lams.items())==main+small+large
    dispersion=len(rows)*sum((d*d/per_a[a] for a,d in errors.items()),Q(0))
    assert (small+large)*(small+large)<=dispersion and 2*main<bp
    assert len(spill)<=main+small+large
    return dict(t=t,lo=L,hi=U,N=n,blockPure=bp,cap2Card=len(rows),spill4=len(spill),
                mid_ranks=dict(modes),source_exponents=dict(conditioned),rank3=witness,
                main=main,small=small,large=large,coherent=small+large,
                aSliceDispersionSq=dispersion,prime_floor_slack=bp-2*main,
                quotient_lift_checks=len(rows)*len(lams))


def stage():
    ps=bank(50000)
    W=prod(ps[:5])
    end=(9*ps[5]*ps[5]*W+3)//4
    prev=(9*ps[4]*ps[4]*prod(ps[:4])+3)//4
    top=(end+2)*W-1
    z=root3(top)
    y=root3(top//(z+1))
    mid=[p for p in ps if ps[4]<p<=y]
    assert (W,end,z,y,len(mid))==(2310,878378,1265,117,25) and 50000*50000>top
    out,G,w=all_cuts(mid,y,z)
    physical=[sample(t,ps,W,y,z,end,prev,mid,G,w) for t in (5201,100000,294800,440000,878300)]
    assert [(v["blockPure"],v["cap2Card"]) for v in physical]==[
        (294,0),(222,51),(230,72),(210,77),(215,102)]
    assert [(m["a"],m["p"],m["b"]) for m in physical[2]["rank3"]]==[(127,1277,4199)]
    return dict(W=W,scanEnd=end,inherited=prev,y=y,cut=z,top=top,profiles=out,samples=physical)


if __name__=="__main__":
    for row in stage()["samples"]:
        print(row["t"],row["blockPure"],row["spill4"],row["cap2Card"],row["rank3"])
