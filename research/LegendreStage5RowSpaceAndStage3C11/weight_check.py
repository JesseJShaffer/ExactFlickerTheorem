"""Exact finite supports and separate evaluations of the two signed dispersion forms."""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from wave_rows import pulse


def support(mid,c):
    assert prod(mid[:3])>c
    return {prod(ps):ps for k in range(3) for ps in combinations(mid,k) if prod(ps)<=c}


def weights(D):
    parts={d:Q(1,prod(p-1 for p in row)) for d,row in D.items()}
    G=sum(parts.values())
    best={d:(-d if len(row)%2 else d)*sum(v for m,v in parts.items() if pulse(d,m))/G
          for d,row in D.items()}
    assert best[1]==1
    return G,best


def grouped(D,w,G):
    lam=Counter()
    for d,r in D.items():
        for e,s in D.items():
            lam[prod(set(r).union(s))]+=w[d]*w[e]
    assert lam[1]==1 and sum(v/m for m,v in lam.items())==1/G
    return lam


def sw(w,b):
    return sum(v for d,v in w.items() if pulse(d,b))


def endpoint(s,c):
    """All middle-source patterns through rank three, including unrealizable large products."""
    D=support(s.mid,c)
    G,w=weights(D)
    pairs=[(d,r) for d,r in D.items() if len(r)==2]
    assert [d for d,_ in pairs]=={317:[],412:[323,391]}[c]
    assert (len(D),len(s.mid))==({317:61,412:77}[c],74)
    B=prod(p-1 for p in s.mid)
    scaled={d:u*B*G for d,u in w.items()}
    assert all(v.denominator==1 for v in scaled.values())
    scaled={d:int(u) for d,u in scaled.items()}
    total=scaled[1]
    assert Q(total,B)==G
    emin,emax,count,within=total,0,0,0
    witness=1
    for k in range(4):
        for S in combinations(s.mid,k):
            b=prod(S)
            count+=1
            within+=int(b<(s.y+1)*(s.y+1))
            value=total+sum(scaled.get(p,0) for p in S)
            cost=sum(p*(B//(p-1)) for p in S if p<=c)
            for d,(p,q) in pairs:
                i,j=p in S,q in S
                value+=scaled[d]*i*j
                cost+=(p*i+q*j-p*q*i*j)*(B//((p-1)*(q-1)))
            assert value+cost==total and -total<=value<=total
            if value<emin or (value==emin and b<witness):
                emin,witness=value,b
            emax=max(emax,value)
    assert Q(emin,total)==sw(w,witness) and emax==total
    return dict(cut=c,primes=[p for p,row in D.items() if len(row)==1],
                pairs=[d for d,_ in pairs],card=len(w),G=G,all_patterns=count,
                below_square=within,min_amplitude=Q(emin,total),max_amplitude=Q(emax,total),
                least_minimizer=witness,at_7429=sw(w,7429))


def stage5_band(s):
    first4=prod(s.mid[:4])
    assert first4==215441>(s.y+1)*(s.y+1)==170569
    assert prod(s.mid[:3])==7429
    D=support(s.mid,23)
    G,w=weights(D)
    off=sw(w,7429)
    a,b=(endpoint(s,c) for c in (317,412))
    assert off < -1 and abs(a['at_7429'])<=1
    # Lean's uniform cost bound at each support change, including the two pair columns.
    changes={}
    prev=0
    for c in range(317,413):
        D=support(s.mid,c)
        g=sum(Q(1,prod(p-1 for p in S)) for S in D.values())
        pair_count=sum(len(S)==2 for S in D.values())
        upper=3*Q(17,16)+Q(pair_count,12)
        assert prev<=g and Q(169,100)<g<=2 and upper<2*g
        assert pair_count<=2 and all(k-pair_count*Q(k,2)>=0 for k in range(4))
        if g!=prev:
            changes[c]=dict(G=g,upper=upper,pair_count=pair_count)
        prev=g
    return dict(stage=s.bounds(),four_source_product=first4,square_ceiling=170569,
                cut_count=len(range(317,413)),changes=changes,EFT_OFF=dict(cut=23,G=G,at_7429=off,
                squared=off*off,passes=False),EFT_ON=[a,b])


def dual(rows,info,s,c):
    D=support(s.mid,c)
    G,w=weights(D)
    lam=grouped(D,w,G)
    A=defaultdict(list)
    for a,p,b in rows:
        A[a].append((p,b))
    U=info['U']
    P,N=info['blockPure'],len(rows)
    main=N/G
    mu=1/G
    # For each modulus use hit vector h_m and deterministic vector l_m = lambda_m / m.
    l={m:v/m for m,v in lam.items()}
    ll=sum(v*v for v in l.values())
    off_ll=mu*mu-ll
    counts=Counter()
    rd=ro=md=mo=coherent=Q(0)
    max_sq=Q(0)
    for a,S in A.items():
        n=len(S)
        strikes=Counter()
        seen=Q(0)
        wave,slot=divmod(U,a)
        for p,b in S:
            v=sw(w,b)
            max_sq=max(max_sq,v*v)
            h=v*v-mu
            rd+=h*h/n
            ro+=2*h*seen/n
            seen+=h
            rem=slot+a*(wave%p)
            assert b==wave//p and rem==U-a*p*b
            for m in lam:
                hit=pulse(m,b)
                assert hit==(U%(a*p*m)==rem)
                if hit:
                    strikes[m]+=1
        counts.update(strikes)
        # Sparse expansion of both ordered products, independent of the physical row loop.
        hv={m:lam[m]*count for m,count in strikes.items()}
        hh=sum(v*v for v in hv.values())
        hl=sum(v*l[m] for m,v in hv.items())
        H=sum(hv.values())
        off_hh=2*sum(u*v for u,v in combinations(hv.values(),2))
        assert seen==H-n*mu
        md+=(hh-2*n*hl+n*n*ll)/n
        mo+=(off_hh-2*n*(H*mu-hl)+n*n*off_ll)/n
        coherent+=seen
    assert md+mo==rd+ro and 4*rd<len(A)
    if max_sq<=1:
        assert rd<=len(A)*max(mu*mu,(1-mu)*(1-mu))<=len(A)
    M={m:v for m,v in lam.items() if m!=1}
    err={m:counts[m]-Q(N,m) for m in M}
    small,large=(sum((v*err[m] for m,v in M.items() if (m<=s.y)==side),Q(0))
                 for side in (True,False))
    assert small+large==coherent and info['spill4']<=main+coherent
    if c>=s.y or c==317:
        assert max_sq<=1 and coherent<=main
    old=sum(v*v/m for m,v in M.items())*sum(m*e*e for m,e in err.items())
    new=sum(abs(v)/m for m,v in M.items())*sum(abs(M[m])*m*e*e for m,e in err.items())
    a_sq=N*(rd+ro)
    assert coherent*coherent<=min(a_sq,new,old)
    assert main<P and a_sq<(P-main)*(P-main)
    return dict(cut=c,G=G,lcm_image=len(lam),N=N,active=len(A),P=P,main=main,
                small=small,large=large,coherent=coherent,max_row_square=max_sq,
                mod_diag=md,mod_off=mo,row_diag=rd,row_off=ro,diag_per_active=rd/len(A),
                dispersion_sq=a_sq,cross_room_sq=(P-main)*(P-main)-a_sq,
                m_old_sq=old,m_abs_inv_sq=new,abs_inv_improves=new<old,
                first_source_slack=P-N+sum(pulse(s.mid[0],b) for _,_,b in rows),
                quotient_lift_checks=N*len(lam))
