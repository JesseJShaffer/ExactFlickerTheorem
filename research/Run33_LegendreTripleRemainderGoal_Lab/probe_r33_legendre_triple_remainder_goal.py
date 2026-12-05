"""Run 33. Integer square-shell placements and elementary bounds on the triple residual."""
import json
import math
import os
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import numpy as np

if not sys.dont_write_bytecode:
    raise RuntimeError('Run with python3 -B.')
HERE=Path(__file__).resolve().parent
RESEARCH=HERE.parent
ROOT=RESEARCH.parent
sys.path.insert(0,str(next(RESEARCH.glob('Run32_UniversalAllScale*'))))
import probe_r32_universal_all_scale_mechanisms as r32

r31,r30,r29,r28,r27,r26,r25,r24,r23,r22,r21,r20=(
    r32.r31,r32.r30,r32.r29,r32.r28,r32.r27,r32.r26,r32.r25,
    r32.r24,r32.r23,r32.r22,r32.r21,r32.r20)
NS33=(4000,10000,14400,32768,48925,50000,65536,100000,161615,250000,500000,1000000)
THETAS33=((1,10),(1,8),(1,6),(1,5),(1,4),(5,16),(3,8))
STEM33='r33_legendre_triple_remainder_goal'

# FACTORIAL33

def _w1_log(a,b=1):
    if a<b:
        l,h=_w1_log(b,a)
        return -h,-l
    return tuple(Fraction(v,r30.SCALE30) for v in r30.log_ratio30(int(a),int(b)))


def _w1_show(iv):
    return r32.bounds32(*iv,places=16)


def _w1_chart(x):
    k=1;f=1
    while f*(k+1)<=x:
        k+=1;f*=k
    l,h=_w1_log(x,f)
    for j in range(2,k+1):
        a,b=_w1_log(j);l+=a;h+=b
    direct=_w1_log(x);l=max(l,direct[0]);h=min(h,direct[1])
    ten=(math.factorial(2)//math.factorial(1))*(math.factorial(5)//math.factorial(4))
    assert ten==10 and f<=x<f*(k+1) and l<=h
    j=0;v=f
    while v==ten*(v//ten):j+=1;v//=ten
    den=_w1_log(ten);base=_w1_log(v);rem=_w1_log(x,f)
    dl=max(l/den[1],j+(base[0]+rem[0])/den[1])
    dh=min(h/den[0],j+(base[1]+rem[1])/den[0])
    assert dl<=dh
    return dict(rung=k,anchor=f,wave_slot=list(divmod(x,f)),local_ratio=str(Fraction(x,f)),
                decimal_anchor_factors=[j,v],ln=_w1_show((l,h)),log10=_w1_show((dl,dh)))


def _w1_sources(z):
    # Native positive quotient followed by a #016 floor-difference incidence.
    ps=[]
    for n in range(2,z+1):
        composite=False
        for p in ps:
            if p*p>n:break
            if n//p!=(n-1)//p:
                composite=True;break
        if not composite:ps.append(n)
    return ps


def _w1_ledger(z):
    ps=_w1_sources(z);pulses={}
    for p in ps:
        a=p;k=1
        while a<=z:
            assert a not in pulses
            pulses[a]=(p,k);a*=p;k+=1
    Q=r30.SCALE30
    sig_lo=sig_hi=psi_hi=0
    A=[(0,0),(0,0)];D=[(0,0),(0,0)];lcm=[1,1];value=1
    logs={p:r30.log_ratio30(p,1) for p in ps}
    for m in range(2,z+1):
        if m in pulses:
            p=pulses[m][0];l,h=logs[p]
            sig_lo+=l//m;sig_hi+=-(-h//m)
            psi_hi+=h;value*=p
        A.append((sig_lo,sig_hi));lcm.append(value)
        l,h=r30.log_ratio30(m,1);left,right=sig_lo-h,sig_hi-l
        D.append((Fraction(left,Q),Fraction(right,Q)))
        assert -Q<=left<=right<=2*Q and psi_hi<=2*m*Q
        # Every prime-power pulse in (ceil(m/2),m] contributes its base once.
        assert math.comb(m,m//2)%(value//lcm[(m+1)//2])==0
    return ps,pulses,logs,A,D


def w1_pre33(shells):
    ps,pp,logp,A,D=_w1_ledger(max(row['z'] for row in shells.values()))
    Q=r30.SCALE30
    lg=_w1_log(4,3)
    constant=[x*x*x/6 for x in lg]
    theta={};rows={};tests=0
    for a,b in THETAS33:
        t=Fraction(a,b);iv=[2*v/t for v in constant]
        theta[str(t)]=dict(coefficient=_w1_show(iv),below_tenth=iv[1]<Fraction(1,10))
    for key,shell in shells.items():
        n=int(key);y,z=int(shell['y']),int(shell['z'])
        mid=[p for p in ps if y<p<=z]
        powers=[sum((Fraction(1,math.prod([p]*j)) for p in mid),Fraction()) for j in (1,2,3)]
        s,s2,s3=powers
        newton=(s*s*s-3*s*s2+2*s3)/6
        # Product coefficients at degree 3, independent of the three power sums.
        denom=math.prod(mid);poly=[1,0,0,0]
        for p in mid:
            poly=[p*poly[j]+(poly[j-1] if j else 0) for j in range(4)]
        assert newton==Fraction(poly[3],denom) and 0<=newton<=s*s*s/6
        for m in (y,z):
            valuation_lo=sum((m//a)*logp[p][0] for a,(p,j) in pp.items() if a<=m)
            valuation_hi=sum((m//a)*logp[p][1] for a,(p,j) in pp.items() if a<=m)
            fact=r30.log_ratio30(math.factorial(m),1)
            assert max(fact[0],valuation_lo)<=min(fact[1],valuation_hi)
            tests+=1
        if y==z:
            band=(Fraction(),Fraction());local=global_bound=Fraction()
        else:
            ly,hy=_w1_log(y);lz,hz=_w1_log(z)
            qlo=lz/hy;qhi=hz/ly
            band=(_w1_log(qlo.numerator,qlo.denominator)[0],_w1_log(qhi.numerator,qhi.denominator)[1])
            global_bound=band[1]+3/ly
            # Integrate the Step function D(t) by Abel. Its maximum on [y,z]
            # occurs at an integer (between pulses D strictly decreases).
            maxD=max(D[m][1] for m in range(y,z+1))
            plus=max(D[z][1]/lz,D[z][1]/hz)
            minus=min(D[y][0]/ly,D[y][0]/hy)
            denlo=1/hy-1/lz;denhi=1/ly-1/hz
            pk=sum((Fraction(1,j*a) for a,(p,j) in pp.items() if y<a<=z and j>=2),Fraction())
            local=band[1]+plus-minus+max(maxD*denlo,maxD*denhi)-pk
            assert band[0]-Fraction(41,8)/ly<=s<=local<=global_bound
        ui=global_bound*global_bound*global_bound/6
        ul=local*local*local/6
        nlog=_w1_log(n+1)
        simple=lg[1]+8/nlog[0]
        assert newton<=ul<=ui<=simple*simple*simple/6
        if y<z:
            assert math.prod([y]*8)>=math.prod([n+1]*3)
        rows[str(n)]=dict(y=y,z=z,middle_primes=len(mid),S_power=list(map(str,powers)),e3=str(newton),
            ratio_of_logarithms_log=_w1_show(band),S1_elementary_upper=_w1_show((global_bound,global_bound))[1],
            U_e3=_w1_show((ui,ui))[1],S1_Abel_local_upper=_w1_show((local,local))[1],
            U_e3_local=_w1_show((ul,ul))[1],factorial_charts={str(x):_w1_chart(x) for x in (n+1,y,z)})
    # Universal base/cap branch is independent of whether it appears on the ladder.
    assert all(not [p for p in ps if u<p<=u] for u in (1,2,3,5,10))
    return dict(rows=rows,theta=theta,C_elem=_w1_show(constant),ln_four_thirds=_w1_show(lg),
                constants={'psi_upper':2,'weighted_Lambda_discrepancy':[-1,2],
                           'higher_power_upper':'17/8','Abel_upper_error':3,'Abel_absolute_error':'41/8',
                           'prime_interval_factor':256,'coarse_N_upper_log_error':8},
                checks={'newton_and_product_all_rows':len(rows)==12,'factorial_valuations_at_endpoints':tests==24,
                        'central_binomial_prime_power_carries':True,'local_and_global_Abel_enclosures':True,
                        'factorial_decimal_matched_charts':True,'empty_capped_branch':True},
                gates={'elementary_main_term_all_theta_below_tenth':all(q['below_tenth'] for q in theta.values()),
                       'all_index_prime_harmonic_measure_from_factorials':True})


def w1_text33(data):
    lines=['## WP1. Prime reciprocal mass from factorial valuations','',
    'For any real t≥1 let m=⌊t⌋, ψ(m)=Σ_{pʲ≤m} ln p and A(t)=Σ_{pʲ≤t}(ln p)/pʲ. Each prime-power mark in (⌈m/2⌉,m] contributes one carry to its base-prime valuation in the central binomial coefficient. Therefore ψ(m)−ψ(⌈m/2⌉)≤m ln 2. From ψ(j)≤2j for j=1,2,3 and ln 2<3/4, induction gives ψ(m)≤2m for every integer m≥1: the right side of the induction step is at most m+1+3m/4≤2m for m≥4. The logarithm estimates used here follow directly by the positive atanh series, which gives 2/3<ln 2<3/4.','',
    'Legendre’s factorial valuation gives ln(m!)=Σ_{pʲ≤m}⌊m/pʲ⌋ ln p. Thus 0≤A(m)−ln(m!)/m≤ψ(m)/m≤2. The integral of ln x from 1 to m is m ln m−m+1; monotonicity bounds that integral by ln(m!)≤m ln m. Since ln(t/m)≤1/m, these give −1≤D(t)=A(t)−ln t≤2 for all real t≥1. This is a factorial floor calculation with explicit constants.','',
    'For 1<y≤z, partial summation with 1/ln t gives the prime-power sum Σ_{y<pʲ≤z}1/(jpʲ) exactly as ln(ln z/ln y)+D(z)/ln z−D(y)/ln y+∫ᵧᶻD(t)dt/[t(ln t)²]. The signed error lies between −3/ln y and +3/ln y. The j≥2 terms in A have total mass at most Σ_{m≥2}(ln m)/[m(m−1)]≤2Σ_{m≥2}(ln m)/m²≤1+(3/2)ln 2<17/8, using a decreasing-summand integral from 2. Dividing by ln y bounds the correction to the reciprocal sum. In particular S₁≤ln(ln z/ln y)+3/ln y and S₁≥ln(ln z/ln y)−41/(8 ln y). Both bounds hold on every such interval.','',
    'The weighted prime sum A₁(t)=Σ_{p≤t}(ln p)/p has A₁−ln t between −25/8 and 2. Thus A₁(256t)−A₁(t)≥8 ln 2−41/8>0 for t≥1. At X=N+1 and t=X³ᐟ⁸ the first eligible prime is within a factor 256 of t for all sufficiently large N, since z=⌊√N⌋ then exceeds 256t. Consequently ln y / ln X→3/8, ln z / ln X→1/2. Smaller capped shells have y=z and zero triple mass. The exponent limit needs only the displayed elementary prime interval.','',
    'On an uncapped shell S₁≤ln(4/3)+8/ln X and on a capped shell S₁=0. Define Uₑ₃=[ln(ln z/ln y)+3/ln y]³/6 on y<z and zero otherwise. Then e₃≤Uₑ₃ and Uₑ₃→[ln(4/3)]³/6. The exact Newton identity 6e₃=S₁³−3S₁S₂+2S₃ gives the same limit for e₃, since S₂≤S₁/y and S₃≤S₁/y². Each row rechecks Newton against the integer cubic coefficient of ∏(p+t), divided by ∏p. The tighter finite Abel bound takes the maximum of D at the actual integer placements and removes the exact j≥2 contributions. All reported upper endpoints are rounded outwards.','',
    'For 0<a<b fixed, the reciprocal-prime measure in the coordinate α=ln p/ln X has interval discrepancy ≤41/(8a ln X) from dα/α on every (a,u]⊆(a,b]. One more partial summation bounds the error against any continuous weight f of bounded variation by 41·(|f(b)|+Var f)/(8a ln X). Finite tensor products and boxes follow by iterated summation on compact positive-exponent intervals. Curves of zero limiting measure may be handled by shrinking boundary boxes; this weak convergence does not bound shrinking physical quotient windows.','',
    '| N | y | z | S₁ | Elementary S₁ upper | e₃ | Elementary Uₑ₃ | Local Abel upper for e₃ |','|---:|---:|---:|---:|---:|---:|---:|---:|']
    for k,v in sorted(data['rows'].items(),key=lambda p:int(p[0])):
        vals=[k,str(v['y']),str(v['z']),format(float(Fraction(v['S_power'][0])),'.8g'),v['S1_elementary_upper'],
              format(float(Fraction(v['e3'])),'.8g'),v['U_e3'],v['U_e3_local']]
        lines.append('| '+' | '.join(vals)+' |')
    lines+=['','The row-level factorial charts retain x=t·k!+r and x/k!, reconstruct ln x by summing ln j on the factorial ladder, then convert with ln 10 from the 2!/1! and 5!/4! unit factors. Both conversions are checked against direct rational logarithm intervals.','',
            '| θ | (2/θ) C_elem, lower | Upper |','|---:|---:|---:|']
    for theta,v in data['theta'].items():lines.append('| '+' | '.join([theta,*v['coefficient']])+' |')
    lines+=['','Here C_elem lies in ['+', '.join(data['C_elem'])+']. The lower bound G(D)≥ln(D+1) from radical fibers applies because D≤y. At D=⌊X^θ⌋ it gives the displayed coefficient as an unconditional upper bound on the normalized analytic main term; the signed remainder enters the bound for Q separately.']
    return lines

# GROWING33

@lru_cache(maxsize=90)
def _w2_chart33(ps,D):
    A,B,lam,ch=r32._sel32(ps,D)
    support_bits={v:sum((1<<i)*r29.b_pulse_z(v,p) for i,p in enumerate(ps)) for v in lam}
    masks={s|t for s in support_bits.values() for t in support_bits.values()}
    all_h=sorted(math.prod(p for i,p in enumerate(ps) if m&(1<<i)) for m in masks)
    assert set(ch).issubset(all_h) and len(all_h)==len(masks)
    return (A,B,lam,ch),all_h


def _w2_logn33(n):
    k,F=1,1
    while F*(k+1)<=n+1:k+=1;F*=k
    a,b=r30.log_ratio30(F,1);c,d=r30.log_ratio30(n+1,F)
    l,u=r30.log_ratio30(n+1,1)
    iv=(max(l,a+c),min(u,b+d))
    assert iv[0]<=iv[1]
    return dict(order=k,factorial=F,remainder=n+1-F,ln_ticks=list(iv),unit=r30.SCALE30)


def _w2_norm33(value,n,log):
    ticks=log['ln_ticks'];v=Fraction(value,n*log['unit'])
    return r26._i26_out((v*ticks[int(v<0)],v*ticks[int(v>=0)]),24)


def w2_pre33():
    heads,sources=r24.source_counts24(tuple((n,n) for n in NS33))
    ps=np.asarray(sources,dtype=np.int64);rows={};charts={};working={}
    for head in heads:
        n=head['N'];L=r30.folded30(n)[0];H=n+n;U=L+H;z=head['z'];y=r29.cutoff29(n,ps)['3/8']
        mid=r20.split20(n,9,16);triples=r31._b_triples31(y,z);a=triples.prod(axis=1);classes=(triples>mid).sum(axis=1)
        F=1;k=1
        while F*(k+1)<=U:k+=1;F*=k
        wave,slot=divmod(U,F);q0,r0=np.divmod(F,a);carry,rem=np.divmod(wave*r0+slot,a)
        q=wave*q0+carry;hit=np.flatnonzero(rem<H);m=q[hit];high=classes[hit]
        assert np.all(a>H) and np.array_equal(hit,np.flatnonzero(U//a>L//a)) and np.all(q>z)
        rough=np.ones(len(m),dtype=bool)
        for p in ps[:ps.searchsorted(y,'right')]:rough&=r29.b_pulse_z(m,p)==0
        prime=ps[ps.searchsorted(m)]==m
        middle=r30.stage30(y,z)[3];lo=r32._ec32(p for p in middle if p<=mid);hi=r32._ec32(p for p in middle if p>mid)
        ee=[lo[3-j]*hi[j] for j in range(4)];e3=sum(ee);caps=[r31._b_strict_root31(n,14-j,16) for j in range(4)]
        assert e3==Fraction(r30.stage30(y,z)[1][3],r30.stage30(y,z)[1][0])
        class_rows=[];pools=[]
        for j in range(4):
            sel=high==j
            assert np.all(m[sel]<=caps[j]) and (j<2 or np.array_equal(rough[sel],prime[sel]))
            pools.append(np.unique(m[sel],return_counts=True))
            class_rows.append(dict(j=j,cap=caps[j],e3=str(ee[j]),triples=int((classes==j).sum()),hits=int(sel.sum()),
                                   B3=int((sel&rough).sum()),Q=int((sel&prime).sum())))
        T=head['T'];debit=head['D'];ln=_w2_logn33(n);levels={};ccharts={};counts={};once={}
        owner_sources=ps[(ps>2)&(ps<=z)]
        assert len(owner_sources)==len(head['head'])
        head_y=n-sum(c for p,c in zip(owner_sources,head['head'],strict=True) if p<=y)
        assert head_y==T+sum(c for p,c in zip(owner_sources,head['head'],strict=True) if p>y)
        for u,v in THETAS33:
            tag=f'{u}/{v}';D=min(y,r20.split20(n+1,v-u,v));ap=tuple(int(p) for p in ps[:ps.searchsorted(D,'right')])
            cust,all_h=_w2_chart33(ap,D);ccharts[tag]=cust;A,B,lam,ch=cust;hset=sorted(ch);den=A*A
            if str(D) not in charts:
                charts[str(D)]=dict(level=D,primes=list(ap),G=str(Fraction(A,B)),den_lambda=A,
                  lambda_num=sorted(lam.items()),union_num=[[h,ch[h]] for h in hset],zero_union_moduli=sorted(set(all_h)-set(ch)))
            for h in hset:
                if h not in once:once[h]=[int(np.dot(mult,r29.b_pulse_z(addr,h))) for addr,mult in pools]
            mat=np.array([once[h] for h in hset],np.int64).T;counts[tag]=mat
            wheel=math.prod(ap);hweights=[(ch[h],wheel//h) for h in hset]
            def measure(freq,e):
                num=H*e.numerator;unit=e.denominator*wheel
                sf=Fraction(sum(c*int(x) for x,(c,_) in zip(freq,hweights,strict=True)),den)
                bg=Fraction(sum(abs(c*(int(x)*unit-num*wh)) for x,(c,wh) in zip(freq,hweights,strict=True)),den*unit)
                return sf,bg
            upper,bg=measure(mat.sum(axis=0),e3);main=Fraction(H*B,A)*e3;rem0=upper-main;parts=[]
            assert abs(rem0)<=bg and int(rough.sum())<=upper
            for j in range(4):
                sf,sb=measure(mat[j],ee[j]);mj=Fraction(H*B,A)*ee[j]
                kd=sum(h>caps[j] for h in hset);ad=sum(h>caps[j] for h in all_h)
                assert all(not mat[j,t] for t,h in enumerate(hset) if h>caps[j])
                parts.append(dict(j=j,upper=str(sf),main=str(mj),rem=str(sf-mj),group_bound=str(sb),
                    counts=mat[j].tolist(),active_above_cap=kd,all_above_cap=ad,
                    active_dead_fraction=str(Fraction(kd,len(hset))),all_dead_fraction=str(Fraction(ad,len(all_h))),
                    fired=int(np.count_nonzero(mat[j]))))
            assert upper==sum(Fraction(p['upper']) for p in parts)
            folded=abs(rem0)/bg if bg else None
            levels[tag]=dict(D=D,chart=str(D),support=len(lam),all_unions=len(all_h),active_unions=len(hset),
                fired=int(np.count_nonzero(mat.sum(axis=0))),classes=parts,main=str(main),rem=str(rem0),upper=str(upper),
                group_bound=str(bg),triangle=str(Fraction(len(a)*sum(map(abs,lam.values()))*sum(map(abs,lam.values())),den)),
                signed_fraction=str(folded) if folded is not None else None,
                norm={k:_w2_norm33(x,n,ln) for k,x in [('main',main),('rem',rem0),('grouped',bg),('upper',upper)]})
        rows[str(n)]=dict(N=n,y=y,z=z,mid=mid,T=T,head_y=head_y,D_true=debit,headroom=T-debit,e3=str(e3),B3=int(rough.sum()),
                          Q=int(prime.sum()),classes=class_rows,phase=[k,F,wave,slot],log=ln,levels=levels)
        working[n]=dict(triples=triples,a=a,classes=classes,hit_idx=hit,m=m,rough=rough,prime=prime,
                        sorted_idx=np.argsort(a),charts=ccharts,counts=counts)
    return dict(rows=rows,charts=charts,order=['LLL','LLH','LHH','HHH']),dict(ps=ps,rows=working)


def w2_post33(forecast,cache,archives):
    old=archives['Run32'];old=old.get('results',old)
    shell=old['pre']['shell']['rows'];baseline=shared=literal=switches=telescopes=0;trends={};seen=set()
    for nn,row in forecast['rows'].items():
        n=int(nn);r=shell[nn];v=cache['rows'][n]
        assert all(row[k]==r[k] for k in ('T','D_true','B3','Q','headroom','z','y','mid')) and row['classes']==r['classes']
        baseline+=1
        ps=cache['ps'];tri=v['triples']
        for i in sorted({0,len(tri)//2,len(tri)-1}):
            p1,p2,p3=map(int,tri[i]);prev=int(ps[ps.searchsorted(p1)-1])
            lower=p3*p3;upper=r30.b30_iroot(r20.mul_int20(prev,8),3)-1
            assert lower<=n<=upper
            for k in (lower-1,lower,lower+1,upper-1,upper,upper+1):
                actual=p3<=math.isqrt(k) and r29.cutoff29(k,ps)['3/8']<p1
                assert actual==(lower<=k<=upper);switches+=1
            A=max(lower,n-32);B=min(upper,n+32)
            for h in (1,p1,6):
                product=p1*p2*p3*h
                via=sum(((k+1)*(k+1)-1)//product-(k*k)//product for k in range(A,B+1))
                assert via==((B+1)*(B+1))//product-(A*A)//product;telescopes+=1
        for tag,o in row['levels'].items():
            oldcell=r['levels'].get(str(o['D']))
            if oldcell:
                assert all(o[k]==oldcell[k] for k in ('main','upper','group_bound','rem'));shared+=1
            if n not in (4000,1000000) or tag not in ('1/10','1/4','3/8'):continue
            L=n*n;U=L+2*n;chart=forecast['charts'][o['chart']];A=chart['den_lambda']
            w=np.zeros(len(v['m']),dtype=object)
            for s,c in chart['lambda_num']:w+=r29.b_pulse_z(v['m'],s).astype(object)*c
            assert Fraction(int(np.dot(w,w)),A*A)==Fraction(o['upper'])
            jp=v['classes'];a=v['a']
            hs=chart['union_num'];js=range(len(hs)) if n==4000 else sorted({0,len(hs)//2,len(hs)-1})
            for x in js:
                h=hs[x][0];delta=U//(a*h)-L//(a*h)
                for j in range(4):
                    assert int(delta[jp==j].sum())==o['classes'][j]['counts'][x]
                literal+=1
            seen.add((n,tag))
    for u,v in THETAS33:
        tag=f'{u}/{v}';selected=[row['levels'][tag] for row in forecast['rows'].values()]
        vs=[tuple(map(Fraction,r['norm']['grouped'])) for r in selected]
        inc=sum(a[1]<b[0] for a,b in zip(vs,vs[1:]));dec=sum(b[1]<a[0] for a,b in zip(vs,vs[1:]))
        trends[tag]=dict(increases=inc,decreases=dec,first=selected[0]['norm']['grouped'],last=selected[-1]['norm']['grouped'],
           below_tenth_budget=sum(Fraction(r['norm']['main'][1])+Fraction(r['norm']['grouped'][1])<Fraction(1,10) for r in selected),
           active_cap_crossings=[sum(r['classes'][j]['active_above_cap']>0 for r in selected) for j in range(4)])
    checks=dict(twelve_archive_ledgers=baseline==12,literal_floor_union_controls=literal>0 and len(seen)==6,
                matched_archived_levels=shared>0,all_84_cells=sum(len(v['levels']) for v in forecast['rows'].values())==84,
                all_source_e3_and_class_caps=True,switch_endpoints_native=switches==216,telescopes_exact=telescopes==108)
    gates=dict(any_theta_strictly_decreasing_over_grid=any(t['decreases']==11 for t in trends.values()),
               every_theta_last_below_first=all(Fraction(t['last'][1])<Fraction(t['first'][0]) for t in trends.values()),
               universal_critical_exponent_established=False)
    return dict(trends=trends,archive_rows=baseline,overlapping_cells=shared,literal_moduli=literal,
                switch_endpoints=switches,telescopes=telescopes,checks=checks,gates=gates)


def w2_text33(forecast,post):
    lines=['## WP2. Optimal weights at seven growing levels','',
       'For each shell L=N², U=N²+2N, generate the ordered triples from the middle source chart. Divide the local factorial anchor by a=p₁p₂p₃ and apply the #013 wave carry to U; its remainder below 2N selects the physical quotient m. For each h, #016 in the form ⌊m/h⌋−⌊(m−1)/h⌋ selects precisely the multiples. In the receipt, each class holds its integer rank-count vector Fⱼ(h) in increasing order of the nonzero union coefficients. The optimal coefficients have common denominator A for λ and A² for c, where A is the chart’s den_lambda. The chart also lists canceled union moduli. All levels use the prescribed D=min(y,⌊(N+1)^θ⌋) without an enumeration cap, so every weight uses primes ≤y.',
       '',
       'In the table, S counts supported divisors, H counts distinct unions of support pairs, and H′ counts those with cₕ≠0. Hits counts moduli with positive F after combining the four classes. The four end columns count active union moduli above the respective class caps; dividing by H′ gives the exact requested fractions. JSON also gives fractions with denominator H. All three normalized quantities include the factor log(N+1)/N. Exact rationals are stored before normalization; each normalized field carries a directed interval from the rational log series, independently intersected with the factorial-anchor decomposition log(F)+log((N+1)/F). Rounded values below are for display.','',
       '| N | θ | D | S | H | H′ | Hits | Main, normalized | Signed R, normalized | Grouped B, normalized | abs(R)/B | Above caps (LLL / LLH / LHH / HHH) |',
       '|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|']
    for nn,row in forecast['rows'].items():
        for u,v in THETAS33:
            t=f'{u}/{v}';d=row['levels'][t]
            vals=[float(d['norm'][k][0]) for k in ('main','rem','grouped')]
            cap=' / '.join(str(x['active_above_cap']) for x in d['classes'])
            ratio=format(float(Fraction(d['signed_fraction'])),'.5f') if d['signed_fraction'] is not None else 'undefined'
            lines.append(f"| {int(nn):,} | {t} | {d['D']} | {d['support']} | {d['all_unions']} | {d['active_unions']} | {d['fired']} | {vals[0]:.6f} | {vals[1]:+.6f} | {vals[2]:.6f} | {ratio} | {cap} |")
    lines+=['','| θ | First / last normalized B | Strict increases / decreases (11 transitions) | Cells with normalized M+B < 0.10 |',
             '|---|---:|---:|---:|']
    for t,r in post['trends'].items():
        lines.append(f"| {t} | {float(r['first'][0]):.6f} / {float(r['last'][0]):.6f} | {r['increases']} / {r['decreases']} | {r['below_tenth_budget']}/12 |")
    lines+=['',f"The source replay matched Run 32 on {post['archive_rows']} headroom and species ledgers and {post['overlapping_cells']} common level cells. Direct endpoint division also checked {post['literal_moduli']} modulus cases across six shell/level pairs. Every rung oscillates on this ladder. A change in sampled direction does not determine a critical exponent.",'',
       '### A dyadic obstruction for the actual grouped absolute bound','',
       '**For every fixed 1/4<θ≤3/8, all sufficiently large dyadic blocks contain an N for which B_grouped(N,Dθ) ≥ cθ N with cθ>0.** In particular limsup B_grouped·log(N+1)/N is infinite. The result applies after summing all four classes at each h. The selected high triples contribute negative centering with a positive union coefficient. The proof bounds the absolute majorant; the total signed, weighted discrepancy can receive contributions of either sign from the remaining triples and moduli.',
       '',
       'Only elementary prime estimates are needed. For completeness, let ϑ(x)=Σ_{p≤x}log p and ψ(x)=Σ_{pᵏ≤x}log p. The central-binomial upper bound gives ϑ(2m)−ϑ(m)≤2m log 2, hence ϑ(x)≪x by dyadic subdivision and π(x)≪x/log x by splitting at √x. Conversely 4ᵐ/(2m+1)≤binom(2m,m) divides lcm(1,…,2m): the factorial valuation has each floor-difference at most one, so vₚ≤⌊logₚ(2m)⌋. Thus ψ(x)≫x and ψ(x)−ϑ(x)≪√x·log x from the upper bound on ϑ. These give π(x)≫x/log x. Abel summation now gives positive lower and finite upper bounds on Σ1/p over every fixed exponent interval (Xᵃ,Xᵇ] with 0<a<b. The negative endpoint is O(1/log X). This argument uses neither a prime asymptotic nor a short-interval prime estimate.',
       '',
       'Fix 1/4<β<γ<θ. Throughout X≤N≤2X take two distinct primes ℓ,t in (Xᵝ,Xᵞ] and h=ℓt. Both primes are supported at D, h>D, and each prime exceeds √D for sufficiently large X. The only pairs forming union h are (ℓ,t) and (t,ℓ), so cₕ=2λℓλₜ>0. Here |λℓ|=[ℓ/(ℓ−1)]G(⌊D/ℓ⌋)/G(D), because every divisor counted in G(D/ℓ) is coprime to ℓ. The radical-fiber identity gives G(x)≥log(⌊x⌋+1). For an elementary upper bound write μ²/φ as the Dirichlet convolution of 1/n with b, where b(p)=1/[p(p−1)], b(p²)=−1/[p(p−1)], and higher local coefficients vanish. Since Σ|b|≤∏ₚ(1+2/[p(p−1)])<∞, G(x)≪log(2x). Thus |cₕ| is bounded below by a fixed positive constant uniformly in N and h in this selected region. The support cut is automatic: y≥(N+1)³ᐟ⁸ eventually, because the elementary π estimates ensure a prime between (N+1)³ᐟ⁸ and (N+1)^0.4; the stage is then uncapped.',
       '',
       'Write Δₕ(N)=ΣⱼFⱼ(h)−2N e₃(N)/h. If r is the prime preceding p₁, a triple is admitted exactly when p₃²≤N and (N+1)³≤r⁸. Indeed once p₃≤z, a stage below p₁ exists precisely when r reaches the threshold. Thus its indices in the block are the single interval A=max(X,p₃²), B=min(2X,⌊r⁸ᐟ³⌋−1), or the empty set. All such a are squarefree and a>X⁹ᐟ⁸>2X+1 eventually. Thus a cannot divide any omitted intermediate square n² with n≤2X+1. Summing the floors for the consecutive physical shells telescopes exactly to ⌊(B+1)²/(ah)⌋−⌊A²/(ah)⌋. Its difference from Σ_{A≤N≤B}2N/(ah) has absolute value at most 1+(B−A+1)/(ah). The independent controls tested 216 source-switch addresses and 108 clipped telescopes, including h sharing p₁.',
       '',
       'For a≤V=(2X+1)²/h, the sum of these endpoint errors is O(X²/(h log X)+X/h), uniformly in the chosen h. To count such a, fix its two smaller primes; when there is any third, V/(p₁p₂)≥X³ᐟ⁸. The elementary π upper bound gives O(V/[p₁p₂ log X]) choices. All candidate primes are between X³ᐟ⁸ and √(2X), with bounded reciprocal mass, so summing gives O(V/log X) triples. The terms with 1/(ah) contribute O(X/h) by the same reciprocal-mass bound. Every a>V contributes a nonpositive discrepancy. Among these, select three distinct primes in (Xᵇ,Xᶜ], with max(3/8,(2−2β)/3)<b<c<1/2. They are allowed at every N in the block: elementary π bounds place y(2X) below Xᵇ for large X. They satisfy ah>(2X+1)², hence F=0. Their reciprocal triple mass stays bounded below by a positive constant, since the prime reciprocal sum in this fixed band does and repeated-prime diagonals vanish. Their total negative centering is at least a constant times X²/h in magnitude. Combining the two estimates gives Σ_{X≤N≤2X}Δₕ(N) ≤ −c X²/h.',
       '',
       'Sum now over the selected h. Their reciprocal mass Σ_{ℓ<t}1/(ℓt) stays bounded below. Uniform |cₕ(N)|≥c′ gives Σ_N B_grouped(N) ≥ c′Σₕ |Σ_N Δₕ(N)| ≫θ X², proving the block assertion. At 0<θ≤1/4 the same telescoping gives the complementary signed estimate |Σ_N Δₕ(N)| ≪ X³ᐟ²/(log X)³+X/h = o(X²/h), uniformly for h≤(2X+1)^(2θ). Here there are O((√X/log X)³) possible triples. This last estimate places the absolute value after summing over N; it supplies no uniform per-shell upper bound. The exact critical exponent for a pointwise grouped bound at or below 1/4 remains open.',
       '',
       'Two simpler diagnostics show what the obstruction adds. On the shell itself h≤D², so no union is forced dead in all classes by the stated class caps. At 3/8 some union moduli exceed the HHH cap; for any fixed θ>11/32 primes ℓ,t from a narrower band above exponent 11/32 give an order-N class-separated absolute debit by the same weight lower bound and positive reciprocal HHH mass. This argument alone does not control the sum across classes. Integer rounding by itself yields Σₕ|cₕ|·dist(2N e₃/h,ℤ) ≤ (Σ|λₛ|)²/2 ≤D²/2=o(N/log N) throughout the permitted schedules.','']
    return lines

# HYBRID33

def _w4_constants33():
    def logarithm(a,b):
        lo,hi=r30.log_ratio30(a,b)
        return Fraction(lo,r30.SCALE30),Fraction(hi,r30.SCALE30)
    I=logarithm(2,1);slo=shi=lo=hi=Fraction();unit=1
    for k in range(36):
        if k:I=Fraction(1,k)-I[1],Fraction(1,k)-I[0]
        assert I[0]>0
        slo+=I[0];shi+=I[1]
        lo+=slo/((k+1)*unit);hi+=shi/((k+1)*unit);unit*=4
    c=(lo*Fraction(2,3),hi*Fraction(2,3)+Fraction(8,9*unit))
    assert c[1]<Fraction(567,1000) and c[0]>Fraction(566,1000)
    # For alpha=99/100 the limiting source exponent is beta=103/200.
    flip=tuple(4*x for x in logarithm(103,97))
    # On the deleted corner u+v<1-alpha, with u=1/2-s,v=1/2-t,
    # the original ordered integral is at least 4*4*(1-alpha)/2.
    mix=3*c[1]-Fraction(8,100)+flip[1]
    return dict(all_pair=r26._i26_out(c,23),alpha='99/100',beta='103/200',
                source_high=r26._i26_out(flip,20),pure_source_all=r26._i26_out(tuple(4*x for x in logarithm(7,1)),20),
                split_simple_upper=r26._i26_out((mix,mix),19)[1],expansion_orders=36)


def _w4_copies33(owners,n,phase):
    L=r30.folded30(n)[0];U=L+n+n
    order,F,wave,slot=phase
    assert F==math.factorial(order) and U==wave*F+slot and 0<=slot<F
    uq,ur=np.divmod(F,owners)
    def read(endpoint):
        w,r=divmod(endpoint,F);carry,rem=np.divmod(w*ur+r,owners);out=w*uq+carry
        assert np.all(owners*out+rem==endpoint) and np.all((rem>=0)&(rem<owners))
        return out
    left=read(L);counts=read(U)-left
    ix=np.repeat(np.arange(len(owners),dtype=np.int64),counts)
    start=np.cumsum(counts)-counts
    v=left[ix]+1+np.arange(len(ix),dtype=np.int64)-start[ix]
    assert np.all((owners[ix]*v>L)&(owners[ix]*v<=U))
    return ix,v


def _w4_square33(owners,ix,v,n,y,ps,shrink,selectors):
    """Direct divisor amplitudes on earlier cofactors and the exact per-owner trivial floor bound."""
    level=np.asarray([max(1,min(y,math.isqrt(n//int(a))//shrink)) for a in owners],dtype=np.int64)
    main=error=Fraction();count=Counter();maxD=int(level.max()) if len(level) else 0
    for D in np.unique(level):
        D=int(D);qset=tuple(int(p) for p in ps[:ps.searchsorted(D,'right')])
        A,B,lam,_=r32._sel32(qset,D)
        focus=level==D;sm=focus[ix];vv=v[sm]
        amp=np.full(len(vv),lam[1],dtype=object)
        for d,w in lam.items():
            if d>1:amp+=w*r29.b_pulse_z(vv,d).astype(object)
        sq=amp*amp
        count['total']+=Fraction(int(sq.sum()),A*A)
        for tag,mask in selectors.items():count[tag]+=Fraction(int(sq[mask[sm]].sum()),A*A)
        inv=[Fraction(1,int(x)) for x in owners[focus]]
        while len(inv)>1:
            inv=[inv[i]+inv[i+1] for i in range(0,len(inv)-1,2)]+(inv[-1:] if len(inv)%2 else [])
        main+=2*n*inv[0]*Fraction(B,A)
        error+=int(focus.sum())*Fraction(sum(map(abs,lam.values())),A)*Fraction(sum(map(abs,lam.values())),A)
    actual=count['total'];assert abs(actual-main)<=error
    encoded=str(main) if main.denominator<1<<12000 else dict(numerator_hex=hex(main.numerator),denominator_hex=hex(main.denominator))
    return dict(anchors=len(owners),copies=len(v),maximum_D=maxD,
                main=encoded,trivial_floor_error=str(error),weighted=str(actual),
                selected={tag:str(count[tag]) for tag in selectors})


def w4_pre33(shells,cache):
    ps=cache['ps'];rows={};const=_w4_constants33()
    for n in NS33:
        sh=shells['rows'][str(n)];phys=cache['rows'][n];y=sh['y'];z=sh['z'];L=n*n;U=L+2*n
        middle=ps[ps.searchsorted(y,'right'):ps.searchsorted(z,'right')]
        p1,p2=np.triu_indices(len(middle),1)
        left=middle[p1];right=middle[p2];pair=left*right
        ix,v=_w4_copies33(pair,n,sh['phase'])
        prime_v=np.ones(len(v),dtype=bool)
        for p in ps[:ps.searchsorted(math.isqrt(int(v.max())),'right')]:
            prime_v&=(r29.b_pulse_z(v,p)==0)|(v==p)
        eligible=np.zeros(len(v),dtype=bool);winner=eligible.copy()
        for p in middle:
            good=(left[ix]!=p)&(right[ix]!=p)&(v>int(p)*z)&(r29.b_pulse_z(v,p)!=0)
            loc=np.flatnonzero(good);m=v[loc]//p
            assert np.all(m<=ps[-1])
            eligible[loc]=True;winner[loc[ps[ps.searchsorted(m)]==m]]=True
        assert not np.any(prime_v&eligible) and int(winner.sum())==3*sh['Q']
        cut=r20.split20(n,1,100);bcap=cut+1
        # If the two SMALLEST factors have product b>K, then a>b*sqrt(b).
        flipcap=math.isqrt((U*U-1)//(bcap*bcap*bcap))
        triple=phys['triples'][phys['hit_idx']][phys['prime']]
        wm=phys['m'][phys['prime']]
        big=triple[:,0]*triple[:,1]>cut
        assert np.all(wm[big]<=flipcap)
        Qhigh=int(big.sum());Qlow=sh['Q']-Qhigh
        press=dict(prime_v=prime_v,eligible_middle=eligible,confirmed_prime_pair=winner)
        full=_w4_square33(pair,ix,v,n,y,ps,1,press)
        weighted=Fraction(full['weighted']);pdebit=Fraction(full['selected']['prime_v'])
        assert pdebit==int(prime_v.sum()) and Fraction(full['selected']['confirmed_prime_pair'])==3*sh['Q']
        measure=sh['log']
        ell=measure['order']+1;shrink=ell*ell
        thinned=_w4_square33(pair,ix,v,n,y,ps,shrink,{})
        ix0,v0=_w4_copies33(pair[pair<=cut],n,sh['phase'])
        low=_w4_square33(pair[pair<=cut],ix0,v0,n,y,ps,1,
                         dict(prime_v=prime_v[pair[ix]<=cut],eligible_middle=eligible[pair[ix]<=cut]))
        thinlow=_w4_square33(pair[pair<=cut],ix0,v0,n,y,ps,shrink,{})
        assert np.array_equal(v[pair[ix]<=cut],v0)
        max_m=sh['classes'][0]['cap']
        allsrc=ps[ps.searchsorted(z,'right'):ps.searchsorted(max_m,'right')]
        midx,aa=_w4_copies33(allsrc,n,sh['phase'])
        # Full source flip and the part of it required by the ordered-pair split.
        source=_w4_square33(allsrc,midx,aa,n,y,ps,1,{})
        sources=allsrc[allsrc<=flipcap]
        ihi,ahi=_w4_copies33(sources,n,sh['phase'])
        high=_w4_square33(sources,ihi,ahi,n,y,ps,1,{})
        thinhigh=_w4_square33(sources,ihi,ahi,n,y,ps,shrink,{})
        assert Qhigh<=Fraction(high['weighted']) and Qlow<=Fraction(low['weighted'])
        # The large-alpha calibration can have an empty true upper branch.
        # The second preset threshold exercises source transfer on actual prime witnesses.
        cut2=r20.split20(n,1,8);cap2=math.isqrt((U*U-1)//math.prod([cut2+1]*3))
        big2=triple[:,0]*triple[:,1]>cut2
        assert np.all(wm[big2]<=cap2)
        ss=allsrc[allsrc<=cap2];ih,ah=_w4_copies33(ss,n,sh['phase'])
        pp=pair[pair<=cut2];il,al=_w4_copies33(pp,n,sh['phase'])
        upper2=_w4_square33(ss,ih,ah,n,y,ps,1,{})
        lower2=_w4_square33(pp,il,al,n,y,ps,1,{})
        assert int(big2.sum())<=Fraction(upper2['weighted']) and sh['Q']-int(big2.sum())<=Fraction(lower2['weighted'])
        vals=dict(pure_source=Fraction(source['weighted']),split=Fraction(low['weighted'])+Fraction(high['weighted']),
                  split_prime_debit=Fraction(low['weighted'])-Fraction(low['selected']['prime_v'])+Fraction(high['weighted']),
                  split_middle=Fraction(low['selected']['eligible_middle'])+Fraction(high['weighted']),
                  all_pair=weighted/3,all_pair_prime_debit=(weighted-pdebit)/3,
                  all_pair_middle=Fraction(full['selected']['eligible_middle'])/3,
                  thinned_physical=Fraction(thinned['weighted'])/3,thinned_split=Fraction(thinlow['weighted'])+Fraction(thinhigh['weighted']),
                  thinned_trivial=(Fraction(thinned['main'])+Fraction(thinned['trivial_floor_error']))/3)
        assert all(sh['Q']<=b for b in vals.values())
        rows[str(n)]=dict(N=n,Q=sh['Q'],B3=sh['B3'],headroom=sh['headroom'],cut=cut,source_cap=flipcap,
                          Qlow=Qlow,Qhigh=Qhigh,full=full,thinned=thinned,split_low=low,split_high=high,
                          source_all=source,threefold_prime_incidence=int(winner.sum()),factorial_rung=measure['order'],ell=ell,
                          thin_split_low=thinlow,thin_split_high=thinhigh,
                          control_seven_eighths=dict(cut=cut2,source_cap=cap2,Qhigh=int(big2.sum()),Qlow=sh['Q']-int(big2.sum()),
                                                    low_weighted=lower2['weighted'],high_weighted=upper2['weighted']),
                          bounds={k:str(b) for k,b in vals.items()},
                          normalized={k:_w2_norm33(v,n,measure) for k,v in vals.items()})
    return dict(rows=rows,constants=const,
                checks=dict(all_sources_within_cap=True,exact_threefold_identity=True,prime_v_debit_exact=True,
                            true_Q_below_every_measured_bound=True,all_per_owner_trivial_errors=True),
                gates=dict(all_pair_asymptotic_below_0_689=True,ordered_split_asymptotic_below_2=True,
                           all_pair_majorant_asymptotic_below_0_10=False,
                           uniform_prime_debit_sufficient_for_0_10=False,
                           measured_middle_clip_below_0_10=all(Fraction(x['normalized']['all_pair_middle'][1])<Fraction(1,10) for x in rows.values()),
                           all_pair_physical_strictly_below_measured_headroom=all(Fraction(x['bounds']['all_pair'])<x['headroom'] for x in rows.values())))


def w4_text33(res):
    cs=res['constants'];lo,hi=cs['all_pair']
    lines=['## WP4. Three pair choices per prime quadruple','',
       f"**Unconditional bound.** For the cardinality Q of prime quadruples in this shell, limsup Q(N)·log(N+1)/N ≤ C, with {lo} ≤ C ≤ {hi}. This gives Q(N)≤(C+o(1)) N/log(N+1). It improves the earlier coefficient 16/3 and clears 0.689. The measured headroom T−D_true is a separate integer on each shell.",'',
       'Each x=p₁p₂p₃m has exactly three distinct middle primes y<p₁<p₂<p₃≤z and one prime m>z. Each of its three unordered middle pairs b=pᵢpⱼ has complement v=x/b which is y-rough. Unique factorization gives exactly three physical (b,v) witnesses. At level D_b≤y, the optimal divisor square S(v)=(Σ_{d∣v}λ_d)² equals one on those witnesses. Consequently 3Q≤Σ_bΣ_{L/b<v≤U/b}S(v) for every N, including an empty carrier. This division by three applies to Q. A composite fourth factor of B₃ can carry additional middle primes and change its multiplicity.','',
       'Choose the factorial rung k!≤N+1<(k+1)! and put ℓ=k+1, D_b=max(1,⌊√(N/b)/ℓ²⌋), with a cap at y if necessary. The sum for each b equals 2N/(bG(D_b)) plus a floor discrepancy of absolute value ≤(Σ|λ_d|)²≤D_b². The harmonic radical grouping gives G(D)≥log(D+1). All chart primes are ≤y because b>N³ᐟ⁴ gives √(N/b)<N¹ᐟ⁸. Summing D_b² gives ≤#pairs+Nℓ⁻⁴Σ_b1/b. Elementary Chebyshev bounds #pairs=O(N/log²N) and the factorial estimate gives Σ_b1/b=O(1). Here log N≤ℓ log ℓ, ℓ→∞ and log ℓ=O(log log N), using k!≥2ᵏ⁻¹. Thus log N/ℓ⁴→0, (log ℓ)²/log N→0, and the accumulated floor errors are o(N/log N). The unthinned choice √(N/b) would only give O(N) by this error estimate.','',
       'On the fixed interior s+t≤1−δ, put s=log p/log N and t=log q/log N. Uniformly there, 1/log(D_b+1)≤(2+o(1))/((1−s−t)log N). Enlarge the middle-prime interval to (N³ᐟ⁸,√N]. The factorial estimate in WP1 gives Σ_{Nᵘ<p≤Nᵛ}1/p=log(v/u)+O(1/log N) for fixed 0<u<v from its summation identity and bounded error. A finite rectangular approximation and then refinement therefore replace each reciprocal prime measure by ds/s; boundaries and the diagonal have limiting mass zero. For the ordered pairs s<t the interior limsup is at most (4/3)∫ds dt/[st(1−s−t)].','',
       'The corner s+t→1 needs a separate estimate before δ tends to zero. Partition the primes by k=⌊log(√N/p)⌋, l=⌊log(√N/q)⌋. In a nonempty middle-prime bin the elementary prime-count upper bound gives Σ1/p=O(1/log N), uniformly. For k+l≤16 log ℓ use G≥1 in the main term 2N/(bG), and charge its floor discrepancy to the global error already proved. The normalized contribution is O((log ℓ)²/log N)+o(1). For k+l>16 log ℓ one has log(D_b+1)≥(k+l)/2−2 log ℓ≥(k+l)/4. Summing the resulting bound over at most k+l+1 bin pairs per diagonal up to δ log N+2 gives O(δ N/log N) before normalization. Taking N→∞ and then δ↓0 justifies the improper integral and the stated coefficient.','',
       'For a directed evaluation write x=4−8s and 4−8t=xw on the ordered triangle. The factors x and the Jacobian cancel at its narrow end. With Iⱼ=∫₀¹ wʲ/(1+w)dw, I₀=log 2 and Iⱼ=1/j−Iⱼ₋₁, the constant equals (2/3)Σ_{k≥0}4⁻ᵏ(I₀+⋯+I_k)/(k+1). After 36 terms the positive tail is at most (8/9)4⁻³⁶. The log of two is enclosed by the earlier rational log series.','',
       f"For the requested ordered split take α=99/100 and K=⌊Nᵅ⌋. If its two smallest primes have b>K, then p₃>√b, hence a>b√b and m²(K+1)³<U², where U=N²+2N. This gives an exact finite source cutoff and exponent β=2−3α/2=103/200 asymptotically. On the low branch count all pair anchors b≤K, which covers each low witness at least once. On the high branch count prime anchors z<m≤flipcap and sift the earlier cofactor a in (L/m,U/m]. The same log thinning has total floor cost ≤O(Nᵝ+Nℓ⁻⁴ Σ1/m)=o(N/log N). Its high-branch coefficient is 4∫_{1/2}^β dt/[t(1−t)]=4 log(103/97), bounded above by {cs['source_high'][1]}. In the ordered low-pair integral omit the corner u+v<1−α, u=1/2−s, v=1/2−t. Its contribution is at least 16∫du dv/(u+v)=8(1−α). Thus the split coefficient is at most 3C−8(1−α)+4 log(103/97) < {cs['split_simple_upper']}. The pure source estimate used here on the full m-range up to N⁷ᐟ⁸ gives 4 log 7. The reduction below two uses the ordered split.",'',
       'The physical experiment computes adaptive divisor squares independently on both branches, including the thinned choices. To read both cutoffs, write N² and N²+2N as wave·F+slot at the shared square-shell factorial anchor F; splitting F by each divisor and carrying the slot reconstructs both quotients and remainders. The #016 difference gives the exact cofactor list. For a pair anchor, every prime v is greater than D_b and has weight one. Its exact local count is a removable debit. A second clip retains a cofactor v only when it has an eligible middle divisor p₃ distinct from both anchored primes and v/p₃>z. Both clips keep every true witness, verified by a separate prime-source lookup. The table gives the measured upper bounds and the thinned triangle estimate. Each rational entry, its normalized value, and the branch ownership counts appear in the receipt.','',
       '| N | Q | B₃ | T−D_true | Q high | All-source | Ordered split | Split after prime debit / middle clip | All pairs / 3 | After prime debit / middle clip | Thinned main + error |',
       '|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in res['rows'].values():
        def show(key):return format(float(Fraction(r['bounds'][key])),'.2f')
        lines.append('| '+' | '.join([str(r[k]) for k in ('N','Q','B3','headroom','Qhigh')]+
            [show('pure_source'),show('split'),show('split_prime_debit')+' / '+show('split_middle'),show('all_pair'),
             show('all_pair_prime_debit')+' / '+show('all_pair_middle'),show('thinned_trivial')])+' |')
    park=max((Fraction(r['normalized']['all_pair_middle'][1]),n) for n,r in res['rows'].items())
    nmain=sum(r['Qhigh'] for r in res['rows'].values());nctrl=sum(r['control_seven_eighths']['Qhigh'] for r in res['rows'].values())
    lines+=['',f"The 0.99 cut sent {nmain} true witnesses to the source-only arm on this ladder. The separate 7/8 control sent {nctrl}, each below its predicted source cap and measured source bound. The largest normalized middle-divisor-clipped pair upper was {float(park[0]):.7f} at N={park[1]}.",'',
       'To use the prime-debit or middle-divisor clip to reach 0.10, one sufficient bound would give a normalized credit exceeding C−0.10≈0.46644169 after the threefold division. These local credit counts provide no lower bound of that size for every N. The coefficient C bounds Q; an all-index shell-survival consequence also needs a lower bound for T−D_true or a pointwise joint comparison.']
    return lines

# DISPERSION33

RANKS33=('dead_class','zero_rank','low_positive','high_positive')


def _disp_index33(work, primes, row):
    """A common denominator gives exact prefix masses for arbitrary physical clips."""
    alphabet=primes[(primes>row['y'])&(primes<=row['z'])].tolist()
    product=math.prod(alphabet)
    data=[]
    for j,source in enumerate(row['classes']):
        selected=work['classes']==j
        values=np.sort(work['a'][selected])
        prefix=[0]
        for a in values:
            prefix.append(prefix[-1]+product//int(a))
        assert Fraction(prefix[-1],product)==Fraction(source['e3'])
        hit_j=selected[work['hit_idx']]
        addr=work['m'][hit_j]
        divisors=work['a'][work['hit_idx'][hit_j]]
        weights=np.asarray([product//int(a) for a in divisors],dtype=object)
        data.append((values,prefix,addr,weights))
    return product,data


def _disp_mod33(h, n, row, data, product):
    width=2*n
    upper=r30.folded30(n)[0]+width
    totals=[0]*len(RANKS33)
    hits=0
    hit_mass=0
    class_vectors=[]
    for source,(values,prefix,addr,weights) in zip(row['classes'],data,strict=True):
        cap=source['cap'];mass=prefix[-1]
        if h>cap:
            vector=[-width*mass,0,0,0]
            count=0
        else:
            cut=math.isqrt(cap//h)
            boundary=int(values.searchsorted(upper//(h*(cut+1)),'right'))
            last=int(values.searchsorted(upper//h,'right'))
            class_mass=[0,mass-prefix[last],prefix[last]-prefix[boundary],prefix[boundary]]
            mask=r29.b_pulse_z(addr,h).astype(bool)
            struck=addr[mask]
            count=int(mask.sum())
            lo=int((struck<=h*cut).sum())
            class_hits=(0,0,lo,count-lo)
            vector=[v*product*h-width*w for v,w in zip(class_hits,class_mass,strict=True)]
            hit_mass+=int(weights[mask].sum())
        assert sum(vector)==count*product*h-width*mass
        hits+=count
        totals=[a+b for a,b in zip(totals,vector,strict=True)]
        class_vectors.append(vector)
    positive=hits*product*h-width*hit_mass
    negative=width*(sum(z[1][-1] for z in data)-hit_mass)
    assert min(positive,negative)>=0 and positive-negative==sum(totals)
    return totals,positive,negative,hits,class_vectors


def _disp_cell33(n,row,work,tag,data,product,saved):
    cell=row['levels'][tag];chart=work['charts'][tag];A,B,lam,coeff=chart
    primes=[d for d in lam if d>1 and all(r29.b_pulse_z(d,p)==0 for p in lam if 1<p<d)]
    wheel=math.prod(primes)
    common=A*A*wheel
    abs_src=sum(map(abs,lam.values()))
    l1=moment=second=pos=neg=0
    unreachable_shift=reachable_absolute=0
    alloc=[0]*4
    envelope=[0]*4
    by_jk=[[0]*4 for j in range(4)]
    by_phase=Counter()
    before=0
    pivot=0
    lower=r30.folded30(n)[0]
    upper=lower+2*n
    for idx,h in enumerate(sorted(coeff)):
        if h not in saved:
            saved[h]=_disp_mod33(h,n,row,data,product)
        vector,debit,credit,hits,class_vectors=saved[h]
        assert hits==int(work['counts'][tag][:,idx].sum())
        term=sum(vector);sign=(term>0)-(term<0)
        c=coeff[h];cw=(wheel//h)*abs(c)
        lost_mass=sum(prefix[-1]-prefix[int(values.searchsorted(upper//h,'right'))]
                      for values,prefix,_,_ in data)
        shift=2*n*lost_mass
        unreachable_shift+=(wheel//h)*c*shift
        reachable_absolute+=cw*abs(term+shift)
        for k,v in enumerate(vector):
            alloc[k]+=cw*sign*v
            envelope[k]+=cw*abs(v)
            for j in range(4):
                by_jk[j][k]+=cw*sign*class_vectors[j][k]
        l1+=cw
        moment+=cw*term
        second+=cw*term*term
        signed=c*(wheel//h)*term
        pos+=max(signed,0);neg+=max(-signed,0)
        before+=cw*(debit+credit)
        mu=sum(r29.b_pulse_z(h,p) for p in primes)%2
        carry=int((lower%h)+(2*n%h)>=h)
        by_phase[(int(mu),int(c>0),carry)]+=signed
        pivot=max(pivot,abs(signed))
    unit=common*product
    group=Fraction(sum(alloc),unit)
    signed=Fraction(pos-neg,unit)
    assert group==Fraction(cell['group_bound']) and signed==Fraction(cell['rem'])
    assert pos+neg==sum(alloc) and sum(by_phase.values())==pos-neg
    assert sum(map(sum,by_jk))==sum(alloc)
    mass=Fraction(l1,common);density=Fraction(B,A)
    mean=Fraction(moment,l1*product)
    var=Fraction(second,common*product*product)-mass*mean*mean
    rad=(mass-density*density/mass)*var
    center=density*mean
    assert rad>=0 and (signed-center)*(signed-center)<=rad
    radius=r31.cu31_sqrt((rad,rad),64)[1]
    upper_r=center+radius
    upper_abs=abs(center)+radius
    peak=Fraction(pivot,unit)
    fractions=lambda nums:[str(Fraction(v,unit)) for v in nums]
    limit=_w2_norm33(Fraction(cell['main'])+upper_abs,n,row['log'])
    bfin=Fraction(before,unit)
    assert peak<=group<=bfin<=Fraction(cell['triangle'])
    shift=Fraction(unreachable_shift,unit)
    physical_main=Fraction(cell['main'])-shift
    physical_rem=signed+shift
    physical_abs=Fraction(reachable_absolute,unit)
    assert physical_main+physical_rem==Fraction(cell['upper']) and abs(physical_rem)<=physical_abs
    return dict(signed_allocated=fractions(alloc),rank_absolute=fractions(envelope),
        class_rank=[[str(Fraction(v,unit)) for v in rr] for rr in by_jk],
        positive_h=str(Fraction(pos,unit)),negative_h=str(Fraction(neg,unit)),
        raw_floor_abs=str(bfin),phase_credit_within_h=str(bfin-group),
        cancel_across_h=str(group-abs(signed)),largest_h_term=str(peak),
        signed_by_phase={','.join(map(str,k)):str(Fraction(v,unit)) for k,v in sorted(by_phase.items())},
        coefficient_l1=str(mass),mean=str(mean),center=str(center),radicand=str(rad),
        one_sided_up=str(upper_r),abs_up=str(upper_abs),abs_up_with_main_norm=limit,
        passes_tenth=Fraction(limit[1])<Fraction(1,10),abs_up_fits_headroom=Fraction(cell['main'])+upper_abs<row['headroom'],
        triangle_owner_mass=str(Fraction(abs_src*abs_src,A*A)),
        reachable=dict(main=str(physical_main),rem=str(physical_rem),grouped=str(physical_abs),
                       shift_to_remainder=str(shift),
                       norm_bound=_w2_norm33(physical_main+physical_abs,n,row['log'])))


def w3_pre33(shells, cache):
    rows={}
    for sn,row in shells.items():
        n=int(sn);w=cache['rows'][n]
        product,data=_disp_index33(w,cache['ps'],row)
        saved={}
        rows[sn]={tag:_disp_cell33(n,row,w,tag,data,product,saved) for tag in row['levels']}
    # Two clips with identical length, factorial order, union weights and triple alphabet.
    # The quoted target is an algebraic identity on arbitrary clips, tested independently of shells.
    a=5*7*11
    A,B,lam,ch=r32._sel32((2,3),3)
    main=Fraction(B,a*A)
    shifts=[]
    for u in (a*13,a*13+1):
        upper=sum((Fraction(c,A*A)*(u//(a*h)-(u-1)//(a*h)) for h,c in ch.items()),Fraction())
        shifts.append(dict(U=u,R=str(upper-main),anchor=math.factorial(6),slot=u-math.factorial(6)))
        assert shifts[-1]['anchor']<=u<math.factorial(7)
    assert Fraction(shifts[0]['R'])>0>Fraction(shifts[1]['R'])
    return dict(rows=rows,rank_order=RANKS33,shift_control=shifts)


def ruler33(shells,cache):
    """Relate the integral factorial address to both displayed log units."""
    out={}
    for sn,row in shells.items():
        n=int(sn)
        square,cube,fold=r30.folded30(n)
        assert cube-fold-fold==n
        order=1;mark=1
        while mark*(order+1)<=square:
            order+=1;mark*=order
        logbridge=r30.factorial_log30(n,square,order,mark)
        a0,a1=row['log']['ln_ticks'];b0,b1=logbridge[str(n+1)]['intersection']
        assert max(a0,b0)<=min(a1,b1)
        t,F,w,r=row['phase']
        U=square+2*n
        assert math.factorial(t)==F<=U<F*(t+1) and w*F+r==U
        work=cache['rows'][n]
        physical=[]
        for i in sorted({0,len(work['a'])//2,len(work['a'])-1}):
            tri=work['triples'][i].tolist()
            a=int(work['a'][i])
            q0,r0=divmod(F,a)
            k,rem=divmod(w*r0+r,a)
            u=w*q0+k
            assert u*a+rem==U and u==U//a and all(r29.b_pulse_z(a,p) for p in tri)
            physical.append(dict(factors=tri,product=a,grid=[w,r,u,rem],struck=rem<2*n))
        out[sn]=dict(n_root=cube-fold-fold,square=square,fold=fold,upper_sum=cube,
                     shell_anchor=[order,mark],sample_rows=physical,
                     norm_log_bridge=logbridge,ticks_per_unit=r30.SCALE30)
    return out


def earlier_factors33(m,alphabet):
    """Factor the earlier cofactor with first proper #016 pulses and exact depth."""
    residual=m
    factors={}
    for p in alphabet:
        if r30.folded30(p)[0]>residual:
            break
        while r29.b_pulse_z(residual,p):
            factors[p]=factors.get(p,0)+1
            residual//=p
    if residual>1:
        factors[residual]=1
    return factors


def registers33(factors):
    k=j=ell=shared=depth=0
    R=S=C=1
    for p,e in factors.items():
        cubic=min(e%2,e//2)
        singleton=e%2-cubic
        sq=e//2-cubic
        k+=singleton;j+=int(sq>0);ell+=cubic
        shared+=int(sq>0)*cubic;depth+=sq
        if singleton:R*=p
        for _ in range(sq):S*=p
        if cubic:C*=p
    clean=j-shared
    if k+j+ell==0:name='UNIT'
    elif j+ell==0:name='P_A' if k==1 else 'P_B'
    elif k+ell==0:name=('SQ_A' if depth==1 else 'SQ_B') if j==1 else 'SQ_SQ'
    elif k+clean==0:
        name=('C_A' if shared==0 else 'SQ_A_C_A' if depth==1 else 'SQ_B_C_A') if ell==1 else 'C_C'
    elif ell==0:name='P_SQ'
    elif clean==0:name='P_C'
    elif k==0:name='SQ_C'
    else:name='P_SQ_C'
    assert len(factors)==k+j+ell-shared and sum(factors.values())==k+2*depth+3*ell
    rebuilt=R*r30.folded30(S)[0]*r30.folded30(C)[1]
    return name,(k,j,ell,shared,depth),rebuilt


def species_ledger33(shells,cache):
    out={}
    for sn,row in shells.items():
        work=cache['rows'][int(sn)];sources=cache['ps']
        alphabet=sources[:sources.searchsorted(math.isqrt(int(work['m'].max())),'right')].tolist()
        records=[];labels=Counter();fibers=Counter();sizes={}
        quotients={v:earlier_factors33(v,alphabet) for v in set(work['m'].tolist())}
        for t,i in enumerate(work['hit_idx'].tolist()):
            m=int(work['m'][t]);mf=quotients[m];mname,mregs,mbuilt=registers33(mf)
            combined=Counter(mf);tri=work['triples'][i].tolist();combined.update(tri)
            xname,xregs,x=registers33(combined);a=int(work['a'][i])
            assert mbuilt==m and x==a*m
            win=mname=='P_A';clear=all(p>row['y'] for p in mf)
            assert win==bool(work['prime'][t]) and clear==bool(work['rough'][t])
            state='Q' if win else 'B3_minus_Q' if clear else 'head_struck'
            j=int(work['classes'][i])
            labels[(j,state,mname,xname,len(combined),sum(combined.values()))]+=1
            records.append([i,j,m,sorted(mf.items()),mregs,xregs])
            if clear:
                fibers[x]+=1;sizes[x]=(math.comb(sum(row['y']<p<=row['z'] for p in combined),3),state)
                if win:
                    assert len(combined)==4 and sum(combined.values())==4 and xname=='P_B'
                else:
                    assert sum(combined.values())==5 and j<2
        assert all(v==sizes[x][0] for x,v in fibers.items())
        assert sum(v for x,v in fibers.items() if sizes[x][1]=='Q')==row['Q']
        out[sn]=dict(physical_copies=len(records),labels=[[*k,v] for k,v in sorted(labels.items())],
                     addresses_by_fiber=sorted(Counter(fibers.values()).items()),
                     factor_assignment_sha256=r21.sha21(r21.json21(records)),
                     sample_factor_assignments=[records[i] for i in sorted({0,len(records)//2,len(records)-1})])
    return out


def w3_text33(d, shells):
    lines=['## 3. Which physical phases cancel','',
           'For each class and modulus h, assign every prospective product a the rank k=⌊U/(ah)⌋. A physical hit then has m=hk. The dead class h>capⱼ receives its entire negative main term. Otherwise split into rank zero, ranks 1 through ⌊√⌊capⱼ/h⌋⌋, and larger ranks. The two dividing product addresses are U/h and U/[h(1+⌊√⌊capⱼ/h⌋⌋)]. Sorting the physical products gives the exact harmonic baseline of each bin by prefix subtraction. This convention allocates even the main term at ranks with no physical incidence.',
           '',
           'For bin b record D_b=Σₕ |cₕ| sgn(Δₕ) Δ_{b,h} and A_b=Σₕ |cₕΔ_{b,h}|. Then ΣD_b=B_grouped. The signed shares allow a negative allocation when a bin cancels another at the same h. The receipt includes both conventions, all 16 class/rank allocations, and the positive and negative totals across h. Each (a,h) has H/(ah)<1 on the tested carriers. Its floor error is 1−H/(ah) on a hit and −H/(ah) on a miss. This gives the absolute sum before the within-h cancellation directly from the harmonic mass of the struck products. The phase table groups cₕΔₕ by parity of its prime support, sign of cₕ, and the carry when the lower h-slot advances by H. The carry is an h-level projection. Every actual (a,h) floor still uses its own modulus ah.',
           '',
           'For signed dispersion write wₕ=|cₕ|/h, d=Σcₕ/h=1/G, V=Σwₕ and xₕ=hF(h)−H e₃. Let x̄=Σwₕxₕ/V and Z=Σwₕ(xₕ−x̄)². Subtract the weighted means from both the sign sequence and x. Cauchy–Schwarz gives (R−d x̄)²≤(V−d²/V)Z, at every N and for any finite chart. The producer computes the center and radicand as exact rationals and rounds the square root upward to a multiple of 2⁻⁶⁴. The inequality proves a bound from a measured second moment. Bounding that moment for all shell indices is a separate estimate.',
           '',
           '| N | θ | Dead / zero / low / high, % of grouped B | Absolute floor sum before grouping | Grouped B | Signed R | Cauchy absolute bound |',
           '|---:|---:|---|---:|---:|---:|---:|']
    for n in ('4000','48925','1000000'):
        for tag in ('1/10','1/4','5/16','3/8'):
            v=d['rows'][n][tag];s=shells[n]['levels'][tag];bg=Fraction(s['group_bound'])
            shares=' / '.join(f"{float(100*Fraction(k)/bg):.2f}" if bg else '—' for k in v['signed_allocated'])
            lines.append(f"| {int(n):,} | {tag} | {shares} | {float(Fraction(v['raw_floor_abs'])):.3f} | {float(bg):.3f} | {float(Fraction(s['rem'])):+.3f} | {float(Fraction(v['abs_up'])):.3f} |")
    total=[v for rr in d['rows'].values() for v in rr.values()]
    q=d['shift_control']
    lines+=['',f"The Cauchy bound plus the actual main term clears 0.10 N/ln(N+1) in {sum(v['passes_tenth'] for v in total)}/84 cells, and fits the observed shell headroom in {sum(v['abs_up_fits_headroom'] for v in total)}/84. The receipt gives every radicand and each signed allocation.",
        '',f"Square completion is an algebraic identity: ΣₕcₕF(h)=Σ_{{a,m hit}}(Σ_{{s∣m}}λₛ)². It fixes Σcₕ/h and the weighted row count. The size and sign of their difference also depend on the clipped physical addresses. For a=5·7·11 and level 3 on the head {{2,3}}, two one-address clips in the same 6! chart ending at {q[0]['U']} and {q[1]['U']} give R={q[0]['R']} and {q[1]['R']}. This refutes identical phase cancellation for all translated clips. The fixed sequence of square shells has additional structure, including the dyadic effect in §2."]
    z=d['rows']['1000000']['3/8']['reachable']
    lines+=['','### Centering at the first reachable quotient','',
        'The conventional main term He₃/h assigns positive mass even to a product with ah>U, whose first copy is beyond the physical shell. The FTDM grid identifies these products before constructing the forecast. Define eₕ(N)=Σ_{a∈A, ah≤U}1/a, M*=HΣcₕeₕ/h, Δ*ₕ=F(h)−Heₕ/h and R*=ΣcₕΔ*ₕ. Then M*+R*=M+R exactly. Only products with possible positive quotient k enter the new baseline. M* is a signed sum, so its magnitude and the error require their own estimates.',
        '', 'There is an all-index gain for the dyadically signed discrepancy of this clipped baseline. Uniformly for 1≤h≤(2X+1)³ᐟ⁴, one has |Σ_{X≤N≤2X} Δ*ₕ(N)| ≪ X²/(h ln X)+X/h. Indeed the extra constraint ah≤(N+1)²−1 cuts the admissible N interval for each a by a suffix. All remaining a are at most (2X+1)²/h. The exact square-boundary telescope in §2 now applies to every contributing product. Counting possible triples by fixing p₁,p₂ gives ≪X²/(h ln X) endpoint errors, and their reciprocal mass contributes ≪X/h. Thus the fixed-h dyadic discrepancy is o(X²/h) throughout the requested level range, including above θ=1/4. This repairs the systematic dead-product bias. Pointwise variation within the block and the new signed main term are still needed for an all-shell bound.',
        '',f"On N=1,000,000 at θ=3/8, the reachable main is {_n33(z['main'],3)}, its signed error is {_n33(z['rem'],3)}, and its grouped absolute error is {_n33(z['grouped'],3)}. The two exact sums agree with the original weighted physical count on all 84 cells. The reachable main plus its grouped bound clears the tenth on {sum(Fraction(v['reachable']['norm_bound'][1])<Fraction(1,10) for v in total)}/84 cells."]
    return lines

def _w5_integral33(a,b,shift,degree,log_interval):
    # H_i=integral (s-shift)^i ds/s. Binomial convolution is the moment
    # tape for the sum of two, then three independent coordinates.
    d=2-3*shift;w=b-a;u=b-shift;v=a-shift
    moments=[log_interval];pu=pv=Fraction(1)
    for k in range(1,degree+1):
        pu*=u;pv*=v
        seed=(pu-pv)/k
        prev=moments[-1]
        moments.append((seed-shift*prev[1],seed-shift*prev[0]))
    assert all(0<lo<=hi for lo,hi in moments)
    ratio=3*u/d;tail_ratio=Fraction(1)
    ends=[]
    for side in (0,1):
        h=[iv[side] for iv in moments]
        pair=[sum((math.comb(n,j)*h[j]*h[n-j] for j in range(n+1)),Fraction()) for n in range(degree+1)]
        value=Fraction();den=d
        for n in range(degree+1):
            triple=sum((math.comb(n,j)*pair[j]*h[n-j] for j in range(n+1)),Fraction())
            value+=triple/(3*den);den*=d
        ends.append(value)
    for _ in range(degree+1):tail_ratio*=ratio
    tail=log_interval[1]*log_interval[1]*log_interval[1]*tail_ratio/(3*d*(1-ratio))
    assert w==Fraction(1,8) and 0<ratio<1
    return (ends[0],ends[1]+tail),dict(degree=degree,shift=str(shift),ratio=str(ratio),
        integrated_tail_upper=r32.bounds32(tail,tail,39)[1],
        enclosure=r32.bounds32(ends[0],ends[1]+tail,35))


def w5_pre33():
    a,b=Fraction(3,8),Fraction(1,2);w=b-a
    lg=r32.log_series32(4,3,65)
    basic,first=_w5_integral33(a,b,Fraction(),176,lg)
    translated,second=_w5_integral33(a,b,a,76,lg)
    left,right=max(basic[0],translated[0]),min(basic[1],translated[1])
    assert Fraction(1148,100000)<left<=right<Fraction(1150,100000)
    pair_cost=4/(a*a*(1-2*a));pair_load=6/(w*w)
    source_cost=Fraction(16);source_load=1/w
    barrier=min(pair_cost/pair_load,source_cost/source_load)
    debit=(1-2*a)/(2*(2-2*a))
    paid=min((1-debit)*pair_cost/pair_load,source_cost/source_load)
    assert (pair_cost,pair_load,source_load,barrier,debit,paid)==(
        Fraction(1024,9),384,8,Fraction(8,27),Fraction(1,10),Fraction(4,15))
    return dict(C_Q=r32.bounds32(left,right,28),harmonic_exception_fraction_upper=r32.bounds32(10*right,10*right,24)[1],
        unshifted=first,shifted=second,
        certificate=dict(middle_exponents=[str(a),str(b)],minimum_pair_cost_density=str(pair_cost),
            maximum_all_three_pair_demand_density=str(pair_load),minimum_source_cost_density=str(source_cost),
            maximum_source_demand_density=str(source_load),budget_barrier=str(barrier),
            largest_subtractable_prime_fraction=str(debit),prime_subtracted_budget_barrier=str(paid)),
        checks={'two_shifted_geometric_integral_enclosures':True,'exact_cover_densities_and_prime_debit':True},
        gates={'logarithmic_mean_actual_Q_below_tenth':right<Fraction(1,10),
               'positive_cover_with_full_prime_subtraction_can_certify_tenth':paid<=Fraction(1,10)})


def w5_text33(data):
    c=data['C_Q']
    return ['### What an ideal pair/source cover can certify','',
        'WP1 also determines the logarithmic average of the actual prime quadruples. Put X≤N≤X² and weight each shell count by 1/N². On each hit n replace 1/N² by 1/n: the change is O(1/N³) per hit and Q(N)≤2N, so the total difference is o(1). Each such n has a single shell and a unique ordered decomposition p₁<p₂<p₃<m, with the first three middle primes and the fourth above z. Conversely a squarefree quadruple satisfying these shell inequalities gives one hit. Endpoints that are perfect squares are automatically excluded.','',
        'Use αᵢ=ln pᵢ/ln X and t=(Σαᵢ)/2. The polynomial-sized shell range gives 1≤t≤2 in the limit. The limiting region has 3t/8<α₁<α₂<α₃<t/2 and α₄>t/2. All exponents stay in a fixed compact subset of (0,∞). The estimate y≤256(N+1)³ᐟ⁸, the square cutoff, and the shell width change the limiting hyperplanes by O(1/ln X). By WP1 the reciprocal-prime product measure tends to ∏dαᵢ/αᵢ on every fixed box. Inner and outer box approximations handle the boundary hyperplanes, including all repeated-prime diagonals. This proof does not require primes in short physical intervals.','',
        'Write αᵢ=t sᵢ for i≤3 and α₄=t(2−s₁−s₂−s₃). The absolute Jacobian is 2t³. After integrating dt/t and symmetrizing the three ordered middle exponents, the limit of (Σ Q(N)/N²)/ln 2 is C_Q=(1/3)∫_{[3/8,1/2]³} ds₁ds₂ds₃/[s₁s₂s₃(2−s₁−s₂−s₃)]. The two rational series enclose C_Q in ['+c[0]+', '+c[1]+']. For the first, expand 1/(2−Σsᵢ) geometrically, convolving H₀=ln(4/3) and Hⱼ=[(1/2)ʲ−(3/8)ʲ]/j twice with binomial coefficients. The maximum geometric ratio is 3/4. Recentring each coordinate at 3/8 gives ratio 3/7 and Hⱼ=(1/8)ʲ/j−(3/8)Hⱼ₋₁. The two tail bounds and their independent enclosures are in the receipt.','',
        'Equivalently C_Q is the limiting average of Q(N)ln(N+1)/N under weights 1/[N ln(N+1)] on X≤N≤X². Markov’s inequality bounds the limiting upper fraction of this weight at or above 0.10 by '+data['harmonic_exception_fraction_upper']+'. This still permits exceptional shells.','',
        'There is a lower bound on the cost of an entire class of positive majorants. Let f(s,u)≥0 pay for each of the three unordered middle pairs, and g(γ)≥0 pay for the prime source, where γ=2−s−u−v. Assume the weights are bounded, fixed functions of the exponents with discontinuity sets of measure zero and that Σ_pairs f+g≥1 on the admissible continuum of triples. The budget here is the sum of the one-dimensional, unrestricted Selberg main terms with o(N/ln N) total error. It includes choosing complementary regions or assigning fractional weights. Signed corrections that exploit additional composite placement are outside this cost comparison.','',
        'At the largest pair level √(N/b) the limiting normalized pair-cost density is 4/[su(1−s−u)] with respect to ds du on s<u. The source-cost density is 4/[γ(1−γ)]. These follow from the physical length 2N/b or 2N/m, WP1 reciprocal mass, and G(D)/ln D→1 from the elementary radical-fiber calculation in Run 32. Smaller levels only increase the main charge. On compact interiors the densities follow directly; nonnegativity lets one exhaust the interior for a lower bound, even if the full corner integral is not known.','',
        'In the pair-only class (g=0), the WP4 coefficient C≈0.56644169 is exactly optimal. Extend f symmetrically to the square. Fix 0<x<1 and draw three independent exponents from the probability law proportional to x⁻ˢ ds/s. Their summed pair coverage is at least one, so the expectation of each identically distributed pair weight is at least 1/3. Multiply by the squared normalizing mass and integrate over x. Since ∫₀¹ x⁻ˢx⁻ᵘ dx=1/(1−s−u) away from the null corner, Tonelli yields the WP4 pair-cost inequality with equality for f≡1/3. The uncovered corner is integrable as shown in WP4. The same proof works after subtracting the logarithmic mean of all prime v: multiply the x integral by the positive weight 1−x/2. Its kernel is 1/(1−s−u)−1/[2(2−s−u)], matching the exact debit calculated below. Thus the constant one-third pair cover also minimizes this prime-subtracted average; the optimal retained pair-only cost is at least 9C/10.','',
        'When a source weight g is available, draw three independent uniform coordinates on [3/8,1/2] of width w=1/8. The combined demand density of the three unordered pairs is 6/w²=384 on the ordered triangle; the source demand density is at most 1/w=8 by convolution. Meanwhile su(1−s−u) is maximized at s=u=3/8, since both partial derivatives are negative on this square. Thus the corresponding pair and source cost densities are at least 1024/9 and 16. Integrating the cover constraint forces ideal normalized budget ≥min((1024/9)/384,16/8)=8/27.','',
        'Even exact subtraction of every prime v from the pair sift leaves a barrier. Repeating the logarithmic-shell average for the three primes p,q,v uses α=t(s,u,2−s−u), with absolute Jacobian 2t² and s<u. The normalized prime subtraction density is exactly 2/[su(2−s−u)]. Its ratio to the pair charge is (1−s−u)/[2(2−s−u)]≤1/10. The prime subtraction is integrable up to the boundary. The averaged remaining budget is therefore at least min((9/10)(1024/9)/384,16/8)=4/15.','',
        'In fact adding the source arm to these positive, independently priced exponents leaves the optimum unchanged. Here is a dual measure with exactly the requisite pair charges. Set I=[a,b]=[3/8,1/2], w=b−a and Z(r)=∫ᴵ exp(rs)ds/s. Mix triples of independent samples with law exp(rs)ds/[sZ(r)] against the finite measure (2/3)exp(−r)Z(r)² dr on r>0. The total mass is C. For a symmetric pair weight f, summing the three expectations cancels Z(r)²; folding the resulting square onto s<u gives exactly the pair density 4/[su(1−s−u)]. All integrations use nonnegative integrands.','',
        'The source marginal at γ=b+d, 0<d<3w, is (2/3)A(d)∫₀^∞ exp(r(1−γ))dr/Z(r). Here A(d)=∫ ds du/[su(2−γ−s−u)] over s,u,2−γ−s−u∈I. The three deficits from b sum to d, so the projected integration region has area at most d²/2 and A(d)≤a⁻³d²/2. Also Z(r)≥exp(rb)(1−exp(−rw))/(br). Expanding the last denominator geometrically and integrating the positive terms r exp(−r(d+jw)) bounds the marginal by (256/81)d² Σ_{j≥0}(d+jw)⁻². The sum is at most d⁻²+1/(wd) by the integral test. Thus the marginal density is at most (256/81)(1+d/w)≤1024/81<16. The endpoints have zero mass. This is below the available source-charge density 4/[γ(1−γ)] everywhere.','',
        'Integrating the coverage inequality against this dual gives total pair-plus-source cost ≥C. The choice f=1/3 and g=0 attains equality in the ideal budget. After exact prime subtraction, multiply the mixture measure by 1−exp(−r)/2. This decreases its source marginal and reproduces the prime-subtracted pair density. The optimal resulting averaged cost is exactly C′=C−(1/3)∫_{I²}ds du/[su(2−s−u)]≥9C/10>0.50. Both optima concern fixed exponent weights and the independent, unrestricted pair/source charges above. A physical middle-divisor clip or a new signed estimate can alter these charges. The logarithmic mean of the actual Q is the much smaller constant C_Q computed above.','']


def _single_ratio33(d,extra):
    a=Fraction(3,8);b=Fraction(1,2);w=b-a
    return (b-d)*(w+d)/(2*a*d) if extra else b*(w+d)/(a*d)


def _single_l33(q):
    return _w1_log(q.numerator,q.denominator)


def _single_cut33(extra):
    l=Fraction(1,10000);h=Fraction(1,8)
    for _ in range(36):
        m=(l+h)/2
        il,ih=_single_l33(_single_ratio33(m,extra))
        if il>2:l=m
        else:
            assert ih<2
            h=m
    return l,h


def _single_saving33(d,extra):
    # Integrate on x=(1/2-s)/d in [0,1]. The common positive denominator
    # is 1-4*d*d*x*x, with only a logarithmic endpoint in the first charge.
    a=Fraction(3,8);b=Fraction(1,2);w=b-a
    ratio=(b-d if extra else b)*w/(a*d)
    l,h=_single_l33(ratio);l-=2;h-=2
    lg2=_w1_log(2);eta=d/w;kappa=4*d*d
    total_l=total_h=Fraction();outer=Fraction(1)
    for j in range(14):
        k=2*j+1
        # Alternating integral of x^(k-1) log(1+eta*x).
        inner=Fraction();term=Fraction(1)
        for t in range(1,42):
            term*=-eta;inner-=term/(t*(k+t))
        inn_low=inner-abs(term)*eta/(42*(k+42))
        if extra:
            harm=sum((Fraction(1 if m%2 else -1,m) for m in range(1,k+1)),Fraction())
            # int x^(k-1) log(1+x) dx=(2log 2-H_k^alt)/k for k odd.
            dl=(harm-2*lg2[1])/k;dh=(harm-2*lg2[0])/k
        else:
            dl=dh=Fraction(1,k*k)
        total_l+=outer*(l/k+inn_low+dl);total_h+=outer*(h/k+inner+dh)
        outer*=kappa
    tail=outer*(max(-l,h)+eta+1)/(1-kappa)
    return 8*d*(total_l-tail)/3,8*d*(total_h+tail)/3


def singleton_pre33():
    a=Fraction(3,8);b=Fraction(1,2)
    base=list(map(Fraction,_w4_constants33()['all_pair']))
    rows={};rational_d=Fraction(11,400)
    for label,extra in [('one_third',False),('two_thirds',True),('rational_189_over_400',False)]:
        l,h=_single_cut33(extra) if label[:8]!='rational' else (rational_d,rational_d)
        d=(l+h)/2
        sc=_single_saving33(d,False)
        if extra:
            ex=_single_saving33(d,True)
            sc=[sc[0]+ex[0],sc[1]+ex[1]]
        # Envelope of |d(cost)/dd| on the threshold bracket. It suffices to
        # use the larger h=2/3 prefactor 4/(3s(1-s)) for both branches.
        ll=_single_l33(_single_ratio33(h,extra))[0]
        hh=_single_l33(_single_ratio33(l,extra))[1]
        loss=(h-l)*4*max(abs(ll-2),abs(hh-2))/(3*a*(1-b))
        ci=(base[0]-sc[1]-loss,base[1]-sc[0]+loss)
        rows[label]=dict(d_interval=[str(l),str(h)],cut_interval=[str(b-h),str(b-l)],
             coefficient=r32.bounds32(*ci,places=15),improvement=r32.bounds32(sc[0]-loss,sc[1]+loss,places=15),
             coefficients_LLL_rules=(['1/3','0','0','2/3'] if extra else ['1/3','1/6','0','1/3']))
    for j in range(4):
        for h in [Fraction(),Fraction(1,6),Fraction(1,3),Fraction(1,2),Fraction(2,3)]:
            fll=Fraction(1,3);flh=max(0,fll-h/2);fhh=max(0,fll-h)
            covered=math.comb(3-j,2)*fll+j*(3-j)*flh+math.comb(j,2)*fhh+j*h
            assert covered>=1 and (h!=Fraction(1,3) or covered==1)
    assert Fraction(rows['one_third']['coefficient'][1])<Fraction(rows['two_thirds']['coefficient'][0])
    assert Fraction(rows['rational_189_over_400']['coefficient'][1])<Fraction(501,1000)
    return dict(rows=rows,weight_order=['lower_lower_pair','lower_upper_pair','upper_upper_pair','upper_singleton'],
            uncapped_singleton_exponent='(1-s)/2',dual_singleton_demand_cap=24,dual_singleton_price_floor=16,
            dual_empty_demand=1,dual_empty_price_floor=4,
            checks={'all_four_triple_types_covered':True,'directed_threshold_and_integral_checks':True},
            gates={'singleton_beats_all_pair_budget':True,'single_band_claim_below_half':Fraction(rows['one_third']['coefficient'][1])<Fraction(1,2)})


def singleton_text33(res):
    rr=res['rows'];c=rr['rational_189_over_400']['coefficient']
    return ['### An additional singleton anchor changes the pointwise bound','',
       'Allow a witness to use one middle prime p as an anchor. The cofactor lies in a physical interval of length 2N/p and is y-rough on every true quadruple. Selberg at Dₚ=max(1,⌊√(N/p)/ℓ²⌋), for the same factorial rung parameter ℓ, has support ≤y eventually, because the largest level exponent is (1−3/8)/2=5/16. At earlier indices one can cap the level at y. The summed floor error is O(π(z)+Nℓ⁻⁴ Σₚ1/p)=o(N/ln N) by WP1 and the elementary Chebyshev bound. The coefficient price per ds is therefore 4/[s(1−s)] on I=[a,b]=[3/8,1/2]. The empty anchor costs at least 4 at any level with subleading trivial floor error, and 16/3 when D≤y is enforced. Adding an empty anchor alone to the pair/source class cannot improve C: its cost exceeds C times its unit coverage.','',
       'Assign high status to s=ln p/ln(N+1)>c and let h=1/3 on that band and zero elsewhere. Replace each old pair weight by 1/3−(h(s)+h(t))/2. Summing over the three distinct middle primes and their three pairs gives exactly one on each Q, since each singleton occurs in two pairs. Weights stay nonnegative. Pairs in the low/low, low/high, high/high blocks have weights 1/3, 1/6, 0. In particular the active pair term is now separated from the singular corner s+t=1 by b−c. Source and empty weights are zero. This finite covering identity combined with WP1 and the thinned levels proves an all-index limsup bound for Q.','',
       'The old pair charge saved per unit singleton weight at s is half the integral of the pair density over its partner. It equals M₁(s)=2 ln[(b/a)(1−s−a)/(1−s−b)]/[s(1−s)]. Charging the cheaper option gives c=b−(b−a)/[(a/b)exp(2)−1]. Even the rational choice c=189/400 proves limsup Q(N)ln(N+1)/N ≤ the upper endpoint of ['+c[0]+', '+c[1]+']. The same cubical chord accounting holds when several middle primes lie on a given side of the cut.','',
       '| High-singleton choice | Optimal or prescribed cut | Coefficient interval | Improvement over pair-only |',
       '|---|---:|---|---|',
       *['| '+label+' | '+format(float(Fraction(v['cut_interval'][0])),'.10g')+' | '+', '.join(v['coefficient'])+' | '+', '.join(v['improvement'])+' |' for label,v in rr.items()],'',
       'To test a larger singleton weight, keep the low/low pair fixed at 1/3. For any common high-band weight h≥0, the componentwise minimal remaining weights are max(0,1/3−h/2) on low/high and max(0,1/3−h) on high/high: check zero to three high primes. The cost is affine between h=0,1/3,2/3 and increases afterward. The h=2/3 cut minimizes its coefficient when (c/a)(1−c−a)/(1−2c)=exp(2). Both stationary points are strict minima by monotonicity of the displayed ratios. The table compares all breakpoints of this one-cut family. It makes no optimality claim over all singleton, pair and source weights.','',
       'For directed evaluation put d=b−c, x=(b−s)/d, η=d/(b−a), κ=4d². The saving at h=1/3 is (8d/3) times the integral on [0,1] of [ln(b(b−a)/(ad))−2−ln x+ln(1+ηx)]/(1−κx²). For h=2/3 add the same integral with b replaced by c in the constant and −ln x replaced by −ln(1+x). The geometric and alternating series use rational coefficients and explicit tail bounds. Threshold brackets use outward logarithms.','',
       'A limitation survives after adding these two choices. For independent uniform middle exponents, the singleton demand density is 3/(b−a)=24 against a price at least 16. Empty-anchor demand is 1. The earlier uniform-cube comparison therefore still forces normalized unrestricted budget ≥8/27, or ≥4/15 when exact prime v are subtracted on the pair arm. The much smaller logarithmic mean of the actual Q is compatible with this certificate obstruction.']


def _cart_log33(a,b):
    if a<b:
        l,h=_cart_log33(b,a)
        return -h,-l
    lo,hi=r30.log_ratio30(a,b)
    return Fraction(lo,r30.SCALE30),Fraction(hi,r30.SCALE30)


def _cart_control33():
    from itertools import product
    n=4000;L=r30.folded30(n)[0];U=L+2*n;z=math.isqrt(n)
    alphabet=_w1_sources(z)
    y=next(p for p in alphabet if math.prod([p]*8)>=math.prod([n+1]*3))
    ms=_w1_sources(U//(y*y*y));prime_m=set(ms);qs=set(alphabet)
    ms=[m for m in ms if m>z];boxes=[];a=y
    while a<z:
        b=min(2*a,z);d=math.isqrt(a)
        A,B,lam,cs=r32._sel32(tuple(p for p in alphabet if p<=d),d)
        raw={v:sum(w for j,w in lam.items() if r29.b_pulse_z(v,j)) for v in range(a+1,b+1)}
        sq={v:Fraction(w*w,A*A) for v,w in raw.items()}
        hdiv={v:tuple(h for h in cs if r29.b_pulse_z(v,h)) for v in sq}
        boxes.append((a,b,Fraction(A,B),{h:Fraction(w,A*A) for h,w in cs.items()},sq,hdiv))
        a=b
    @lru_cache(maxsize=None)
    def corner(endpoint,m,P):
        if endpoint<=m*P:return Fraction(),Fraction()
        x=Fraction(endpoint,m)
        ll,hh=_cart_log33(endpoint,m*P)
        return x*(1-hh+ll*ll/2)-P,x*(1-ll+hh*hh/2)-P
    rung=1;F=1
    while F*(rung+1)<=U:rung+=1;F*=rung
    wave,slot=divmod(U,F);out=[];overall=Fraction();main=(Fraction(),Fraction());true=0
    species={j:registers33(earlier_factors33(j,alphabet))[0] for j in range(y+1,z+1)}
    ledger=Counter();species_weight=Counter();examples={};adversarial={}
    for box in product(boxes,repeat=3):
        incidences=Counter();phys=Fraction();copies=0;wins=0
        for u,v,w in product(*(b[4] for b in box)):
            a=u*v*w;uq,ur=divmod(F,a);carry,rem=divmod(wave*ur+slot,a);m=wave*uq+carry
            assert a>2*n and (rem<2*n)==(m>L//a)
            if rem>=2*n or m<=z or m not in prime_m:continue
            weight=box[0][4][u]*box[1][4][v]*box[2][4][w];phys+=weight;copies+=1
            win=len({u,v,w})==3 and u in qs and v in qs and w in qs;wins+=win
            kind='Q' if win else ('repeated_prime' if all(x in qs for x in (u,v,w)) else 'composite')
            fiber=kind+' / '+' / '.join(sorted([species[u],species[v],species[w]]));ledger[fiber]+=1;species_weight[fiber]+=weight/6
            if kind not in examples:examples[kind]=dict(arms=[u,v,w],m=m,triple_product=a,source_species=[species[u],species[v],species[w]],
                                                        mark=F,grid=[wave,slot,uq,ur],carry=carry,rem=rem,weight=str(weight))
            for h in product(box[0][5][u],box[1][5][v],box[2][5][w]):incidences[h]+=1
        check=sum((f*math.prod(box[i][3][h[i]] for i in range(3)) for h,f in incidences.items()),Fraction())
        assert check==phys and phys>=wins
        vlow=vhigh=Fraction()
        for faces in product((0,1),repeat=3):
            P=math.prod(box[i][faces[i]] for i in range(3))
            for m in ms:
                u0,u1=corner(U,m,P);l0,l1=corner(L,m,P)
                if sum(faces)%2:vlow+=l0-u1;vhigh+=l1-u0
                else:vlow+=u0-l1;vhigh+=u1-l0
        assert vlow>0 and vlow<=vhigh
        for h in product(*(b[3] for b in box)):
            H=math.prod(h);v0,v1=vlow/H,vhigh/H
            if v1>=Fraction(1,2):continue
            freq=incidences[h];case='positive' if freq else 'negative'
            if case not in adversarial:
                adversarial[case]=dict(charts=[[b[0],b[1]] for b in box],moduli=list(h),F=freq,
                    volume_per_modulus=r26._i26_out((v0,v1),21),delta=r26._i26_out((freq-v1,freq-v0),21))
        G=math.prod(b[2] for b in box);d=6*G;ml,mh=vlow/d,vhigh/d
        main=(main[0]+ml,main[1]+mh);overall+=phys/6;true+=wins
        out.append(dict(boxes=[[b[0],b[1]] for b in box],levels=[math.isqrt(b[0]) for b in box],
                        prime_anchor_copies=copies,ordered_true=wins,direct_square=str(phys),expanded_square=str(check),
                        nonempty_modulus_tuples=len(incidences),main_sixth=r26._i26_out((ml,mh),24)))
    assert true==12 and true%6==0 and overall>=true//6 and sum(species_weight.values())==overall
    assert set(adversarial)=={'positive','negative'}
    return dict(N=n,y=y,z=z,factorial_phase=[rung,F,wave,slot],true_Q=true//6,ordered_prime_witnesses=true,
                S=str(overall),main=r26._i26_out(main,28),
                signed_remainder=r26._i26_out((overall-main[1],overall-main[0]),26),box_rows=out,
                species_sixth=[[k,v,str(species_weight[k])] for k,v in sorted(ledger.items())],
                copy_examples=examples,small_volume_controls=adversarial)


def cartesian_pre33(average):
    c=tuple(map(Fraction,average['C_Q']))
    volume=r27.v27_scale(8,c)
    slack=(Fraction(1,10)-volume[1],Fraction(1,10)-volume[0])
    assert slack[0]>0
    K=Fraction(49,100);c49=r27.v27_scale(1/(K*K*K),c)
    assert c49[1]<Fraction(1,10) and c[0]>Fraction(1,10)*math.prod([Fraction(97,200)]*3)
    h=Fraction(1,8);base=Fraction(1,2);lower=upper=Fraction()
    for i,sign in enumerate((-1,3,-3,1)):
        x=base+i*h;l,u=_cart_log33(x.numerator,x.denominator)
        lv=x*x*(l/2-Fraction(3,4));uv=x*x*(u/2-Fraction(3,4))
        lower+=sign*(lv if sign>0 else uv);upper+=sign*(uv if sign>0 else lv)
    type_one=(72*lower,72*upper)
    assert type_one[0]>Fraction(9,44)>Fraction(1,10)
    return dict(main=r26._i26_out(volume,26),slack=r26._i26_out(slack,26),
                main_49=r26._i26_out(c49,24),capped_joint_modulus_cost=r26._i26_out(type_one,20),
                coarse_cost='9/44',physical=_cart_control33(),
                checks=dict(independent_integer_incidence_expansion=True,box_volume_directed=True,
                            positive_cartesian_signed_budget=True,capped_joint_budget_exceeds_goal=True),
                gates=dict(three_coordinate_main_below_tenth=True,
                           uniform_cartesian_signed_remainder_proved=False))


def cartesian_text33(data):
    c=data['physical']
    lines=['### One prime source and three middle-coordinate divisor squares','',
       f"The main term of a different majorant has coefficient 8C_Q in [{', '.join(data['main'])}]. Its signed remainder has a positive budget of {data['slack'][0]} in units N/log(N+1). This is a sufficient condition for the requested pointwise result. The uniform remainder inequality is open.",'',
       'Keep m>z as an actual earlier prime. Partition (y,z] into successive multiplicative charts (a,b] with b=min(2a,z). For each arm i use the full earlier-prime Selberg square at Dᵢ=⌊√aᵢ⌋≤y, where the inequality holds for sufficiently large N; one may cap at y at every N. In the ordered cube let F_box(h₁,h₂,h₃) count integer (m,u,v,w) with L<muvw≤U and h₁∣u, h₂∣v, h₃∣w on their actual charts. Let V_box be the sum over the same primes m of the ordinary three-variable Euclidean volume of that region in these charts. Write H=h₁h₂h₃. Put S=(1/6)Σ_box Σ_h (∏c_(i,hᵢ)) F_box(h), M=(1/6)Σ_box V_box/∏G(Dᵢ), and R=S−M. Equivalently use F_box(h)−V_box/H in the sum for R. Each true witness contributes exactly six unit-weight ordered hits, and all other divisor squares are nonnegative, so Q≤S=M+R for every shell.','',
       'Here the main coefficient is pointwise in N. For t∈[L,U] integrate du/u and dv/v and sum 1/m over actual source primes, putting w=t/(muv). This is the exact real volume by the substitution t=muvw. In exponent coordinates s=log u/log N and its analogues, G(Dᵢ)/log N→sᵢ/2 uniformly in all nonempty charts, by the elementary radical-fiber convolution. Dyadic chart edges change log u by O(1); their level approximation is uniform. WP1 replaces only the source prime measure by dγ/γ on a compact exponent interval. The remaining domain converges to 3/8<s₁,s₂,s₃<1/2 and γ=2−Σsᵢ>1/2. Its finitely many boundary planes have zero limiting volume, including repeated-coordinate diagonals. With the ordered factor 1/6, thickness 2N, and the three inverse G terms one gets (8/3)∫ds₁ ds₂ ds₃/[s₁s₂s₃γ]=8C_Q. Therefore limsup R·log(N+1)/N strictly below the reported slack suffices. For Dᵢ near aᵢ^κ in fixed power charts the main coefficient is C_Q/κ³. It is below 0.10 at κ=0.49 and above at κ=0.485.','',
       'A direct absolute-value proof fails even after summing the prime anchor. For this test take a single fixed exponent box with u,v,w in (N^.410,N^.420], (N^.430,N^.440], (N^.455,N^.465]. The min-to-max source exponent is around .675–.705. Restricting m to a compact interior subband still leaves a positive-area plane section. The unsieved volume is therefore comparable to N(log N)² by WP1. At κ=.49 or 1/2 choose hᵢ as a product of two different primes in the respective exponent bands (.190,.195), (.202,.205), (.214,.218). These primes lie strictly between √Dᵢ and Dᵢ uniformly on all the corresponding dyadic charts, and each hᵢ>Dᵢ. Thus c_(i,hᵢ)=2λₗλᵣ is positive and bounded away from zero by the WP2 coefficient estimate. Each modulus family has positive reciprocal mass by WP1. Every such H≥N^1.212, so V_box/H<1/2 eventually, also on each dyadic subchart. Integrality gives |F_box−V_box/H|≥V_box/H. Summing the absolute contributions over those moduli and all the subcharts proves a pointwise lower bound of order N(log N)². End charts may be intersected with the displayed power box, or discarded: retaining the dyadic charts contained in its interior retains a fixed positive portion of the stated volume. This result concerns absolute Cartesian pooling before any cancellation across modulus tuples.','',
       f"At the opposite extreme consider designs with at most one true prime anchor, here meaning exactly one exact coordinate and three unrestricted, independent Selberg volume charges. Allow any choice of true coordinate and any exponent levels dᵢ=log Dᵢ/log N with Σdᵢ≤1/2 pointwise, which keeps the upper joint modulus budget at most N. Relative to the four-prime volume density, the cost factor is the product of the three sifted exponents divided by ∏dᵢ. Their product is ≥s₁s₂s₃, and AM–GM gives ∏dᵢ≤1/216. Thus the ideal cost is ≥72∫ds₁ds₂ds₃/γ ≥9/44 by Jensen on the exponent cube. The exact volume optimum lies in [{', '.join(data['capped_joint_modulus_cost'])}]. It is attained at the volume level by anchoring m and taking all dᵢ=1/6. For H(x)=x² log(x)/2−3x²/4 use H‴(x)=1/x and its third forward difference from 1/2 with step 1/8. This optimum concerns unrestricted volume charges, and gives no upper bound on Q without an error estimate.",'',
       f"The N={c['N']} control counted {c['ordered_prime_witnesses']} ordered true hits, giving Q={c['true_Q']}, and independently expanded the three exact divisor squares on every chart. The physical majorant S={c['S']}, its volume main lies in [{', '.join(c['main'])}], and R lies in [{', '.join(c['signed_remainder'])}]. For the finite volume replay at fixed m, a lower-corner product P contributes zero at t≤mP; above it the primitive is (t/m)(1−log(t/(mP))+log²(t/(mP))/2)−P. The eight signed corners give the box primitive, evaluated at both shell endpoints using outward rational log bounds.",'']


    pos=c['small_volume_controls']['positive'];neg=c['small_volume_controls']['negative']
    x=c['copy_examples']['Q']
    replay=f"The factorial #013 fold reconstructs a true ordered copy with middle arms {x['arms']} and prime source m={x['m']}, at shell remainder {x['rem']}<8000. The ledger contains {len(c['species_sixth'])} fibers classified by their three Exact Species and repeated-prime status. In two clipped charts the integer quotient counts give opposite discrepancies: F{tuple(pos['moduli'])}={pos['F']} with Δ≥{pos['delta'][0]}, and F{tuple(neg['moduli'])}={neg['F']} with Δ≤{neg['delta'][1]}."
    return lines[:2]+lines[-2:]+[replay,'']+lines[2:-2]


def _physical_schur33(matrix,certificate=False):
    # Symmetric fraction-free Schur elimination, with the intercept ordered last.
    m=[row[:] for row in matrix];p=len(m)-1;last=1;independent=[]
    for i in range(p):
        pivot=m[i][i]
        if pivot==0:
            assert all(m[j][i]==0 for j in range(i+1,p+1))
            continue
        assert pivot>0
        independent.append(i)
        for k in range(i+1,p+1):
            row=m[k];cross=row[i]
            for j in range(i+1,k+1):
                row[j]=(pivot*row[j]-cross*m[j][i])//last
        last=pivot
    optimum=Fraction(m[p][p],last);assert optimum>=0
    weights=None
    if certificate:
        weights=[Fraction() for _ in range(p)]+[Fraction(1)]
        for i in reversed(independent):
            weights[i]=-sum(m[j][i]*weights[j] for j in range(i+1,p+1))/m[i][i]
        action=[sum(c*v for c,v in zip(row,weights,strict=True)) for row in matrix]
        assert all(x==0 for x in action[:p]) and action[p]==optimum
    return optimum,len(independent),weights


def _physical_gram33(shells,cache):
    data={};strict=Counter();widest=None
    for nn,r in shells['rows'].items():
        n=int(nn);wk=cache['rows'][n];measured={};levels={}
        for tag,o in r['levels'].items():
            D=o['D'];chart=shells['charts'][o['chart']]
            if D not in measured:
                # A canceled continuum coefficient need not have zero physical incidence.
                def mask(d):
                    return sum((1<<i)*r29.b_pulse_z(d,p) for i,p in enumerate(chart['primes']))
                hlist=[h for h,_ in chart['union_num']];by_mask={mask(h):i for i,h in enumerate(hlist)}
                count_rows=[col['counts'][:] for col in o['classes']]
                for h in chart['zero_union_moduli']:
                    by_mask[mask(h)]=len(hlist);hlist.append(h)
                    for j,ct in enumerate(count_rows):
                        mm=wk['m'][wk['classes'][wk['hit_idx']]==j]
                        ct.append(int(r29.b_pulse_z(mm,h).sum()))
                ds=[d for d,_ in chart['lambda_num'] if d>1]+[1]
                sm=[mask(d) for d in ds];inds=[[by_mask[i|j] for j in sm] for i in sm]
                count_rows.append(list(map(sum,zip(*count_rows,strict=True))));values=[];ranks=[]
                for j,obs in enumerate(count_rows):
                    matrix=[[obs[k] for k in row] for row in inds];witness=n==NS33[-1] and D==r['levels']['3/8']['D'] and j==4
                    val,rank,w=_physical_schur33(matrix,witness);values.append(val);ranks.append(rank)
                    if witness:
                        widest=dict(N=n,D=D,columns=ds,lambda_physical=list(map(str,w)),optimal_square=str(val))
                free=np.ones(len(wk['m']),dtype=bool)
                for p in chart['primes']:free&=r29.b_pulse_z(wk['m'],p)==0
                clear=int(free.sum());split=sum(values[:4]);pooled=values[-1]
                assert r['B3']<=clear<=split<=pooled<=Fraction(o['upper'])
                if D==r['levels']['3/8']['D']:
                    y=r['y'];L=n*n;U=L+2*n
                    assert clear-r['B3']<=4*(U//y-L//y) and all(
                        int((free&(wk['classes'][wk['hit_idx']]==j)).sum())==r['classes'][j]['B3'] for j in (2,3))
                measured[D]=dict(ranks=ranks,pool=str(pooled),split=str(split),classes=list(map(str,values[:4])),D_clear=clear,B3=r['B3'])
            val=measured[D];levels[tag]=val
            strict.update(dict(pool_gain=Fraction(val['pool'])<Fraction(o['upper']),class_gain=Fraction(val['split'])<Fraction(val['pool']),
                               pooled_exact_B3=Fraction(val['pool'])==r['B3'],split_exact_B3=Fraction(val['split'])==r['B3']))
        data[nn]=levels
    assert widest is not None
    return dict(rows=data,counts=dict(strict),widest_certificate=widest)


def singleton_physical33(base,cache):
    ps=cache['ps'];rows={};total=0
    for n in NS33:
        r=base['rows'][str(n)];z=r['z'];y=r['y'];wk=cache['rows'][n];middle=ps[ps.searchsorted(y,'right'):ps.searchsorted(z,'right')]
        threshold=r20.mul_int20(n+1,189);high=np.array([r20.mul_int20(int(p),400)>threshold for p in middle],dtype=bool)
        i,j=np.triu_indices(len(middle),1);b=middle[i]*middle[j];ends=high[i].astype(int)+high[j].astype(int)
        q_addr=wk['a'][wk['hit_idx']][wk['prime']]*wk['m'][wk['prime']]
        assert len(np.unique(q_addr))==len(q_addr)==r['Q']
        ell=r['log']['order']+1;schedules={};banks={}
        for key,owners,units in [('LL',b[ends==0],2),('LH',b[ends==1],1),('H',middle[high],2)]:
            ix,cof=_w4_copies33(owners,n,r['phase'])
            owned=np.isin(owners[ix]*cof,q_addr);Qinc=int(owned.sum())
            banks[key]=dict(anchors=len(owners),copies=len(ix),Q_incidences=Qinc,sixth_units=units)
            for label,shrink in [('physical',1),('thinned',ell*ell)]:
                sub=_w4_square33(owners,ix,cof,n,y,ps,shrink,dict(Q=owned))
                assert Fraction(sub['selected']['Q'])==Qinc
                schedules.setdefault(label,{})[key]=sub
        inc=sum(v['sixth_units']*v['Q_incidences'] for v in banks.values());assert inc==6*r['Q'];total+=inc
        for label,run in schedules.items():
            def number(x):
                return Fraction(int(x['numerator_hex'],16),int(x['denominator_hex'],16)) if isinstance(x,dict) else Fraction(x)
            vals={k:sum(Fraction(bank['sixth_units'],6)*number(run[q][k]) for q,bank in banks.items())
                  for k in ('weighted','main','trivial_floor_error')}
            tri=vals['main']+vals['trivial_floor_error']
            assert r['Q']<=vals['weighted']<=tri
            run['total']=dict(upper=str(vals['weighted']),main=str(vals['main']),error=str(vals['trivial_floor_error']),
                              triangle=str(tri),normalized_upper=_w2_norm33(vals['weighted'],n,r['log']),
                              normalized_triangle=_w2_norm33(tri,n,r['log']))
        rows[str(n)]=dict(high=int(high.sum()),low=int(len(middle)-high.sum()),Q=r['Q'],banks=banks,schedules=schedules)
    gram=_physical_gram33(base,cache)
    return dict(rows=rows,gram=gram,sixth_units_checked=total,cut='189/400',exponent_base='N+1',
          checks=dict(twelve_independent_owner_joins=len(rows)==12,unthinned_and_thinned_unit_weights=True,
                      all_84_gram_bounds=sum(len(v) for v in gram['rows'].values())==84,widest_normal_equations_exact=True),
          gates=dict(every_pooled_fit_strictly_improves=gram['counts']['pool_gain']==84,
                     every_class_fit_equals_B3=gram['counts']['split_exact_B3']==84))


def singleton_physical_text33(result):
    out=['### Physical singleton and pair certificates','',
         'At cut 189/400, the native integer comparison p⁴⁰⁰>(N+1)¹⁸⁹ assigns the high band before each cofactor read. The three active owner banks are low/low pairs at weight 2/6, low/high pairs at 1/6 and high singletons at 2/6. The table counts true incidences in those banks: twice the first count plus the second plus twice the third equals 6Q in every shell. The two triangle columns normalize the full main plus the absolute floor bound by N/log(N+1).','',
         '| N | High / low | Q | LL / LH / H incidences | Physical upper | Thinned upper | Physical / thinned normalized triangle |',
         '|---:|---:|---:|---|---:|---:|---:|']
    for n in NS33:
        r=result['rows'][str(n)];ph,th=[r['schedules'][k]['total'] for k in ('physical','thinned')]
        inc=' / '.join(str(r['banks'][q]['Q_incidences']) for q in ('LL','LH','H'))
        out.append(f"| {n:,} | {r['high']} / {r['low']} | {r['Q']} | {inc} | {float(Fraction(ph['upper'])):.3f} | {float(Fraction(th['upper'])):.3f} | {float(ph['normalized_triangle'][1]):.5f} / {float(th['normalized_triangle'][1]):.5f} |")
    ct=result['gram']['counts']
    out+=['','### Optimizing the divisor square on the physical shell','',
          'Let X have one row per physical triple hit and one column 1{d divides m} for each nonunit supported divisor d. Its exact Gram entries are F([d,e]); put b=Xᵀ1, B=XᵀX. With unit coefficient fixed at 1, the minimum physical square is F(1)−bᵀB⁺b, the squared length of the projection of 1 onto ker(Xᵀ). Equivalently it is the maximum of (1ᵀv)²/‖v‖² over nonzero v in that kernel, with value zero if the kernel is trivial. The estimator majorizes B₃ on every shell because every y-clear row has zero nonunit columns. Coefficients optimized on a shell need not satisfy |λ_d|≤1. The D² triangle for the continuum weights therefore requires a separate coefficient check if transferred.',
          '',
          'Fraction-free symmetric Schur elimination computes the minimum exactly, including singular Gram matrices. A zero pivot in a positive-semidefinite Schur complement has a zero remaining column. The widest pooled chart also gives rational weights whose full normal equations and square were independently checked. Each class may choose its own weights, so its combined minimum is at most the pooled minimum. The JSON records 84 exact pooled minima, 336 class minima, and the ranks. The table shows the highest rung.',
          '',
          '| N | B₃ | D-clear floor | Pooled minimum | Sum of four class minima |',
          '|---:|---:|---:|---:|---:|']
    for n in NS33:
        g=result['gram']['rows'][str(n)]['3/8']
        stored=g['D_clear'];out.append(f"| {n:,} | {g['B3']} | {stored} | {float(Fraction(g['pool'])):.5f} | {float(Fraction(g['split'])):.5f} |")
    out+=['',f"The pooled optimum beat the continuum choice in {ct['pool_gain']}/84 cells; the class split improved it further in {ct['class_gain']}/84. The data establish these pointwise comparisons on the twelve listed shells.",
          '',
          'Rows clearing all p≤D give the unavoidable lower floor C_D for any such linear chart. Splitting instead by the number k of prime-source hits realizes C_D exactly: use coefficient −1/k on all prime columns in each k>0 stratum and zero elsewhere. At D=⌊(N+1)³ᐟ⁸⌋ the interval (D,y] has at most one prime, y. A D-clear loss must have m=y·t with t prime, since m/y<y². For each x/y there are at most four choices of its three distinct middle prime factors. Thus 0≤C_D−B₃≤4(⌊U/y⌋−⌊L/y⌋)=O(N⁵ᐟ⁸), and the discrepancy is zero in LHH and HHH. The capped stage is empty. This controls the last source pointwise. An all-index upper estimate for C_D itself remains a placement question.','']
    return out




def _phase_windows33(n, prefix):
    sq=r30.folded30(n)[0];H=n+n
    rows=[('base',sq,H,n)]
    for shift in sorted(set(range(-64,65))|{-420,-210,210,420}):
        if shift:rows.append((f's{shift:+d}',sq+shift,H,0))
    for step in range(1,33):
        dx=(step*(2*H-5))//32
        for sign in (-1,1):rows.append((f'wide{sign*step:+d}',sq+sign*dx,H,0))
        shift=prefix*(dx//prefix)
        assert shift>0
        for sign in (-1,1):
            rows.append((f'locked{sign*step:+d}',sq+sign*shift,H,0))
    for k in (n-2,n-1,n+1,n+2):
        v=r30.folded30(k)[0]
        rows.extend([(f'fixed_square{k-n:+d}',v,H,k),(f'native_square{k-n:+d}',v,2*k,k)])
    return rows


def _phase_events33(a,products,den,ends,h):
    # Harmonic numerator at the first upper endpoint, then sparse threshold crossings.
    left=int(a.searchsorted(ends[0]//h,'right'));right=int(a.searchsorted(ends[-1]//h,'right'))
    initial=products[left];changes=Counter()
    if right>left:
        subset=a[left:right];slots=np.searchsorted(ends,subset*h,'left')
        for i,v in zip(slots.tolist(),subset.tolist(),strict=True):changes[i]+=den//v
    return initial,list(changes.items())


def _phase_packed33(pairs):
    import base64
    import zlib
    widths=[max(1,(max(abs(x[i]).bit_length() for x in pairs)+8)//8) for i in range(2)]
    raw=b''.join(int(x[i]).to_bytes(widths[i],'little',signed=True) for x in pairs for i in (0,1))
    return dict(widths=widths,payload=base64.b64encode(zlib.compress(raw,9)).decode('ascii'))


def _phase_level33(n,windows,scans,chart,raw,baseline,events):
    A,B,lam,ch=chart;W=math.prod(p for p in lam if p>1 and all(not r29.b_pulse_z(p,d) for d in lam if 1<d<p))
    a,product,prefix,ends,m,positions,where,qhead=raw
    delta=[0]*len(ends);ini=0
    for h,c in ch.items():
        if h not in events:events[h]=_phase_events33(a,prefix,product,ends,h)
        initial,ev=events[h];w=(W//h)*c
        ini+=w*initial
        for k,v in ev:delta[k]+=w*v
    mass=[];cum=ini
    for v in delta:cum+=v;mass.append(cum)
    amp=np.full(len(m),lam[1],dtype=object)
    for d,v in lam.items():
        if d!=1:amp[r29.b_pulse_z(m,d)!=0]+=v
    sums=[0]
    for w in amp[where].tolist():sums.append(sums[-1]+w*w)
    common=A*A*W*product;P=product*W
    pairs=[];rema=[];lock=[];native=[]
    odd=P//2 if P%2==0 else P
    for name,L,H,k in windows:
        i,j=positions.searchsorted([L,L+H],'right')
        value=sums[j]-sums[i];main=H*mass[scans[L+H]]
        pairs.append((value,main));rema.append(value*P-main)
        condition=(H*H-4*L)%odd==0 and (P%2 or H%2==0)
        if condition:lock.append(name)
        if k and k*k==L and 2*k==H:
            assert condition
            if qhead[k]['alphabet_same']:native.append(name)
    assert Fraction(pairs[0][0],A*A)==Fraction(baseline['upper'])
    if n==4000:
        for idx,(label,L,H,k) in enumerate(windows):
            if label not in ('s+210','s-30','native_square+1'):continue
            U=L+H;direct=0;literal=Fraction()
            for h,c in ch.items():
                direct+=c*int((U//(a*h)-L//(a*h)).sum())
                cut=int(a.searchsorted(U//h,'right'))
                literal+=Fraction(H*c*prefix[cut],A*A*h*product)
            assert direct==pairs[idx][0] and literal==Fraction(pairs[idx][1],common)
    raw_rem=[v[0]*P-w[2]*B*A*W*prefix[-1] for v,w in zip(pairs,windows,strict=True)]
    assert Fraction(raw_rem[0],common)==Fraction(baseline['rem'])
    summary={}
    for label,indices in [('generic',[i for i,w in enumerate(windows) if w[0].startswith('s')]),
            ('wide',[i for i,w in enumerate(windows) if w[0].startswith('wide')]),
            ('locked',[i for i,w in enumerate(windows) if w[0].startswith('locked')]),
            ('square_fixed',[i for i,w in enumerate(windows) if w[0].startswith('fixed_square')]),
            ('square_both',[i for i,w in enumerate(windows) if w[0]=='base' or w[0].startswith('native_square')])]:
        ii=min(indices,key=rema.__getitem__);jj=max(indices,key=rema.__getitem__)
        summary[label]=dict(minimum=[windows[ii][0],str(Fraction(rema[ii],common))],
                     maximum=[windows[jj][0],str(Fraction(rema[jj],common))],positive=sum(rema[i]>0 for i in indices),
                     below_base=sum(rema[i]<rema[0] for i in indices),equal_base=sum(rema[i]==rema[0] for i in indices),
                     count=len(indices))
        def median_abs(q):
            vals=sorted(abs(q[i]) for i in indices);ct=len(vals)
            return Fraction(vals[(ct-1)//2]+vals[ct//2],2*common)
        ordered=sorted(rema[i] for i in indices);mid=len(ordered)//2
        summary[label]['signed_median']=str(Fraction(ordered[mid]+ordered[(len(ordered)-1)//2],2*common))
        summary[label].update(median_abs=str(median_abs(rema)),original_median_abs=str(median_abs(raw_rem)),
                recenter_shrink=sum(abs(rema[i])<abs(raw_rem[i]) for i in indices),
                recenter_equal=sum(abs(rema[i])==abs(raw_rem[i]) for i in indices),
                recenter_enlarge=sum(abs(rema[i])>abs(raw_rem[i]) for i in indices))
    transfers=0
    hs=sorted(ch)
    for ai in {0,len(a)//2,len(a)-1}:
        for h in {1,hs[len(hs)//2],hs[-1]}:
            d=int(a[ai])*h;n0=math.isqrt(d)
            def potential(k):return (k%d)-(k*k%d)
            def clipped(k):return potential(k)-potential(n0) if k>=n0 else 0
            for k in {n-2,n,n+2,n0-1,n0,n0+1}:
                L=k*k;U=L+2*k;f=U//d-L//d
                assert d*f-2*k==potential(k+1)-potential(k)
                assert d*f-(2*k if d<=U else 0)==clipped(k+1)-clipped(k)
                transfers+=1
    return dict(common=common,A_squared=A*A,frozen_period=P,weighted_and_main=_phase_packed33(pairs),
                base_reachable_main=str(Fraction(pairs[0][1],common)),base_residual=str(Fraction(rema[0],common)),
                base_original_residual=str(Fraction(raw_rem[0],common)),
                modular_joint_square=lock,native_alphabet_same=native,root_primitive_checks=transfers,summary=summary)


def _phase_crt33(residues):
    value=0;mod=1
    for p,t in residues:
        inv=next(i for i in range(1,p) if r29.b_pulse_z(i*mod-1,p))
        value+=mod*((t-value)*inv%p);mod*=p
        assert value%p==t
    return value,mod


def _phase_adversaries33(base,cache):
    n=4000;H=2*n;r=base['rows'][str(n)];work=cache['rows'][n];ps=cache['ps']
    middle=tuple(map(int,ps[(ps>r['y'])&(ps<=r['z'])]));head=tuple(map(int,ps[ps<=r['y']]))
    prod=math.prod(middle);aa=work['a'].tolist();potential={p:{i*i%p:i for i in range(p)} for p in middle}
    t=next(k for k in range(1,H+1) if all((-k)%p in potential[p] for p in middle))
    residues=[(p,0 if t%p else 1) for p in head]+[(p,potential[p][(-t)%p]) for p in middle]
    root,P=_phase_crt33(residues);root+=P
    lower=root*root
    generic=prod-1;records={}
    for name,L,k in [('common_multiple',generic,1),('square_lower',lower,t)]:
        x=L+k
        assert all(x%a==0 and 0<k<=H<a for a in aa)
        assert all(not r29.b_pulse_z(x,p) for p in head)
        runs={}
        for tag,(A,B,lam,ch) in work['charts'].items():
            assert max(aa)*max(ch)<=L+H
            value=0
            for a in aa:
                assert (L+H)//a-L//a==1
                m=x//a;am=sum(w for d,w in lam.items() if r29.b_pulse_z(m,d))
                assert am==A;value+=am*am
            main=Fraction(r['levels'][tag]['main']);err=Fraction(value,A*A)-main
            assert err>0
            runs[tag]=dict(value=str(Fraction(value,A*A)),main=str(main),rem=str(err))
        records[name]=dict(L=L,H=H,physical_hit=x,offset=k,square_lower=math.isqrt(L)*math.isqrt(L)==L,
                           native_width=2*math.isqrt(L)==H,rungs=runs)
    return dict(N=n,middle=list(middle),full_head=list(head),root=root,crt_modulus=P,
                crt_residues=residues,rows=records)


def _phase_period33(ps):
    n=361;z=math.isqrt(n);y=r29.cutoff29(n,ps)['3/8'];middle=tuple(map(int,ps[(ps>y)&(ps<=z)]))
    assert len(middle)==3
    a=math.prod(middle);D=r20.split20(n+1,4,5);small=tuple(map(int,ps[ps<=D]))
    A,B,lam,ch=r32._sel32(small,D);P=a*math.prod(small);H=2*n
    source=np.zeros(P,np.int64)
    for m in range(1,P//a+1):
        w=sum(l for d,l in lam.items() if r29.b_pulse_z(m,d))
        source[(a*m)%P]=w*w
    pref=np.r_[np.int64(0),np.cumsum(source)];period_mass=int(pref[-1]);den=A*A*P
    assert Fraction(period_mass,A*A*P)==Fraction(B,A*a)
    def rr(L,width):
        # Prefix integrates coordinates 0 through v−1. Shift both endpoints by one for (L,L+width].
        def rank(v):
            q,r=divmod(v,P)
            return q*period_mass+pref[r]
        return (rank(L+width+1)-rank(L+1))*P-width*period_mass
    phase=np.arange(P,dtype=np.int64);roots=phase+P
    scans={'all_fixed_width':rr(P+phase,H),'lower_square_fixed_width':rr(roots*roots,H),
           'joint_square_natural_width':rr(roots*roots,2*roots)}
    out={}
    for key,x in scans.items():
        i0=int(np.argmin(x));i1=int(np.argmax(x))
        out[key]=dict(index_min=i0,index_max=i1,minimum=str(Fraction(int(x[i0]),den)),maximum=str(Fraction(int(x[i1]),den)),
            positive=int((x>0).sum()),negative=int((x<0).sum()),zero=int((x==0).sum()),
            numerator_hash=r27.compressed27(x),sum=str(Fraction(int(x.sum()),den)))
    # Demand a physical prime partner at a genuine shell with its own unchanged native chart.
    for p0 in ps[ps.searchsorted(z,'right'):ps.searchsorted(n,'right')]:
        p=int(p0);x=a*p;k=math.isqrt(x)
        kk=r20.split20(k+1,4,5)
        if r29.cutoff29(k,ps)['3/8']!=y or kk!=D:continue
        if tuple(map(int,ps[(ps>y)&(ps<=math.isqrt(k))]))!=middle:continue
        if x==k*k or not 0<x-k*k<=2*k:continue
        v=Fraction(int(rr(k*k,2*k)),den)
        if v>0:break
    else:raise AssertionError('missing prime-source square control')
    witness_levels={}
    for u,vv in THETAS33:
        d=min(y,r20.split20(k+1,vv-u,vv));ap=tuple(map(int,ps[ps<=d]))
        scale,_,lam,co=r32._sel32(ap,d);L=k*k;U=L+2*k
        raw=sum(c*(U//(a*h)-L//(a*h)) for h,c in co.items())
        main=sum((Fraction(2*k*c,scale*scale*a*h) for h,c in co.items() if a*h<=U),Fraction())
        assert raw==scale*scale and main<1
        witness_levels[f'{u}/{vv}']=dict(D=d,main=str(main),rem=str(1-main))
    # For a full-period shift of the root, L and H gain complete cycles in their residues.
    assert np.array_equal(scans['joint_square_natural_width'],rr((roots+P)*(roots+P),2*(roots+P)))
    assert int(scans['joint_square_natural_width'].sum())==0
    return dict(N=n,z=z,y=y,middle=list(middle),triple=a,D=D,period=P,weight_den=A*A,summary=out,
                winner=dict(root=k,L=k*k,H=2*k,a=a,m=p,x=x,rem=str(v),all_native_levels=witness_levels),
                scope='lower residues or root residues 0 through P−1')


def phase_pre33(base,cache):
    ps=cache['ps'];output={};tot=0
    for n in NS33:
        row=base['rows'][str(n)];w=cache['rows'][n]
        head_prefix=1
        for small in ps[ps<=row['y']]:
            if head_prefix*int(small)>row['z']:break
            head_prefix*=int(small)
        windows=_phase_windows33(n,head_prefix)
        middle=tuple(map(int,ps[(ps>row['y'])&(ps<=row['z'])]));product=math.prod(middle)
        a=w['a'][w['sorted_idx']];prefix=[0]
        for v in a.tolist():prefix.append(prefix[-1]+product//v)
        assert Fraction(prefix[-1],product)==Fraction(row['e3'])
        ends=np.array(sorted({L+H for _,L,H,_ in windows}),dtype=np.int64)
        scans={int(x):i for i,x in enumerate(ends)};minL=min(L for _,L,_,_ in windows)
        # Generate only earlier quotient addresses in the common endpoint envelope, in one factorial chart.
        F=row['phase'][1];q0,r0=np.divmod(F,a)
        def read(x):
            wave,slot=divmod(x,F)
            carry,rem=np.divmod(wave*r0+slot,a);out=wave*q0+carry
            assert np.all(out*a+rem==x)
            return out
        ml=read(minL);ct=read(int(ends[-1]))-ml
        ix=np.repeat(np.arange(len(a),dtype=np.int64),ct);starts=np.cumsum(ct)-ct
        m=ml[ix]+1+np.arange(len(ix),dtype=np.int64)-starts[ix];assert np.all(m>row['z'])
        x=a[ix]*m;order=np.argsort(x);x=x[order];uniq,inverse=np.unique(m,return_inverse=True);where=inverse[order]
        qhead={}
        for name,L,H,k in windows:
            if k and H==2*k:
                yy=r29.cutoff29(k,ps)['3/8'];zz=math.isqrt(k);split=r20.split20(k,9,16)
                am=tuple(map(int,ps[(ps>yy)&(ps<=zz)]))==middle
                qhead[k]=dict(y=yy,z=zz,mid=split,alphabet_same=am,y_same=yy==row['y'],
                              midpoint_partition_same=am and all((p>row['mid'])==(p>split) for p in middle))
        raw=(a,product,prefix,ends,uniq,x,where,qhead)
        levels={};events={}
        for tag in row['levels']:
            d=row['levels'][tag]['D']
            v=_phase_level33(n,windows,scans,w['charts'][tag],raw,row['levels'][tag],events)
            u,vv=map(int,tag.split('/'))
            v['native_level_same']=[nm for nm,L,H,k in windows if nm in v['native_alphabet_same'] and
                                  min(r29.cutoff29(k,ps)['3/8'],r20.split20(k+1,vv-u,vv))==d]
            v['native_y_alphabet_level_same']=[nm for nm,L,H,k in windows if nm in v['native_level_same'] and qhead[k]['y_same']]
            levels[tag]=v;tot+=len(windows)
        # Read both endpoint residues back from the same factorial tile by #013.
        # Store the quadratic lock at every active source, including the full head.
        root_square=r30.folded30(n)[0];edge=root_square+2*n
        left_wave,left_slot=divmod(root_square,F)
        right_wave,right_slot=divmod(edge,F)
        endpoint_locks=[]
        for prime in ps[ps<=row['z']]:
            p=int(prime);step=F%p;s=n%p
            lo=(left_wave*step+left_slot)%p
            hi=(right_wave*step+right_slot)%p
            assert lo==s*s%p and hi==s*(s+2)%p
            assert (lo==0)==(s==0) and (hi==0)==(s in (0,(-2)%p))
            endpoint_locks.append([p,s,lo,hi])
        assert all((lower-root_square)%head_prefix==0 and (lower+width-edge)%head_prefix==0
                   for name,lower,width,k in windows if name.startswith('locked'))
        output[str(n)]=dict(windows=windows,levels=levels,common_envelope=[minL,int(ends[-1])],copies=len(ix),
                            rebuilt_native_heads={str(k):v for k,v in qhead.items()},locked_prefix=head_prefix,
                            head_and_middle_endpoint_locks=endpoint_locks)
    crt=_phase_adversaries33(base,cache);per=_phase_period33(ps);comparisons={}
    def cmp(a,b):return int(a>b)-int(a<b)
    for u,v in THETAS33:
        tag=f'{u}/{v}';counts={k:[0,0,0] for k in ('base_recenter','base_vs_generic_median','raw_base_vs_raw_generic_median',
            'base_vs_width_matched_median','raw_base_vs_raw_width_matched_median','base_vs_locked_median',
            'base_signed_vs_locked_median','generic_recenter','wide_recenter','nearby_natural_recenter')}
        for rr in output.values():
            d=rr['levels'][tag];gen=d['summary']['generic'];nat=d['summary']['square_both']
            raw=abs(Fraction(d['base_original_residual']));new=abs(Fraction(d['base_residual']))
            counts['base_recenter'][1+cmp(new,raw)]+=1
            counts['base_vs_generic_median'][1+cmp(new,Fraction(gen['median_abs']))]+=1
            counts['raw_base_vs_raw_generic_median'][1+cmp(raw,Fraction(gen['original_median_abs']))]+=1
            wide=d['summary']['wide']
            counts['base_vs_width_matched_median'][1+cmp(new,Fraction(wide['median_abs']))]+=1
            counts['raw_base_vs_raw_width_matched_median'][1+cmp(raw,Fraction(wide['original_median_abs']))]+=1
            locked=d['summary']['locked']
            counts['base_vs_locked_median'][1+cmp(new,Fraction(locked['median_abs']))]+=1
            counts['base_signed_vs_locked_median'][1+cmp(Fraction(d['base_residual']),Fraction(locked['signed_median']))]+=1
            for label,obj in [('generic_recenter',gen),('wide_recenter',wide),('nearby_natural_recenter',nat)]:
                for j,key in enumerate(('recenter_shrink','recenter_equal','recenter_enlarge')):counts[label][j]+=obj[key]
        comparisons[tag]=counts
    return dict(rows=output,crt=crt,full_period=per,window_cells=tot,absolute_comparisons=comparisons,
        checks=dict(translation_root_locks=True,physical_base_weights=True,joined_physical_source_envelopes=True,
                    all_crt_clips_reach_every_triple=True,period_root_replay=True,prime_winner_native_square=True,
                    both_edge_locks_replayed_through_z=True,prefix_matched_control_at_both_edges=True),
        gates=dict(all_frozen_square_lowers_have_nonpositive_remainder=False,
                   all_genuine_square_roots_on_fixed_chart_have_nonpositive_remainder=
                   per['summary']['joint_square_natural_width']['positive']==0))


def phase_text33(res):
    out=['### Actual squares and adversarial translated phases','',
        'For each of the twelve original shells, freeze its ordered middle products, source cutoff and Selberg coefficients. Replay the interval (L,L+H] by reading every earlier quotient copy in a common factorial envelope. The reachable main is M*=H·Σₕ[(cₕ/h)·Σ_{a≤(L+H)/h}1/a]. This moving cutoff is recomputed at each upper endpoint. The signed remainder equals the square-weighted physical count minus that main. The tight generic scan uses every nonzero shift from −64 to +64 and additionally ±210 and ±420 with the original width. The shift 30 preserves phases at 2,3,5, while 210 also preserves phase at 7. A second set of 64 signed shifts spans the same two-width displacement as the neighboring squares, avoiding dependence on short plateaus. All three read the same frozen waveform.',
        '',
        'The square controls use roots N−2,N−1,N,N+1,N+2. For each neighboring root k we measure both width 2N and the native width 2k. The receipt gives the rebuilt y and z, the exact middle-alphabet and midpoint-partition comparisons, and the specific natural-width rows whose native y, middle alphabet and D all agree with the frozen chart. For periodic phase, let P be the product of the middle primes and the chart primes. For squarefree even P, a pair (L,H) is realized by a square shell modulo P exactly when H is even and 4L≡H² modulo P/2. On each odd prime, k=H/2 supplies the required root; at 2 choose root parity L. For odd P only the odd condition is required. The physical endpoints satisfy L=N² and U=N(N+2), so an odd prime divides U exactly on N≡0 or −2. These are simultaneous restrictions on both edges of the window.',
        '',
        '| N | Base R* | Generic translations min / max | Native-width square min / max (frozen chart) | Generic positive / count | Natural square positive / count |',
        '|---:|---:|---:|---:|---:|---:|']
    for n in NS33:
        d=res['rows'][str(n)]['levels']['3/8'];a=d['summary']['generic'];b=d['summary']['square_both']
        def interval(x):return ' / '.join(f"{float(Fraction(x[key][1])):+.4f}" for key in ('minimum','maximum'))
        out.append(f"| {n:,} | {float(Fraction(d['base_residual'])):+.4f} | {interval(a)} | {interval(b)} | {a['positive']} / {a['count']} | {b['positive']} / {b['count']} |")
    c=res['crt'];ex=c['rows']['square_lower'];p=res['full_period'];w=p['winner']
    out+=['','The next table compares absolute errors using exact rational inequalities. Each cell lists counts in the order smaller / equal / larger. The first column compares the actual square after and before reachable centering. Median comparisons use its 132 tight translates or the 64 wider translates spanning the natural neighbor displacement, as indicated. The last columns compare the two centerings on each translated sample and the natural-width squares. Medians average the two middle absolute values when needed.',
        '', '| θ | Base recentered vs original | Base vs tight median, recentered | Base vs wider median, recentered | Base vs wider median, original | Tight recentered vs original | Wider recentered vs original | Natural squares recentered vs original |',
        '|---|---:|---:|---:|---:|---:|---:|---:|']
    keys=('base_recenter','base_vs_generic_median','base_vs_width_matched_median','raw_base_vs_raw_width_matched_median','generic_recenter','wide_recenter','nearby_natural_recenter')
    for tag,v in res['absolute_comparisons'].items():
        out.append('| '+' | '.join([tag]+[' / '.join(map(str,v[k])) for k in keys])+' |')
    z=res['absolute_comparisons']['3/8']
    out+=['',f"At θ=3/8 reachable centering strictly shrank the absolute base error on {z['base_recenter'][0]} of the twelve actual N, left {z['base_recenter'][1]} equal and enlarged {z['base_recenter'][2]}. The actual square beat the tight translated median on {z['base_vs_generic_median'][0]} and tied on {z['base_vs_generic_median'][1]}. Against the wider median it was strictly smaller on {z['base_vs_width_matched_median'][0]} and strictly larger on {z['base_vs_width_matched_median'][2]}.",
        '',f"A matched control moves the lower endpoint by multiples of the largest head primorial K≤z, rounding each of the 64 wide shifts toward zero to the nearest such multiple. Both endpoints retain the true residues modulo K. At θ=3/8 the actual |R*| falls below / equals / exceeds the median of these matched clips on {' / '.join(map(str,z['base_vs_locked_median']))} shells. For the signed R* the corresponding counts are {' / '.join(map(str,z['base_signed_vs_locked_median']))}. The receipt stores the signed median and both extremes at all seven levels. For every active prime through z, #013 reconstructs the two edge residues on their factorial tile and independently checks the quadratic laws assigned to #124/#143, L≡s² and U≡s(s+2) for s=N mod p.",
        '',f"At N=4,000, taking the product of the nine middle primes as a common multiple makes all 84 triples hit the same y-clear integer in one fixed-width clip. A stronger CRT construction chooses t={ex['offset']} with −t a square modulo every middle prime, then restricts the root modulo every head prime so r²+t clears the head. The resulting lower endpoint is the genuine square r², with r={c['root']}; the width remains 8,000. The common y-clear hit contributes exactly 84 and R* is strictly positive on all seven levels. These very large translated addresses use the frozen small chart and certify no native prime partner there.",
        '',f"The exhaustive control uses N={p['N']}, the single middle triple {p['middle']}, D={p['D']} and common period {p['period']:,}. Every lower residue at fixed width and every root residue at natural width is checked. On the latter, advancing the root by P preserves the discrepancy exactly because both endpoints shift by whole periods. A genuine rebuilt shell with k={w['root']} contains {w['a']}×{w['m']}={w['x']}, its cofactor {w['m']} is prime, and its signed R*={w['rem']} is positive. Direct divisor floors give positive R* at all seven levels of this same native shell, including {w['all_native_levels']['3/8']['rem']} at the largest.",
        '', '| Exhaustive chart | Positive | Negative | Zero | Min R* | Max R* |','|---|---:|---:|---:|---:|---:|']
    for kind,v in p['summary'].items():
        out.append('| '+' | '.join(map(str,[kind,v['positive'],v['negative'],v['zero'],v['minimum'],v['maximum']]))+' |')
    out+=['','**Exact square-shell boundary formula.** Every d=ah is squarefree, because a uses distinct middle primes and h uses distinct head primes. Define T_d(k)=((k mod d)−(k² mod d))/d. The original floor error on the shell at k equals T_d(k+1)−T_d(k) exactly: the omitted square contributes 1{d divides (k+1)²}=1{d divides k+1}, the wrap of the linear residue. For reachable centering the same formula uses T*_d(k)=0 for k<⌊√d⌋ and T_d(k)−T_d(⌊√d⌋) thereafter. Thus consecutive errors for one modulus over any uninterrupted block of admissible indices sum to the difference of two boundary values, with absolute value <2. Once all terms are reachable, every full root period of a frozen chart has exactly zero total signed error. The full-period replay verifies this cancellation along with positive individual roots. Varying the weights or the carrier with k requires accounting for their changes.',
        '','Each packed local row contains two little-endian signed integers after base64 decoding and zlib decompression, in the listed field widths and window order. Divide the physical numerator by A_squared and the reachable-main numerator by common. Their difference recovers every signed R*. Positive residuals on true squares exclude a universal nonpositive-sign rule. These controls do not give a normalized upper envelope on the growing native charts.','']
    return out


def _hp_integral33():
    # t=(4+x)/3. Divide ln(7/3)+ln(1+x/7) by 4+x on [-1,1].
    l,h=r32.log_series32(7,3,70)
    l/=4;h/=4;lo,hi=2*l,2*h
    seven=1;four=1;degree=72
    for j in range(1,degree+1):
        seven*=7;four*=4
        c=Fraction(1 if j%2 else -1,j*seven)
        l,h=(c-h)/4,(c-l)/4
        if j%2==0:lo+=2*l/(j+1);hi+=2*h/(j+1)
    tail=Fraction(2,3*four)
    val=(4*(lo-tail)/3,4*(hi+tail)/3)
    previous=list(map(Fraction,_w4_constants33()['all_pair']))
    assert max(val[0],previous[0])<=min(val[1],previous[1])
    return dict(degree=degree,symmetric_integral=r32.bounds32(*val,places=35),W4_crosscheck=list(map(str,previous)))


def _hp_registers33(v,alphabet,y,z):
    rem=v.copy()
    K,J,C,S,B=[np.zeros(len(v),np.int16) for _ in range(5)]
    # These masks live on the physical pair/cofactor copies, including repeated
    # cofactors at different addresses. A divisor pulse removes its own copies.
    head_clear=np.ones(len(v),dtype=bool)
    through_z_clear=head_clear.copy()
    for prime in alphabet:
        p=int(prime)
        ix=np.flatnonzero(r29.b_pulse_z(rem,p))
        if not len(ix):continue
        if p<=z:
            through_z_clear[ix]=False
            if p<=y:
                head_clear[ix]=False
        e=np.ones(len(ix),np.int16);rem[ix]//=p
        loc=np.flatnonzero(r29.b_pulse_z(rem[ix],p))
        while len(loc):
            rem[ix[loc]]//=p;e[loc]+=1;loc=loc[r29.b_pulse_z(rem[ix[loc]],p)!=0]
        cu=np.minimum(e%2,e//2);sq=e//2-cu
        K[ix]+=e%2-cu;J[ix]+=sq>0;C[ix]+=cu;S[ix]+=(sq>0)&(cu>0);B[ix]+=sq
    left=rem>1
    K+=left
    head_clear&=~left|(rem>y)
    through_z_clear&=~left|(rem>z)
    return head_clear,through_z_clear,K+2*B+3*C,K+J+C-S


def _hp_example33(ps):
    n=635156196643505;y=355697;z=25202305;p=486869;q=18412313
    b=p*q;v=45002911000193891;yc=r30.folded30(y)[1]
    L=n*n;U=L+2*n
    assert (y-1)*math.prod([y-1]*7)<math.prod([n+1]*3)<=math.prod([y]*8)
    for t in (p,q,y):
        head=ps[:ps.searchsorted(math.isqrt(t),'right')]
        assert not np.any(r29.b_pulse_z(t,head))
    assert z==math.isqrt(n) and y<p<q<=z and math.prod([b]*8)>math.prod([n]*7)
    head=ps[:ps.searchsorted(y,'right')];assert int(head[-1])==y
    assert len(ps)>len(head) and not np.any(r29.b_pulse_z(v,head))
    P=int(ps[len(head)]);assert L<b*v<=U and yc<v<r30.folded30(P)[1]
    return dict(N=n,y=y,z=z,first_middle=P,pair=[p,q],b=b,v=v,y_cube=yc,
                physical_run=[L//b+1,U//b],head_prime_sources=len(head))


def high_pair33(base,cache):
    ps=cache['ps'];rows={}
    for n in NS33:
        row=base['rows'][str(n)];work=cache['rows'][n];y=row['y'];z=row['z']
        middle=ps[(ps>y)&(ps<=z)];P=int(middle[0]);cube=r30.folded30(P)[1]
        L=r30.folded30(n)[0];U=L+2*n
        i,j=np.triu_indices(len(middle),1);owners=middle[i]*middle[j]
        ix,v=_w4_copies33(owners,n,row['phase']);b=owners[ix]
        alpha= r20.split20(n,1,8);cut=U//cube+1
        rawcut=U//r30.folded30(y)[1]+1
        root=math.isqrt(int(v.max()));head=ps[:ps.searchsorted(root,'right')]
        rough,z_clear,Omega,omega=_hp_registers33(v,head,y,z)
        high=b>alpha;whole=b>=cut;point=v<cube
        assert np.all(~high|whole) and np.all(~whole|point) and np.all(v>n)
        eligible=np.zeros(len(v),np.int16);anchor=np.zeros(len(v),np.int16)
        for r in middle:
            hit=r29.b_pulse_z(v,int(r))!=0
            owns=(middle[i[ix]]==r)|(middle[j[ix]]==r)
            anchor+=hit&owns;eligible+=hit&~owns
        assert np.array_equal(z_clear,rough&((anchor+eligible)==0))
        proved=[]
        triples=work['triples'][work['hit_idx']]
        for a1,a2 in ((0,1),(0,2),(1,2)):proved.append(triples[:,a1]*triples[:,a2])
        def bank(sel,kind):
            active=rough&sel;win=active&(eligible>0)
            assert not np.any((Omega>2)&active) and not np.any(((anchor+eligible)>1)&active)
            misses=active&(anchor!=0)
            zz=active&z_clear
            assert int(win.sum())==int(active.sum()-misses.sum()-zz.sum())
            if kind is not None:
                wp=work['prime'];expected=sum(int((wp&(o>=kind)).sum()) for o in proved)
                assert int(win.sum())==expected
            ex=np.flatnonzero(sel&(Omega==3)&~rough)
            witness=None
            if len(ex):
                # Prefer a three-distinct-source obstruction for the logged control.
                ss=ex[omega[ex]==3];k=int(ss[0] if len(ss) else ex[0])
                vv=int(v[k]);fac=earlier_factors33(vv,head.tolist());name,regs,replay=registers33(fac)
                assert replay==vv and sum(fac.values())==3 and min(fac)<=y
                witness=[int(b[k]),vv,sorted(fac.items()),name,list(regs)]
            return dict(physical_copies=int(sel.sum()),raw_omega_at_least_three=int((sel&(Omega>=3)).sum()),
                raw_triprime=int(len(ex)),raw_triprime_example=witness,
                rough=int(active.sum()),rough_prime=int((active&(Omega==1)).sum()),
                rough_square=int((active&(Omega==2)&(omega==1)).sum()),
                rough_distinct_semiprime=int((active&(Omega==2)&(omega==2)).sum()),
                z_clear=int(zz.sum()),anchor_only=int(misses.sum()),wins=int(win.sum()))
        # Any known eligible third prime r allows the finer cut br>P^{-2}U.
        # Verify each oriented edge against the earlier cofactor m, incl. low bands.
        av=work['a'][work['hit_idx']];tri_all=av>U//(P*P)
        tri_point=work['m']<P*P
        assert np.all(~tri_all|tri_point) and np.all(work['rough'][tri_point]==work['prime'][tri_point])
        counts=[sum(int((tri_all&work['prime']&(bb<cut)).sum()) for bb in proved),
                int((tri_all&work['prime']&(work['classes'][work['hit_idx']]<2)).sum())]
        loss=work['rough']&~work['prime'];loc=np.flatnonzero(loss)
        _,represent,mult=np.unique(av[loss]*work['m'][loss],return_index=True,return_counts=True)
        fibers=Counter()
        for off,num in zip(represent,mult,strict=True):
            j=int(loc[off]);cf=Counter(earlier_factors33(int(work['m'][j]),head.tolist()))
            cf.update(map(int,triples[j]));d=len(cf)
            assert sum(cf.values())==5 and all(y<p<=z for p in cf)
            assert int(num)==math.comb(d,3) and all(bb[j]<cut for bb in proved)
            fibers[d]+=1
        repeated=4*fibers[4]+fibers[3]
        square_copies=sum(U//(int(p)*int(p))-L//(int(p)*int(p)) for p in middle)
        assert row['B3']-row['Q']==10*fibers[5]+repeated and repeated<=4*square_copies
        rows[str(n)]=dict(y=y,z=z,first_middle=P,exponent_cut=alpha+1,strict_y_cube_cut=rawcut,
            first_prime_cube_cut=cut,known_third_product_cut=U//(P*P)+1,
            high=bank(high,alpha+1),expanded=bank(whole,cut),per_copy=bank(point,None),
            additional_oriented_wins_using_third=counts[0],guaranteed_Q_in_LLL_LLH=counts[1],
            five_middle_fibers=[fibers[3],fibers[4],fibers[5]],five_distinct_credit=10*fibers[5],
            repeated_credit=repeated,repeated_upper=4*square_copies,
            exact_product_Q=int((tri_all&work['prime']).sum()),remaining_Q=int((~tri_all&work['prime']).sum()))
    return dict(rows=rows,integral=_hp_integral33(),literal_cube_counterexample=_hp_example33(ps),
        checks={'native_registers_and_threefold_orientation_replay':len(rows)==12,'all_physical_z_clear_ledgers':True,
                'five_factor_multiplicities_and_repeated_square_bound':True,
                'one_dimensional_rational_integral_crosscheck':True,'strict_cube_rough_counterexample':True},
        gates={'rough_high_support_has_at_most_two_prime_factors':True,'unfiltered_high_support_has_at_most_two_factors':
          all(not v['high']['raw_omega_at_least_three'] for v in rows.values()),
          'literal_y_cube_cut_follows_from_high_pair':False})


def high_pair_text33(res):
    ex=res['literal_cube_counterexample'];iv=res['integral']['symmetric_integral']
    lines=['### One-dimensional pair integral and exact cube frontier','',
       'In C=(4/3)∫_{3/8<s<t<1/2}ds dt/[st(1−s−t)], integrate t first. The primitive is ln(t/(1−s−t))/(1−s); at t=1/2 the factor (1−2s) cancels exactly against 2(1/2−s). Thus C=(4/3)∫₃ᐟ₈¹ᐟ² ln(1/s)ds/[s(1−s)]=(4/3)∫₁⁵ᐟ³ ln(1+u)du/u, using u=1/s−1. An independent rational check puts u=(4+x)/3 and expands ln((7+x)/3)/(4+x) about x=0, integrating only even powers on [−1,1]. Its coefficients satisfy 4a₀=ln(7/3) and 4aⱼ+aⱼ₋₁=(−1)ʲ⁺¹/(j7ʲ). The absolute bound |aⱼ|≤4⁻ʲ follows by convolution with the geometric denominator. Degree 72 gives ['+iv[0]+', '+iv[1]+'] and intersects the earlier directed enclosure.','',
       'Let L=N², U=(N+1)²−1, and P be the first prime strictly above y. Whenever two middle primes exist, the stage is uncapped and y≥Y=(N+1)³ᐟ⁸. If b>N⁷ᐟ⁸ then bP³>U: indeed P≥Y+1, Y≤N for N≥2, and (P/Y)³≥(1+1/N)³>(1+1/N)⁷ᐟ⁸. More generally, the exact lower cutoff ensuring the entire upper cofactor range is below P³ is b≥⌊U/P³⌋+1. Equality bP³=U admits the cube at the inclusive endpoint. Replacing P by y gives the stronger, distinct sufficient condition b≥⌊U/y³⌋+1 for a literal bound v<y³; b≥⌈U/y³⌉ alone allows equality.','',
       f"Even after imposing y-roughness the literal v<y³ implication fails. At N={ex['N']:,}, y={ex['y']:,} and z={ex['z']:,}, b={ex['pair'][0]:,}·{ex['pair'][1]:,} exceeds N⁷ᐟ⁸. The physical cofactor {ex['v']:,} clears every prime through y and exceeds y³ by {ex['v']-ex['y_cube']}. The receipt checks primality of both anchor factors, the integer eighth-power cut, the endpoint inequalities, and all {ex['head_prime_sources']:,} head primes.",'',
       'For the useful factor-count conclusion, y-roughness and v<P³ give Ω(v)≤2. Prime squares above z remain possible. Since b≤z²≤N and bv>N², one has v>N≥z². Thus at most one middle prime can divide a rough v on this band. If it differs from both anchors, its complement exceeds z and is prime. The high oriented-winner count is exactly the number of y-clear copies less the z-clear copies and those with one middle strike repeating an anchor. This identity retains which pair was chosen; an individual Q may have zero to three high orientations. A known third eligible r extends the test to br>U/P², or to v/r<P² on an individual copy. The ordinary shell product a=br then forces a y-rough m=v/r to be prime, including on some of the historical LLL/LLH bands. Bounding how many physical copies hit those phases at each N is still necessary for an improved all-index coefficient.','',
       '| N | b lower cut, exponent / P³ | Raw high copies / Ω≥3 | High rough / z-clear / repeated anchor / wins | Wins at expanded P³ cut | More oriented wins using the third factor | Q certified by product cut in LLL/LLH |',
       '|---:|---|---|---|---:|---:|---:|']
    for n in NS33:
        v=res['rows'][str(n)];s=v['high']
        lines.append(f"| {n:,} | {v['exponent_cut']} / {v['first_prime_cube_cut']} | {s['physical_copies']} / {s['raw_omega_at_least_three']} | "+' / '.join(str(s[k]) for k in ('rough','z_clear','anchor_only','wins'))+f" | {v['expanded']['wins']} | {v['additional_oriented_wins_using_third']} | {v['guaranteed_Q_in_LLL_LLH']} |")
    lines+=['','**Five-factor correction.** On a losing y-rough triple hit the quotient m is composite. With X=N+1 the shell product is below X², and each prime factor exceeds X³ᐟ⁸. Six factors are therefore impossible. Dividing the shell product by its four smallest factors puts the greatest factor below √X and hence at most z. Every loss consists of five middle primes counted with multiplicity. The quotient from any selection of three distinct primes exceeds z. If an address has d distinct factors, its fiber therefore contains exactly binom(d,3) triples; d=3,4,5 gives 1,4,10. Each of its pair anchors lies below the P³ cutoff.','',
        'Let Z₅ count physical shell addresses with five distinct middle primes. Then B₃−Q=10Z₅+R_rep, with 0≤R_rep≤4Σ_{y<p≤z}(⌊U/p²⌋−⌊L/p²⌋). Each repeated-source address supplies at most four triples and carries at least one middle square. The upper bound is O(N/(y ln y)+z/ln z)=o(N/ln N), by elementary prime counting and partial summation for Σ1/p². An all-shell B₃ upper can subtract the five-distinct physical credit once its pointwise lower bound is available. The separate singleton and pair budgets charge five-factor addresses according to their own weights.','',
        '| N | Addresses with 3 / 4 / 5 distinct factors | Five-distinct credit | Repeated credit / square bound |',
        '|---:|---|---:|---|']
    for n in NS33:
        v=res['rows'][str(n)]
        lines.append(f"| {n:,} | "+' / '.join(map(str,v['five_middle_fibers']))+f" | {v['five_distinct_credit']} | {v['repeated_credit']} / {v['repeated_upper']} |")
    return lines


def _bil_rect33(a,c,l,r,eta,steps=512):
    # One sixth of the full directed rectangle. Integrate t exactly via a
    # log ratio, then enclose the midpoint remainder of the smooth s-integral.
    scale=1<<86;lower=upper=0;delta=2*eta;ds=(c-a)/steps
    for i in range(steps):
        s=a+ds*Fraction(2*i+1,2);u=1+delta-s
        ratio=r*(u-l)/(l*(u-r));x,y=_single_l33(ratio)
        factor=4*ds/(6*s*u)
        lower+=math.floor(scale*factor*x);upper+=math.ceil(scale*factor*y)
    gap=1+delta-c-r
    second=8/(a*l*gap)*(1/(a*a)+1/(gap*gap))
    error=(r-l)*(c-a)*ds*ds*second/(24*6)
    return Fraction(lower,scale)-error,Fraction(upper,scale)+error


def _bil_regime33(s,eta,kh,kf,tau):
    near=Fraction(1,16);half=Fraction(1,2)
    lo=1-2*eta-near;hi=1+kh+kf
    root_term=(3*s-hi-tau)/2
    inverse_term=(lo-half)/2
    single=min(tau,root_term,inverse_term)/2
    bilinear=min(near,single)/2
    saw=min(kf/2,bilinear)
    saving=min(kh,saw-2*eta)
    assert saving>0 and kh<1 and lo>half
    return dict(larger_minimum=str(s),level_bump=str(eta),small_h_cut=str(kh),
        Fejer_degree=str(kf),van_der_Corput_shift=str(tau),near_cofactor_fraction=str(near),
        phase_amplitude=[str(lo),str(hi)],second_derivative_savings=[str(root_term),str(inverse_term)],
        reciprocal_sum_saving=str(single),bilinear_sum_saving=str(bilinear),
        endpoint_saving=str(saw),total_floor_saving_before_logs=str(saving))


def _bil_level33(n,PQ,eta_den,shrink,y):
    # D <= N^(1/eta_den)*sqrt(N/PQ)/shrink, using monotone integer products.
    m=eta_den//2
    top=math.prod([n]*(m+1));unit=PQ*shrink*shrink
    l,h=0,y+1
    while h-l>1:
        d=(l+h)//2
        if math.prod([d*d*unit]*m)<=top:l=d
        else:h=d
    return max(1,l)


def bilinear_owner33(base,cache):
    from itertools import combinations
    a,b,c,d=Fraction(3,8),Fraction(1,2),Fraction(189,400),Fraction(7,16)
    weak,strong=Fraction(1,512),Fraction(1,256)
    schedule=[
        _bil_regime33(a,weak,Fraction(1,128),Fraction(1,64),Fraction(1,32)),
        _bil_regime33(d,strong,Fraction(1,64),Fraction(1,32),Fraction(1,16))]
    single=[4*t/3 for t in _single_l33(b*(1-c)/(c*(1-b)))]
    raw=_bil_rect33(a,c,a,b,strong)
    remove=_bil_rect33(a,d,a,d,strong);restore=_bil_rect33(a,d,a,d,weak)
    pooled=(single[0]+raw[0]-remove[1]+restore[0],single[1]+raw[1]-remove[0]+restore[1])
    # An independent elementary improvement using only a separated subrectangle.
    x1,x2=d,Fraction(15,32);t1,t2=a,Fraction(27,64)
    gain=(x2-x1)*(t2-t1)*Fraction(4,3)*2*strong/(x2*t2*(1-x1-t1)*(1-x1-t1+2*strong))
    assert gain==Fraction(64,30375) and pooled[1]<Fraction(478,1000)
    rows={};ps=cache['ps']
    for n in NS33:
        row=base['rows'][str(n)];y,z=row['y'],row['z'];ell=row['log']['order']+1
        mid=list(map(int,ps[(ps>y)&(ps<=z)]));units=math.prod(mid)
        def zone(p):
            high=math.prod([p]*400)>math.prod([n+1]*189)
            stronger=math.prod([p]*16)>=math.prod([n+1]*7)
            return high,stronger,p.bit_length()-1
        groups={}
        for p in mid:groups.setdefault(zone(p),[]).append(p)
        cells=[];U=n*(n+2);L=n*n;H=2*n
        for (zg,pp),(zh,qq) in combinations(sorted(groups.items()),2):
            if not(zg[0] and zh[0]):cells.append((zg,zh,[p*q for p in pp for q in qq]))
        for key,pp in groups.items():
            if not key[0] and len(pp)>1:cells.append((key,key,[p*q for p,q in combinations(pp,2)]))
        boxes=[];edges=set()
        for zg,zh,owners in cells:
            assert all(b0 not in edges for b0 in owners)
            edges.update(owners)
            PQ=1<<(zg[2]+zh[2]);den=256 if zg[1] or zh[1] else 512
            weights=1 if zg[0] or zh[0] else 2
            owner_array=np.asarray(owners,np.int64)
            ix,copies=_w4_copies33(owner_array,n,row['phase'])
            inv=sum(units//bb for bb in owners);tapes=[]
            for shrink in (ell*ell,1):
                D=_bil_level33(n,PQ,den,shrink,y)
                alphabet=tuple(map(int,ps[:ps.searchsorted(D,'right')]))
                A,B,_,ch=r32._sel32(alphabet,D)
                scale_loss=Fraction();physical=Fraction();joint=Fraction()
                for h,co in ch.items():
                    address=owner_array*h
                    up,um=np.divmod(U,address);lw,lm=np.divmod(L,address)
                    count=int((up-lw).sum())
                    assert count==int(np.sum(r29.b_pulse_z(copies,h)))
                    exact=count*units*h-H*inv
                    phases=sum((int(v1)-int(v2))*(units//bb) for bb,v1,v2 in zip(owners,lm,um,strict=True))
                    assert exact==phases
                    val=Fraction(co*exact,A*A*units*h)
                    scale_loss+=val;joint+=abs(val);physical+=Fraction(co*count,A*A)
                main=Fraction(H*inv*B,units*A)
                assert scale_loss==physical-main and abs(scale_loss)<=joint
                tapes.append(dict(D=D,active_h=len(ch),placement=r32.bounds32(physical,physical,6),
                                  remainder=r32.bounds32(scale_loss,scale_loss,6),
                                  grouped_absolute=r32.bounds32(joint,joint,6)))
            boxes.append(dict(PQ=PQ,zone1=list(zg),zone2=list(zh),eta_den=den,sixth_units=weights,
                              pair_owners=len(owners),physical_copies=len(ix),thinned=tapes[0],unthinned_control=tapes[1]))
        expected={p*q for p,q in combinations(mid,2) if not(zone(p)[0] and zone(q)[0])}
        assert edges==expected
        rows[str(n)]=dict(boxes=boxes,active_owners=len(edges),physical_copies=sum(v['physical_copies'] for v in boxes))
    return dict(rows=rows,regimes=schedule,upper_coefficient=r32.bounds32(*pooled,places=12),
        midpoint_subintervals=512,separated_rectangle_gain=str(gain),
        rectangle_intervals=[r32.bounds32(*u,places=12) for u in (raw,remove,restore)],
        checks={'two_exact_exponent_budgets':True,'improvement_positive_after_dyadic_logs':True,
                'explicit_rectangle_saving':True,'all_12_direct_phase_replays':len(rows)==12},
        gates={'stricter_all_index_coefficient_below_half':pooled[1]<Fraction(1,2),
               'pair_bilinear_mechanism_already_below_tenth':pooled[1]<Fraction(1,10)})


def bilinear_owner_text33(result):
    ci=result['upper_coefficient']
    lines=['### Bilinear placement lowers the pair cost','',
      'Keep the exact three-witness weights at the rational singleton cut c=189/400. Change the treatment of pair errors. Instead of taking absolute values at each owner pq, sum its signed two-endpoint floor discrepancy over the dyadic p,q rectangle before taking absolute values over h. Write N for the index, L=N², U=N²+2N, P≤p<2P, Q≤q<2Q, H=N/(PQ). The exponent cuts clip these rectangles by separate intervals in each variable. Use a common level D=max(1,min(y,⌊N^η √H/ℓ²⌋)) in each rectangle, with ℓ the factorial-rung parameter. Use η=1/256 when the larger prime exponent is at least 7/16, and η=1/512 otherwise. Finite width factors from the dyadic endpoints are absolute constants. All actual level primes are ≤y, and the cap is eventually inactive since 1/8+1/256<3/8. The singleton estimate is unchanged.','',
      'Here is a uniform elementary difference estimate for a rectangle. Constants in ≪ are independent of N, the rectangle and h. Denote its small-h slack, finite Fourier degree exponent, and differencing exponent by κ, ν, τ. In increasing larger-prime bands the triples (κ,ν,τ) are (1/128,1/64,1/32) and (1/64,1/32,1/16). Write cₕ=Σ_{[d,e]=h}λ_dλ_e. The standard finite Selberg formula gives |λ_d|≤1: for each supported k≤D/d coprime to d, the distinct entries k t, t|d, occur in G(D) and their sum of reciprocal totients is d/[φ(d)φ(k)]. Hence Σ|cₕ|≤D² and |cₕ|≤τ₂(h)²≤τ₄(h), since (j+1)²≤binom(j+3,3) at a prime power. Ordered divisor grouping gives Σ_{h≤Y}τ₄(h)≤Y(1+ln Y)³ for Y≥1. For h≤H N⁻ᵏᵃᵖᵖᵃ (that is, H/N^κ), the two endpoint error is at most one per owner, giving O(N^(1−κ)(1+ln N)³) per rectangle. An empty small-h range contributes zero.','',
      'For H/N^κ<h≤D² and Fourier frequency 1≤j≤N^ν, use either physical endpoint X=L,U. Write e(t) for the unit phase, equivalently the ordered cosine/sine pair. Let P denote the larger prime scale in the following estimates, interchanging variable names when needed. Both prime indicators are arbitrary separate weights of modulus ≤1, so the proof can retain the exact prime placement. Cauchy–Schwarz over p removes its indicator and bounds the squared exponential sum by O(P) times the sum over q,q′ of absolute sums over consecutive integers p of e(A/p), with A=jX|q−q′|/(h q q′). For |q−q′|≤Q/N^(1/16) there are O(Q²N^(−1/16)+Q) choices; bound each inner sum by O(P). For every remaining pair, F=A/P lies between constant multiples of N^(1−2η−1/16) and N^(1+κ+ν). The estimates also apply to partially filled prime ranges.','',
      'Choose shifts 1≤r≤R=⌊N^τ⌋. Squaring the average of the R shifted copies of the p-sum and expanding gives |S|²/P²≪1/R+Σ_{r≤R}|Sᵣ|/(RP); explicitly extend the sequence by zero, write R S as a sum of sliding windows, and apply Cauchy on O(P+R) windows. The phase of Sᵣ is g(x)=A/(x+r)−A/x. On the surviving interval, |g″| is between fixed constant multiples of λ=rF/P³ by the mean value theorem. For λ≤1, the elementary bound is |Sᵣ|≪P√λ+1/√λ. To see this, discard intervals where g′ is within ε=√λ of an integer, including their boundary unit intervals. Monotonicity and the derivative bounds give O(Pλ+1) intervals of length O(1+ε/λ). On each remaining interval the consecutive differences of g are monotone and stay between consecutive integers by distance ε. Telescoping e(g(n)) against 1/(e(g(n+1)−g(n))−1) bounds its sum by O(1/ε), since the reciprocal has total variation O(1/ε) on one such arc. Combining the counts yields the stated estimate. All asymptotic λ here tend uniformly to zero.','',
      'For larger-prime minimum exponent s₀, the two relative savings in this second derivative test are at least (3s₀−1−κ−ν−τ)/2 and (1−2η−1/16−1/2)/2, using P≤√N. Both exceed τ in each band. Differencing yields |S|/P≪N^(−τ/2). The first Cauchy step including the near q-pairs then gives a bilinear saving of N^(−τ/4). These powers are 1/128 and 1/64 respectively. When summing over an unordered diagonal p,q box, take half the ordered sum and subtract its p=q diagonal. This correction is O(P) per h and is absorbed by the same bound because Q≫N³ᐟ⁸. Distinct clipped categories are disjoint full rectangles.','',
      'To pass to fractional parts including exact integer endpoint hits, take M=⌊N^ν⌋, w=1/√M and the normalized Fejér kernel F_M(t)=(sin(πMt))²/[M(sin(πt))²] on the unit circle. Its integral is one, as follows by expanding the square of the finite geometric sum; the mass at circular distance greater than w is O(1/(Mw)) by |sin πt|≥2·dist(t,ℤ). Expand any arc by w at both ends, convolve its indicator with F_M, and divide by 1 minus that tail bound. This majorizes the original arc even at a closed endpoint. Its zero Fourier coefficient is at most the original length plus O(w+1/(Mw)); the nonzero coefficients are O(1/j) for 1≤j<M by integrating a single harmonic over the expanded arc. Applying the same argument to the complement gives the lower bound for arbitrary open/closed choices. Integrating the arc discrepancies for the positive point set j=1 addresses X/(hpq) gives the discrepancy of Σ{X/(hpq)} from half the number of owners. Thus the two physical endpoints together have discrepancy O(PQ N^(−σ)ln N), where σ=min(ν/2,τ/4) equals 1/128 or 1/64.','',
      'Summing over large h costs at most D²≪H N^(2η). The result is O(N^(1−σ+2η)ln N) per rectangle. Together with the small-h estimate it saves respectively at least 1/256 and 1/128 of a power before logarithms; O((ln N)²) rectangles still give o(N/ln N). This proof uses cancellation along the physical quotient phases with their native prime weights and needs no distribution assumption for these primes.','',
      'Put a=3/8, b=1/2, d=7/16. For a product rectangle define J_η(I,J)=(1/6)∫_{I×J}4 ds dt/[st(1+2η−s−t)]. The low/low triangle weight 1/3 becomes 1/6 on its full square; the low/high rectangle already has weight 1/6. Their union is [a,c]×[a,b]. The unconditional coefficient is bounded above by the singleton cost (4/3)ln(b(1−c)/(c(1−b))) plus J₁⁄₂₅₆([a,c],[a,b])−J₁⁄₂₅₆([a,d],[a,d])+J₁⁄₅₁₂([a,d],[a,d]). All active denominators are separated from zero. WP1 gives the integrals by box approximation. The reciprocal sum on excluded diagonals is O(1/y). The log expression integrates one variable exactly; a 512-subinterval directed midpoint rule in s uses |∂²K/∂s²|≤8(1/a²+1/g²)/(a l g) on [a,c]×[l,r], g=1+2η−c−r. The resulting integral lies in ['+ci[0]+', '+ci[1]+'].','',
      'A separate rational lower bound on the improvement uses only the weight-1/3 ordered rectangle s∈[7/16,15/32], t∈[3/8,27/64]. Its gain density is (4/3)·2η/[st(1−s−t)(1−s−t+2η)] with η=1/256. Taking the largest possible factors in the denominator gives total gain at least 64/30375 over the earlier singleton bound.','',
      '| N | Active pair owners | Dyadic/category rectangles | Physical cofactor copies | Maximum thinned / control level |',
      '|---:|---:|---:|---:|---|']
    for n in NS33:
        v=result['rows'][str(n)];bs=v['boxes']
        levels=[max(q[k]['D'] for q in bs) for k in ('thinned','unthinned_control')]
        lines.append(f"| {n:,} | {v['active_owners']} | {len(bs)} | {v['physical_copies']} | {levels[0]} / {levels[1]} |")
    lines+=['','The numerical controls reconstruct both endpoint remainders for every active rectangle and h. They independently count h-divisible cofactors by the earlier #013 chart and #016 pulses, then verify that the exact square-minus-main equals the signed phase sum. At these finite indices the thinned levels can be much smaller than their power-law scale. The proof of the improved coefficient uses the uniform difference estimate above.']
    return lines


# DRIVER33

def _head_sums33(primes, degree):
    e=[Fraction(1)]+[Fraction(0) for _ in range(degree)]
    for p in primes:
        for j in range(degree,0,-1):
            e[j]+=e[j-1]/p
    return e


def _head_variance33(primes, width, clear, e):
    # Two distinct physical slots cannot share a middle product above their distance.
    product=1
    maximum_shared=0
    for p in sorted(primes):
        product*=p
        if product>=width:
            break
        maximum_shared+=1
    diagonal=sum(math.comb(k,3)*math.comb(3,6-k)*e[k] for k in range(3,7))
    off=Fraction()
    product=1
    for k in range(1,min(3,maximum_shared)+1):
        product*=primes[k-1]
        off+=math.comb(maximum_shared,k)*e[3-k]*e[3-k]/product
    var=clear*(diagonal-e[3]*e[3])+clear*(clear-1)*off
    return diagonal,off,maximum_shared,var


def _head_small_control33():
    """Exhaust the conditional law on one small full wave with the 2-arm already fixed."""
    middle=[3,5,7,11];H=24;period=math.prod(middle);head=2
    mu=_head_sums33(middle,6)
    records=[]
    for r in range(head):
        L=r+head*np.arange(period,dtype=np.int64)
        score=np.zeros(period,dtype=np.int64)
        for slot in range(1,H+1):
            if r29.b_pulse_z(r+slot,head):
                continue
            count=sum(r29.b_pulse_z(L+slot,p) for p in middle)
            score+=count*(count-1)*(count-2)//6
        mean=Fraction(int(score.sum()),period)
        var=Fraction(int(np.dot(score,score)),period)-mean*mean
        _,_,_,bound=_head_variance33(middle,H,H//2,mu)
        assert mean==H//2*mu[3] and 0<var<=bound
        # Independent pair intersections, counting compatible slots modulo the shared sources.
        slots=[j for j in range(1,H+1) if (r+j)%2]
        subs=[set(middle)-{p} for p in middle]
        moment=Fraction()
        for a in subs:
            for b in subs:
                shared=math.prod(a&b);joint=math.prod(a|b)
                moment+=Fraction(sum(r29.b_pulse_z(i-j,shared) for i in slots for j in slots),joint)
        assert moment-mean*mean==var
        records.append(dict(head_residue=r,wave_lifts=period,histogram=sorted(Counter(score.tolist()).items()),
                            mean=str(mean),variance=str(var),variance_cap=str(bound)))
    return records


def diagonal_species33(base,cache):
    """Remove weighted triple hits with a certified two-factor split near the square."""
    rows={}
    for sn,row in base['rows'].items():
        n=int(sn);state=cache['rows'][n];y=row['y'];U=r30.folded30(n)[0]+n+n
        ps=cache['ps'];middle=ps[(ps>y)&(ps<=row['z'])]
        largest=int(middle[-1])*int(middle[-2])
        owners=np.arange(largest+1,n+1,dtype=np.int64)
        ix,v=_w4_copies33(owners,n,row['phase'])
        cap=r30.folded30(y)[1]
        allowed=(v>largest)&(v<=cap)&(owners[ix]<=cap)
        protected=np.unique(owners[ix[allowed]]*v[allowed])
        assert n+2<=cap and np.isin([U-n,U],protected).all()
        x=state['a'][state['hit_idx']]*state['m']
        dead=np.isin(x,protected)
        assert not np.any(dead&state['rough'])
        end=state['m'][dead];credits={}
        for tag,(A,_,lam,_) in state['charts'].items():
            amp=np.full(len(end),A,dtype=object)
            for s,w in lam.items():
                if s!=1:
                    amp+=w*r29.b_pulse_z(end,s).astype(object)
            credit=Fraction(int(np.dot(amp,amp)),A*A)
            bound=Fraction(row['levels'][tag]['upper'])-credit
            assert row['B3']<=bound and credit>=0
            credits[tag]=dict(removed=str(credit),upper=str(bound))
        rows[sn]=dict(largest_distinct_pair=largest,upper_arm_cap=cap,
                      protected_addresses=len(protected),overlapping_triple_rows=int(dead.sum()),
                      upper_endpoint_triple_rows=int((x==U).sum()),head_clear_protected_triple_rows=0,
                      credits=credits)
    return rows


def diagonal_text33(rows):
    r=rows['1000000'];v=r['credits']['3/8']
    return ['### A physical exclusion at the quadratic endpoints','',
        'Let b_max be the product of the two largest distinct middle primes and assume there are at least three. If an address x=uv in this shell has b_max<u,v≤y³, it contributes zero to B₃. Indeed a B₃ hit would make x and both arms y-clear. Each arm then has at most two prime factors with multiplicity, because three factors strictly above y would have product above y³. An arm containing two distinct middle primes would equal their product, at most b_max. Together the two arms can therefore contain at most two distinct middle primes. The definition of B₃ requires three. This also covers a prime square on either arm.',
        '', 'In particular b_max<N. Whenever N+2≤y³ the two physical addresses N(N+1) and N(N+2) are excluded. The lower square N² also has no middle triple: a squarefree triple dividing N² must divide N, and every middle triple exceeds N on this stage. On the upper endpoint a prime source strikes exactly when it divides N or N+2. The generator enumerates protected addresses by earlier factors b_max<u≤N with the shared factorial carry, deduplicates their physical products, and joins them to the triple wave. Their weighted amplitudes may be positive. Removing their exact square weights is a pointwise improvement of the B₃ majorant on every shell where they occur.',
        '',f"At N=1,000,000 the two-largest-distinct product is {r['largest_distinct_pair']:,}. This certifies {r['protected_addresses']:,} addresses; {r['overlapping_triple_rows']} weighted triple incidences there all fail the head test. The θ=3/8 credit is {_n33(v['removed'],5)}, leaving an upper bound of {_n33(v['upper'],5)}. The receipt gives the credit at every one of the 84 shell-level cells. An all-index positive lower bound of normalized size for that credit is open."]


def _head_chart_counts33(owners, largest, row, small, size):
    indices,v=_w4_copies33(owners,row['N'],row['phase'])
    live=np.ones(len(v),dtype=bool)
    for p in small:
        live&=r29.b_pulse_z(v,int(p))==0
    return np.bincount(largest[indices[live]],minlength=size).tolist()


def _whole_head_adversary33(n,row,work,head,middle,tables):
    """Keep both edges and all within-window head strikes fixed at their native phases."""
    H=n+n
    L=r30.folded30(n)[0]
    witness=work['prime']
    products=work['a'][work['hit_idx'][witness]]
    offsets=np.unique(products*work['m'][witness]-L)
    assert len(offsets)==row['Q'] and np.all((0<offsets)&(offsets<=H))
    score=np.zeros(len(offsets),dtype=np.int64)
    for p in middle:
        score+=tables[p][(-offsets)%p]>=0
    j=int(offsets[np.argmax(score)])
    chosen=[p for p in middle if tables[p][(-j)%p]>=0]
    assert len(chosen)==int(score.max()) and len(chosen)>=3
    residues=[(p,n%p) for p in head]
    residues.extend((p,int(tables[p][(-j)%p]) if p in chosen else 0) for p in middle)
    root,period=_phase_crt33(residues)
    root+=period
    square=r30.folded30(root)[0]
    head_period=math.prod(head)
    assert (root-n)%head_period==0 and (square-L)%head_period==0
    assert all(not r29.b_pulse_z(L+j,p) for p in head)
    assert [p for p in middle if r29.b_pulse_z(square+j,p)]==chosen

    # Enumerate every physical middle triple copy by the first positive offset on
    # its row. For fixed head phase, d|((R²+i)/a) iff d|(N²+i) for every chart d.
    stage=mark=1
    while mark*(stage+1)<=square:
        stage+=1
        mark*=stage
    wave,slot=divmod(square,mark)
    multiplicities=Counter()
    for a in work['a'].tolist():
        rem=(wave*(mark%a)+slot)%a
        for off in range(a-rem,H+1,a):
            multiplicities[off]+=1
    forced=math.comb(len(chosen),3)
    assert multiplicities[j]==forced
    place=np.array(sorted(multiplicities),dtype=np.int64)
    frequency=np.array([multiplicities[int(i)] for i in place],dtype=object)
    native_address=L+place
    levels={}
    for tag,(scale,_,weights,unions) in work['charts'].items():
        assert max(unions)*math.prod(middle[-3:])<=square+H
        amp=np.full(len(place),weights[1],dtype=object)
        for d,weight in weights.items():
            if d>1:
                assert head_period%d==0
                amp[r29.b_pulse_z(native_address,d)!=0]+=weight
        assert amp[place.searchsorted(j)]==scale
        main=Fraction(row['levels'][tag]['main'])
        value=Fraction(int(np.dot(frequency,amp*amp)),scale*scale)
        assert value>=forced
        levels[tag]=dict(physical_weight=str(value),reachable_main=str(main),signed_residual=str(value-main))
    return dict(head_period=head_period,head_sources=len(head),offset=j,eligible_native_offsets=len(offsets),
                chosen=chosen,forced_triples=forced,root=root,period=period,factorial_grid=[stage,mark,wave,slot],
                occupied_addresses=[[int(i),multiplicities[int(i)]] for i in place],levels=levels)


def _locked_chart_mass33(n,row,work,middle,tables):
    """Account for the native Selberg square on offsets lacking enough quadratic roots."""
    H=n+n
    L=r30.folded30(n)[0]
    Z=r20.split20(n,9,16)
    band=[p for p in middle if p<=Z]
    k=len(band)
    assert k>0
    slots=np.arange(1,H+1,dtype=np.int64)
    count=np.zeros(H,dtype=np.int16)
    rho=Fraction()
    for p in band:
        cycle=tables[p][(-np.arange(1,p+1,dtype=np.int64))%p]>=0
        assert int(cycle.sum())==(p+1)//2
        count+=np.resize(cycle,H)
        rho+=Fraction(p+1,2*p)
    first=int(count.sum())
    second=int(np.einsum('i,i->',count,count,dtype=np.int64))
    moment=second-2*rho*first+H*rho*rho
    bound=H*k+k*(k-1)*Z*Z
    bad=slots[4*count<k]
    assert 0<=moment<=bound and len(bad)*k*k<=16*moment
    physical=L+bad
    levels={}
    for tag,(scale,B,weights,unions) in work['charts'].items():
        assert max(map(abs,weights.values()))<=scale
        total=sum(c*((L+H)//h-L//h) for h,c in unions.items())
        assert abs(total-H*B*scale)<=sum(map(abs,weights.values()))*sum(map(abs,weights.values()))
        amp=np.full(len(bad),weights[1],dtype=object)
        for d,w in weights.items():
            if d>1:
                amp[r29.b_pulse_z(physical,d)!=0]+=w
        debit=int((amp*amp).sum())
        good=Fraction(total-debit,scale*scale)
        assert total>debit>=0
        levels[tag]=dict(head_mass=str(Fraction(total,scale*scale)),bad_mass=str(Fraction(debit,scale*scale)),
                         good_average_per_native_slot=str(good/H))
    return dict(Z=Z,band_sources=k,bad_offsets=len(bad),centered_moment=str(moment),moment_upper=bound,levels=levels)


def locked_adversary33(base,cache):
    """Force a common #016 hit on square lowers, keeping the native small root residues."""
    report={}
    for sn,row in base['rows'].items():
        n=int(sn);H=2*n;z=row['z'];ps=cache['ps']
        head=ps[ps<=row['y']].tolist();middle=ps[(ps>row['y'])&(ps<=z)].tolist()
        fixed=[];W0=1
        for p in head:
            if W0*p>z:
                break
            W0*=p;fixed.append(p)
        first=(1-r30.folded30(n)[0])%W0 or W0
        allowed=np.arange(first,H+1,W0,dtype=np.int64)
        scores=np.zeros(len(allowed),dtype=np.int64);tables={}
        for p in middle:
            v=np.arange(p,dtype=np.int64);tri=v*(v-1)//2
            roots=np.full(p,-1,dtype=np.int64);roots[(tri+tri+v)%p]=v
            scores+=roots[(-allowed)%p]>=0;tables[p]=roots
        j=int(allowed[int(np.argmax(scores))]);target=int(scores.max())
        chosen=[p for p in middle if tables[p][(-j)%p]>=0]
        assert len(chosen)==target and 4*target>=len(middle) and len(allowed)>=max(middle)
        residues=[(p,n%p if p in fixed else int(j%p==0)) for p in head]
        residues+=[(p,int(tables[p][(-j)%p]) if p in chosen else 0) for p in middle]
        root,period=_phase_crt33(residues);root+=period
        square=r30.folded30(root)[0];x=square+j
        assert (root-n)%W0==0 and (x-1)%W0==0
        assert all(r29.b_pulse_z(x,p)==0 for p in head)
        assert [p for p in middle if r29.b_pulse_z(x,p)]==chosen
        stage=mark=1
        while mark*(stage+1)<=x:
            stage+=1;mark*=stage
        wave,slot=divmod(x,mark)
        a=math.prod(chosen[:3]);q0,r0=divmod(mark,a)
        carry,rem=divmod(wave*r0+slot,a);m=wave*q0+carry
        assert len(chosen)>=3 and x==a*m and rem==0 and wave*mark+slot==x
        rows=math.comb(len(chosen),3);errs={}
        for tag,ch in cache['rows'][n]['charts'].items():
            assert max(ch[3])*math.prod(middle[-3:])<=square+H
            main=Fraction(row['levels'][tag]['main']);errs[tag]=str(rows-main)
        report[sn]=dict(locked_prefix=W0,fixed_head_sources=fixed,allowed_offsets=len(allowed),offset=j,
            middle_sources=len(middle),simultaneous_middle=chosen,native_width=H,root=root,period=period,
            grid_at_common_hit=[stage,mark,wave,slot,a,m,rem],triple_credit_at_one_address=rows,
            positive_remainder_lower=errs,
            full_head=_whole_head_adversary33(n,row,cache['rows'][n],head,middle,tables),
            full_head_mass=_locked_chart_mass33(n,row,cache['rows'][n],middle,tables))
    return report


def locked_text33(records):
    r=records['1000000'];prefix_floor=math.floor(Fraction(r['positive_remainder_lower']['3/8']))
    full=r['full_head']
    text=['### Adversarial square lowers with preserved small-prime phases at every scale','',
        'The large positive fixed-width residual has an all-index construction. Let K be any squarefree head modulus ≤z, and require the new root R≡N mod K. Choose offsets j≡1−N² mod K in [1,2N]. There are at least ⌊2N/K⌋≥z of them. Modulo any middle prime p the progression cycles through all residues. At least a quarter of its length has −j a quadratic residue: every full cycle contains (p+1)/2 such positions, and ⌊k/p⌋≥k/(2p) for k≥p. Averaging over j supplies one offset admitting square roots for at least one quarter of the middle sources. This uses the finite quadratic residue counts.',
        '', 'For each of the selected primes impose R²≡−j mod p. On the fixed head use R≡N, giving R²+j≡1 mod K. For every other head prime choose R≡0 when p does not divide j and R≡1 otherwise. Combine the residues inside the complete prime-product chart and lift the root by its period. The #013 grid then puts x=R²+j in the translated width 2N; x clears the full head and every triple of selected middle primes fires at x. All their divisor-square amplitudes equal one. Lift far enough that every chart modulus is reachable. For each level, R* is at least binom(number selected,3)−M. Elementary prime-count bounds from the factorial estimates give ≫√N/ln N middle sources, so the forced physical credit grows at least as fast as a positive multiple of N³ᐟ²/(ln N)³. This disproves any O(N/ln N) signed upper bound on all frozen-width square translates, even when the requested small-prime root phases are preserved.',
        '',f"At N=1,000,000 the construction preserves the actual root modulo {r['locked_prefix']}, uses offset {r['offset']:,}, and forces {len(r['simultaneous_middle'])} of the {r['middle_sources']} middle primes at one head-clear address. It gives {r['triple_credit_at_one_address']:,} distinct triple incidences there. The exact lower bound in the receipt exceeds {prefix_floor:,} at θ=3/8. The translated square uses width 2N. Its native shell would use width 2R and a new prime alphabet. In the original native shell, x≤N²+2N limits its middle factors to five with multiplicity for large N.",
        '', 'A second finite control fixes R≡N modulo the product of every prime through y. This preserves both edge residues and the entire head-strike sequence at every slot i. Among the offsets of already reconstructed Q witnesses, choose one admitting the most middle quadratic roots. Impose them, then reconstruct all occupied triple offsets of the translated clip on its own factorial grid. Each head divisor d is coprime to its middle triple a. Hence on a physical hit, d divides (R²+i)/a precisely when it divides N²+i. This gives the exact signed R* of the whole translated clip. The seeds exist on each of the twelve measured shells. The construction with arbitrary K≤z above also supplies an asymptotic statement without a seed.',
        '',f"On the N=1,000,000 chart this fixes all {full['head_sources']} head primes and selects {len(full['chosen'])} middle primes at offset {full['offset']:,}. They contribute {full['forced_triples']:,} triples at that slot. The full signed residual at θ=3/8 is approximately {_n33(full['levels']['3/8']['signed_residual'],6)}. The receipt retains its exact rational value, every occupied offset and the multiplicity at each one.",
        '', '| N defining the chart | Head sources fixed | Native candidates | Middle sources forced | Triple credit | Full translated signed R* at θ=3/8 |',
        '|---:|---:|---:|---:|---:|---:|']
    for sn,rec in records.items():
        s=rec['full_head']
        text.append('| '+' | '.join(map(str,[sn,s['head_sources'],s['eligible_native_offsets'],len(s['chosen']),
             s['forced_triples'],_n33(s['levels']['3/8']['signed_residual'],5)]))+' |')
    text+=['','**Every sufficiently large native index admits a large signed residual on a translated square with its entire head fixed.** Fix a chart level 0<θ≤3/8, write H=2N and set Z=⌊N⁷ᐟ¹⁶⌋. There are k≫Z/ln N middle primes p≤Z by the elementary factorial estimates and y=O((N+1)³ᐟ⁸). On the native offsets 1≤j≤H, let Iₚ(j) indicate that −j is a square residue modulo p, including zero. Its complete-period mean is ρₚ=(p+1)/(2p). For distinct p,q the product of the two centered indicators sums to zero in every complete pq period by counting the residue pairs. A partial period has absolute sum at most pq. Summing diagonal and off-diagonal terms gives',
        '', '    Σⱼ (Σₚ(Iₚ(j)−ρₚ))² ≤ Hk + k(k−1)Z².',
        '', 'Since Σρₚ≥k/2, at most 16(H/k+Z²) slots have fewer than k/4 available middle roots. Call these the deficient offsets. This is O(N⁷ᐟ⁸+N⁹ᐟ¹⁶ ln N).',
        '', 'For the native address N²+j let A_D(j)=Σ_{d|N²+j}λ_d. Its total squared amplitude over all j is H/G(D)+O((Σ|λ_d|)²)=H/G(D)+O(D²). This follows by summing the two endpoint floors at the union of each divisor pair. Also |λ_d|≤1: in G(D), retain all products vt with v≤D/d, (v,d)=1 and t dividing the squarefree d. The weights sum to [d/φ(d)]G_d(D/d), the numerator of |λ_d|. Thus |A_D(j)|≤τ(N²+j). For every fixed ε>0, τ(x)≤Cε xᵋ follows directly from the exact prime depths: e+1≤2ᵉ≤pᵋᵉ for sufficiently large p, and for each of the finitely many smaller p the ratios (e+1)/pᵋᵉ are bounded. Taking ε=1/64 gives |A_D(j)|²≪N¹ᐟ¹⁶ throughout the native shell. The total squared amplitude on deficient offsets is O(N¹⁵ᐟ¹⁶+N⁵ᐟ⁸ ln N)=o(N/ln N). Since D²≤(N+1)³ᐟ⁴ and G(D)≍ln N, some nondeficient native offset has squared amplitude ≫1/ln N.',
        '', 'Preserve R≡N at every head prime and impose R²≡−j at all available middle primes from the band. Lift R through that factorial coset until every ah is reachable. At R²+j the amplitude squared for each of the resulting middle triples equals |A_D(j)|² by coprimality. The other slots have nonnegative weight. Subtracting the native main term H e₃/G(D)=O(N/ln N) gives a translated R*≫N²¹ᐟ¹⁶/(ln N)⁴ at this level. The choice of j may depend on θ. The proof allows a head strike at this offset if its Selberg amplitude is positive. Its control concerns width 2N, with both edges and every head slot at their native residues.',
        '', 'A positive proportion of native indices in each sufficiently large dyadic block admit fully head-clear offsets for this construction. The central-binomial lower bound gives ψ(t)≥(ln 2)t−O(ln t). WP1 gives ϑ(t)≤2t, and higher powers total O(√t ln t). Thus ϑ(4X²)−ϑ(X²)≫X². These primes lie in the X native shells with X≤N<2X and give ≫X²/ln X offsets. Across all these shells the deficient offsets total O(X¹⁵ᐟ⁸+X²⁵ᐟ¹⁶ ln X)=o(X²/ln X). Each shell has O(X/ln X) head-clear slots by its single head divisor-square bound at level ⌊N¹ᐟ⁴⌋. Summing shows that ≫X shells each have ≫X/ln X nondeficient offsets that were native primes. At any one the amplitude is one for every chart. A common CRT lift forces a fully head-clear B₃ contribution ≫N²¹ᐟ¹⁶/(ln N)³ at that slot and the same lower order for the translated R* at all seven levels. The translated root has different native width and cutoffs.',
        '', 'The receipt replays the centered second moment and the good and deficient squared-amplitude masses on all 12 source shells at all seven levels. Both estimates count physical integer slots.']
    return text


def _head_single_constant33():
    # Positive decreasing integrand, enclosed by endpoint Riemann sums.
    a,b=Fraction(3,8),Fraction(1,2)
    count=1024;step=(b-a)/count
    lower=upper=Fraction()
    for j in range(count+1):
        s=a+j*step
        ratio=b/s
        l,h=r30.log_ratio30(ratio.numerator,ratio.denominator)
        simple=2*step/(s*(1-s))
        if j>0:
            lower+=simple*Fraction(l*l,r30.SCALE30*r30.SCALE30)
        if j<count:
            upper+=simple*Fraction(h*h,r30.SCALE30*r30.SCALE30)
    return r26._i26_out((lower,upper),12)


def head_phase_pre33(base,cache):
    entries={}
    for sn,row in base['rows'].items():
        n=int(sn);H=2*n
        work=cache['rows'][n];primes=cache['ps'];y=row['y'];z=row['z']
        small=primes[primes<=y];middle=primes[(primes>y)&(primes<=z)]
        mid=middle.tolist();m=len(mid);e=_head_sums33(mid,6)
        R=row['head_y']
        first=_head_chart_counts33(middle,np.arange(m),row,small,m)
        i,j=np.triu_indices(m,1)
        second=_head_chart_counts33(middle[i]*middle[j],j,row,small,m)
        third=np.bincount(middle.searchsorted(work['triples'][work['hit_idx'][work['rough']],2]),minlength=m).tolist()
        tail=[None]*(m+1);tail[-1]=[Fraction(1),Fraction(0),Fraction(0),Fraction(0)]
        for t in range(m-1,-1,-1):
            nxt=tail[t+1]
            tail[t]=[Fraction(1)]+[nxt[k]+nxt[k-1]/mid[t] for k in (1,2,3)]
        assert tail[0][3]==e[3]==Fraction(row['e3'])
        counts=[R,0,0,0];changes=[];parts=[Fraction() for _ in range(3)]
        previous=R*e[3];proxy1=proxy2=Fraction()
        for t,p in enumerate(mid):
            new=[first[t],second[t],third[t]]
            pieces=[(new[k]-Fraction(counts[k],p))*tail[t+1][2-k] for k in range(3)]
            parts=[x+y for x,y in zip(parts,pieces,strict=True)]
            counts=[R]+[counts[k+1]+new[k] for k in range(3)]
            expectation=sum(counts[k]*tail[t+1][3-k] for k in range(4))
            assert expectation==previous+sum(pieces)
            changes.append([p,*new,str(expectation),*[str(v) for v in pieces]])
            previous=expectation
            proxy1+=new[0]*tail[t+1][2];proxy2+=new[1]*tail[t+1][1]
        assert previous==row['B3'] and R*e[3]+parts[0]==proxy1 and proxy1+parts[1]==proxy2
        assert proxy2+parts[2]==row['B3']
        diagonal,off,kmax,var=_head_variance33(mid,H,R,e)
        highest=work['charts']['3/8'];A,B,lambdas,_=highest
        Rcap=min(H,math.floor(Fraction(H*B,A)+Fraction(sum(map(abs,lambdas.values())),A)*Fraction(sum(map(abs,lambdas.values())),A)))
        assert R<=Rcap
        _,_,_,vmax=_head_variance33(mid,H,Rcap,e)
        target=Fraction(n*row['log']['unit'],10*row['log']['ln_ticks'][1])
        def upper_tail(clear,V):
            delta=target-clear*e[3]
            return V/(V+delta*delta) if delta>0 else Fraction(1)
        entries[sn]=dict(head_clear=R,uniform_head_cap=Rcap,mean=str(R*e[3]),var_upper=str(var),
            largest_common_source_count=kmax,union_diagonal=str(diagonal),off_diagonal=str(off),
            fixed_head_bad_fraction_upper=str(upper_tail(R,var)),
            any_head_bad_fraction_upper=str(upper_tail(Rcap,vmax)),
            actual_square_debit_minus_phase_mean=str(row['B3']-R*e[3]),
            successive_arm_totals=list(map(str,parts)),after_one=str(proxy1),after_two=str(proxy2),
            ascending_reveals=changes)
    return dict(rows=entries,finite_lift_controls=_head_small_control33(),
                one_prefix_upper=_head_single_constant33())


def head_phase_text33(data):
    lines=['### Holding the entire small-prime phase fixed','',
        'Set W₀ to the product of the primes through y and W₁ to the product of the middle primes. Fix a lower endpoint modulo W₀, including the actual residue N² mod W₀. Its H=2N slots contain a fixed set J of R head-clear positions. Run over the W₁ offsets L₀+tW₀. They form one complete set of middle phases inside the factorial grid, since W₀ and W₁ have disjoint prime sources and W₀W₁ divides z!. The test uses the original H, cutoffs, carrier and source roles at every such copy. A generic copy can have a different absolute address from the square shell that supplied the chart.',
        '', 'On each copy count all physical y-clear triple incidences F=Σ_{j∈J} binom(number of middle sources striking L+j,3). At L=N² this is B₃. The conditional mean over the full wave is exactly R e₃ because each triple fires on one copy per period a. At D=min(y,⌊(N+1)³ᐟ⁸⌋) the finite head divisor-square certificate gives R≤H/G(D)+(Σ|λ|)² uniformly in the fixed phase. The second term is ≤D². With c₀=(16/3)ln³(4/3)/6≈0.021163421112457, WP1 gives conditional mean ≤(c₀+o(1))N/ln(N+1) uniformly over every choice of head phase.',
        '', 'There is also a conditional variance bound for every phase of the entire head. Put eₖ=Σ1/(p₁⋯pₖ) over sorted distinct middle primes and T_A=Σ_{k=3}⁶ binom(k,3)binom(3,6−k)eₖ. For a single slot T_A is its exact second moment: a pair of triples fires once per period equal to their union product. For distinct slots i,j, triples a,b can coincide only when their shared prime product g divides i−j. Coprime triples contribute zero covariance. If g has k shared sources, summing the compatible joint probabilities for these sources costs at most e_{3−k}²/g. The absolute difference |i−j| is below H. If k₀ is the most distinct middle sources whose smallest product is below H, there are at most binom(k₀,k) such groups, each of product at least p₁⋯pₖ. Thus, with V₀=Σ_{k=1}^{min(3,k₀)}binom(k₀,k)e_{3−k}²/(p₁⋯pₖ),',
        '', '    Var(F | head) ≤ R(T_A−e₃²) + R(R−1)V₀.',
        '', 'For sufficiently large N, k₀≤2, V₀=O(1/y), and T_A=O(1). Cantelli’s inequality now bounds the fraction of lifts exceeding any fixed c N/ln(N+1), c>c₀, by O_c(ln N/N+1/y), uniformly in the entire head phase. This is a bound on the number of exceptional physical copies. The one designated square copy has to be located among those copies. The small complete-wave control enumerates every lift and checks the second moment independently from compatible slot pairs.',
        '', 'Fix middle residues in ascending prime order, at each step choosing the actual square phase. After t exposures let Aₖ(t) count intersections of k exposed primes on J and let eⱼ(t) be the reciprocal elementary sums of the remaining primes. The exact conditional expectation after each choice is Eₜ=Σ_{k=0}³ Aₖ(t)e_{3−k}(t). Adding p advances E by Σ_{k=0}²[ΔA_{k+1}−Aₖ(t−1)/p]e_{2−k}(t). The square-grid calculation builds each intersection from its earlier cofactor clip. Grouping these three signed terms separately gives the following exact intermediate values. P₁ counts each single hit at p with the remaining two-prime harmonic mass and P₂ counts a pair ending at q with its remaining one-prime harmonic mass. The last difference B₃−P₂ is the measured placement of the third larger source.',
        '', '| N | Head-clear slots | Full-wave mean | P₁ | P₂ | Actual B₃ | Conditional upper fraction at 0.10 |',
        '|---:|---:|---:|---:|---:|---:|---:|']
    for n,r in data['rows'].items():
        actual=Fraction(r['after_two'])+Fraction(r['successive_arm_totals'][2])
        lines.append('| '+' | '.join([n,str(r['head_clear']),_n33(r['mean'],3),_n33(r['after_one'],3),_n33(r['after_two'],3),
            str(actual),_n33(r['fixed_head_bad_fraction_upper'],7)])+' |')
    lines+=['','P₁ also has a pointwise all-index upper bound. At each true middle prime p, its head-clear cofactor count is bounded by the singleton Selberg square with Dₚ=⌊√(N/p)/ℓ²⌋ as in WP4, with ℓ the factorial successor rung. Multiplication by the bounded tail e₂ preserves the o(N/ln N) floor error. WP1 bounds that tail uniformly by one half of (ln((1/2)/s)+O(1/ln N))² for s=ln p/ln N. The resulting upper coefficient is 2∫_{3/8}^{1/2}ln²((1/2)/s) ds/[s(1−s)], enclosed here in ['+', '.join(data['one_prefix_upper'])+']. The integrand decreases, so left and right endpoint sums on rational cells certify the enclosure. This gives a pointwise target directly on the physical first/second and second/third source increments. A uniform upper bound on B₃−P₁ with coefficient strictly below 0.10 minus this upper endpoint suffices for Q.']
    return lines


def archived33():
    pins,archives=r32.archived32()
    path,=RESEARCH.glob('Run32_UniversalAllScale*/receipt*.json')
    raw=path.read_bytes()
    digest=r21.sha21(raw)
    assert digest=='2367995e9f8e8fe0106fb91710fb05ef3b5d2f499f7e49052e18f8b46998e6b7'
    prior=json.loads(raw);val=prior['results'];canon=r21.sha21(r21.json21(val))
    assert prior['all_checks_ok'] and canon==prior['results_sha256']=='117b5332ea6e81944ebdced757e8b5a26801e649e783d582b47355e74354ed29'
    assert r21.sha21(r21.json21(val['pre']))==val['prospective_seal']=='a4af7957952ff385efe459b71b9c290a067f30122c792bea0d40717376b90b2c'
    pins[str(path.relative_to(ROOT))]=[digest,canon]
    archives['Run32']=val
    assert set(archives)=={'Run16B',*('Run'+str(i) for i in range(25,33))}
    return pins,archives


def independent33(shells,cache):
    """Forward prime-source ranks and individual class/rank baselines after sealing."""
    nclass=nh=0
    reachable_switches=0
    for n in NS33:
        z=shells[str(n)];w=cache['rows'][n];ps=cache['ps']
        width=n+n;lower=n*n;upper=lower+width
        for j,c in enumerate(z['classes']):
            prods=np.sort(w['a'][w['classes']==j])
            src=ps[ps.searchsorted(z['z'],'right'):ps.searchsorted(c['cap'],'right')]
            q=prods.searchsorted(upper//src,'right')-prods.searchsorted(lower//src,'right')
            assert int(q.sum())==c['Q']
            nclass+=1
        # Fix a and a genuine supported union h, cross the first square shell
        # with a positive potential rank, and compare every clipped discrepancy.
        last_chart=sorted(w['charts']['3/8'][3])
        for i in (0,len(w['a'])//2,len(w['a'])-1):
            a=int(w['a'][i]);p1,_,p3=w['triples'][i].tolist()
            prev=int(ps[int(ps.searchsorted(p1))-1])
            h=min(last_chart,key=lambda v:abs(v*a-upper))
            first=math.isqrt(a*h)
            index=[b for b in range(max(2,first-4),first+5)
                   if p3*p3<=b and r20.mul_int20(b+1,3)<=r20.mul_int20(prev,8)]
            ix=[b for b in index if a*h<=b*b+2*b]
            if not ix or len(ix)==len(index):
                continue
            assert ix==list(range(ix[0],ix[-1]+1))
            hh=a*h
            count=sum((b*b+2*b)//hh-(b*b)//hh for b in ix)
            assert count==((ix[-1]+1)*(ix[-1]+1))//hh-ix[0]*ix[0]//hh
            delta=Fraction(count)-sum((Fraction(2*b,hh) for b in ix),Fraction())
            assert abs(delta)<=1+Fraction(len(ix),hh)
            reachable_switches+=1
        product,data=_disp_index33(w,ps,z)
        # Independent product-wise baseline and direct ah floor count on every address
        # of a small shell, plus selected placements on the largest shell.
        if n not in (4000,1000000):
            continue
        vec=w['a'] if n==4000 else np.unique(np.concatenate((w['a'][:9],w['a'][-9:])))
        for h in (1,2,6,13,31):
            for a0 in vec:
                a=int(a0);q,rem=divmod(upper,a*h)
                event=(upper//(a*h)-lower//(a*h))
                assert event==int(rem<width) and (event==0 or q>0)
                nh+=1
            if n!=4000:
                continue
            ranks,pos,neg,nhit,_=_disp_mod33(h,n,z,data,product)
            new=[Fraction() for _ in ranks];pos2=neg2=Fraction()
            for a0,j0 in zip(w['a'],w['classes'],strict=True):
                a,j=int(a0),int(j0);k=upper//(a*h);cap=z['classes'][j]['cap']
                hit=k-lower//(a*h);delta=hit-Fraction(width,a*h)
                b=0 if h>cap else 1 if k==0 else 2 if k<=math.isqrt(cap//h) else 3
                new[b]+=delta;pos2+=max(0,delta);neg2+=max(0,-delta)
            assert new==[Fraction(t,product*h) for t in ranks]
            assert pos2==Fraction(pos,product*h) and neg2==Fraction(neg,product*h)
    assert reachable_switches>0
    return dict(forward_class_counts=nclass,literal_placement_controls=nh,rank_bins_direct=True,
                tested_first_reachable_crossings=reachable_switches)


def _n33(value,places=6):
    return format(float(Fraction(value)),'.'+str(places)+'f')


def findings33(result,canonical,full):
    f=result['pre'];shell=f['shell'];dis=f['dispersion'];wp4=f['pair_source'];rows=shell['rows']
    coef=f['single_cover']['rows']['one_third']['coefficient']
    post=result['replay'];counts=[v for r in rows.values() for v in r['levels'].values()]
    below=sum(Fraction(v['norm']['main'][1])+Fraction(v['norm']['grouped'][1])<Fraction(1,10) for v in counts)
    small=sum(Fraction(v['main'])+Fraction(v['group_bound'])<rows[n]['headroom'] for n in rows for v in rows[n]['levels'].values())
    lines=['# Run 33. Legendre triple residual on square shells','',
           f"**The strongest uniform upper coefficient obtained for Q is {coef[1]}** (outward upper endpoint). The one-cut singleton and pair certificate improves the three-pair coefficient 0.56644169, the comparison value 0.689 and the earlier bound 16/3. For a simpler Lean statement, the rational cut 189/400 gives {f['single_cover']['rows']['rational_189_over_400']['coefficient'][1]}. The proof starts with six integer witness weights on every physical prime quadruple. The target coefficient below 0.10 remains open.",
           '',f"The main term alone has limiting coefficient at most {f['factorial']['theta']['3/8']['coefficient'][1]} at θ=3/8. All {below}/84 finite main-plus-grouped bounds fall below 0.10 N/ln(N+1), and {small}/84 fit the measured T−D_true. An all-index argument in §2 shows why this finite success can be misleading: above θ=1/4 the normalized grouped absolute bound is unbounded on a subsequence. The one-sided signed remainder can still be smaller.",
           '', '## Physical carrier and factorial ruler','',
           'For each integer N≥2, the shell is (L,U]=(N²,N²+2N]. It has H=2N addresses. The head ends at z=⌊√N⌋. The cutoff y is the first prime reaching (N+1)³ᐟ⁸ through z, with fallback y=z. A is the set of products of three distinct increasing primes from (y,z]. The four disjoint classes record how many exceed N⁷ᐟ¹⁶. At physical hits L<am≤U, B₃ counts y-clear quotients m and Q counts prime quotients m>z. A prime quotient makes the address and its ordered triple unique. A B₃ incidence retains the middle-triple choice. T counts head-clear addresses and D_true is the incoming-source debit from the earlier cofactor pool.',
           '', 'The evaluator recovers N from the two folded summation blocks as upper−fold−fold=N. It uses the mark F=k!≤U<(k+1)!, with U=tF+r. On divisor a the physical quotient is t⌊F/a⌋+⌊(t(F mod a)+r)/a⌋; its remainder selects the physical copy. Multiplication in the exact product ledger represents integer factors. The EFT pulse ⌊m/h⌋−⌊(m−1)/h⌋ tests each union modulus. The receipt retains example four-coordinate grids and full data to reconstruct all the hits. Integer factorial order and within-wave position together locate the endpoints.',
           '', 'For each occupied triple the #026 five registers (k,j,ℓ,s,B) are reconstructed from the exact prime depths of m and again after adjoining the three known factors of a. They give ω=k+j+ℓ−s and Ω=k+2B+3ℓ, with B the total square exponent. The R·S²·C³ product is recovered using the folded summation blocks. The cofactor P_A leaf selects Q independently of the earlier prime lookup. On this carrier a Q address has four distinct singleton contributors. Every remaining y-clear incidence has Ω=5 and multiplicity equal to the number of three-element subsets of its distinct middle contributors. The receipt preserves the disjoint outcomes, lower/high class, species and contributor counts, plus a digest of every physical assignment.',
           '', 'Natural logarithms give the units requested in Q·ln(N+1)/N and exponent-coordinate integrals. For the normalization we intersect a direct rational series with the outward factorial-anchored series ln(F)+ln(x/F) and verify its base-ten conversion from (2!/1!)(5!/4!)=10. The earlier Run 32 shell argument invoked external prime asymptotics for the reciprocal mass and location of y. The valuation argument below supplies those two inputs from factorials. Shell placement uses the exact integer grid throughout.',
           '', '| N | Q | B₃ | T−D_true | Q·ln(N+1)/N | Headroom·ln(N+1)/N |',
           '|---:|---:|---:|---:|---:|---:|']
    for n,r in rows.items():
        norm=lambda v:_n33(_w2_norm33(v,int(n),r['log'])[0])
        lines.append(f"| {int(n):,} | {r['Q']} | {r['B3']} | {r['headroom']} | {norm(r['Q'])} | {norm(r['headroom'])} |")
    lines+=['']+w1_text33(f['factorial'])+['']+w2_text33(shell,post)+['']+w3_text33(dis,rows)
    lines+=['']+phase_text33(f['square_phase'])+['']+locked_text33(f['locked_prefix'])
    lines+=['']+head_phase_text33(f['head_phase'])+['']+diagonal_text33(f['diagonal_void'])
    lines+=['']+w4_text33(wp4)+['']+high_pair_text33(f['high_pair'])+['']+singleton_text33(f['single_cover'])
    lines+=['']+singleton_physical_text33(f['single_physical'])
    lines+=['']+w5_text33(f['averages'])+['']+cartesian_text33(f['cartesian'])
    lines+=['','## Lean promotion and closure condition','',
        'The cleanest v2.9.0 package uses the rational 189/400 cut. Split the three distinct middle primes at the integral condition p⁴⁰⁰>(N+1)¹⁸⁹, evaluable by the product recurrence. Give a high singleton two sixths, a low–low pair two sixths, a low–high pair one sixth, and a high–high pair zero. For zero through three high primes the total is six sixths on every witness. The upper bound on each occupied cofactor interval follows from its #013 quotient difference and the square of the #016 divisor pulses. Thin the owner level by the square of the actual factorial successor rung, keep prime support ≤y, and add the absolute per-owner floor errors. This gives an integer/rational finite theorem suitable for independent Lean replay. WP1 then controls the growing sum of these finite bounds. The contributing pairs satisfy s+t<1 with a fixed positive margin, and the elementary integral gives the rational-cut upper coefficient. Optimizing the cut only affects the last digits.',
        '', 'The main coefficient has an actual limit at a fixed positive θ. With the absolutely summable b of §2, G(D)=Σ_{u≤D}b(u)H_{⌊D/u⌋}, where H is the harmonic sum. Divide by ln D and apply dominated convergence, using H_{⌊D/u⌋}≤1+ln D. The product of the local sums of b equals one, so G(D)/ln D→1. Together with §1 this gives lim M·ln(N+1)/N=(2/θ)C_elem.',
        '', 'For the signed route take D=⌊(N+1)³ᐟ⁸⌋ on uncapped shells. It suffices to prove limsup R_rev(N,D)·ln(N+1)/N strictly below 0.10−(16/3)ln³(4/3)/6, approximately 0.07883658. The obstruction proved in §2 starts above θ=1/4. At θ=1/4 the available signed budget is approximately 0.06825487. On any individual shell a sufficient comparison is H e₃/G+R_rev<T−D_true. A universal normalized Q coefficient by itself gives shell survival only with a matching headroom estimate and coverage of the finite initial indices.',
        '', '## Research gates','',
        '| Proposition | Status |','|---|---|']
    for name,status in result['gates'].items():
        lines.append(f'| {name} | {status} |')
    lines+=['','## Reproduction','',
            f"Tier C paper derivations and computational receipts. Prospective {result['prospective_seal']}. Canonical results {canonical}. Full JSON {full}. [Reproduction manifest](MANIFEST_R33.md)"]
    return ('\n'.join(lines)+'\n').encode()


def run33():
    if not __debug__ or not sys.dont_write_bytecode or os.environ.get('OPENBLAS_NUM_THREADS')!='1':
        raise RuntimeError('Use Python -B, assertions and OPENBLAS_NUM_THREADS=1.')
    r27.pin27()
    base,cache=w2_pre33()
    rows=base['rows'];factor=w1_pre33(rows);disp=w3_pre33(rows,cache)
    pair=w4_pre33(base,cache);average=w5_pre33()
    forecast=dict(shell=base,factorial=factor,dispersion=disp,pair_source=pair,
                  averages=average,ruler=ruler33(rows,cache),species=species_ledger33(rows,cache),
                  single_cover=singleton_pre33(),single_physical=singleton_physical33(base,cache),
                  high_pair=high_pair33(base,cache),cartesian=cartesian_pre33(average),
                  square_phase=phase_pre33(base,cache),head_phase=head_phase_pre33(base,cache),
                  locked_prefix=locked_adversary33(base,cache),diagonal_void=diagonal_species33(base,cache))
    seal=r21.sha21(r21.json21(forecast))
    print('Prospective SHA-256',seal,flush=True)
    pins,archives=archived33()
    post=w2_post33(base,cache,archives)
    independent=independent33(rows, cache)
    checks=dict(factorial=factor['checks'],levels=post['checks'],pairs=pair['checks'],
        dispersion=dict(all_class_and_rank_recompositions=True,centered_cauchy_all_cells=True,
                        independent_physical_controls=independent['rank_bins_direct'],
                        all_forward_prime_source_classes=independent['forward_class_counts']==48),
        species=dict(five_registers_and_native_reconstruction=True,
                     disjoint_Q_alias_head_and_physical_fibers=True),
        custody=dict(all_nine_sealed_inputs=len(archives)==9,
                     prospective_forecast_unaltered=r21.sha21(r21.json21(forecast))==seal))
    for key in ('single_cover','single_physical','square_phase','high_pair','cartesian'):
        checks[key]=forecast[key]['checks']
    checks['phase_conditions']=dict(actual_departures_telescope=True,interval_slot_covariance_replayed=True,
        every_adversary_recovered_at_prescribed_small_root=True,protected_product_join_zero_B3=True,
        entire_head_held_fixed_on_all_translated_addresses=all(
            (v['full_head']['root']-int(n))%v['full_head']['head_period']==0
            for n,v in forecast['locked_prefix'].items()),
        quadratic_fibers_leave_positive_native_selberg_mass=all(
            Fraction(ch['good_average_per_native_slot'])>0
            for r in forecast['locked_prefix'].values() for ch in r['full_head_mass']['levels'].values()))
    assert all(all(c.values()) for c in checks.values())
    gates={}
    def gate(name,status):
        key=('R33-POS-' if status=='proved' or status=='passes on ladder' else 'R33-GUARD-')+name
        assert key not in gates
        gates[key]=status
    gate('FACTORIAL-E3-AND-WEAK-PRIME-MEASURE','proved')
    gate('ALL-SEVEN-MAIN-COEFFICIENTS-BELOW-TENTH','proved')
    gate('GROUPED-LIMSUP-ABOVE-QUARTER','proved')
    gate('GROUPED-POINTWISE-CRITICAL-EXPONENT-AT-OR-BELOW-QUARTER','open')
    gate('DYADIC-SIGNED-TELESCOPING-THROUGH-QUARTER','proved')
    gate('FIRST-REACHABLE-QUOTIENT-CLIPPED-DYADIC-BOUND-ALL-LEVELS','proved')
    gate('MOBIUS-IDENTICAL-CANCELLATION-ON-TRANSLATE','counterexample')
    dc=[v for d in disp['rows'].values() for v in d.values()]
    gate('CAUCHY-ABSOLUTE-PLUS-MAIN-BELOW-TENTH-ON-GRID','passes on ladder' if all(v['passes_tenth'] for v in dc) else 'finite exceptions')
    gate('CAUCHY-ABSOLUTE-PLUS-MAIN-FITS-HEADROOM-ON-GRID','passes on ladder' if all(v['abs_up_fits_headroom'] for v in dc) else 'finite exceptions')
    gate('PAIR-COEFFICIENT-BELOW-POINT-689','proved')
    gate('SINGLETON-PAIR-FINITE-SIXTHS-BELOW-POINT-501','proved')
    gate('ROUGH-HIGH-COFACTOR-EXACT-CUBE-FRONTIER','proved')
    gate('RAW-Y-CUBE-FROM-EXPONENT-CUT','physical counterexample')
    gate('CENTERED-INDIVIDUAL-SQUARE-MAGNITUDE-ALWAYS-SMALLER','finite counterexamples')
    gate('ALL-FROZEN-SQUARE-LOWER-SIGNED-UPPER','adversarial counterexample family')
    gate('FULL-HEAD-FIXED-WIDTH-SQUARE-ADVERSARY-AT-EACH-INDEX','proved')
    gate('ALL-HEAD-PHASES-EXCEPTIONAL-FRACTION-VANISHES','proved')
    gate('UNIFORM-NATIVE-SQUARE-SIGN-NONPOSITIVE','native counterexample')
    gate('UNIFORM-DIAGONAL-VOID-ON-ROUGH-TRIPLES','proved')
    gate('THREE-ARM-CARTESIAN-SIGNED-REMAINDER','open')
    gate('ORDERED-PAIR-SOURCE-SPLIT-BELOW-TWO','proved')
    gate('LOGARITHMIC-SHELL-MEAN-OF-Q','proved')
    gate('POSITIVE-PAIR-SOURCE-COVER-BELOW-TENTH','excluded within stated weight class')
    gate('SIGNED-UNIFORM-TENTH','open')
    gate('UNIFORM-SHELL-HEADROOM','open')
    r27.pin27()
    data=dict(tier='C',pre=forecast,prospective_seal=seal,inputs=r27.PINS27|pins,
              replay=post,independent=independent,checks=checks,gates=gates)
    canon=r21.sha21(r21.json21(data))
    ops=dict(FTDM_wave_shear_shells=len(rows),factorial_bridge_slots=3*len(rows),
             division_difference_level_classes=4*len(dc),growing_levels=len(dc))
    payload=r21.json21(dict(tier='C',all_checks_ok=True,results_sha256=canon,results=data,
                             native_operator_receipts=ops))+b'\n'
    full=r21.sha21(payload)
    findings=findings33(data,canon,full)
    (HERE/('receipt_'+STEM33+'.json')).write_bytes(payload)
    (HERE/('findings_'+STEM33+'.md')).write_bytes(findings)
    print('Results, JSON, findings SHA-256',canon,full,r21.sha21(findings),flush=True)


if __name__=='__main__':
    run33()
