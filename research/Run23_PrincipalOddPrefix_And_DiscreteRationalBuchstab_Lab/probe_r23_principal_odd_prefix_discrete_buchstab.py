"""Run 23. Odd-prefix cancellation, septic bands and rational cofactor models."""
import hashlib
import importlib.util
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
if not sys.dont_write_bytecode:
    raise RuntimeError("Run with python3 -B")
spec=importlib.util.spec_from_file_location("run22",next((ROOT/"research").glob("Run22_Weighted*/probe*.py")))
r22=importlib.util.module_from_spec(spec)
spec.loader.exec_module(r22)
r21,r20,r19,r18=r22.r21,r22.r20,r22.r19,r22.r18
b_pulse_z=r18.b_pulse_z

# A1 PREFIX
ANCHORS=(900,3600,5040)
FACTORS=('mu','chi_neg4','chi_neg3','chi_pos12')


def combine(stats):
    return tuple(map(sum,zip(*stats)))


def certificate(stat,k,V,U):
    ticks,pairs,events=stat
    scale=Fraction(k,(1<<55)*V*V*V)
    tail=Fraction(k,3*U*U*U)
    lo=max(Fraction(),scale*(ticks-pairs))
    hi=scale*(ticks+events-pairs)
    return dict(ticks=list(stat),finite=list(map(str,(lo,hi))),upper=str(hi+tail),
                sub1=r18._b_pass(hi+tail,k),sub010=r18._b_pass(10*(hi+tail),k))


def layer_stat(weights,signs):
    if not len(weights):
        return 0,0,0
    pref=np.cumsum(signs,dtype=np.int32)
    drops=np.r_[weights[:-1]-weights[1:],weights[-1]]
    ticks=r22.weighted(drops,abs(pref))
    count=len(signs)
    pairs=(count-abs(int(pref[-1])))//2
    return ticks,pairs,count


def wave_split(ix,signs,w,V,U,A):
    # ix indexes physical addresses in (V,U]. A boundary is included in M(tA).
    if not len(ix):
        return [0]*6
    x=ix+V+1
    pref=np.cumsum(signs,dtype=np.int32)
    weight=w[ix]
    next_weight=np.r_[weight[1:],np.int64(0)]
    drop=weight-next_weight
    cuts=np.arange((V//A+1)*A,U+1,A,dtype=np.int32)
    prefix0=np.r_[np.int32(0),pref]
    at_cut=prefix0[np.searchsorted(x,cuts,side='right')]
    wave=(x//A)-(V//A)
    slow=np.r_[np.int32(0),at_cut][wave]
    next_cut_weight=np.r_[w[cuts-V-1],np.int64(0)][wave]
    before=weight-np.maximum(next_weight,next_cut_weight)
    after=drop-before
    assert np.all(before>=0) and np.all(after>=0)
    orient=np.sign(pref)
    fast=pref-slow
    slow_cost=r22.weighted(before,abs(slow))+r22.weighted(after,abs(pref))
    fast_cost=r22.weighted(before,abs(fast))
    macro=r22.weighted(before,orient*slow)+r22.weighted(after,abs(pref))
    micro=r22.weighted(before,orient*fast)
    cost=r22.weighted(drop,abs(pref))
    if len(cuts):
        cw=w[cuts-V-1]
        assert slow_cost==r22.weighted(np.r_[cw[:-1]-cw[1:],cw[-1]],abs(at_cut))
    assert macro+micro==cost and slow_cost+fast_cost>=cost
    return [cost,slow_cost,fast_cost,macro,micro,len(ix)]


def global_walks(data):
    n=np.arange(data.high+1,dtype=np.int32)
    walks={}
    for i,lift in ((0,-1),(2,1)):
        signs=r22.sign_values(n,data,i)
        total=np.cumsum(signs,dtype=np.int32)
        odd=np.cumsum(np.where(n%2==1,signs,0),dtype=np.int32)
        assert np.array_equal(total,odd+lift*odd[n//2])
        walks[i]=(odd,total)
    return walks


def audit_lift(m,i,w,walks,old,V,U,k):
    n=np.arange(V+1,U+1,dtype=np.int32)
    odd,total=walks[i]
    first=odd[V+1:U+1]-odd[V]
    half=odd[n//2]-odd[V//2]
    full=total[V+1:U+1]-total[V]
    assert int(total[V])==old['M_V'] and np.array_equal(full,first+(-half if i==0 else half))
    drops=np.r_[w[:-1]-w[1:],w[-1]]
    pieces=[]
    for f,ref in ((first,old['odd']),(half,old['even']),(full,old['whole'])):
        increments=np.diff(f,prepend=np.int32(0))
        num=int(np.count_nonzero(increments))
        ticks=r22.weighted(drops,abs(f))
        record=certificate((ticks,(num-abs(int(f[-1])))//2,num),k,V,U)
        assert record['ticks']==ref['ticks'] and record['upper']==ref['upper']
        pieces.append(record)
    triangle=certificate(combine(v['ticks'] for v in pieces[:2]),k,V,U)
    assert triangle['upper']==old['split_with_one_tail']
    return dict(factor=FACTORS[i],m=m,addresses=U-V+1,first=pieces[0],half=pieces[1],
                joint=pieces[2],triangle=triangle,M_V=int(total[V]),M_U=int(total[U]),
                O_V=int(odd[V]),O_U=int(odd[U]),H_V=int(odd[V//2]),H_U=int(odd[U//2]))


def coupling(data,x,weights,A):
    # x contains only odd squarefree contributor addresses, sorted in physical order.
    q=data.owner0[x]
    om=data.big_omega[x]
    signs=data.mu[x]
    assert np.all(signs!=0) and np.all(np.where(q==0,1,q)*data.owner_cof[x]==x)
    locked=(q>0)&(b_pulse_z(A,np.maximum(q,1))!=0)
    large=q>32
    pair=(q==0)|(large&(om==2))
    def classify(codes,groups):
        cells=[layer_stat(weights[codes==g],signs[codes==g]) for g in range(groups)]
        assert sum(cell[2] for cell in cells)==len(x)
        return cells
    split1=classify(np.where(locked,0,1),2)
    split2=classify(np.select([pair,locked],[0,1],default=2),3)
    split3=classify(np.minimum((om-1)//2,3),4)
    p=(om==1);two=(om==2)
    pa=int(weights[p].sum());semi=int(weights[two].sum())
    assert np.all(signs[p]==-1) and np.all(signs[two]==1)
    gain=pa+semi-split3[0][0]
    assert gain>=0 and gain%2==0
    return [split1,split2,split3],dict(prime_mass=pa,semiprime_mass=semi,
        credit_each=gain//2,over95_both=(20*(gain//2)>19*max(pa,semi)),
        combined_saved=str(Fraction(gain,pa+semi)),prime_count=int(p.sum()),semiprime_count=int(two.sum()))


def all_partitions(labels):
    if not labels:
        yield ()
        return
    head,*tail=labels
    for prior in all_partitions(tail):
        yield (head,)+prior
        for j in range(len(prior)):
            yield prior[:j]+(head|prior[j],)+prior[j+1:]


def refinements(data,x,w,A,k,V,U,donor):
    q=data.owner0[x]; signs=data.mu[x]; om=data.big_omega[x]
    locked=(q>0)&(b_pulse_z(A,np.maximum(q,1))==1)
    types=np.select([q==0,locked,q<=32,om==2],[0,1,2,3],default=4)
    drop=np.r_[w[:-1]-w[1:],w[-1]]
    paths=[];counts=[];balances=[]
    for j in range(5):
        subset=types==j
        vals=np.where(subset,signs,0)
        paths.append(np.cumsum(vals,dtype=np.int32))
        counts.append(int(subset.sum()));balances.append(int(paths[-1][-1]))
    # Traverse subset masks by one added or removed disjoint owner at a time.
    by_mask={}
    walk=np.zeros(len(x),dtype=np.int32);prev=0
    for i in range(1,32):
        mask=i^(i//2); changed=prev^mask; j=changed.bit_length()-1
        if mask&changed:walk+=paths[j]
        else:walk-=paths[j]
        ix=[j for j in range(5) if mask&(1<<j)]
        count=sum(counts[j] for j in ix);balance=sum(balances[j] for j in ix)
        assert int(walk[-1])==balance
        by_mask[mask]=(r22.weighted(drop,abs(walk)),(count-abs(balance))//2,count)
        prev=mask
    parts=[];ambiguous=[0,0]
    for masks in all_partitions([1,2,4,8,16]):
        odd=combine(by_mask[j] for j in masks)
        part=certificate(odd,k,V,U); full=certificate(combine((odd,donor)),k,V,U)
        for i,rec in enumerate((part,full)):
            lower=Fraction(rec['finite'][0])+Fraction(k,3*U*U*U)
            ambiguous[i]+=int(r18._b_pass(10*lower,k) and not rec['sub010'])
        parts.append(dict(masks=list(masks),odd=part['upper'],plus_donor=full['upper'],
                          odd_pass=part['sub010'],full_pass=full['sub010']))
    assert len(parts)==len({tuple(sorted(p['masks'])) for p in parts})==52
    def finest(key):
        passing=[p['masks'] for p in parts if p[key]]
        top=max(map(len,passing),default=0)
        return [p for p in passing if len(p)==top]
    return dict(parts=parts,finest_odd=finest('odd_pass'),finest_full=finest('full_pass'),threshold_straddles=ambiguous)


def shear_count(x,data,A):
    # Prime endpoints carry their own physical pulse. Composite endpoints use the outer-lobe owner.
    checks=0
    for j in range(0,len(x),131072):
        addr=x[j:j+131072].astype(np.int64)
        q=data.owner0[addr].astype(np.int64)
        owner=np.where(q==0,addr,q)
        wave,slot=np.divmod(addr,A)
        base,phase=np.divmod(A,owner)
        carry,rem=np.divmod(wave*phase+slot,owner)
        cof=wave*base+carry
        assert np.array_equal(A*wave+slot,owner*cof+rem) and not np.any(rem)
        assert np.array_equal(cof,np.where(q==0,1,data.owner_cof[addr]))
        checks+=len(addr)
    return checks


def analyze_frontier(m,data,walks,old_by):
    k=420*m*m*m*m;U=8*m*m*m;V=math.isqrt(4*k-1)+1
    w=r21.a21_weights(V,U,k)
    lifts=[audit_lift(m,i,w,walks,old_by[m,FACTORS[i]],V,U,k) for i in (0,2)]
    n=np.arange(V+1,U+1,dtype=np.int32)
    x=n[(n%2==1)&(data.mu[n]!=0)]
    even=n[(n%2==0)&(data.mu[n]!=0)]
    donor=even//2
    assert np.all(donor%2==1) and np.array_equal(data.mu[even],-data.mu[donor])
    ow=w[x-V-1]; ew=w[even-V-1]
    charts={}; layerwaves={}; locked_censuses={}; shears={}
    for A in ANCHORS:
        shears[str(A)]=shear_count(x,data,A)+shear_count(even,data,A)
        splits,depth=coupling(data,x,ow,A)
        half_splits,half_depth=coupling(data,donor,ew,A)
        groups=[]
        for left,right in zip(splits,half_splits):
            a=combine(left); b=combine(right)
            groups.append(dict(pieces=[certificate(c,k,V,U) for c in left],
                               donor_pieces=[certificate(c,k,V,U) for c in right],
                               odd=certificate(a,k,V,U),
                               full_with_joint_donor=certificate(combine((a,lifts[0]['half']['ticks'])),k,V,U),
                               full_same_split=certificate(combine((a,b)),k,V,U)))
        assert all(g['odd']['ticks'][2]==len(x) and g['full_same_split']['ticks'][2]==len(x)+len(even) for g in groups)
        charts[str(A)]={'splits':groups,'depth':depth,'donor_depth':half_depth}
        signature=tuple(v for v in (3,5,7,11,13,17,19,23,29,31) if b_pulse_z(A,v))
        if signature not in locked_censuses:
            locked_censuses[signature]=refinements(data,x,ow,A,k,V,U,lifts[0]['half']['ticks'])
        census=locked_censuses[signature]
        for target,nominal in [([2,29],groups[0]),([9,2,20],groups[1])]:
            rec=next(v for v in census['parts'] if sorted(v['masks'])==sorted(target))
            assert rec['odd']==nominal['odd']['upper'] and rec['plus_donor']==nominal['full_with_joint_donor']['upper']
        charts[str(A)]['census']=census
        streams={}
        for i in range(4):
            sign=r22.sign_values(x,data,i)
            ok=sign!=0
            if i==0:
                streams[FACTORS[i]]={'joint_odd':wave_split(x-V-1,sign,w,V,U,A)}
                assert streams[FACTORS[i]]['joint_odd'][0]==lifts[0]['first']['ticks'][0]
                continue
            q=data.owner0[x]
            locked=(q!=0)&(b_pulse_z(A,np.maximum(q,1))>0)
            layer=np.select([q==0,locked,q<=32],[0,1,2],default=3)
            cells={}
            for g,name in enumerate(('PA','locked','rotating','large')):
                selected=ok&(layer==g)
                stats=wave_split(x[selected]-V-1,sign[selected],w,V,U,A)
                cells[name]=stats
            if i==2:
                se=r22.sign_values(even,data,i)
                cells['even_lift']=wave_split(even[se!=0]-V-1,se[se!=0],w,V,U,A)
            assert sum(v[5] for v in cells.values())==old_by[m,FACTORS[i]]['whole']['ticks'][2]
            streams[FACTORS[i]]=cells
        layerwaves[str(A)]=streams
    tick=Fraction(k,(1<<55)*V*V*V); tail=Fraction(k,3*U*U*U)
    gross={}
    for anchor,streams in layerwaves.items():
        gross[anchor]={}
        for label,cells in streams.items():
            # For each atom, changing from exact to floor ticks costs at most
            # the positive variation of the path magnitude. The slow path has
            # total variation <= events, and inside-wave changes plus resets <= twice events.
            bound=tail+tick*sum(v[1]+v[2]+3*v[5] for v in cells.values())
            gross[anchor][label]={'upper':str(bound),'sub1':r18._b_pass(bound,k),'sub010':r18._b_pass(10*bound,k)}
    return dict(m=m,k=k,V=V,U=U,lifts=lifts,charts=charts,waves=layerwaves,
                wave_gross=gross,shear_events=shears)


# A2 SEPTICS

def septic_bands(co,x):
    h,g,f,e,d,c,b,leading=co
    assert leading==1
    half=Fraction(1,2)
    hat=r21.a21_hat
    ladder=[Fraction()]
    for degree in range(2,7):
        last=ladder[-1]
        ladder.append(half*hat(last,last+x-1))
    b2,b4,b6=ladder[1::2]
    y1=(1-b)*half
    upper=hat(b6+y1+g*half,b6+x-y1+g*half)
    def lower(band,u,v):
        val=(u*x+v)*(2*band+x)
        if u:
            y=(1-v/u)*half
            assert u*hat(band+y,band+x-y)==val
        return val
    return upper+lower(b4,c,d)+lower(b2,e,f)-b*g+h


def septic_sign(co,n,D):
    h,g,f,e,d,c,b,lead=co
    dd=D*D
    d3=dd*D
    d4=dd*dd
    d5=d4*D
    d6=d4*dd
    diff=n-D
    b2=n*diff
    b3=n*(b2+diff*D)
    b4=n*(b3+diff*dd)
    b5=n*(b4+diff*d3)
    b6=n*(b5+diff*d4)
    return ((lead*n+b*D)*(lead*(b6+n*d5)+g*d6)
            +lead*(c*n+d*D)*(b4+n*d3)*dd
            +lead*(e*n+f*D)*(b2+n*D)*d4+(h*lead-b*g)*d6*D)


def septic_candidates(co,bound,D):
    if len(co)<8:
        return r22.sextic_candidates(co,bound,D)
    deriv=[i*v for i,v in enumerate(co) if i]
    cuts={-bound*D,bound*D}
    cuts.update((a+b)//2 for a,b in r22.sextic_candidates(deriv,bound,D))
    cuts=sorted(cuts)
    vals=[septic_sign(co,n,D) for n in cuts]
    brackets=[(a,a) for a,v in zip(cuts,vals) if v==0]
    for a,b,left,right in zip(cuts,cuts[1:],vals,vals[1:]):
        if left*right>=0:
            continue
        while b-a>2:
            m=(a+b)//2
            v=septic_sign(co,m,D)
            if v==0:
                a=b=m
                break
            if (left>0)==(v>0):
                a=m
            else:
                b=m
        brackets.append((a,b))
    return sorted(brackets)


def septic_cell(name,box,D,C,R):
    assert box[-1][0]>0
    monic=[]
    for lo,hi in box[:-1]:
        vs=[v/t for v in (lo,hi) for t in box[-1]]
        monic.append((min(vs),max(vs)))
    monic.append((Fraction(1),Fraction(1)))
    exact=all(a==b for a,b in box)
    if exact:
        centre=[a for a,b in monic]
        parts=r21.a21_exact_parts(centre)
    else:
        centre=[Fraction(round((a+b)*C/2),C) for a,b in monic]
        parts=[(centre,1)]
    radii=[max(abs(n-l),abs(n-r)) for n,(l,r) in zip(centre,monic)]
    def band_interval(x):
        y=septic_bands(centre,x)
        assert y==r21.a21_horner(centre,x)
        rad=r21.a21_horner(radii,abs(x))
        return y-rad,y+rad
    roots=[]
    sturm=[]
    for poly,mult in parts:
        den=math.lcm(*(v.denominator for v in poly))
        co=[int(den*v) for v in poly]
        if min(co)>0:
            limit=2+max((a+b-1)//b for a,b in zip(co,co[1:]))
        else:
            limit=2+max((abs(a)+co[-1]-1)//co[-1] for a in co[:-1])
        count,simple=r19._c19_sturm(co)
        cands=septic_candidates(co,limit,D)
        assert simple and len(cands)==count
        sturm.append([len(poly)-1,mult,count])
        for ai,bi in cands:
            ai-=8
            bi+=8
            a,b=Fraction(ai,D),Fraction(bi,D)
            assert r21.a21_horner(poly,a)*r21.a21_horner(poly,b)<0
            if not exact or mult%2:
                for left,right in ((band_interval(a),band_interval(b)),
                                   (r21.a21_coeff_iv(box,a),r21.a21_coeff_iv(box,b))):
                    assert left[1]<0<right[0] or right[1]<0<left[0]
            x=(a+b)/2
            mono=math.ceil(R*max(map(abs,band_interval(x))))
            raw=math.ceil(R*max(map(abs,r21.a21_coeff_iv(box,x))))
            assert max(mono,raw)<=1
            roots.append([ai,bi,mult,mono,raw])
    roots.sort()
    assert all(a[1]<b[0] for a,b in zip(roots,roots[1:]))
    if not exact:
        assert len(roots)==7 and all(b<0 for a,b,*_ in roots)
    return {'name':name,'roots':roots,'sturm_degree_multiplicity_real':sturm,
            'input_coefficient_intervals':[[str(a),str(b)] for a,b in box]}


def septics(old16_results):
    from itertools import product
    D,C,R=1<<400,1<<480,1<<300
    # Vary both vanishing coefficients independently and include fractional data.
    params=((-2,Fraction(3,2)),(0,2),(-3,Fraction(1,2)),(-1,0,2),
            (-2,3),(-1,0,Fraction(2,3)),(-4,0,2))
    checks=0
    for coeff in product(*params):
        co=list(map(Fraction,coeff))+[Fraction(1)]
        for x in (Fraction(-4,3),Fraction(0),Fraction(2),Fraction(5,7)):
            want=r21.a21_horner(co,x)
            assert want==septic_bands(co,x)
            den=math.lcm(*(v.denominator for v in co))
            ints=[int(den*v) for v in co]
            lifted=septic_sign(ints,x.numerator,x.denominator)
            assert Fraction(lifted,den*den*math.prod([x.denominator]*7))==want
            checks+=1
    fixed=[('sparse-x7-x-1',[-1,-1,0,0,0,0,0,1]),
           ('integer-seven',r21.a21_linear_factors((-5,-4,-3,-2,-1,1,5))),
           ('irrational-seven-A',r21.a21_linear_factors((-6,-4,-2,1,3,5,7),Fraction(1,2))),
           ('irrational-seven-B',r21.a21_linear_factors((-7,-5,-2,0,2,4,7),Fraction(-1,2))),
           ('repeated-2-4-1',r21.a21_linear_factors((-3,-3,0,0,0,0,2)))]
    assert fixed[1][1][5]==0 and fixed[1][1][3]!=0
    assert fixed[-1][1][3]==0 and fixed[-1][1][5]!=0
    for _,co in fixed[2:4]:
        assert co[-2]!=0 and co[3] and co[5]
    classical=[septic_cell(name,[(Fraction(v),Fraction(v)) for v in poly],D,C,R) for name,poly in fixed]
    counts=[len(row['roots']) for row in classical]
    mults=[r[2] for r in classical[-1]['roots']]
    assert counts==[1,7,7,7,3] and mults==[2,4,1]
    jensen=[]
    cache={}
    for fam in old16_results['A']['families']:
        name=fam['family']
        raw=fam['true_moment_certificate']['raw_even_moment_intervals']
        cache[name]=len(raw)
        assert len(raw)>=18
        gamma=[tuple(Fraction(w)*Fraction(math.factorial(j),math.factorial(j+j)) for w in iv)
               for j,iv in enumerate(raw[:18])]
        for n in range(11):
            box=[tuple(math.comb(7,j)*v for v in gamma[n+j]) for j in range(8)]
            jensen.append(septic_cell(f'{name}/n={n}',box,D,C,R))
    total=sum(len(row['roots']) for row in jensen)
    negative=sum(b<0 for row in jensen for a,b,m,mono,raw in row['roots'])
    assert total==negative==231
    return {'D':D,'C':C,'R':R,'classical':classical,'jensen':jensen,'cached_moment_count':cache,
            'root_columns':['left_over_D','right_over_D','multiplicity','monic_midpoint_upper_over_R','original_midpoint_upper_over_R'],
            'moment_indices_used':[0,17],'identity_grid_evaluations':checks,'historical_degree_counts':[99,132,165,198],
            'septic_jensen_count':total,'negative_jensen_count':negative,'cumulative_jensen_count':594+total,
            'checks':{'grid':checks==4*math.prod(map(len,params)),'classical':counts==[1,7,7,7,3],
                      'all_jensen_negative':len(jensen)==33 and total==negative==231,'multiplicity':mults==[2,4,1]}}


def septic_tables(result):
    lines=['### A2. Septic root certificates','',
           'The three bands evaluate (x+b)(x⁶+g), (cx+d)x⁴, and (ex+f)x². Subtracting bg and adding h gives the original monic polynomial. A zero c or e leaves a scalar multiple of the corresponding even-degree term. Both the rational and homogeneous integer evaluations agreed with Horner evaluation at '+str(result['identity_grid_evaluations'])+' coefficient/address combinations.',
           '',
           'The Run 16B cache supplies every moment index from 0 through 17. Seven disjoint sign-changing brackets for the full coefficient intervals certify seven simple negative roots for each Jensen polynomial. The Sturm count checks each rational center and each exact square-free factor of the classical controls. Across degrees 3 through 7 the finite Jensen count is '+str(result['cumulative_jensen_count'])+'.',
           '',
           'The two irrational controls have the form P(x) ± 1/2 with P a product of seven monic integer linear factors. A rational zero of 2P ± 1 must have denominator 1 or 2. On integers the value is odd. At an odd numerator over 2, multiplying 2P ± 1 by 64 again gives an odd integer. Each of their seven certified real roots is therefore irrational.',
           '','| Classical control | Coefficients, constant first | Distinct real roots | Roots with multiplicity |',
           '|---|---|---:|---:|']
    for row in result['classical']:
        co=', '.join(a for a,b in row['input_coefficient_intervals'])
        lines.append(f"| {row['name']} | {co} | {len(row['roots'])} | {sum(v[2] for v in row['roots'])} |")
    lines+=['','Each ordered pair [a,b] below is the original-variable bracket [a/D,b/D] with D = 2^400. The final two entries bound the absolute midpoint residual, in units of 2⁻³⁰⁰. A zero records exact vanishing. The receipt gives the exact rational input bounds.',
            '','| Polynomial | Root | Left numerator a | Right numerator b | Multiplicity | Monic units | Input units |',
            '|---|---:|---:|---:|---:|---:|---:|']
    for row in result['classical']+result['jensen']:
        for j,(a,b,m,mono,raw) in enumerate(row['roots'],1):
            lines.append(f"| {row['name']} | {j} | {a} | {b} | {m} | {mono} | {raw} |")
    return '\n'.join(lines)


# B1 MODELS
_B23_MODELS=('M','B','R1','R2','F')


def _b23_prime_prefix(high,small,holes=()):
    """Square-onset q*u on a clipped 13# quotient–residue chart."""
    W=30030; slots,_=r21._l21_slots()
    idx=np.full(W,-1,np.int32);idx[slots]=np.arange(len(slots),dtype=np.int32)
    size=(high//W)*len(slots)+int(slots.searchsorted(high%W,side='right'))
    clear=np.ones(size,dtype=bool);clear[0]=False
    def index_at(t):return (t//W)*len(slots)+int(slots.searchsorted(t%W,side='right'))
    pieces=[]; start=1
    for a,b in holes:
        pieces.append((start,a-1)); clear[index_at(a-1):index_at(b)]=False;start=b+1
    if start<=high:pieces.append((start,high))
    for p in small:
        p=int(p)
        if p<=13:continue
        if p*p>high:break
        for a,b in pieces:
            low=max(p-1,(a-1)//p)
            if low>=b//p:continue
            cof=r21._l21_coords(low,b//p,slots);addr=p*cof
            ix=idx[addr%W]
            assert np.all(ix>=0)
            if len(addr):assert np.all(b_pulse_z(addr[[0,-1]],p)==1)
            clear[(addr//W)*len(slots)+ix]=False
    ix=np.flatnonzero(clear)
    return np.r_[np.asarray([p for p in (2,3,5,7,11,13) if p<=high],np.int32),
                 ((ix//len(slots))*W+slots[ix%len(slots)]).astype(np.int32)]


def _b23_aggregate_pi(x,small):
    """Descending distinct-quotient counts, retaining no destination membership flags."""
    root=math.isqrt(x)
    idx=np.arange(root+1,dtype=np.int64)
    low=np.maximum(0,idx-1)
    high=x//np.maximum(idx,1)-1
    for pp in small:
        p=int(pp); square=p*p
        if square>x:break
        end=min(root,x//square)
        at=idx[1:end+1]*p;cut=min(end,root//p)
        before=int(low[p-1])
        high[1:cut+1]-=high[at[:cut]]-before
        high[cut+1:end+1]-=low[x//at[cut:]]-before
        if square<=root:
            low[square:]-=low[idx[square:]//p]-before
    return int(high[1])


def _b23_rank_reader(primes,holes,sources):
    cache={}
    def aggregate(x):
        x=int(x)
        if x not in cache:cache[x]=_b23_aggregate_pi(x,sources)
        return cache[x]
    correction=[aggregate(b)-aggregate(a-1) for a,b in holes]
    def ranks(xs):
        xs=np.asarray(xs,dtype=np.int64);out=primes.searchsorted(xs,side='right')
        for (a,b),missing in zip(holes,correction):
            inside=(xs>=a)&(xs<=b)
            out=out+np.where(xs>b,missing,0)
            if np.any(inside):
                vals=np.unique(xs[inside])
                repl=np.array([aggregate(v) for v in vals],dtype=np.int64)
                if xs.ndim==0:return int(repl[0])
                out[inside]=repl[vals.searchsorted(xs[inside])]
        return out
    return ranks,cache


def _b23_rung(xs,fac,S):
    vals=np.asarray(xs,dtype=np.int64)
    j=np.searchsorted(fac,vals,side='right')-1
    low=fac[j]; width=j*low
    assert np.all(width>0) and np.all(vals>=low) and np.all(vals-low<width)
    return j*S+(vals-low)*S//width,j*S-(-(vals-low)*S//width)


def _b23_fratio(xs,z,fac,S):
    zl,zh=_b23_rung(z,fac,S)
    xl,xh=_b23_rung(xs,fac,S)
    return xl*S//zh,-(-xh*S//zl)


def _b23_fomega(l,h,S,eg):
    # Classical omega=0 below 1 and 1/u on [1,2]. This grid lies strictly above 1.
    assert np.all(l>=S) and np.all(h<=3*S)
    al,_=r22.log_ratio_band(np.maximum(S,l-S),S)
    _,ah=r22.log_ratio_band(np.maximum(S,h-S),S)
    wl=(S+al)*S//h; wh=-(-(S+ah)*S//l)
    return wl*eg[0]//S,-(-wh*eg[1]//S)


def _b23_rat_prefix(primes,H):
    lo=[H]; hi=[H]
    for vv in primes:
        p=int(vv)
        lo.append(lo[-1]*(p-1)//p)
        hi.append(-(-hi[-1]*(p-1)//p))
    hl=np.r_[0,np.cumsum(H//primes,dtype=np.int64)]
    hh=np.r_[0,np.cumsum(-(-H//primes),dtype=np.int64)]
    return np.asarray(lo),np.asarray(hi),hl,hh


def _b23_h_exact(primes):
    sums=[Fraction(1,int(p)) for p in primes]
    while len(sums)>1:
        sums=[a+b for a,b in zip(sums[0::2],sums[1::2])]+(sums[-1:] if len(sums)%2 else [])
    return sums[0] if sums else Fraction()


def _b23_source_prefix(limit, supplied):
    """Complete a partial initial prime list by the native square-onset rule."""
    expected = np.asarray(r21._l21_sources(limit), dtype=np.int64)
    if supplied is not None:
        count = min(len(expected), len(supplied))
        if not np.array_equal(expected[:count], supplied[:count]):
            raise ValueError("The supplied source list must start with the consecutive primes")
    return expected


def b23_exact_R1(N,q,z=None,primes=None,trace=False):
    """Exact R1 alone; the native source generator receives only N."""
    n=int(N); q=int(q); z=math.isqrt(n) if z is None else int(z)
    if not 1<=z<q<=n:raise ValueError('Source must satisfy z < q <= N')
    ps=_b23_source_prefix(n,primes)
    def rank(t):return int(ps.searchsorted(t,side='right'))
    iz,iq,iN=rank(z),rank(q),rank(n)
    if iq==0 or int(ps[iq-1])!=q:raise ValueError('Source must be prime')
    def euler(values):
        return Fraction(math.prod(p-1 for p in values),math.prod(values))
    x=n*n//q
    H1=_b23_h_exact(ps[iz:rank(min(n,x//z))])
    vratio=euler(ps[iq:iN].tolist())
    R1=Fraction(2*iN,q)*(1+H1)/(2-vratio)
    if not trace:return R1
    vq=euler(ps[:iq].tolist());vz=euler(ps[:iz].tolist())
    return dict(N=n,q=q,z=z,x=x,pi_N=iN,V_z=vz,V_q=vq,V_N=vq*vratio,H1=H1,R1=R1)


def b23_exact_rational(N,q,z=None,primes=None,rank_reader=None):
    """Exact reduced R1/R2 fractions at one address, including the individual prefix constituents."""
    n=int(N);q=int(q);z=math.isqrt(n) if z is None else int(z)
    if not 1<=z<q<=n:raise ValueError('Source must satisfy z < q <= N')
    x=n*n//q
    primes=_b23_source_prefix(max(n,x//z),primes)
    def rank(t):return int(primes.searchsorted(t,side='right'))
    out=b23_exact_R1(n,q,z,primes[:rank(n)],True)
    iz=rank(z);H2=_b23_h_exact(primes[iz:rank(x//z)])
    pair=Fraction();pre=Fraction()
    if x>z*z*z:
        for p in primes[iz:rank(x//(z*z))].tolist():
            pair+=pre/p;pre+=Fraction(1,p)
    pi_x=_b23_aggregate_pi(x,primes)
    if rank_reader is not None and int(rank_reader(x))!=pi_x:
        raise ValueError("Supplied prime rank disagrees with the exact quotient count")
    d0=Fraction(2*n*pi_x,q*x)
    out.update(pi_x=pi_x,H2=H2,pair=pair,R2_base=d0*(1+H2),R2_increment=d0*pair,R2=d0*(1+H2+pair))
    return out


def _b23_center_summary(shells,S):
    K=r22._BUCH_K
    def err(b,i):return (b[0]*S-b[1+i][1],b[0]*S-b[1+i][0])
    groups=[]
    for start in sorted({r['block'] for r in shells}):
        rr=[r for r in shells if r['block']==start]
        models={}
        for i,name in enumerate(_B23_MODELS):
            dts=[];dqs=[]; pooled=[[0,0] for _ in range(8)]
            for row in rr:
                e=[err(b,i) for b in row['bands']]
                for band,span in zip(pooled,e):
                    band[0]+=span[0];band[1]+=span[1]
                E=r22._buch_abs(r22._buch_sum(e)); T=row['T']
                dts.append(r22._buch_norm(E,T,S))
                dqs.append(r22._buch_norm(E,T,S,True))
            nn=len(rr)
            dt=r22._buch_div(r22._buch_sum(dts),(nn,nn),1)
            dq=r22._buch_div(r22._buch_sum(dqs),(nn,nn),1)
            worst=[max(v[0] for v in dts),max(v[1] for v in dts)]
            plausible=[r['N'] for r,v in zip(rr,dts) if v[1]>=worst[0]]
            models[name]=dict(mean_abs_over_T=dt,mean_abs_over_sqrtT=dq,worst_abs_over_T=worst,
                              worst_possible_N=plausible,pooled_band_error=pooled,
                              narrow_signs=[r22._buch_sign(v) for v in pooled[4:]])
        for val in models.values():
            for key in ('mean_abs_over_T','mean_abs_over_sqrtT'):
                val['retained_'+key]=r22._buch_div(val[key],models['M'][key],K)
        groups.append(dict(block=start,last=rr[-1]['N'],shells=len(rr),models=models))
    counts={}
    for nm in _B23_MODELS:
        sg=[s for g in groups for s in g['models'][nm]['narrow_signs']]
        counts[nm]={s:sg.count(s) for s in ('+','−','0','?')}
    def flat(x):
        return all(20*g['models'][x]['mean_abs_over_sqrtT'][0]>=7*K and
                   20*g['models'][x]['mean_abs_over_sqrtT'][1]<=9*K for g in groups)
    def better(x,y):
        return all(g['models'][x]['mean_abs_over_sqrtT'][1]<g['models'][y]['mean_abs_over_sqrtT'][0]
                   for g in groups)
    return dict(blocks=groups,narrow_signs=counts,normalization_scale=K,
                gates={'R1_mean_abs_sqrtT_inside_035_045_every_block':flat('R1'),
                       'B_mean_abs_sqrtT_inside_035_045_every_block':flat('B'),
                       'R1_smaller_than_M_every_block':better('R1','M'),
                       'R2_smaller_than_M_every_block':better('R2','M'),
                       'B_smaller_than_F_every_block':better('B','F'),
                       'R1_smaller_than_F_every_block':better('R1','F'),
                       'R2_smaller_than_F_every_block':better('R2','F')})


def model_tables(result):
    S=result['scale']; Q=result['ratio_scale']; su=result['summary'];K=su['normalization_scale']
    def line(xs):return '| '+' | '.join(map(str,xs))+' |'
    def hdr(xs):return [line(xs),line(['---']*len(xs))]
    def fmt(x):return r22._buch_fmt(x,K,5)
    parts=['## B1. Five prospective source-density centers','',
           f"R2 reaches π({result['max_x']:,}) = {result['generated_prime_count']:,}. The earlier cofactor prefix physically excludes every target shell block it crosses. It computes {len(result['aggregate_pi_queries'])} aggregate prime ranks for those exclusions using descending distinct quotients. R1 uses only the primes through the shell index N. R1 and R2 contain rational terms throughout. Their aggregate intervals include outward rounding at each arithmetic step. The receipt gives exact reduced fractions for independent individual-source checks. The callable b23_exact_R1(N,q) regenerates a single exact R1 term with an N-capped alphabet.",'',
           f"The two-step correction was evaluated on {len(result['corrections'])} integer (N,q) rows. Of the geometric crossings, {len(result['floor_equality'])} round back to equality at the integer boundary. The allowed prime-pair sets contain a total of {result['contributing_double_pairs']} pairs. The R1 endpoint at q=N equals 2 exactly. The factorial control uses the normalized linear interpolation j+(x−j!)/(j·j!) of the integer kernel rung. Its sampled arguments range over {r22._buch_fmt(result['flog_u_range'],S,5)}. Both the M and continuous B centers use the original Run 22 intervals.",'',
           'The retained fraction is the block mean absolute error divided by its corresponding Mertens mean. The narrow signs are ordered by increasing owner band with W+ before W−. All numerical intervals round outward.','']
    parts+=hdr(['N block','Model','Mean abs error / T','Retained','Mean abs error / √T','Retained','Worst abs error / T','Possible worst N','Narrow signs'])
    for g in su['blocks']:
        for k,w in g['models'].items():
            parts.append(line([str(g['block'])+'–'+str(g['last']),k,fmt(w['mean_abs_over_T']),fmt(w['retained_mean_abs_over_T']),
                               fmt(w['mean_abs_over_sqrtT']),fmt(w['retained_mean_abs_over_sqrtT']),fmt(w['worst_abs_over_T']),
                               ', '.join(map(str,w['worst_possible_N'])),''.join(w['narrow_signs'])]))
    parts+=['','### Pooled narrow-cell signs','']+hdr(['Model','Positive','Negative','Zero','Unresolved'])
    for k,c in su['narrow_signs'].items():parts.append(line([k]+[c[s] for s in ('+','−','0','?')]))
    parts+=['','### Every physical shell','','Entries M through F give signed incidence errors D minus the model center. Each of the eight chiral-band centers is separately retained in the receipt. The last three columns test the two proposed boundary rulers.','']
    parts+=hdr(['N','T','D']+list(_B23_MODELS)+['R1 u(z)','F(z²)/F(z)','F(z³)/F(z)'])
    for row in result['rows']:
        dt=[]
        for i in range(5):
            lo,hi=r22._buch_sum([b[1+i] for b in row['bands']])
            dt.append(r22._buch_fmt([row['D']*S-hi,row['D']*S-lo],S,5))
        parts.append(line([row['N'],row['T'],row['D']]+dt+[r22._buch_fmt(row['u_rat_z_Q'],Q,5)]+
                          [r22._buch_fmt(v,S,5) for v in row['u_F_z2_z3']]))
    return '\n'.join(parts)


def models23(rows,sources,pre22):
    """Directed enclosures of all five centers on precisely the sealed source support."""
    S=pre22['scale']; Q=1<<28; H=1<<48; lift=Q//S
    ps=np.asarray(sources,np.int64)
    xmax=max(r['N']*r['N']//int(ps[r['q_slice'][0]]) for r in rows)
    holes=[(a*a,min(xmax,(b+1)*(b+1))) for a,b in pre22['blocks'] if a*a<=xmax]
    primes=_b23_prime_prefix(xmax,ps,holes)
    pi_reader,pi_cache=_b23_rank_reader(primes,holes,ps)
    assert np.array_equal(primes[:len(ps)],ps) and primes[len(ps)]>rows[-1]['N']
    hmax=max(max(r['N'],r['N']*r['N']//int(ps[r['q_slice'][0]])//r['z']) for r in rows)
    small=primes[:primes.searchsorted(hmax,'right')].astype(np.int64)
    vl,vh,hl,hh=_b23_rat_prefix(ps,H)
    if len(small)==len(ps):
        assert np.array_equal(small,ps)
        hl2,hh2=hl,hh
    else:
        _,_,hl2,hh2=_b23_rat_prefix(small,H)
    unit=H//Q
    vlo=vl//unit; vhi=-(-vh//unit)
    fac=[1,1]
    while fac[-1]<=max(xmax,max(r['z']*r['z']*r['z'] for r in rows)):
        fac.append(fac[-1]*len(fac))
    fac=np.asarray(fac,np.int64)
    shells=[]; corrections=[]; floor_equality=[]; spots=[]; fmin=3*S; fmax=0
    seconds=0
    for r,pre in zip(rows,pre22['rows']):
        n=r['N']; z=r['z']; T=r['T']; i,j=r['q_slice']
        assert n==pre['N'] and z==pre['z'] and T==pre['T']
        q=ps[i:j]; x=n*n//q
        assert int(x[0])*int(x[0])<n*n*n and int(x[0])<n*n
        iz=int(small.searchsorted(z,'right')); jn=int(small.searchsorted(n,'right'))
        assert i==iz and j==jn
        iq=np.arange(i+1,j+1,dtype=np.int64)
        upper=small.searchsorted(x//z,side='right')
        assert np.all(upper>=iz)
        ir=ps[:jn].searchsorted(np.minimum(n,x//z),side='right')
        # Exact rational V(N)/V(q) from clipped prime prefix products. Reduce
        # prefix limbs outward before division so all products fit signed int64.
        ratio_lo=vlo[j]*Q//vhi[iq]
        ratio_hi=-(-vhi[j]*Q//vlo[iq])
        ratio_hi=np.minimum(Q,ratio_hi)
        assert np.all((ratio_lo<=ratio_hi)&(ratio_lo>0))
        h1lo=(hl[ir]-hl[iz])//unit;h1hi=-(-(hh[ir]-hh[iz])//unit)
        b1lo=(Q+h1lo)*Q//(2*Q-ratio_lo)
        b1hi=-(-(Q+h1hi)*Q//(2*Q-ratio_hi))
        R1=[2*jn*b1lo//(q*lift),-(-2*jn*b1hi//(q*lift))]
        pix=pi_reader(x)
        d2lo=pix.astype(np.int64)*Q//x; d2hi=-(-pix.astype(np.int64)*Q//x)
        h2lo=(hl2[upper]-hl2[iz])//unit;h2hi=-(-(hh2[upper]-hh2[iz])//unit)
        b2base_l=(Q+h2lo)*d2lo//Q; b2base_h=-(-(Q+h2hi)*d2hi//Q)
        base=[int((2*n*b2base_l//(q*lift)).sum()),int((-(-2*n*b2base_h//(q*lift))).sum())]
        geom=n*n>q*z*z*z
        assert int(geom.sum())==pre['above3'] and np.all(geom|(x<=z*z*z))
        for t in np.flatnonzero(geom&(x==z*z*z)):
            floor_equality.append([n,int(q[t]),int(x[t])])
        for t in np.flatnonzero(x>z*z*z):
            top=int(x[t])//(z*z)
            candidates=small[iz:small.searchsorted(top,'right')].tolist()
            harmonic=Fraction(); pair=Fraction()
            for p in candidates:
                pair+=harmonic/p;harmonic+=Fraction(1,p)
            h2lo[t]+=math.floor(pair*Q); h2hi[t]+=math.ceil(pair*Q)
            increment=Fraction(2*n*int(pix[t]),int(q[t])*int(x[t]))*pair
            corrections.append([n,int(q[t]),int(x[t]),top,candidates,str(pair),str(increment)])
            seconds+=len(candidates)*(len(candidates)-1)//2
        b2lo=(Q+h2lo)*d2lo//Q; b2hi=-(-(Q+h2hi)*d2hi//Q)
        R2=[2*n*b2lo//(q*lift),-(-2*n*b2hi//(q*lift))]
        # Factorial-rung interpolation of the pinned integer anchor decomposition.
        fl,fh=_b23_fratio(x,z,fac,S);oml,omh=_b23_fomega(fl,fh,S,pre22['egamma_ticks'])
        fmin=min(fmin,int(fl.min()));fmax=max(fmax,int(fh.max()))
        prod=Fraction(pre['product']); a=2*n*prod*S
        ml=math.floor(a)//q; mh=-(-math.ceil(a)//q)
        F=[ml*oml//S,-(-mh*omh//S)]
        edge=[r20.split20(n,2,5),r20.split20(n,1,4),r20.split20(n,3,25)]
        ids=2*np.searchsorted(edge,q,side='left')+(q%4==3)
        bands=[]
        for g in range(8):
            obs,mlo,mhi,blo,bhi=pre['bands'][g]
            mask=ids==g
            assert int(ml[mask].sum())==mlo and int(mh[mask].sum())==mhi
            bands.append([obs,[mlo,mhi],[blo,bhi]]+
                         [[int(l[mask].sum()),int(h[mask].sum())] for l,h in (R1,R2,F)])
        for L,R in (R1,R2,F):assert np.all((L>=0)&(L<=R))
        # One independent exact Fraction check per block, including an interior
        # term with nonempty H and nontrivial V(N)/V(q) in the first block.
        if n==pre['block']:
            for t in ([int(q.searchsorted(n//2)),len(q)-2] if n==rows[0]['N'] else [len(q)-2]):
                audit=b23_exact_rational(n,int(q[t]),z,primes,pi_reader)
                rr1,rr2=audit['R1'],audit['R2']
                assert rr1==b23_exact_R1(n,int(q[t]),z,ps[:jn])
                assert int(R1[0][t])<=rr1*S<=int(R1[1][t])
                assert int(R2[0][t])<=rr2*S<=int(R2[1][t])
                spots.append([n,int(q[t]),int(x[t]),int(pix[t]),str(rr1),str(rr2)])
        zratio=[vlo[j]*Q//vhi[iz],-(-vhi[j]*Q//vlo[iz])]
        rung=[]
        for a in (z*z,z*z*z):
            l,h=_b23_fratio(a,z,fac,S);rung.append([int(l),int(h)])
        shells.append(dict(N=n,z=z,T=T,D=r['D']['50'],block=pre['block'],bands=bands,R2_base_ticks=base,
                           u_rat_z_Q=[int(4*Q-2*zratio[1]),int(4*Q-2*zratio[0])],
                           u_F_z2_z3=rung,u_F_range=[int(fl.min()),int(fh.max())]))
    assert len(shells)==len(rows)==len(pre22['rows'])
    summary=_b23_center_summary(shells,S)
    return dict(rows=shells,summary=summary,gates=summary['gates'],scale=S,ratio_scale=Q,
                rational_prefix_scale=H,labels=list(_B23_MODELS),max_x=xmax,max_H_endpoint=hmax,
                generated_prime_count=int(pi_reader(xmax)),explicit_prime_count=len(primes),rational_spots=spots,
                excluded_physical_target_intervals=holes,aggregate_pi_queries=sorted(pi_cache.items()),
                corrections=corrections,floor_equality=floor_equality,contributing_double_pairs=seconds,flog_u_range=[fmin,fmax],
                schema={'bands':'Each chirality band is [D, M interval, B interval, R1 interval, R2 interval, F interval] with model-center endpoints in ticks. Signs and errors use D minus center. Order is the Run22 band order.',
                        'R1_R2':'R1 is exactly 2*pi(N)*(1+H1)/(q*(2-product_{q<p<=N}(p-1)/p)); R2 is 2N*pi(x)*(1+H2+Hpair)/(q*x). Each finite rational source expression is recoverable from N,q,z and the displayed formula. All pooled values use directed integer enclosures. rational_spots additionally stores exact reduced Fraction terms.',
                        'u_R1':'2*(2-V(N)/V(q)); u_rat(N)=2 exactly since its product ratio is one. u_rat_z_Q is the exact-product endpoint enclosure at q=z.',
                        'F':'F retains the continuous center amplitude 2NV(z)exp(gamma)/q and replaces u by the piecewise-linear rung ratio. The pinned Lean flog returns integer j; the chosen interpolation uses j+anchorScaleMantissaQ/j, or j+(x-j!)/(j*j!). omega(u)=0 below 1; every sampled F value is above 1. Shape uses 1/u on [1,2], (1+ln(u-1))/u on [2,3].',
                        'R2_pair':'At x>z cubed each correction is [N,q,x,floor(x/z²),eligible primes,exact sum of 1/(p1*p2) for p1<p2,exact weighted R2 increment]. This finite suggested correction is included inside 1+H. R2_base_ticks encloses the uncorrected center separately. The geometric threshold uses N²/q before flooring. floor_equality contains every geometric crossing rounded back to equality.',
                        'prefix':'R2 uses the 13# prefix chart with square-onset q*u progressions outside all destination shell blocks. Any destination intervals within the global earlier cofactor prefix are excluded from physical generation, and exact integer prime ranks inside/across them use descending distinct-quotient counts and the square cutoff. R1 only consumes its input alphabet up to N.'})

# B2 OVERLAP

def rung23(sources):
    """Compute exact rough prefix ranks on the requested dependency graph."""
    from bisect import bisect_right
    src=np.asarray(sources,np.int64)
    js=[(n,24,120) for n in range(14400,14416)]+[(n,120,402) for n in range(161604,161620)]
    imax=bisect_right(sources,402)
    requests=[[] for _ in range(imax+1)]
    for n,lower,upper in js:
        a=bisect_right(sources,lower);b=bisect_right(sources,upper)
        for x in (n*n,n*n+2*n):
            requests[a].append(x);requests[b].append(x)
            for i in range(a,b):requests[i].append(x//sources[i])
    need=[np.unique(np.asarray(lst,np.int64)) for lst in requests]
    for i in range(imax,6,-1):
        p=int(src[i-1]);x=need[i];large=x[x>p*p]
        need[i-1]=np.unique(np.concatenate((need[i-1],large,large//p)))
    slots,_=r21._l21_slots()
    W=math.prod(sources[:6]);left=need[6]
    vals=[None]*len(need)
    vals[6]=len(slots)*(left//W)+slots.searchsorted(left%W,side='right')
    for i in range(7,imax+1):
        x=need[i];p=int(src[i-1]);low=x<=p*p
        y=np.empty(len(x),np.int64);a=x[low]
        y[low]=np.where(a==0,0,1+np.maximum(0,src.searchsorted(a,side='right')-i))
        a=x[~low];prev=need[i-1]
        y[~low]=vals[i-1][prev.searchsorted(a)]-vals[i-1][prev.searchsorted(a//p)]
        vals[i]=y
    def get(i,x):
        at=int(need[i].searchsorted(x));assert need[i][at]==x
        return int(vals[i][at])
    rows=[]
    for n,lower,upper in js:
        a=bisect_right(sources,lower);b=bisect_right(sources,upper);L=n*n;U=L+2*n
        sl=[]
        for v in (L,U):
            debit=[get(i,v//sources[i]) for i in range(a,b)]
            y=get(b,v);base=get(a,v)
            assert y==base-sum(debit)
            sl.append([y,base,debit])
        diff=[u-l for u,l in zip(sl[1][2],sl[0][2])]
        for j,i in enumerate(range(a,b)):
            p=sources[i];co=np.arange(L//p+1,U//p+1,dtype=np.int64)
            for head in sources[:i]:
                co=co[r18.b_pulse_z(co,head)==0]
            assert len(co)==diff[j]
        rows.append(dict(N=n,L=L,U=U,z0=lower,z=upper,p=sources[a:b],
                         left=sl[0],right=sl[1],cofactor_interval_debits=diff,T=sl[1][0]-sl[0][0]))
    harmonics=[]
    for lo,hi,j in ((24,120,4),(120,402,5),(120,720,5)):
        primes=sources[bisect_right(sources,lo):bisect_right(sources,hi)]
        mass=sum((Fraction(1,p) for p in primes),Fraction())
        progress=Fraction(hi-lo,math.factorial(j+1)-lo)
        harmonics.append(dict(lo=lo,hi=hi,j=j,prime_count=len(primes),sum=str(mass),
                              flog_hi=str(j+progress),rung_fraction=str(progress),
                              full_benchmark=str(Fraction(1,j)),fractional_linear_benchmark=str(progress/j),
                              difference_from_full=str(mass-Fraction(1,j)),multiple_of_full=str(j*mass)))
    return {'rows':rows,'harmonics':harmonics,'prefix_values':sum(map(len,need))}


def credit23(rows,sources,pre22):
    """Count ordered earlier prime cofactors on the full physical open-shell clip."""
    from itertools import groupby
    src=np.asarray(sources,np.int64)
    high=max(r['N'] for r in rows)
    assert src[0]==2 and np.all(np.diff(src)>0)
    rank=src.searchsorted(np.arange(high+1),side='right')
    pre={r['N']:r for r in pre22['rows']};out=[]
    for base,it in groupby(rows,key=lambda r:r['block_start']):
        group=list(it);H=len(group);N=np.array([r['N'] for r in group],np.int64)
        z=np.array([r['z'] for r in group],np.int64)
        L=N*N;U=L+2*N;last=int(U[-1]); by_rail=np.zeros((H,4,3),np.int64)
        offers=[None]*H
        for d0 in src[src>z.min()]:
            p=int(d0)
            qmax=math.isqrt(last//p)
            if qmax<p:break
            q=src[np.searchsorted(src,p):np.searchsorted(src,qmax,side='right')]
            pair=p*q
            low=np.maximum(L[:,None]//pair,q-1)
            hi=U[:,None]//pair
            take=(p>z[:,None])&(hi>low)
            assert np.all((~take)|(hi<=N[:,None]))
            allr=np.where(take,rank[np.minimum(hi,high)]-rank[np.minimum(low,high)],0)
            diag=take&(low<q)&(q<=hi)
            same=q==p
            cube=(diag&same).sum(axis=1)
            twice=allr[:,same].sum(axis=1)-cube+(diag&~same).sum(axis=1)
            distinct=allr.sum(axis=1)-cube-twice
            assert np.all(distinct>=0)
            rail=(1,5,7,11).index(p%12)
            by_rail[:,rail]+=np.column_stack((cube,twice,distinct))
            for j in range(H):
                if offers[j] is not None or not allr[j].any():continue
                k=int(np.flatnonzero(allr[j])[0]);b=int(q[k]);c=int(src[rank[low[j,k]]])
                x=p*b*c;assert L[j]<x<=U[j] and z[j]<p<=b<=c<=N[j]
                offers[j]=[p,b,c,x]
        for j,v in enumerate(group):
            a,b,c=map(int,by_rail[j].sum(axis=0)); O2=b+3*c;O3=c;ex=b+2*c
            delta={}
            for d,(cut,nw,narrow,w13,w17,n13,n17) in pre[v['N']]['hybrid'].items():
                raw=w17+narrow
                delta[d]=[raw,raw-ex,v['T']-(raw-ex)]
            out.append(dict(N=v['N'],block=base,T=v['T'],D=v['D']['50'],N3=a+b+c,O2=O2,O3=O3,
                            excess3=ex,prime_forecast=v['T']-v['D']['50']+ex,classes=[a,b,c],
                            classes_by_lpf_rail=by_rail[j].tolist(),example=offers[j],by_delta=delta))
    summary={}
    for d in out[0]['by_delta']:
        result={}
        for i,name in enumerate(('raw','credited')):
            values=[Fraction(r['by_delta'][d][i],r['T']) for r in out]
            worst=max(range(len(values)),key=values.__getitem__)
            result[name]=dict(clear=sum(v<1 for v in values),max_ratio=str(values[worst]),
                              worst_N=out[worst]['N'],min_margin=min(r['T']-r['by_delta'][d][i] for r in out))
        summary[d]=result
    ru=rung23(sources)
    available={r['N']:r['T'] for r in out}
    assert all(r['T']==available[r['N']] for r in ru['rows'] if r['N'] in available)
    return {'rows':out,'by_delta':summary,'rungs':ru,
            'checks':{'all_rung_endpoints':all(row['right'][0]-row['left'][0]==row['T'] for row in ru['rows'])},
            'gates':dict([('positive_credit_every_shell',all(r['excess3']>0 for r in out))]+
                         [('credited_all_'+d,v['credited']['clear']==len(out)) for d,v in summary.items()])}


def check_credit23(credit,post):
    rows=credit['rows'];assert len(rows)==len(post)
    return {'matching_shells':all(r['N']==p['N'] for r,p in zip(rows,post)),
            'matching_offer_species':all(r['classes']==p['trip_m_hist'] for r,p in zip(rows,post)),
            'matching_O2_O3_N3_credit':all(all(r[k]==p[k] for k in ('N3','O2','O3','excess3')) for r,p in zip(rows,post)),
            'matching_prime_forecast':all(r['prime_forecast']==p['prime'] for r,p in zip(rows,post))}


def credit_tables(credit,post):
    lines=['## B2. Ordered overlap offers and factorial rungs','',
           'For ordered primes z < p ≤ q ≤ r, the cofactor r lies in the interval from max(q−1, ⌊L/(pq)⌋) exclusive to ⌊U/(pq)⌋ inclusive. An earlier prime rank counts this interval. Since pq ≥ (z+1)² ≥ N+1, every admitted r is at most N. The cofactor search uses q ≤ ⌊√(U/p)⌋. Each physical triprime has exactly one ordered factorization and at most three distinct active source labels. A cube contributes zero net credit, a product with exactly two equal factors contributes one and a squarefree triple contributes two. Subtracting this credit from the cyclic debit therefore gives an upper bound for the union of strikes.','',
           '| δ | Coverage | Raw clears | Credited clears | Worst raw ratio at N | Worst credited ratio at N | Minimum margin raw / credited |',
           '|---|---:|---:|---:|---|---|---|']
    for d,t in credit['by_delta'].items():
        a=t['raw'];b=t['credited']
        lines.append(f"| {d} | {len(post)} | {a['clear']} | {b['clear']} | {a['max_ratio']} at {a['worst_N']} | {b['max_ratio']} at {b['worst_N']} | {a['min_margin']} / {b['min_margin']} |")
    lines+=['','| N | T | D | Cubes / repeated / squarefree triples | O₂ | O₃ | Credit | Prime forecast / replay | Credited 17# numerators, δ = .20 / .25 / .30 / .35 |',
            '|---:|---:|---:|---|---:|---:|---:|---|---|']
    for r,p in zip(credit['rows'],post):
        budgets=' / '.join(str(r['by_delta'][d][1]) for d in ('1/5','1/4','3/10','7/20'))
        classes=' / '.join(map(str,r['classes']))
        lines.append(f"| {r['N']} | {r['T']} | {r['D']} | {classes} | {r['O2']} | {r['O3']} | {r['excess3']} | {r['prime_forecast']} / {p['prime']} | {budgets} |")
    lines+=['','For each shell endpoint x, the third quantity below sums the ranks Bₚ₋₁(⌊x/p⌋) on the intervening source rows. The receipt retains every summand and its shell difference. Earlier-cofactor division pulses independently replay each of those differences.','',
            '| N | z₀ → z | Lower endpoint Bz₀ / debit / Bz | Upper endpoint Bz₀ / debit / Bz | T |',
            '|---:|---|---|---|---:|']
    for r in credit['rungs']['rows']:
        l=r['left'];u=r['right']
        lines.append(f"| {r['N']} | {r['z0']} → {r['z']} | {l[1]} / {sum(l[2])} / {l[0]} | {u[1]} / {sum(u[2])} / {u[0]} | {r['T']} |")
    lines+=['','| Prime interval | Count | Flog at upper end | Exact prime reciprocal sum | 1/j | Sum divided by 1/j |',
            '|---|---:|---:|---|---:|---:|']
    for h in credit['rungs']['harmonics']:
        lines.append(f"| ({h['lo']},{h['hi']}] | {h['prime_count']} | {h['flog_hi']} | {h['sum']} | {h['full_benchmark']} | {float(Fraction(h['multiple_of_full'])):.6f} |")
    return '\n'.join(lines)

# DRIVER
def load_pins():
    path,=(ROOT/'research').glob('Run22_Weighted*/receipt*.json')
    raw=path.read_bytes()
    digest=r21.sha21(raw)
    assert digest=='d1f1116f9922e1f38ccc8e6c7ca9a6315517114c55044d8f621753a89b6c2598'
    doc=json.loads(raw);old=doc['results']
    assert r21.sha21(r21.json21(old))==doc['results_sha256']
    inputs={str(path.relative_to(ROOT)):[digest,doc['results_sha256']]}
    cache={}
    for name,fingerprint in old['inputs'].items():
        if name.endswith('.lean'):
            assert r21.sha21(r19.git_blob(r20.PIN20,name))==fingerprint
        elif name.startswith(('research/Run16B','research/Run21')):
            raw=(ROOT/name).read_bytes();assert r21.sha21(raw)==fingerprint[0]
            obj=json.loads(raw)['results']
            assert r21.sha21(r21.json21(obj))==fingerprint[1]
            cache[name.split('/')[1].split('_')[0]]=obj
        else:continue
        inputs[name]=fingerprint
    assert len(inputs)==9 and set(cache)=={'Run21','Run16B'}
    return inputs,cache,old


def prefix_tables(rows):
    lines=['## A1. Odd-prefix transfers','','All costs below are outward upper bounds normalized by the target k⁻³⁄⁴. The two component columns omit the tail. Both combined bounds charge it once. Run 22 parity-split and joint rational endpoints were reproduced exactly. The two integer branches are evaluated at t and ⌊t/2⌋, each relative to its own lower endpoint.','',
           '| m | Factor | Checked t | Odd cost | Half-address cost | Triangle + tail | Joint + tail | M(V) | M(U) |',
           '|---:|---|---:|---:|---:|---:|---:|---:|---:|']
    for r in rows:
        fmt=lambda x: f"{r22.normalized(x,r['k']):.8f}"
        for t in r['lifts']:
            values=[t['first']['finite'][1],t['half']['finite'][1],t['triangle']['upper'],t['joint']['upper']]
            lines.append(f"| {r['m']} | {t['factor']} | {t['addresses']} | "+
                         ' | '.join(map(fmt,values))+f" | {t['M_V']} | {t['M_U']} |")
    lines+=['','### Three odd-species partitions','',
            'Odd uses the prescribed partition of the odd physical support. Full + joint donor also bounds the even contribution by its single odd-cofactor walk. Full + split donor applies the same partition rule a second time to those odd cofactors, measuring them at their physical addresses 2b. Each listed component is finite.','',
            '| m | Anchor | Split | Odd component bounds | Odd + tail | Full + joint donor | Full + split donor |',
            '|---:|---:|---:|---|---:|---:|---:|']
    for r in rows:
        for A,c in r['charts'].items():
            for i,g in enumerate(c['splits'],1):
                terms=', '.join(fmt_local(v['finite'][1],r) for v in g['pieces'])
                vals=[fmt_local(g[key]['upper'],r) for key in ('odd','full_with_joint_donor','full_same_split')]
                lines.append(f"| {r['m']} | {A} | {i} | {terms} | "+' | '.join(vals)+' |')
    lines+=['','Component orders are (1) locked and joint rough, (2) primes with large-owner semiprimes, locked, rotating with large higher-depth contributors, and (3) depths 1–2, 3–4, 5–6 and 7 or more. The donor pieces and rational endpoints are in the receipt.',
            '','### How much of each depth-one and depth-two drift cancels?','',
            'Credit is the sum of the smaller ticks in each opposite-sign rank pair. It is applied once to each sign. The combined saving is twice the credit divided by the total unmated mass.','',
            '| m | Domain | Prime count | Semiprime count | Prime credit share | Semiprime credit share | Combined saving | Both above 95% |',
            '|---:|---|---:|---:|---:|---:|---:|---|']
    for r in rows:
        for key in ('depth','donor_depth'):
            v=r['charts']['900'][key];credit=v['credit_each']
            lines.append(f"| {r['m']} | {key} | {v['prime_count']} | {v['semiprime_count']} | "+
                         ' | '.join(f'{float(x):.7f}' for x in (Fraction(credit,v['prime_mass']),Fraction(credit,v['semiprime_mass']),Fraction(v['combined_saved'])))+
                         f" | {v['over95_both']} |")
    lines+=['','### Finest passing owner partitions on the finite grid','',
            'This census enumerates all 52 partitions of five odd owner classes. Bit assignments are PA=1, locked=2, rotating=4, large semiprimes=8 and large higher-depth=16. A block mask is the sum of its bits. The table lists every partition tied for the greatest number of separate buckets with a strict 0.10 certificate. The depth-pair split cuts across these five owner classes and is reported above. The receipt includes the certified upper bounds for all 52 alternatives on every chart.','',
            '| m | Anchor | Odd passes / 52 | Finest odd masks | With joint donor passes / 52 | Finest full masks |',
            '|---:|---:|---:|---|---:|---|']
    for r in rows:
        for A,v in r['charts'].items():
            c=v['census']; fmtm=lambda items:' / '.join(','.join(map(str,p)) for p in items) or 'none'
            lines.append(f"| {r['m']} | {A} | {sum(p['odd_pass'] for p in c['parts'])} | {fmtm(c['finest_odd'])} | "+
                         f"{sum(p['full_pass'] for p in c['parts'])} | {fmtm(c['finest_full'])} |")
    lines+=['','### Macro and intra-wave costs on each layer','',
            'The slow walk includes the event at its boundary tA when present. The fast component is the change since that boundary. The initial partial wave starts at V. Gross costs use absolute values before the two components are added. Signed shares use the sign of the full layer prefix and sum to one when the layer cost is positive. The printed costs use snapped integer weights and exclude the common tail.','',
            '| m | A | Factor | Standalone layer | Events | Joint cost | Gross slow | Gross fast | Slow signed share | Fast signed share |',
            '|---:|---:|---|---|---:|---:|---:|---:|---:|---:|']
    for r in rows:
        V=r['V'];tick=Fraction(r['k'],(1<<55)*V*V*V)
        for A,streams in r['waves'].items():
            for label,cells in streams.items():
                for name,(base,slow,fast,macro,micro,num) in cells.items():
                    vals=[fmt_local(tick*t,r) for t in (base,slow,fast)]
                    shares=[f'{float(Fraction(t,base)):.7f}' if base else 'empty' for t in (macro,micro)]
                    lines.append(f"| {r['m']} | {A} | {label} | {name} | {num} | "+' | '.join(vals+shares)+' |')
    lines+=['','Each gross upper bound below adds a single tail and covers rounding using at most three event ticks per address. The positive variation of the slow path is at most the event count. The fast path has at most one event tick and one boundary-reset tick per contributing address in total. The μ column covers the odd walk. Each twisted column includes all of its physical support.','',
            '| m | Anchor | μ odd | χ₋₄ | χ₋₃ | χ₊₁₂ |','|---:|---:|---:|---:|---:|---:|']
    for r in rows:
        for A,v in r['wave_gross'].items():
            lines.append(f"| {r['m']} | {A} | "+' | '.join(fmt_local(v[f]['upper'],r) for f in FACTORS)+' |')
    return '\n'.join(lines)


def fmt_local(value,row):
    return f"{r22.normalized(value,row['k']):.8f}"


def common_rules(charts):
    result={}
    for label in ('odd','full'):
        pools=[{tuple(sorted(v['masks'])) for v in c['census']['parts'] if v[label+'_pass']} for c in charts]
        shared=sorted(set.intersection(*pools))
        size=max(map(len,shared),default=0)
        result[label]={'count':len(shared),'max_buckets':size,'finest':[p for p in shared if len(p)==size],
                       'all':shared}
    return result




def run23():
    rows,sources,base=r22.prospective()
    credit=credit23(rows,sources,base)
    models=models23(rows,sources,base)
    base_digest=r21.sha21(r21.json21(base))
    pre={'base22_seal':base_digest,'models':models,'credit':credit}
    seal=r21.sha21(r21.json21(pre))
    print('All seven source forecasts sealed',seal,flush=True)
    post=r22.post_shells(rows,sources)
    post_checks=check_credit23(credit,post)
    assert all(post_checks.values()) and all(credit['checks'].values())
    assert r21.sha21(r21.json21(pre))==seal
    del rows,sources
    inputs,cache,old22=load_pins()
    assert old22['B_seal']==base_digest and old22['B_post']==post
    old_by={(v['m'],v['factor']):v for v in old22['A_rows']}
    poly=septics(cache['Run16B'])
    assert all(poly['checks'].values())
    assert old22['A_sextics']['cumulative_jensen_count']+poly['septic_jensen_count']==poly['cumulative_jensen_count']
    assert sum(len(c['roots']) for c in cache['Run21']['A_quintics']['jensen'])==165
    ms=(24,32,48,64,80,96,112)
    top=ms[-1];data,spine=r21.native21(8*top*top*top)
    walks=global_walks(data);experiments=[];waves=[]
    for m in ms:
        actual=r22.folded_wave(m,data)
        assert actual==next(w for w in old22['A_waveforms'] if w['m']==m)
        waves.append(actual)
        experiments.append(analyze_frontier(m,data,walks,old_by))
        print('Audited both integer lifts, folded waveform and owner charts at m =',m,flush=True)
    charts=[c for r in experiments for c in r['charts'].values()]
    common=common_rules(charts)
    counts={}
    for i in range(3):
        counts[str(i+1)]={key:{level:sum(c['splits'][i][key][level] for c in charts)
                              for level in ('sub010','sub1')} for key in ('odd','full_with_joint_donor','full_same_split')}
    checks={'LIFTS-REPLAY':len(experiments)==7,'SEPTIC-NEGATIVE-231':poly['negative_jensen_count']==231,
            'DEPTH-PAIR-CREDITS-95PCT-BOTH-ALL':all(c['depth']['over95_both'] for c in charts),
            'TWISTED-GROSS-SLOW-FAST-H1-ALL':all(v[f]['sub1'] for r in experiments for v in r['wave_gross'].values() for f in FACTORS[1:])}
    for group,dd in counts.items():
        for kind in ('odd','full_with_joint_donor','full_same_split'):
            for level in ('sub010','sub1'):
                checks['SPLIT'+group+'-'+kind.upper().replace('_','-')+'-'+level.upper()+'-ALL']=dd[kind][level]==len(charts)
    for prefix,gg in [('MODEL-',models['gates']),('CREDIT-',credit['gates'])]:
        checks.update({prefix+k.upper().replace('_','-').replace('/','OF'):bool(v) for k,v in gg.items()})
    gates={('R23-POS-' if value else 'R23-GUARD-')+key:value for key,value in checks.items()}
    results={'tier':'C','inputs':inputs,'kernel_commit':r20.PIN20,'prospective_seal':seal,'B_pre':pre,
             'B_post':post,'B_checks':post_checks,'A_rows':experiments,'A_counts':counts,'A_common_rules':common,'A_waveforms':waves,
             'A_spine':spine,'A_septics':poly,'gates':gates}
    ops={'square_cutoff_factorial_addresses':data.high,'folded_root_checks':sum(w['root_checks'] for w in waves),
         'lift_identity_checks':sum(t['addresses'] for r in experiments for t in r['lifts']),
         'physical_chart_shear_checks':sum(sum(r['shear_events'].values()) for r in experiments),
         'owner_partitions':len(charts)*52,'septic_real_brackets':poly['negative_jensen_count'],
         'sealed_shells':len(post),'source_addresses':sum(rs['q_slice'][1]-rs['q_slice'][0] for rs in base['rows']),
         'factorial_rung_endpoint_checks':2*len(credit['rungs']['rows'])}
    digest=r21.sha21(r21.json21(results))
    blob=r21.json21(dict(all_checks_ok=True,tier='C',native_operator_receipts=ops,
                         results_sha256=digest,results=results))+b'\n'
    (HERE/'receipt_r23_principal_odd_prefix_discrete_buchstab.json').write_bytes(blob)
    focus=next(r for r in experiments if r['m']==64)
    sample=focus['charts']['900']['splits']
    c30=credit['by_delta']['3/10']; c25=credit['by_delta']['1/4']
    high_models=models['summary']['blocks'][-1]['models']
    model_scale=models['summary']['normalization_scale']
    model_comparison=', '.join(f"{name} {r22._buch_fmt(high_models[name]['mean_abs_over_sqrtT'],model_scale,3)}"
                               for name in ('M','B','R1','R2','F'))
    summary=['# Run 23 · Principal odd-prefix cancellation and prospective overlap credit','',
             f"Both absolute-prefix identities hold at all {ops['lift_identity_checks']:,} character/address comparisons. All seven principal and conductor-three parity-split and joint upper endpoints agree with their Run 22 rational certificates. Split 1 clears 0.10 on {counts['1']['odd']['sub010']}/21 odd charts and on {counts['1']['full_with_joint_donor']['sub010']}/21 full-support charts with a joint even donor. See the owner census for ties and finer partitions on individual frontiers.",
             '',f"At m=64, anchor 900, the normalized odd costs with one tail for Splits 1, 2 and 3 are {', '.join(fmt_local(c['odd']['upper'],focus) for c in sample)}. Each split preserves physical support. The change comes from which positive and negative contributors may cancel before an absolute value is taken.",
             '',f"Across all seven frontiers and all three anchors, {common['full']['count']} of the 52 partitions of the five odd owner classes clear 0.10 for full μ with an independently matched even donor. The largest number of separate buckets among those common rules is {common['full']['max_buckets']}. Their finest block masks are {common['full']['finest']}, using PA=1, locked=2, rotating=4, large semiprimes=8, large higher depth=16. These are common rules on the sampled grid.",
             '',f"Earlier prime cofactors predict all physical overlap credits before the target raster opens. At δ=0.30 this takes the 17# hybrid from {c30['raw']['clear']} to {c30['credited']['clear']} certified shells of 388, with minimum margin {c30['credited']['min_margin']}. At δ=0.25 the credited hybrid clears {c25['credited']['clear']}/388. The independent physical fold recovers every predicted prime count.",
             '',f"The highest shell block gives the following mean absolute errors in units of √T: {model_comparison}. Both proposed rational density centers have much larger normalized errors on this block. The two-step correction has {models['contributing_double_pairs']} eligible prime pairs across {len(models['corrections'])} integer crossings.",
             '',f"The three-band septic identity and original-variable intervals certify {poly['negative_jensen_count']} negative roots on 33 supplied Jensen moment windows. The cumulative finite total across degrees 3–7 is {poly['cumulative_jensen_count']}.",
             '','## Mechanisms and scope','',
             'For a positive integer t, every even squarefree address through t is uniquely 2b with b odd and squarefree. This gives M(t)=O(t)−O(⌊t/2⌋) for bare Möbius. In the conductor-three channel χ₋₃(2)=−1 gives a plus sign. Subtract the identity at V before measuring the prefix mass. The even donor uses the derivative weight at the physical address 2b. Each upper interval includes exactly one integral tail k/(3U³).',
             '', 'On each clipped signed layer, the rank-matching tick cost equals the sum of successive weight drops times the absolute prefix. The last drop is to zero. Splitting into more layers can remove cancellation between signs. The raw rational derivative weight is enclosed in ticks of k/(2⁵⁵V³) using the additive square ruler. All seven frontiers regenerate the folded KFlexp wave and check its two-limb root extraction and signed interval against the sealed predecessor. Finite pass decisions compare integer fourth powers.',
             '', 'The split comparisons and septic certificates apply on the recorded frontiers and polynomial degrees. A uniform odd-prefix bound, a certificate for every square shell, and a Jensen condition for arbitrary degree each require a further estimate. The five density centers are measured models. All 17# shell certificates use finite inequality bounds and exact prospective credit.',
             '', 'Reproduction commands, timings and independent checks are in the [manifest](MANIFEST_R23.md).',
             '',prefix_tables(experiments),'',septic_tables(poly),'',model_tables(models),'',credit_tables(credit,post),
             '','## Scientific gates','','| Gate | Passed |','|---|---|']
    summary.extend('| '+key+' | '+str(v)+' |' for key,v in gates.items())
    summary.extend(['','Canonical results SHA-256 `'+digest+'`. Full receipt SHA-256 `'+r21.sha21(blob)+'`.',''])
    (HERE/'findings_r23_principal_odd_prefix_discrete_buchstab.md').write_text('\n'.join(summary))
    print('Canonical and complete SHA-256',digest,r21.sha21(blob),len(blob),flush=True)


def audit_buchstab23():
    """Post-seal replay of every cofactor row and both rational model tables."""
    import base64
    import zlib

    base_path, = (ROOT / "research").glob("Run22_Weighted*/receipt*.json")
    lab_path, = HERE.glob("receipt_r23*.json")
    old = json.loads(base_path.read_bytes())["results"]["B_pre"]
    document = json.loads(lab_path.read_bytes())
    result = document["results"]
    assert r21.sha21(r21.json21(result)) == document["results_sha256"]
    assert r21.sha21(r21.json21(old)) == result["B_pre"]["base22_seal"]
    assert r21.sha21(r21.json21(result["B_pre"])) == result["prospective_seal"]
    capped = r21._l21_sources(4000)
    example = b23_exact_rational(4000, 67, primes=capped)
    assert example["pi_x"] == 21126 and example == b23_exact_rational(4000, 67)
    assert example["R1"] == b23_exact_R1(4000, 67, primes=r21._l21_sources(67))
    models = result["B_pre"]["models"]
    shells = old["rows"]
    sources = np.array(r21._l21_sources(max(row["N"] for row in shells)), np.int64)
    assert sources.tolist() == old["sources"]
    max_endpoint = max((r["N"] * (r["N"] + 2)) // int(sources[r["q_slice"][0]]) for r in shells)
    holes = [(a*a, min(max_endpoint, (b+1)*(b+1))) for a,b in old["blocks"] if a*a <= max_endpoint]
    prefix = _b23_prime_prefix(max_endpoint, sources, holes)
    ranks, _ = _b23_rank_reader(prefix, holes, sources)
    max_small = max(r["N"] * (r["N"] + 2) // int(sources[r["q_slice"][0]]) // int(sources[r["q_slice"][0]]) for r in shells)
    small_ranks = sources.searchsorted(np.arange(max_small + 1), side="right")
    assert max_small <= int(shells[-1]["N"])
    # Independent arbitrary-precision enclosure. Store only floors of the
    # reciprocals. A sum over k terms is at most k ticks above this floor sum.
    unit = 1 << 112
    prime_list = list(map(int, sources))
    harmonic = [0]
    for prime in prime_list:
        harmonic.append(harmonic[-1] + unit // prime)
    ticks = models["scale"]
    totals = dict(source_rows=0, prime_cofactors=0, square_cofactors=0, distinct_semiprime_cofactors=0,
                  compared_model_bands=0, geometric_crossings=0, nonempty_pair_lists=0)
    strict_over = [0, 0]
    examples = {}
    for row, model, physical in zip(shells, models["rows"], result["B_post"], strict=True):
        n, z = row["N"], row["z"]
        assert n == model["N"] == physical["N"] and z == math.isqrt(n)
        i,j = row["q_slice"]
        q = sources[i:j]
        least = int(q[0])
        left = n*n // q
        right = n*(n+2) // q
        assert left[-1] >= n > z and right[0] < least*least*least
        prime_part = ranks(right) - ranks(left)
        semi = np.zeros(len(q), np.int64)
        squares = 0
        for s in prime_list[i:int(sources.searchsorted(math.isqrt(int(right[0])), side="right"))]:
            # Only intervals ending at or above s*s can have an s-owned pair.
            stop = len(q) - int(right[::-1].searchsorted(s*s, side="left"))
            lo = np.maximum(s-1, left[:stop] // s)
            hi = right[:stop] // s
            semi[:stop] += small_ranks[hi] - small_ranks[lo]
            squares += int(((lo < s) & (hi >= s)).sum())
        packed = row["per_source"]
        raw = zlib.decompress(base64.b85decode(packed["zlib85"]))
        observed = np.frombuffer(raw, dtype=packed["dtype"]).reshape(packed["shape"])[:, 0]
        assert np.array_equal(prime_part + semi, observed)
        assert int(observed.sum()) == row["D"] == model["D"] == physical["D"]
        assert physical["prime"] == row["T"] - int(observed.sum()) + physical["O2"] - physical["O3"]
        totals["source_rows"] += len(q)
        totals["prime_cofactors"] += int(prime_part.sum())
        totals["square_cofactors"] += squares
        totals["distinct_semiprime_cofactors"] += int(semi.sum()) - squares

        # Recompute R1 backwards from the empty product at the largest q.
        # R2 uses the physical left endpoint's prime count and its own H cap.
        ceiling_rank = sources.searchsorted(left // z, side="right").tolist()
        assert int(left[0]) // z <= shells[-1]["N"]
        prime_counts = ranks(left).tolist()
        edges = [r20.split20(n, a, b) for a,b in ((2,5),(1,4),(3,25))]
        band_ids = (2*np.searchsorted(edges, q, side="left") + (q%4 == 3)).tolist()
        bounds = [[[0,0] for _ in range(8)] for _ in range(2)]
        prod_lo = prod_hi = unit
        addresses = left.tolist()
        for k in reversed(range(j-i)):
            p = prime_list[i+k]
            x = addresses[k]
            b = ceiling_rank[k]
            a = min(b, j)
            h1 = unit + harmonic[a] - harmonic[i]
            h2 = unit + harmonic[b] - harmonic[i]
            if x > z*z*z:
                totals["geometric_crossings"] += 1
                pair_count = int(sources.searchsorted(x//(z*z), side="right")) - i
                totals["nonempty_pair_lists"] += int(pair_count > 0)
                assert pair_count == 0  # receipt's empty extra harmonic on this grid
            numer1 = 2*j*unit
            numer2 = 2*n*prime_counts[k]
            b1, b2 = (model_bounds[band_ids[k]] for model_bounds in bounds)
            b1[0] += numer1*h1 // (p*(2*unit-prod_lo))
            b1[1] += -(-numer1*(h1+a-i) // (p*(2*unit-prod_hi)))
            b2[0] += numer2*h2 // (p*x)
            b2[1] += -(-numer2*(h2+b-i) // (p*x))
            prod_lo = prod_lo*(p-1)//p
            prod_hi = -(-prod_hi*(p-1)//p)
        for index, model_bounds in enumerate(bounds):
            for band, (low, high) in zip(model["bands"], model_bounds, strict=True):
                published_lo, published_hi = band[3+index]
                assert published_lo*unit <= low*ticks <= high*ticks <= published_hi*unit
                totals["compared_model_bands"] += 1
            strict_over[index] += sum(lo for lo,_ in model_bounds) > row["D"]*unit
        if n in (4000, 161604):
            examples[str(n)] = dict(D=row["D"], prime=int(prime_part.sum()), square=squares,
                                    distinct_semiprime=int(semi.sum())-squares,
                                    first_source=least, lower=int(left[0]), upper=int(right[0]))
    return dict(**totals, shell_count=len(shells), strictly_above_D=strict_over, examples=examples)


if __name__=='__main__':
    if sys.argv[1:] == ["--audit-buchstab"]:
        print(json.dumps(audit_buchstab23(), sort_keys=True))
    elif len(sys.argv) == 1:
        run23()
    else:
        raise SystemExit("usage: probe [--audit-buchstab]")
