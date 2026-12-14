"""Run 22. Finite rank-paired character budgets, Jensen sextics, and physical square shells."""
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
spec=importlib.util.spec_from_file_location("run21",next((ROOT/"research").glob("Run21_RH_*/probe*.py")))
r21=importlib.util.module_from_spec(spec)
spec.loader.exec_module(r21)
r20,r19,r18=r21.r20,r21.r19,r21.r18
b_pulse_z=r18.b_pulse_z

def folded_wave(m,data):
    """Full folded-sum evaluation, with two additive limbs past the uint64 cube limit."""
    k=420*m*m*m*m
    U=8*m*m*m
    V=math.isqrt(4*k-1)+1
    bits=58+(k.bit_length()-1)//2
    extra=1<<(bits-r18.DAMP_BITS)
    one=r18.DAMP_ONE
    base=1<<32
    tri=upper=fold=0
    examples=[]
    totals=np.zeros((4,4),dtype=np.int64)
    support=np.zeros(4,dtype=np.int64)
    for first in range(1,U+1,8192):
        d=np.arange(first,min(first+8192,U+1),dtype=np.int64)
        t=tri+np.cumsum(d)
        tri=int(t[-1]); pre=t-d; Q=pre+pre+d; prev=Q-d-d+1
        incU=np.cumsum(prev+prev+Q); incF=np.cumsum(prev+t-1)
        assert int(incU[-1])>0 and int(incF[-1])>=0
        # Each per-chunk cumulative sum fits signed int64 for every scheduled m.
        assert len(d)*3*int(Q[-1])<(1<<63)
        def limbs(origin,delta):
            v=origin%base+delta
            return origin//base+v//base,v%base
        vh,vl=limbs(upper,incU+pre)
        fh,fl=limbs(fold,incF)
        bl=fl+fl; bh=fh+fh+bl//base; bl%=base
        dif=vl-bl
        assert np.all((vh-bh)*base+dif==d)
        # Independent reconstruction after extraction, with no cubic overflow.
        qq=Q%base*d
        assert np.all(qq%base==vl) and np.all(Q//base*d+qq//base==vh)
        upper+=int(incU[-1]); fold+=int(incF[-1])
        inside=d>V
        if not np.any(inside):continue
        d=d[inside]; q=Q[inside].astype(np.uint64)
        lo=one-(one+q-1)//q; hi=one-one//q
        aa=np.full(len(d),one,np.uint64); bb=aa.copy(); steps=k
        while steps:
            if steps&1:
                aa=r18.mul_q62(aa,lo,False);bb=r18.mul_q62(bb,hi,True)
            steps//=2
            if steps:
                lo=r18.mul_q62(lo,lo,False);hi=r18.mul_q62(hi,hi,True)
        def weight(vec,up):
            a,b=np.divmod(vec,q)
            assert int(q.max())*extra+int(q.max())<(1<<64)
            return (a*extra+(b*extra+(q-1 if up else 0))//q).astype(np.int64)
        low=weight(aa,False); high=weight(bb,True)
        a0,b0=divmod(1<<bits,one)
        baseline=(a0*(one//q)+(a0*(one%q)+b0)//q).astype(np.int64)
        maglo=np.maximum(0,baseline-high); maghi=baseline+1-low
        assert np.all(low<=high) and np.all(maglo<=maghi)
        mu=data.mu[d]
        chi4=np.array([0,1,0,-1],np.int8)[d%4]
        chi3=np.array([0,1,-1],np.int8)[d%3]
        for i,c in enumerate((np.ones_like(mu),chi4,chi3,chi3*chi4)):
            signs=mu*c; pos=signs>0; neg=signs<0
            support[i]+=int(pos.sum()+neg.sum())
            totals[i]+=[int(low[pos].sum())-int(high[neg].sum()),int(high[pos].sum())-int(low[neg].sum()),
                        int(maglo[neg].sum())-int(maghi[pos].sum()),int(maghi[neg].sum())-int(maglo[pos].sum())]
        if len(examples)<1 or d[-1]==U:
            i=0 if not examples else -1
            examples.append([int(d[i]),int(q[i]),int(low[i]),int(high[i])])
    # Global absolute sum of every unsigned directed tick stays below int64.
    assert (1<<bits)//V+U<(1<<63)
    return {'m':m,'k':k,'V':V,'U':U,'bits':bits,'support_full':support.tolist(),
            'signed_atom_and_h1_ticks':totals.tolist(),'endpoints':examples,'root_checks':U}


# SECTION A1
FACTORS=("mu","chi_neg4","chi_neg3","chi_pos12")
ANCHORS=((900,3600,5040),(900,3600,5040),(900,3600,5040),(450,2310,3150))
def sign_values(d,data,i):
    if i==0:
        return data.mu[d]
    return data.mu[d]*r21.a21_character(d,"invL_"+FACTORS[i])


def weighted(drops,prefix):
    assert int(drops.sum())*int(np.max(abs(prefix),initial=0))<1<<63
    return int(np.dot(drops,prefix.astype(np.int64,copy=False)))


def rank_cost(weights,signs):
    credit,pairs=r21._audit_rank_pairs(weights,signs)
    return int(weights[signs!=0].sum())-2*credit,pairs,int(np.count_nonzero(signs))


def peak(prefix,n):
    square=prefix.astype(np.int64)*prefix
    i=int(np.argmax(square/n))
    num,den=int(square[i]),int(n[i])
    assert int(square.max())*int(n[-1])<1<<63
    assert np.all(square*den<=num*n.astype(np.int64))
    return [int(prefix[i]),den,str(Fraction(num,den))]


def character_row(m,i,data,n,w,physical):
    V,U,k=(physical[key] for key in ("V","U","k"))
    sign=sign_values(n,data,i)
    early=np.arange(1,V+1,dtype=np.int32)
    offset=int(sign_values(early,data,i).sum())
    pref=np.cumsum(sign,dtype=np.int32)
    drops=np.r_[w[:-1]-w[1:],w[-1]]
    assert np.all(drops>=0)
    tick=Fraction(k,(1<<55)*V*V*V)
    tail=Fraction(k,3*U*U*U)
    def interval(triple):
        cost,pairs,total=triple
        return [max(Fraction(),tick*(cost-pairs)),tick*(cost+total-pairs)]
    def record(triple):
        lo,hi=interval(triple)
        return dict(ticks=list(triple),finite=list(map(str,(lo,hi))),upper=str(hi+tail))
    joint=rank_cost(w,sign)
    assert joint[0]==weighted(drops,abs(pref))
    whole=record(joint)
    flo,fhi=interval(joint)
    direct_ticks=physical['signed_atom_and_h1_ticks'][i][2:]
    direct=Fraction(max(map(abs,direct_ticks)),1<<physical['bits'])
    assert direct<=fhi and joint[2]==physical['support_full'][i]
    odd=record(rank_cost(w[n%2==1],sign[n%2==1]))
    even=record(rank_cost(w[n%2==0],sign[n%2==0]))
    assert odd['ticks'][2]+even['ticks'][2]==joint[2]
    even_active=n[(n%2==0)&(sign!=0)]
    if len(even_active):
        b=even_active//2
        lift=-1 if i==0 else 1
        assert i in (0,2) and np.all(b%2==1)
        assert np.all(data.owner0[even_active]==2) and np.array_equal(sign_values(even_active,data,i),lift*sign_values(b,data,i))
    A=ANCHORS[i][0]
    blocks={}
    for W in (16,32,64,128,256):
        edges=range((V+1)//(A*W)*A*W,(U//(A*W)+1)*A*W,A*W)
        stats=[0,0,0]
        for e in edges:
            sl=slice(max(0,e-V-1),min(U+1,e+A*W)-V-1)
            for j,v in enumerate(rank_cost(w[sl],sign[sl])):
                stats[j]+=v
        assert stats[2]==joint[2] and stats[0]>=joint[0]
        blocks[str(W)]=record(stats)
    ceff=[x*x*x*x*k*k*k*9604 for x in (flo,fhi)]
    row=dict(m=m,factor=FACTORS[i],A=A,V=V,U=U,k=k,tick=str(tick),tail=str(tail),
             whole=whole,odd=odd,even=even,split_with_one_tail=str(Fraction(odd['finite'][1])+Fraction(even['finite'][1])+tail),
             blocks=blocks,M_V=offset,peaks=[peak(pref,n),peak(pref+offset,n)],
             ceff_fourth=list(map(str,ceff)),signed_ticks=direct_ticks,signed_bits=physical['bits'],
             direct_plus_tail=str(direct+tail),pass_one=r18._b_pass(fhi+tail,k),
             pass_tenth=r18._b_pass(10*(fhi+tail),k))
    if m not in (48,64,80,96):
        return row
    owners=data.owner0[n]
    active=sign!=0
    om=data.big_omega[n]
    assert np.all(np.where(owners==0,1,owners)*data.owner_cof[n]==n)
    details={}
    for anchor in ANCHORS[i]:
        locked=b_pulse_z(anchor,np.maximum(owners,1))!=0
        layer=np.select([n%2==0,owners==0,locked,owners<=32,om==2],[5,0,1,2,3],default=4)
        pieces=[rank_cost(w[active&(layer==v)],sign[active&(layer==v)]) for v in range(6)]
        large_mask=active&((layer==3)|(layer==4))
        large=rank_cost(w[large_mask],sign[large_mask])
        total_cost=sum(v[0] for v in pieces)
        parts=tuple(sum(v[j] for v in pieces) for j in range(3))
        coarse=tuple(parts[j]-pieces[3][j]-pieces[4][j]+large[j] for j in range(3))
        assert parts[2]==joint[2] and total_cost>=joint[0]
        assert joint[0]<=coarse[0]<=parts[0] and coarse[2]==parts[2]
        # Every boundary includes its endpoint in M(tA), including active even addresses.
        boundary=np.maximum(V,n//anchor*anchor)-V
        slow=np.r_[np.int32(0),pref][boundary]
        fast=pref-slow
        orient=np.sign(pref)
        wave=[weighted(drops,v) for v in (abs(slow),abs(fast),orient*slow,orient*fast)]
        assert wave[2]+wave[3]==joint[0] and sum(wave[:2])>=joint[0]
        details[str(anchor)]={'layers':[record(v) for v in pieces],'large_joint':record(large),
                              'combined':record(parts),'coarse':record(coarse),
                              'sum_layers_pass1':r18._b_pass(interval(parts)[1]+tail,k),
                              'coarse_pass1':r18._b_pass(interval(coarse)[1]+tail,k),'wave_ticks':wave}
    nb=n[:V]
    sg=sign[:V]
    core=np.where(nb%2==0,nb//2,nb)
    rail=np.take(np.array([2,0,2,2,2,0,2,1,2,2,2,1],np.int8),core%12)
    band={}
    orient=np.sign(pref[:V])
    at=int(np.argmax(abs(pref[:V])))
    for parity in (0,1):
        for even_slot in (0,1):
            for ch in range(3):
                pick=((om[:V]%2)==parity)&((nb%2==0)==bool(even_slot))&(rail==ch)
                flow=np.where(pick,sg,0)
                path=np.cumsum(flow,dtype=np.int32)
                band[f'{parity}/{even_slot}/{ch}']=[int(np.sum(flow>0)),int(np.sum(flow<0)),int(path[-1]),
                                                     int(path.min(initial=0)),int(path.max(initial=0)),int(path[at]),
                                                     weighted(drops[:V],orient*path)]
    assert sum(u[2] for u in band.values())==int(pref[V-1])
    assert sum(u[-1] for u in band.values())==weighted(drops[:V],abs(pref[:V]))
    assert sum(u[-2] for u in band.values())==int(pref[at])
    row['A2']={'charts':details,'band':band,'band_peak':[int(nb[at]),int(pref[at])],
               'band_weight_drop_fraction':str(Fraction(int(drops[:V].sum()),int(drops.sum())))}
    return row


# SECTION A3

def sextic_bands(co,x,y=None):
    g,f,e,d,c,b,leading=co
    assert leading==1
    half=Fraction(1,2)
    hat=r21.a21_hat
    band=Fraction()
    for degree in range(2,6):
        band=half*hat(band,band+x-1)
        if degree==3:
            cube_band=band
    y1=(1-b)*half
    first=hat(band+y1+f*half,band+x-y1+f*half)
    middle=(c*x+d)*(2*cube_band+x)
    if c:
        y2=(1-d/c)*half
        assert middle==c*hat(cube_band+y2,cube_band+x-y2)
    if y is None:
        y=x//2
    square=hat(y,x-y)+(2*y-1)*x
    return first+middle+e*square-b*f+g


def sextic_homogeneous(co,n,D):
    g,f,e,d,c,b,h=co
    dd=D*D
    d3=dd*D
    d4=dd*dd
    d5=d4*D
    diff=n-D
    h2=n*diff
    h3=n*(h2+diff*D)
    h4=n*(h3+diff*dd)
    h5=n*(h4+diff*d3)
    y=n//(2*D)
    sq=(n-2*y*D+D)*n+(2*y-1)*n*D
    return ((n*h+b*D)*(h*(h5+n*d4)+f*d5)
            +h*(c*n+d*D)*(h3+n*dd)*dd+h*e*sq*d4+(g*h-b*f)*d5*D)


def sextic_candidates(co,bound,D):
    if len(co)<7:
        return r21.a21_candidates(co,bound,D)
    derivative=[i*c for i,c in enumerate(co) if i]
    cuts={-bound*D,bound*D}
    cuts.update((a+b)//2 for a,b in r21.a21_candidates(derivative,bound,D))
    cuts=sorted(cuts)
    vals=[sextic_homogeneous(co,n,D) for n in cuts]
    brackets=[(a,a) for a,v in zip(cuts,vals) if not v]
    for a,b,left,right in zip(cuts,cuts[1:],vals,vals[1:]):
        if left*right>=0:
            continue
        while b-a>2:
            mid=(a+b)//2
            value=sextic_homogeneous(co,mid,D)
            if value==0:
                a=b=mid
                break
            if (left>0)==(value>0):
                a=mid
            else:
                b=mid
        brackets.append((a,b))
    return sorted(brackets)


def sextic_cell(name,box,D,C,R):
    leading=box[-1]
    assert leading[0]>0
    monic=[]
    for a,b in box[:-1]:
        quotients=[v/t for v in (a,b) for t in leading]
        monic.append((min(quotients),max(quotients)))
    monic.append((Fraction(1),Fraction(1)))
    exact=all(a==b for a,b in box)
    if exact:
        centre=[a for a,b in monic]
        parts=r21.a21_exact_parts(centre)
    else:
        centre=[Fraction(round((a+b)*C/2),C) for a,b in monic]
        parts=[(centre,1)]
    radii=[max(abs(v-a),abs(v-b)) for v,(a,b) in zip(centre,monic)]
    def native_interval(x):
        v=sextic_bands(centre,x)
        assert v==r21.a21_horner(centre,x)
        error=r21.a21_horner(radii,abs(x))
        return v-error,v+error
    roots=[]
    sturm=[]
    for poly,mult in parts:
        den=math.lcm(*(v.denominator for v in poly))
        ico=[int(v*den) for v in poly]
        if min(ico)>0:
            bound=2+max((a+b-1)//b for a,b in zip(ico,ico[1:]))
        else:
            bound=2+max((abs(v)+ico[-1]-1)//ico[-1] for v in ico[:-1])
        count,simple=r19._c19_sturm(ico)
        brackets=sextic_candidates(ico,bound,D)
        assert simple and count==len(brackets)
        sturm.append([len(poly)-1,mult,count])
        for ai,bi in brackets:
            ai-=8
            bi+=8
            a,b=Fraction(ai,D),Fraction(bi,D)
            assert r21.a21_horner(poly,a)*r21.a21_horner(poly,b)<0
            if not exact or mult%2:
                left,right=native_interval(a),native_interval(b)
                assert left[1]<0<right[0] or right[1]<0<left[0]
                left,right=r21.a21_coeff_iv(box,a),r21.a21_coeff_iv(box,b)
                assert left[1]<0<right[0] or right[1]<0<left[0]
            x=(a+b)/2
            m=math.ceil(R*max(map(abs,native_interval(x))))
            raw=math.ceil(R*max(map(abs,r21.a21_coeff_iv(box,x))))
            assert max(m,raw)<=1
            roots.append([ai,bi,mult,m,raw])
    roots.sort()
    assert all(a[1]<b[0] for a,b in zip(roots,roots[1:]))
    if not exact:
        assert len(roots)==6 and all(b<0 for a,b,*_ in roots)
    return {'name':name,'roots':roots,'sturm_degree_multiplicity_real':sturm,
            'input_coefficient_intervals':[[str(a),str(b)] for a,b in box]}


def sextic_quadratics(centres,rads):
    poly=[Fraction(1)]
    for a,t in zip(centres,rads):
        out=[Fraction()]*(len(poly)+2)
        for j,v in enumerate(poly):
            out[j]+=(a*a-t)*v
            out[j+1]-=2*a*v
            out[j+2]+=v
        poly=out
    return poly


def sextics(old16_results):
    from itertools import product
    D,C,R=1<<380,1<<465,1<<300
    checks=0
    for six in product((-2,0,Fraction(3,2)),repeat=6):
        co=list(map(Fraction,six)) + [Fraction(1)]
        for x in (Fraction(-4,3),Fraction(0),Fraction(2),Fraction(5,7)):
            want=r21.a21_horner(co,x)
            assert sextic_bands(co,x)==sextic_bands(co,x,Fraction(7,5))==want
            den=math.lcm(*(v.denominator for v in co))
            ints=[int(den*v) for v in co]
            lifted=sextic_homogeneous(ints,x.numerator,x.denominator)
            unit=den*den*math.prod([x.denominator]*6)
            assert Fraction(lifted,unit)==want
            checks+=1
    fixed=[('sparse-x6-x-1',[-1,-1,0,0,0,0,1]),
           ('integer-six',r21.a21_linear_factors((-4,-2,-1,1,3,6))),
           ('irrational-six-A',sextic_quadratics((-5,1,7),(2,3,5))),
           ('irrational-six-B',sextic_quadratics((-6,-1,4),(7,2,3))),
           ('positive-no-real',sextic_quadratics((-2,1,4),(-1,-2,-3))),
           ('repeated-3-2-1',r21.a21_linear_factors((-3,-3,-3,2,2,5)))]
    classical=[sextic_cell(name,[(Fraction(v),Fraction(v)) for v in co],D,C,R) for name,co in fixed]
    assert [len(r['roots']) for r in classical]==[2,6,6,6,0,3]
    assert [r[2] for r in classical[-1]['roots']]==[3,2,1]
    jensen=[]
    cache={}
    for fam in old16_results['A']['families']:
        name=fam['family']
        raw=fam['true_moment_certificate']['raw_even_moment_intervals']
        cache[name]=len(raw)
        assert len(raw)>=17
        gamma=[tuple(Fraction(v)*Fraction(math.factorial(j),math.factorial(j+j)) for v in pair)
               for j,pair in enumerate(raw[:17])]
        for n in range(11):
            box=[tuple(math.comb(6,j)*v for v in gamma[n+j]) for j in range(7)]
            jensen.append(sextic_cell(f'{name}/n={n}',box,D,C,R))
    total=sum(len(r['roots']) for r in jensen)
    negative=sum(b<0 for row in jensen for a,b,m,rm,ri in row['roots'])
    assert len(jensen)==33 and total==negative==198
    return {'D':D,'C':C,'R':R,'classical':classical,'jensen':jensen,
            'cached_moment_count':cache,'moment_indices_used':[0,16],'identity_grid_evaluations':checks,
            'root_columns':['left_over_D','right_over_D','multiplicity','monic_midpoint_upper_over_R','original_midpoint_upper_over_R'],
            'historical_degree_counts':[99,132,165],'sextic_jensen_count':total,'negative_jensen_count':negative,
            'cumulative_jensen_count':396+total,
            'checks':{'grid':checks==2916,'classical':len(classical)==6,'jensen':len(jensen)==33 and total==198,
                      'all_jensen_negative':negative==total==198,
                      'multiplicity':sum(r[2] for r in classical[-1]['roots'])==6}}


def sextic_tables(result):
    lines=['### A3. Three-band sextics','',
           'The three bands give (x+b)(x⁵+f), (cx+d)x³, and e x². Subtracting bf and adding g recovers the monic sextic. The middle band also applies when c=0 via d x³. The final band permits any rational y. The exact rational grid checked '+str(result['identity_grid_evaluations'])+' coefficient/address combinations.',
           '',
           'The three Run 16B moment caches supply j=0 through 16 inclusive. Each Jensen row has six disjoint negative brackets. Opposite directed endpoint signs transfer the exact center Sturm count to every polynomial in its input box. Exact square-free factors give multiplicities in the classical controls. The cumulative finite count across degrees 3 through 6 is '+str(result['cumulative_jensen_count'])+'.',
           '','| Classical control | Coefficients, constant term first | Distinct real roots | With multiplicity |',
           '|---|---|---:|---:|']
    for row in result['classical']:
        coef=', '.join(x[0] for x in row['input_coefficient_intervals'])
        lines.append(f"| {row['name']} | {coef} | {len(row['roots'])} | {sum(r[2] for r in row['roots'])} |")
    lines.extend(['','Every following pair of integers [a,b] encodes the original-variable bracket [a/D,b/D], with D = '+str(result['D'])+' (2^380). The last two columns are upper bounds for absolute midpoint residuals in units of 1/R, where R = 2^300. Zero denotes exact vanishing. The JSON includes the rational coefficient intervals and Sturm counts.',
                  '','| Polynomial | Root | Left numerator a | Right numerator b | Multiplicity | Monic residual units | Input residual units |',
                  '|---|---:|---:|---:|---:|---:|---:|'])
    for row in result['classical']+result['jensen']:
        for j,(a,b,m,r,s) in enumerate(row['roots'],1):
            lines.append(f"| {row['name']} | {j} | {a} | {b} | {m} | {r} | {s} |")
    return '\n'.join(lines)


# SECTION B1
_BUCH_K=1000000000
_BUCH_NAMES=('z–.60 W+','z–.60 W−','.60–.75 W+','.60–.75 W−',
             '.75–.88 W+','.75–.88 W−','.88–1 W+','.88–1 W−')


def _buch_metrics(values,S):
    d,l,h,a,b=values
    return (d*S-h,d*S-l),(d*S-b,d*S-a),(l-b,h-a)


def _buch_abs(v):
    x,y=v
    return max(0,x,-y),max(-x,y)


def _buch_div(v,positive_den,mult):
    dl,dh=positive_den
    if dl<=0: return None
    corners=[(x*mult,d) for x in v for d in (dl,dh)]
    return [min(x//d for x,d in corners),max(-(-x//d) for x,d in corners)]


def _buch_norm(v,T,S,root=False):
    K=_BUCH_K
    if root:
        r=math.isqrt(T*K*K)
        return _buch_div(v,(S*r,S*(r+int(r*r<T*K*K))),K*K)
    return _buch_div(v,(S*T,S*T),K)


def _buch_sum(rows):
    return [sum(c) for c in zip(*rows)]


def _buch_sign(v):
    if v[1]<0: return '−'
    if v[0]>0: return '+'
    if v==(0,0) or v==[0,0]:return '0'
    return '?'


def buch_summary(pre):
    S=pre['scale']; K=_BUCH_K
    blocks=[]; cells=0; nonnegative=0; narrow_in=all_in=better=0
    maxwidth=0; bounds_max=0; broad=[]; narrow=[]; crossing=[]; maxu=0
    for a,b in pre['blocks']:
        rs=[r for r in pre['rows'] if r['block']==a]; n=len(rs)
        assert [r['N'] for r in rs]==list(range(a,b+1))
        pooled=[_buch_metrics(_buch_sum([r['bands'][g] for r in rs]),S) for g in range(8)]
        signed=[[_buch_sign(x),_buch_sign(y)] for x,y,z in pooled]
        per_norm=[[],[]]; per_b=[]; per_n=[]
        for r in rs:
            T=r['T']; bands=r['bands']; tt=_buch_sum(bands)
            assert tt[0]==r['D']
            v,u,delta=_buch_metrics(tt,S)
            abs_v,abs_u=_buch_abs(v),_buch_abs(u)
            better+=int(abs_u[1]<abs_v[0])
            norm_l=_buch_norm(delta,T,S)
            narrow_delta=_buch_metrics(_buch_sum(bands[4:]),S)[2]
            norm_n=_buch_norm(narrow_delta,T,S)
            # Use exact tick inequalities at the two stated endpoints.
            narrow_in+=int(50*narrow_delta[0]>=S*T and 40*narrow_delta[1]<=S*T)
            all_in+=int(50*delta[0]>=S*T and 40*delta[1]<=S*T)
            per_b.append(norm_l); per_n.append(norm_n)
            broad.append(norm_l); narrow.append(norm_n)
            if r['above3']:crossing.append([r['N'],r['above3']])
            maxu=max(maxu,r['u24'][1])
            maxwidth=max(maxwidth,u[1]-u[0])
            bounds_max=max(bounds_max,_buch_norm((0,u[1]-u[0]),T,S)[1])
            for g in range(4,8):
                ub=_buch_metrics(bands[g],S)[1]
                cells+=1; nonnegative+=int(ub[0]>=0)
            for tag in (0,1):
                per_norm[tag].append([_buch_norm(vv,T,S,tag) for vv in (abs_v,abs_u)])
        avg=[]
        for items in per_norm:
            tot=[_buch_sum([x[i] for x in items]) for i in (0,1)]
            avg.append([_buch_div(v,(n,n),1) for v in tot]+[_buch_div(tot[1],tot[0],K)])
        def hull(xs):return [min(x[0] for x in xs),max(x[1] for x in xs)]
        blocks.append(dict(start=a,end=b,signs=signed,pooled_band_intervals=[[list(i) for i in cell] for cell in pooled],
                           mean_abs_normalized=avg,all_bonus_T=hull(per_b),narrow_bonus_T=hull(per_n)))
    narrow_signs=[p for b in blocks for p in b['signs'][4:]]
    B=len(pre['rows'])
    return dict(summary_scale=K,raw_scale=S,blocks=blocks,
                negative_block_narrow_M_B=[sum(v[i]=='−' for v in narrow_signs) for i in (0,1)],
                narrow_block_cells=len(narrow_signs),narrow_shell_cells=cells,
                nonnegative_narrow_shell_cells=nonnegative,absolute_residual_shrinks_shells=better,
                narrow_bonus_in_range_shells=narrow_in,all_bonus_in_range_shells=all_in,
                all_bonus_T_range=hull(broad),narrow_bonus_T_range=hull(narrow),
                extra_branch_shell_sources=crossing,extra_branch_source_count=sum(r[1] for r in crossing),
                max_u_upper_ticks=maxu,finite_roundoff={'max_total_B_interval_ticks':maxwidth,'max_total_B_width_over_T':bounds_max},
                gates={'aggregate_narrow_negative_cells_eliminated':all(v[1] in ('+','0') for v in narrow_signs),
                       'all_narrow_shell_cells_nonnegative':nonnegative==cells,
                       'all_narrow_bonus_between_two_and_two_point_five_pct':narrow_in==B,
                       'all_whole_bonus_between_two_and_two_point_five_pct':all_in==B,
                       'all_shell_abs_discrepancy_improves':better==B,'some_u_strictly_above_three':bool(crossing)})


def _buch_fmt(v,scale=1,places=5):
    if v is None:return 'unbounded'
    unit=10
    for _ in range(1,places):unit*=10
    def show(x):
        a,b=divmod(abs(x),unit)
        return ('−' if x<0 else '')+str(a)+'.'+str(b).zfill(places)
    l=v[0]*unit//scale; h=-(-v[1]*unit//scale)
    return '['+show(l)+', '+show(h)+']'


def buch_tables(pre):
    """Per-shell, per-band physical observations and outward center/error tables."""
    S=pre['scale']; K=_BUCH_K; z=buch_summary(pre); nr=len(pre['rows'])
    def raw(v):return _buch_fmt(v,S,5)
    def dec(v):return _buch_fmt(v,K,5)
    def row(seq):return '| '+' | '.join(map(str,seq))+' |'
    def header(labels):return [row(labels),row(['---']*len(labels))]
    def normpair(v,u,T,rt):return ' / '.join(dec(_buch_norm(_buch_abs(x),T,S,rt)) for x in (v,u))
    lc=pre['constant_check']; eg=lc['egamma_ticks']
    parts=['## B1. Buchstab centering on the physical shells','',
           'M and B denote the observed source incidence minus the Mertens and Buchstab centers. The band endpoints are exponents of N. W+ contains residues 1 and 5 modulo 12, and W− contains 7 and 11. Each decimal interval rounds outward. The retained fraction is the absolute Buchstab error divided by the absolute Mertens error. Values below 1 indicate improvement. The bonus is the Mertens center minus the Buchstab center.','',
           f"The independent integer-series calculation encloses all {lc['log_arguments']} logarithms to at most {lc['max_log_width_ticks']} tick(s) of 2⁻³⁴ and encloses exp(γ) in [{eg[0]}, {eg[1]}] / {S}. The widest whole-shell B enclosure has width {raw([z['finite_roundoff']['max_total_B_interval_ticks']]*2)} incidence units. The largest certified upper endpoint for u is {z['max_u_upper_ticks']}/{S}.",
           f"{z['extra_branch_source_count']} source incidences in {len(z['extra_branch_shell_sources'])} shells satisfy N² > q z³. The extension above u=3 integrates (u ω(u))′ = ω(u−1), with lower integrand 1/(u−1) and upper integrand (1+log(u−2))/2 on the clipped continuation interval.",'',
           f"Among {z['narrow_block_cells']} pooled narrow cells, {z['negative_block_narrow_M_B'][0]} have strictly negative M and {z['negative_block_narrow_M_B'][1]} have strictly negative B. On individual shells {z['nonnegative_narrow_shell_cells']}/{z['narrow_shell_cells']} narrow cells certify nonnegative B. Centering reduces the absolute whole-shell discrepancy on {z['absolute_residual_shrinks_shells']}/{nr} shells.",
           f"The all-source bonus divided by T ranges over {dec(z['all_bonus_T_range'])}; the contribution of only the two narrow bands ranges over {dec(z['narrow_bonus_T_range'])}. The respective counts enclosed wholly in [0.020, 0.025] are {z['all_bonus_in_range_shells']}/{nr} and {z['narrow_bonus_in_range_shells']}/{nr}.",'',
           'Block means use shellwise absolute discrepancies. The retained fraction divides the two means with the same normalization. Narrow-cell signs follow increasing band index, W+ then W−.','']
    parts+=header(['Shells','Narrow signs M / B','Mean abs M / T','Mean abs B / T','Retained','Mean abs M / √T','Mean abs B / √T','Retained','All bonus / T range','Narrow bonus / T range'])
    for b in z['blocks']:
        signs=b['signs'][4:]
        sg=''.join(v[0] for v in signs)+' / '+''.join(v[1] for v in signs)
        parts.append(row([f"{b['start']}–{b['end']}",sg]+[dec(v) for group in b['mean_abs_normalized'] for v in group]+[dec(b['all_bonus_T']),dec(b['narrow_bonus_T'])]))
    parts+=['','### Every whole shell','','Within each combined column the first interval uses M and the second B.','']
    parts+=header(['N','z','T','D','M signed','B signed','abs M/T / abs B/T','abs M/√T / abs B/√T','Retained','All bonus/T','Narrow bonus/T','u>3 sources'])
    for r in pre['rows']:
        T=r['T'];bands=r['bands']
        v,u,d=_buch_metrics(_buch_sum(bands),S)
        narrow=_buch_metrics(_buch_sum(bands[4:]),S)[2]
        parts.append(row([r['N'],r['z'],T,r['D'],raw(v),raw(u),normpair(v,u,T,False),normpair(v,u,T,True),
                          dec(_buch_div(_buch_abs(u),_buch_abs(v),K)),dec(_buch_norm(d,T,S)),dec(_buch_norm(narrow,T,S)),r['above3']]))
    parts+=['','### Every physical owner band and chirality','']
    parts+=header(['N','Owner band','Observed D','Signs M/B','M signed','B signed','abs M/T / abs B/T','abs M/√T / abs B/√T','Retained','Bonus/T'])
    for r in pre['rows']:
        T=r['T']
        for tag,val in zip(_BUCH_NAMES,r['bands']):
            v,u,d=_buch_metrics(val,S)
            parts.append(row([r['N'],tag,val[0],_buch_sign(v)+'/'+_buch_sign(u),raw(v),raw(u),normpair(v,u,T,False),
                              normpair(v,u,T,True),dec(_buch_div(_buch_abs(u),_buch_abs(v),K)),dec(_buch_norm(d,T,S))]))
    return '\n'.join(parts)


def _buch_log_unit(a,b,Q):
    """Integer enclosure of Q times log(a/b), for b <= a <= 2b."""
    assert b<=a<=2*b
    yl=(a-b)*Q//(a+b)
    yh=-(-(a-b)*Q//(a+b))
    lo=hi=0
    l,h=yl,yh
    ll=yl*yl//Q
    hh=-(-yh*yh//Q)
    for j in range(1,54,2):
        lo+=l//j
        hi+=-(-h//j)
        l=l*ll//Q
        h=-(-h*hh//Q)
    return 2*lo,2*hi+4*(-(-h//55))


def _buch_log_gamma_audit(addresses,S):
    """Independent integer-series bounds, including all log arguments on this grid."""
    Q=1<<80
    l2,h2=_buch_log_unit(2,1,Q)
    result={}
    legacy_width=0
    for n in sorted(addresses):
        n=int(n); e=n.bit_length()-1
        l,h=_buch_log_unit(n,1<<e,Q)
        l=(e*l2+l)//(1<<46); h=-(-(e*h2+h)//(1<<46))
        old_lo,old_hi=r21.b21_log(n)
        assert old_lo<=l<=h<=old_hi
        result[n]=(l,h); legacy_width=max(legacy_width,old_hi-old_lo)
    # Alternating Euler–Maclaurin remainder for H_256 encloses gamma.
    n=256
    harmonic=sum((Fraction(1,j) for j in range(1,n+1)),Fraction())
    center=harmonic-Fraction(1,2*n)+Fraction(1,12*n*n)
    lower=center-Fraction(8*h2,Q)-Fraction(1,120*n*n*n*n)
    upper=center-Fraction(8*l2,Q)
    gl=math.floor(lower*Q); gh=math.ceil(upper*Q)
    assert 0<gl<gh<Q
    el=eh=tl=th=Q
    for j in range(1,27):
        tl=tl*gl//(Q*j); th=-(-th*gh//(Q*j))
        el+=tl; eh+=th
    eh+=2*(-(-th*gh//(27*Q)))
    ans=(el*S//Q,-(-eh*S//Q))
    coarse=r21.b21_gammaconstant()
    assert coarse[0]<=ans[0]<=ans[1]<=coarse[1]
    return result,ans,dict(log_arguments=len(result),series_scale_bits=80,log_scale_bits=34,
                           max_log_width_ticks=max(h-l for l,h in result.values()),
                           max_legacy_log_width_ticks=legacy_width,legacy_egamma_ticks=list(coarse),
                           egamma_ticks=list(ans),validation='Every integer-series log enclosure is contained in its independent decimal predecessor; the independent rational Euler-Maclaurin/exponential bounds are contained in the Run21 Euler-gamma enclosure.')


def log_ratio_band(x,S):
    """Log of x/S for S <= x <= 3S via positive atanh terms and a geometric tail."""
    assert np.all((x>=S)&(x<=3*S))
    yl=(x-S)*S//(x+S)
    yh=-(-(x-S)*S//(x+S))
    yl2=yl*yl//S
    yh2=-(-yh*yh//S)
    lo=yl.copy(); hi=yh.copy()
    a=lo.copy(); b=hi.copy()
    for j in range(3,28,2):
        a=a*yl2//S
        b=-(-b*yh2//S)
        lo+=a//j
        hi+=-(-b//j)
    # The next odd term and all later terms are at most twice b*yh2/(29*S).
    return 2*lo,2*hi+4*(-(-b*yh2//(29*S)))


def buch_bounds(ul,uh,S,glo,ghi):
    assert np.all(ul>=2*S) and np.all(uh<4*S)
    cl=np.minimum(ul,3*S); ch=np.minimum(uh,3*S)
    l,_=log_ratio_band(cl-S,S)
    _,h=log_ratio_band(ch-S,S)
    left=S+l; right=S+h
    # Beyond three use (u omega(u))'=omega(u-1) on this first additional branch.
    ext=np.maximum(0,uh-3*S)
    extra_lo=np.maximum(0,ul-3*S)*S//(np.maximum(uh,3*S)-S)
    _,lg=log_ratio_band(S+ext,S)
    extra_hi=-(-ext*(S+lg)//(2*S))
    left+=extra_lo;right+=extra_hi
    wl=left*S//uh
    wh=-(-right*S//ul)
    return wl*glo//S,-(-wh*ghi//S)


def cycle_maxima(primes,widths):
    period=math.prod(primes)
    x=np.arange(period,dtype=np.int64)
    clear=np.ones(period,dtype=bool)
    for p in primes:
        clear&=b_pulse_z(x,p)==0
    prefix=np.r_[0,np.cumsum(np.tile(clear,2),dtype=np.int32)]
    mass=int(clear.sum())
    assert mass==math.prod(v-1 for v in primes)
    cache={}
    for rem in sorted({int(w)%period for w in widths}):
        cache[rem]=int(np.max(prefix[rem:rem+period]-prefix[:period]))
    return {w:divmod(w,period)[0]*mass+cache[w%period] for w in widths}


def prospective():
    blocks=r21._L21_B+((161604,161619),)
    rows,sources,_=r21.b21_forecast(blocks)
    ps=np.asarray(sources,np.int64)
    widths=set()
    for row in rows:
        i,j=row['q_slice']; q=ps[i:j]; nn=2*row['N']
        widths.update(map(int,np.unique((nn+q-1)//q)))
    caps=[cycle_maxima(pr,widths) for pr in ((2,3,5,7,11,13),(2,3,5,7,11,13,17))]
    S=1<<24
    all_log,gamma,constant_check=_buch_log_gamma_audit(set(sources)|{r['N'] for r in rows}|{r['z'] for r in rows},S)
    glo,ghi=gamma
    logs=np.array([all_log[q] for q in sources],np.int64)
    inputs=[]
    for row in rows:
        n=row['N']; z=row['z']; i,j=row['q_slice'];q=ps[i:j]
        obs=np.array(row['counts']['50'],np.int64)
        product=r21.b21_mult(z,tuple(v for v in sources if v<=z))
        coeff=2*n*product*S
        ml=int(coeff)//q
        mh=(math.ceil(coeff)+q-1)//q
        qlog=logs[i:j]
        ln0,ln1=all_log[n]; lz,hz=all_log[z]
        assert 2*ln1*S<(1<<63) and int(mh.max())*2*S<(1<<63)
        ul=np.maximum(2*S,(2*ln0-qlog[:,1])*S//hz)
        uh=-(-(2*ln1-qlog[:,0])*S//lz)
        assert np.all(q*z*z<=n*n)
        rl,rh=buch_bounds(ul,uh,S,glo,ghi)
        bl=ml*rl//S
        bh=-(-mh*rh//S)
        assert np.all(bl<=bh) and np.all(rh<2*S)
        edges=[r20.split20(n,2,5),r20.split20(n,1,4),r20.split20(n,3,25)]
        band=2*np.searchsorted(edges,q,side='left')+(q%4==3)
        buckets=[]
        for g in range(8):
            mask=band==g
            buckets.append([int(vec[mask].sum()) for vec in (obs,ml,mh,bl,bh)])
        w=(2*n+q-1)//q
        bounds=[np.array([cap[int(v)] for v in w],np.int64) for cap in caps]
        assert np.all(bounds[1]<=bounds[0]) and np.all(obs<=bounds[1])
        hybrid={}
        for a,b in ((1,5),(1,4),(3,10),(7,20)):
            cut=r20.split20(n,a,b)
            wide=q<=cut
            hybrid[str(Fraction(a,b))]=[cut,int(wide.sum()),int(obs[~wide].sum()),
                                       int(bounds[0][wide].sum()),int(bounds[1][wide].sum()),
                                       int(bounds[0][~wide].sum()),int(bounds[1][~wide].sum())]
        inputs.append(dict(N=n,T=row['T'],D=row['D']['50'],z=z,block=row['block_start'],q_slice=[i,j],
                           product=str(product),bands=buckets,hybrid=hybrid,
                           above3=int(np.count_nonzero(q*z*z*z<n*n)),u24=[int(ul.min()),int(uh.max())],
                           per_source=r21.pack21(np.column_stack((obs,rl,rh)),'<i4')))
    return rows,sources,{'rows':inputs,'sources':sources,'scale':S,'egamma_ticks':list((glo,ghi)),
                         'constant_check':constant_check,
                         'caps':[[int(w),caps[0][w],caps[1][w]] for w in sorted(widths)],'blocks':blocks}


# SECTION B2

def post_shells(rows,sources):
    """Group the physical W3 strike addresses before counting intersections."""
    from itertools import groupby
    src=np.asarray(sources,np.int64)
    slots,_=r21._l21_slots()
    out=[]
    for start,block in groupby(rows,key=lambda row:row['block_start']):
        local=list(block); end=local[-1]['N']; H=len(local)
        ns=np.arange(start,end+2,dtype=np.int64); bounds=ns*ns
        assert [v['N'] for v in local]==ns[:-1].tolist()
        L,R=int(bounds[0]),int(bounds[-1])
        z=np.array([v['z'] for v in local])
        assert z.min()>=13
        x=r21._l21_coords(L,R-1,slots)
        shell=bounds.searchsorted(x,side='right')-1
        open_slot=x!=bounds[shell]
        x,shell=x[open_slot],shell[open_slot]
        for p in src[(src>13)&(src<=z.max())]:
            take=(p>z[shell])|(b_pulse_z(x,p)==0)
            x,shell=x[take],shell[take]
        target=np.array([v['T'] for v in local])
        assert np.array_equal(np.bincount(shell,minlength=H),target)
        radix=1<<(end+1).bit_length()
        fact=1;j=1
        while fact*(j+1)<=L:
            j+=1;fact*=j
        events=[]
        for p0 in src[(src>z.min())&(src<=end)]:
            p=int(p0)
            lo=max(L,p*p)//p
            u=np.arange(lo+1+lo%2,(R-1)//p+1,2,dtype=np.int64)
            n=p*u
            ix=x.searchsorted(n)
            valid=(ix<len(x))&(x[np.minimum(ix,len(x)-1)]==n)
            ix,n,u=ix[valid],n[valid],u[valid]
            if not len(ix):continue
            assert np.all((p>z[shell[ix]])&(p<=ns[shell[ix]]))
            t,r=np.divmod(n,fact)
            base,phase=divmod(fact,p)
            carry,rem=np.divmod(t*phase+r,p)
            assert not np.any(rem) and np.array_equal(t*base+carry,u)
            assert np.all(b_pulse_z(n,p)==1)
            events.append(ix*radix+p)
        codes=np.sort(np.concatenate(events) if events else np.array([],np.int64))
        assert np.all(np.diff(codes)>0)
        ix,q=np.divmod(codes,radix)
        hit,first,k=np.unique(ix,return_index=True,return_counts=True)
        sh=shell[hit]; n=x[hit]; owner=q[first]; co=n//owner
        assert np.all((owner>2)&(owner<=co)) and np.all(n==owner*co)
        # Both factors exceed one, giving positive 15-M5 radius gap
        # (owner*owner-1)*(co*co-1) without squaring a large physical address.
        assert np.all((owner>1)&(co>1)) and np.all(k<=3)
        repeated=(np.maximum.reduceat(b_pulse_z(x[ix]//q,q),first)>0 if len(first)
                  else np.array([],bool))
        three=(k>=2)|repeated
        cube=owner*owner==co
        assert np.array_equal(three&(k==1),cube)
        assert np.array_equal(three&(k==2),repeated&~cube)
        assert np.array_equal(three&(k==3),three&~repeated)
        index=shell[ix]*len(src)+src.searchsorted(q)
        strikes=np.bincount(index,minlength=H*len(src)).reshape(H,len(src))
        def count(select):
            return np.bincount(sh[select],minlength=H)
        hits=[count(k==i) for i in (1,2,3)]
        triples=[count(three&(k==i)) for i in (1,2,3)]
        n2=count(~three)
        rails=[count(owner%12==i) for i in (1,5,7,11)]
        prime=np.bincount(shell[np.flatnonzero(~np.isin(np.arange(len(x)),hit,assume_unique=True))],minlength=H)
        assert np.array_equal(prime+sum(hits),target)
        for j,v in enumerate(local):
            lo,hi=v['q_slice']; D=v['D']['50']; P=int(prime[j])
            assert np.array_equal(strikes[j,lo:hi],v['counts']['50'])
            h=[P]+[int(b[j]) for b in hits]; tr=[int(b[j]) for b in triples]
            O2=h[2]+3*h[3]; O3=h[3]
            N3=sum(tr); excess=tr[1]+2*tr[2]
            assert D==int(strikes[j].sum())==h[1]+2*h[2]+3*h[3]
            assert P==v['T']-D+O2-O3 and excess==O2-O3
            assert tr[1:]==h[2:] and v['N']==sum(v['head_owner_counts'])+P+int(n2[j])+N3
            ri=int(sh.searchsorted(j)); witness=[]
            if ri<len(sh) and sh[ri]==j:
                a,p,u=map(int,(n[ri],owner[ri],co[ri]))
                tw,sl=divmod(a,fact)
                assert 1+a*a-p*p-u*u==(p*p-1)*(u*u-1)>0
                witness=[a,fact,tw,sl,p,u]
            out.append(dict(N=v['N'],block=start,T=v['T'],D=D,prime=P,N2=int(n2[j]),N3=N3,
                            O2=O2,O3=O3,excess3=excess,m_hist=h,trip_m_hist=tr,
                            rail_lpf=[int(b[j]) for b in rails],outer_lobe_n_F_t_slot_q_u=witness))
    return out


def shell_overlap_summary(pre,post):
    rr=pre['rows']; assert len(rr)==len(post) and all(a['N']==b['N'] for a,b in zip(rr,post))
    by_block=[]
    for lo,hi in pre['blocks']:
        slab=[x for x in post if lo<=x['N']<=hi]
        t={key:sum(x[key] for x in slab) for key in ('T','D','prime','N2','N3','O2','O3','excess3')}
        t.update(block=[lo,hi],floor=t['T']-t['D'],
                 O2_over_N3=str(Fraction(t['O2'],t['N3'])),O3_over_N3=str(Fraction(t['O3'],t['N3'])),
                 excess_over_prime=str(Fraction(t['excess3'],t['prime'])),
                 trip_m_hist=[sum(x['trip_m_hist'][j] for x in slab) for j in range(3)])
        by_block.append(t)
    by_delta={}
    for delta in rr[0]['hybrid']:
        score=[[],[],[],[]]
        for r in rr:
            _,_,narrow,w13,w17,n13,n17=r['hybrid'][delta]
            scores=(w13+narrow,w17+narrow,w13+n13,w17+n17)
            assert r['D']<=scores[1]<=scores[0] and scores[1]<=scores[3]<=scores[2]
            for vec,c in zip(score,scores):vec.append([Fraction(c,r['T']),r['N'],r['T']-c])
        entry={}
        for key,vec in zip(('hybrid13','hybrid17','all13','all17'),score):
            w=max(vec,key=lambda z:z[0])
            entry[key]={'clear':sum(v[0]<1 for v in vec),'max_ratio':str(w[0]),
                        'attaining_N':w[1],'min_margin':min(v[2] for v in vec)}
        entry['max_ratio_reduction_13_to_17']=str(max(v[0] for v in score[0])-max(v[0] for v in score[1]))
        by_delta[delta]=entry
    checks={'contact_count':all(x['D']==sum(i*c for i,c in enumerate(x['m_hist'])) for x in post),
            'physical_prime_union':all(x['prime']==x['T']-x['D']+x['O2']-x['O3'] for x in post),
            'triprime_excess':all(x['excess3']==x['O2']-x['O3'] for x in post),
            'outer_owner_rails':all(sum(x['rail_lpf'])==x['T']-x['prime'] for x in post)}
    gates={'D_lt_T_every_shell':all(x['D']<x['T'] for x in post),
           'positive_net_overlap_every_shell':all(x['excess3']>0 for x in post)}
    for d,tt in by_delta.items():
        for name in ('hybrid13','hybrid17','all13','all17'):
            gates[name+'_all_clear_delta_'+d]=tt[name]['clear']==len(rr)
    return dict(by_block=by_block,by_delta=by_delta,checks=checks,gates=gates)


def shell_overlap_tables(pre,post):
    s=shell_overlap_summary(pre,post); rr=pre['rows']
    lines=['## B2. Physical intersections and cyclic coverage','','Each head-clear W3 address contributes one incidence for each distinct active prime source. The zero-source addresses give the physical prime count. The net overlap credit adds to the prospective floor on each shell.','',
           'The three multiplicity columns have an exact interpretation on any such square shell. Any two prime factors of a head-clear triprime have product at least (z+1)² ≥ N+1. A third factor greater than N would put the product at or beyond the excluded right square. Hence all three prime factors lie in the active range. Write a, b and c for the counts of prime cubes, triprimes with exactly two equal factors, and squarefree triprimes. The constituent source sets give O₂ = b+3c, O₃ = c and net credit b+2c. Repeated factors account for the entire differences 3N₃−O₂ = 3a+2b and N₃−O₃ = a+b.','',
           '| Shell block | T | D | T−D | Primes | N₃ | Triprimes with 1, 2, 3 sources | O₂ | O₃ | O₂/N₃ | O₃/N₃ | (O₂−O₃)/P |',
           '|---|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|']
    for b in s['by_block']:
        lo,hi=b['block'];trip='/'.join(map(str,b['trip_m_hist']))
        lines.append(f"| {lo}–{hi} | {b['T']} | {b['D']} | {b['floor']} | {b['prime']} | {b['N3']} | {trip} | {b['O2']} | {b['O3']} | {b['O2_over_N3']} | {b['O3_over_N3']} | {b['excess_over_prime']} |")
    lines+=['','The following maxima use the exact head count as denominator. Hybrid columns retain the sealed narrow-band counts. All-phase columns apply cyclic maxima on both bands. The last column is the difference between the two worst hybrid ratios.','',
            '| δ | Budget | Shells clearing | Worst ratio | At N | Minimum integer margin | Reduction in worst hybrid ratio |',
            '|---|---|---:|---:|---:|---:|---:|']
    for d,ent in s['by_delta'].items():
        for k in ('hybrid13','hybrid17','all13','all17'):
            z=ent[k];gain=ent['max_ratio_reduction_13_to_17'] if k=='hybrid17' else ''
            lines.append(f"| {d} | {k} | {z['clear']}/{len(rr)} | {z['max_ratio']} | {z['attaining_N']} | {z['min_margin']} | {gain} |")
    lines+=['','Each shell row below gives the physical intersections and the hybrid numerator at each δ in the order 13#/17#. The final pair is the all-phase numerator, independent of the wide-band cutoff. Every numerator uses T from its row.','',
            '| N | T | D | P | N₃ | Source multiplicities 0/1/2/3 | O₂ | O₃ | Net credit | δ=1/5 | δ=1/4 | δ=3/10 | δ=7/20 | All phase |',
            '|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r,m in zip(rr,post):
        raw=[r['N'],r['T'],r['D'],m['prime'],m['N3'],'/'.join(map(str,m['m_hist'])),m['O2'],m['O3'],m['excess3']]
        both=set()
        for d in ('1/5','1/4','3/10','7/20'):
            _,_,narrow,w13,w17,n13,n17=r['hybrid'][d]
            raw.append(f'{w13+narrow}/{w17+narrow}')
            both.add((w13+n13,w17+n17))
        assert len(both)==1
        a,b=both.pop();raw.append(f'{a}/{b}')
        lines.append('| '+' | '.join(map(str,raw))+' |')
    return '\n'.join(lines)

# SECTION DRIVER
def source_inputs():
    # The sealed Run 21 record binds the six Lean blobs and the first three archives.
    path,=(ROOT/'research').glob('Run21_RH_*/receipt*.json')
    raw=path.read_bytes()
    pin='654f4643cf4679d1fc2ba8d7929e09b3031b8879c2a491683b89660fe9e1442e'
    assert r21.sha21(raw)==pin
    doc=json.loads(raw)
    old=doc['results']
    assert r21.sha21(r21.json21(old))==doc['results_sha256']
    inputs={str(path.relative_to(ROOT)):[pin,doc['results_sha256']]}
    old16=None
    for name,expected in old['inputs'].items():
        if name.endswith('.lean'):
            assert r21.sha21(r19.git_blob(r20.PIN20,name))==expected
        elif name.startswith(('research/Run16B','research/Run19','research/Run20')):
            with (ROOT/name).open('rb') as stream:
                actual=hashlib.file_digest(stream,'sha256').hexdigest()
            assert actual==expected[0]
            if name.startswith('research/Run16B'):
                old16=json.loads((ROOT/name).read_bytes())['results']
                assert r21.sha21(r21.json21(old16))==expected[1]
        else:
            continue
        inputs[name]=expected
    assert len(inputs)==10 and old16 is not None
    return inputs,old16,old


def prior_rank_replay(n,w,s,V,k,A,W):
    """Abel sum with independent block restarts; return rational upper endpoint."""
    ids=n//(A*W)
    cuts=np.r_[0,np.flatnonzero(ids[1:]!=ids[:-1])+1,len(n)]
    ticks=pairs=active=0
    for l,r in zip(cuts,cuts[1:]):
        steps=np.r_[w[l:r-1]-w[l+1:r],w[r-1]]
        walk=np.cumsum(s[l:r],dtype=np.int32)
        ticks+=weighted(steps,abs(walk))
        pairs+=min(int((s[l:r]>0).sum()),int((s[l:r]<0).sum()))
        active+=int(np.count_nonzero(s[l:r]))
    return Fraction(k*(ticks+active-pairs),(1<<55)*V*V*V)


def normalized(value,k):
    return float(Fraction(value))*math.sqrt(k*math.sqrt(k))


def character_tables(rows):
    lines=['## A1. All four factors','',
           'Each displayed cost is an outward upper bound in units of the target. The whole and block columns each include the common unresolved tail once. Peak columns show the square roots of exact rational maxima. The receipt gives the maximizing physical addresses and exact squared ratios.','',
           '| m | Factor | Whole | Direct | W16 | W32 | W64 | W128 | W256 | Peak increment | Peak absolute | Effective constant |',
           '|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in rows:
        k=r['k']
        cols=[normalized(r['whole']['upper'],k),normalized(r['direct_plus_tail'],k)]
        cols.extend(normalized(r['blocks'][str(w)]['upper'],k) for w in (16,32,64,128,256))
        cols.extend(math.sqrt(float(Fraction(x[2]))) for x in r['peaks'])
        cols.append(math.sqrt(math.sqrt(float(Fraction(r['ceff_fourth'][1])))))
        lines.append('| '+str(r['m'])+' | '+r['factor']+' | '+' | '.join(f'{x:.8f}' for x in cols)+' |')
    lines+=['','### Odd and even physical contributions','',
            'The two finite columns omit the tail. Separate matching in the odd and even parts incurs the displayed split cost with one tail. Whole-carrier matching may pair across the parity boundary.','',
            '| m | Factor | Odd support | Even support | Odd finite | Even finite | Split + tail | Joint + tail | Tail |',
            '|---:|---|---:|---:|---:|---:|---:|---:|---:|']
    for r in rows:
        k=r['k']
        values=[r['odd']['finite'][1],r['even']['finite'][1],r['split_with_one_tail'],r['whole']['upper'],r['tail']]
        lines.append(f"| {r['m']} | {r['factor']} | {r['odd']['ticks'][2]} | {r['even']['ticks'][2]} | "+
                     ' | '.join(f'{normalized(v,k):.8f}' for v in values)+' |')
    lines+=['','## A2. Disjoint Pven contributions and wave split','',
            'The individual layers carry normalized finite costs. Coarse groups both large-owner species before taking absolute values. Fine takes each large-owner species separately. Both sums use one tail. Cancel gives the fraction of fine standalone tick cost recovered by jointly matching the physical support.','',
            '| m | Factor | Anchor | PA | Locked | Rotating | Large Ω2 | Large Ω≥3 | Even lift | Coarse + tail | Fine + tail | Cancel |',
            '|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    detailed=[r for r in rows if 'A2' in r]
    for r in detailed:
        for A,v in r['A2']['charts'].items():
            values=[x['finite'][1] for x in v['layers']]+[v['coarse']['upper'],v['combined']['upper']]
            cancel=1-Fraction(r['whole']['ticks'][0],v['combined']['ticks'][0])
            lines.append(f"| {r['m']} | {r['factor']} | {A} | "+
                         ' | '.join(f"{normalized(x,r['k']):.6f}" for x in values)+f' | {float(cancel):.6f} |')
    lines+=['','The macro walk evaluates the prefix through its current wave boundary or the initial clip V. The micro walk is the additional signed displacement inside that wave. Gross shares take absolute values separately. The signed shares weight each walk by the sign of their sum, so they add to exactly one. All shares use the joint integer-tick cost as denominator.','',
            '| m | Factor | Anchor | Gross macro | Gross micro | Signed macro | Signed micro |',
            '|---:|---|---:|---:|---:|---:|---:|']
    for r in detailed:
        for A,v in r['A2']['charts'].items():
            lines.append(f"| {r['m']} | {r['factor']} | {A} | "+
                         ' | '.join(f"{float(Fraction(x,r['whole']['ticks'][0])):.6f}" for x in v['wave_ticks'])+' |')
    lines+=['','### Excursions in the first doubled band','',
            'The physical band is (V,2V]. For an even address the rail refers to its odd cofactor. Column 3/9 retains the odd multiples of three. The table gives positive and negative event counts, net drift, the minimum and maximum partial drift, drift at the first peak of the absolute joint walk, and the signed contribution to the joint derivative-tick cost inside this band.','',
            '| m | Factor | Ω parity | Physical | Core rail | Positive | Negative | Drift | Low | High | At peak | Contribution (ticks) |',
            '|---:|---|---:|---|---|---:|---:|---:|---:|---:|---:|---:|']
    for r in detailed:
        for tag,vals in r['A2']['band'].items():
            parity,even,ch=map(int,tag.split('/'))
            lines.append(f"| {r['m']} | {r['factor']} | {parity} | {('odd','even')[even]} | {('W+','W−','3/9')[ch]} | "+
                         ' | '.join(map(str,vals))+' |')
    return '\n'.join(lines)




def run22():
    prospective_rows,sources,pre=prospective()
    seal=r21.sha21(r21.json21(pre))
    print("Prospective shell seal",seal,flush=True)
    post=post_shells(prospective_rows,sources)
    assert r21.sha21(r21.json21(pre))==seal
    del prospective_rows
    inputs,old16,old21=source_inputs()
    old_post={p['N']:p for p in old21['B_post']}
    joint_replay=0
    for p in post:
        if p['N'] in old_post:
            old=old_post[p['N']]
            assert [p[v] for v in ('prime','T','N3','excess3')]==[old[v] for v in ('prime','T','N3','excess3')]
            joint_replay+=1
    assert joint_replay==372
    polynomial=sextics(old16)
    past=old21['A_quintics']
    historical=[past['historical_root_brackets_replayed'][k] for k in ('3','4')]
    historical.append(sum(len(t['roots']) for t in past['jensen']))
    assert historical==polynomial['historical_degree_counts']
    overlap=shell_overlap_summary(pre,post)
    center=buch_summary(pre)
    assert all(overlap['checks'].values()) and all(polynomial['checks'].values())
    ms=(24,32,48,64,80,96,112)
    last=ms[-1]
    data,spine=r21.native21(8*last*last*last)
    frontiers=[];rows=[];replays=[]
    for m in ms:
        wave=folded_wave(m,data)
        if m!=112:
            old=next(t for t in old21['A_waveforms'] if t['m']==m)
            assert old['signed_atom_and_h1_ticks']==wave['signed_atom_and_h1_ticks'][1:]
            assert old['support_full']==wave['support_full'][1:]
        V,U,k=(wave[key] for key in ('V','U','k'))
        n=np.arange(V+1,U+1,dtype=np.int32)
        w=r21.a21_weights(V,U,k)
        for i in range(4):
            row=character_row(m,i,data,n,w,wave)
            if m in (64,80) and i==1:
                tail=Fraction(row['tail'])
                for W,dest in ((256,row['blocks']['256']),(1<<int(U//900).bit_length(),row['whole'])):
                    v=prior_rank_replay(n,w,sign_values(n,data,i),V,k,900,W)+tail
                    assert str(v)==dest['upper']
                    replays.append([m,W,str(v),f'{normalized(v,k):.6f}'])
            rows.append(row)
        frontiers.append(wave)
        print("Four signed factors complete at m =",m,flush=True)
    assert [v[-1] for v in replays]==['0.026386','0.021161','0.023915','0.021794']
    predictions={'A-FOUR-FACTORS-H1':all(r['pass_one'] for r in rows),
                 'A-FOUR-FACTORS-SUB010':all(r['pass_tenth'] for r in rows),
                 'A-LAYERS-SEPARATE-H1':all(c['coarse_pass1'] for r in rows if 'A2' in r for c in r['A2']['charts'].values()),
                 'A-FINE-LAYERS-SEPARATE-H1':all(c['sum_layers_pass1'] for r in rows if 'A2' in r for c in r['A2']['charts'].values()),
                 'A-JENSEN-NEGATIVE-198':polynomial['negative_jensen_count']==198}
    for group,dct in (('B1-',center['gates']),('B2-',overlap['gates'])):
        predictions.update({group+key.upper().replace('_','-').replace('/','OF'):bool(v) for key,v in dct.items()})
    gates={('R22-POS-' if v else 'R22-GUARD-')+k:v for k,v in predictions.items()}
    assert len(gates)==len(predictions)
    results={'inputs':inputs,'lean_commit':r20.PIN20,'B_seal':seal,'B_pre':pre,'B_post':post,
             'B_buch_summary':center,'B_overlap_summary':overlap,'B_archived_replays':joint_replay,
             'A_rows':rows,'A_waveforms':frontiers,'A_spine':spine,'A_rank_replays':replays,'A_sextics':polynomial,'gates':gates}
    ops={'species_spine_addresses':data.high,'prospective_shells':len(post),'physical_source_strikes':sum(p['D'] for p in post),
         'additive_root_addresses':sum(w['root_checks'] for w in frontiers),'signed_character_frontiers':len(rows),
         'sextic_brackets':polynomial['sextic_jensen_count'],'finite_rank_replays':len(replays)}
    digest=r21.sha21(r21.json21(results))
    blob=r21.json21({'tier':'C','all_checks_ok':True,'native_operator_receipts':ops,'results':results,'results_sha256':digest})+b'\n'
    target=HERE/'receipt_r22_weighted_prefix_imbalance_buchstab.json'
    target.write_bytes(blob)
    total=len(rows); worst=max(rows,key=lambda row:normalized(row['whole']['upper'],row['k']))
    fine=sum(c['sum_layers_pass1'] for r in rows if 'A2' in r for c in r['A2']['charts'].values())
    charts=sum(len(r['A2']['charts']) for r in rows if 'A2' in r)
    principal=[r for r in rows if r['factor']=='mu']
    principal_charts=[c for r in principal if 'A2' in r for c in r['A2']['charts'].values()]
    example=next(r for r in principal if r['m']==64)
    split=example['A2']['charts']['900']['coarse']['upper']
    hybrid35=overlap['by_delta']['7/20']['hybrid17']
    hybrid30=overlap['by_delta']['3/10']['hybrid17']
    summary=[
        '# Run 22 · Weighted prefix imbalance, cyclotomic factors and square shells','',
        f"All {sum(r['pass_tenth'] for r in rows)}/{total} whole-carrier Taylor certificates clear 0.10. The largest normalized upper bound is {normalized(worst['whole']['upper'],worst['k']):.8f} for {worst['factor']} at m={worst['m']}. Each bound includes one integral tail. The χ₋₄ calibration matches the four published six-decimal results at m=64 and 80. The 33 new sextics contribute 198 certified negative roots.",
        '',f"The six separately matched owner classes clear the unit budget on {fine}/{charts} charts. For bare Möbius, only {sum(c['coarse_pass1'] for c in principal_charts)}/{len(principal_charts)} charts pass even after grouping the large owners. At m=64, A=900 the separately bounded classes cost {normalized(split,example['k']):.6f}. Allowing owner classes to cancel inside each parity gives {normalized(example['split_with_one_tail'],example['k']):.6f}. Allowing all signs to match gives {normalized(example['whole']['upper'],example['k']):.6f}. A bound on the joint signed prefix walk would preserve precisely this cancellation.",
        '',f"The Legendre pre-seal covers {len(post)} shells and the historical physical overlap replay covers {joint_replay}. The cofactor-size parameter ln(N²/q)/ln(z) exceeds 3 on {sum(x['above3'] for x in pre['rows'])} source/shell rows. The additional Buchstab branch uses its delay equation. The Run 21 parameter used interval width 2N/q in the numerator and has a different range.",
        '',f"The 17# wide-band certificate with exact narrow placements passes {hybrid35['clear']}/{len(post)} shells at δ=0.35, with a smallest margin of {hybrid35['min_margin']} head-surviving addresses. At δ=0.30 it passes {hybrid30['clear']}/{len(post)}. Buchstab centering reduces absolute whole-shell error on {center['absolute_residual_shrinks_shells']}/{len(post)} shells. The finite periodic bounds certify survival independently of the accuracy of this density model.",
        '', 'The [reproduction manifest](MANIFEST_R22.md) gives the commands, measured times, and independent controls.',
        '','## Scope and arithmetic','',
        'The signed coefficients are μ, μχ₋₄, μχ₋₃ and μχ₊₁₂ on physical integer addresses in (V,U]. Rank matching uses the sign of μχ. The Euler factor 1/ζ uses every squarefree address, including odd multiples of three and the even lift. For the principal factor μ(2b)=−μ(b) when b is odd squarefree. For χ₋₃ the character at 2 reverses that sign again. Higher even powers carry zero. The whole support permits cross-parity matches. Every composite carries an exact (least prime, cofactor) tag on the native lemniscate spine. The integer tick is k/(2⁵⁵ V³), with weight floors from Q=T(d−1)+T(d−1)+d. The direct signed interval uses the two folded additive limb sums to recover d before evaluating the reciprocal-square factors with outward rounding.',
        '', 'For arbitrary finite blocks, a horizontal weight level crosses at least the absolute difference in cardinalities of the two sign sets above it. Pairing each sign in physical rank order attains that count at every level. Thus the optimum for tick weights is exactly the sum of tick differences times absolute prefix imbalance. Continuous-weight bounds widen each pair cost by at most one tick in each direction and each singleton upward by one tick. The global walk is Mχ(t)−Mχ(V), including the final drop to zero at U. The unresolved tail is bounded by k/(3U³).',
        '', 'The effective constant uses the finite optimum alone. Integrating 4k t⁻⁵ C√t from V to infinity gives at most C₀C k⁻³⁄⁴ with V≥2√k and C₀=1/(7√2). The exact effective-constant threshold for a certificate with the explicit tail is (1−normalized tail)·7√2. A uniform bound on the weighted prefix sums over all frontiers remains a separate mathematical requirement. The direct signed comparison uses an independent folded waveform on the resolved carrier.',
        '', 'The six owner classes are odd PA, odd locked LPF dividing the chart anchor, odd rotating LPF through 32, odd large LPF with Ω=2, odd large LPF with Ω≥3, and even squarefree lifts. They form a partition only on supported events. The exceptional odd source 3 and the even cofactor rails are retained. The 93.75% heuristic refers to derivative-weight drop between V and 2V. It does not fix that band’s share of the absolute prefix cost.',
        '',character_tables(rows),'',sextic_tables(polynomial),'',buch_tables(pre),'',shell_overlap_tables(pre,post),
        '','## Scientific gates','','| Gate | Result |','|---|---|']
    summary.extend('| '+key+' | '+str(val)+' |' for key,val in gates.items())
    summary.extend(['','Canonical results SHA-256 `'+digest+'`. Full-file SHA-256 `'+r21.sha21(blob)+'`.',''])
    (HERE/'findings_r22_weighted_prefix_imbalance_buchstab.md').write_text('\n'.join(summary))
    print('Canonical and full receipt',digest,r21.sha21(blob),len(blob),flush=True)


if __name__=='__main__':
    run22()
