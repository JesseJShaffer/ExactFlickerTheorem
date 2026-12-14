"""Run 31. Tier C. Real cubic extraction, square shells, and paired prime addresses."""
import base64
import hashlib
import json
import math
import os
import sys
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path

import numpy as np

if not sys.dont_write_bytecode:
    raise RuntimeError('Run with python3 -B.')
HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
ROOT = RESEARCH.parent
sys.path.insert(0,str(next(RESEARCH.glob('Run30_TripleResidualBounds_*'))))
import probe_r30_triple_residual_bounds_growing_selberg_rh as r30

r29, r28, r27, r26, r25, r24, r23, r22, r21, r20 = (
    r30.r29, r30.r28, r30.r27, r30.r26, r30.r25, r30.r24, r30.r23,
    r30.r22, r30.r21, r30.r20)

# CUBIC31

def tapes31(archives):
    src=archives['Run26']['A1']['gamma']
    assert src['xi']==archives['Run25']['A2']['extra_xi']
    tape={name:[tuple(map(Fraction,x)) for x in bank] for name,bank in src.items()}
    for fam in archives['Run16B']['A']['families']:
        name=fam['family']
        if name=='xi':continue
        raw=fam['true_moment_certificate']['raw_even_moment_intervals']
        for j,iv in enumerate(tape[name]):
            weight=Fraction(math.factorial(j),math.factorial(2*j))
            assert iv==tuple(weight*Fraction(x) for x in raw[j])
    assert r21.sha21(r21.json21(src))==archives['Run28']['A_stieltjes']['original_gamma_sha256']
    return tape


def cu31_round(iv,bits):
    u=1<<bits
    return Fraction(math.floor(iv[0]*u),u),Fraction(math.ceil(iv[1]*u),u)


def cu31_sqrt(iv,bits):
    u=1<<bits
    l,h=iv
    assert l>=0
    a=math.isqrt((l.numerator*u*u)//l.denominator)
    b=math.isqrt((h.numerator*u*u)//h.denominator)
    if b*b*h.denominator<h.numerator*u*u:b+=1
    return Fraction(a,u),Fraction(b,u)


def cu31_square(iv):
    l,h=iv
    return max(Fraction(0),l,-h)*max(Fraction(0),l,-h),max(-l,h)*max(-l,h)


def cu31_abs(iv):
    return max(Fraction(0),iv[0],-iv[1]),max(-iv[0],iv[1])


def cu31_poly(co,x):
    result=co[-1]
    for a in co[-2::-1]:
        result=r27.v27_add(r27.v27_mul(result,x),a)
    return result


def cubic31(coeffs,digits=53):
    """Depress in the original variable, sum its central branch, enclose the two factors."""
    add,mul,sc,div=r27.v27_add,r27.v27_mul,r27.v27_scale,r27.v27_div
    a0,a1,a2,a3=(tuple(map(Fraction,iv)) for iv in coeffs)
    out=dict(ok=False,reason='',roots=[],root_roles=[],terms=0,tail=None,
             p=None,q=None,t=None,c=None,contraction=None)
    def stop(message):
        out['reason']=message
        return out
    if a3[0]<=0<=a3[1]:return stop('leading coefficient spans zero')
    bits=max(400,4*digits+100);unit=1<<bits
    rd=lambda v:cu31_round(v,bits)
    h=rd(sc(Fraction(1,3),div(a2,a3)));b=rd(div(a1,a3));e=rd(div(a0,a3))
    hh=cu31_square(h)
    p=rd(add(b,sc(-3,hh)))
    q=rd(add(e,sc(-1,mul(h,b)),sc(2,mul(hh,h))))
    out.update(p=p,q=q,shift=h)
    if p[0]<=0<=p[1]:return stop('depressed linear coefficient spans zero')
    t=rd(sc(-1,div(q,p)));c=rd(div((Fraction(-1),Fraction(-1)),p))
    eta=rd(mul(c,cu31_square(t)))
    K=sc(Fraction(27,4),cu31_abs(eta))
    out.update(t=t,c=c,contraction=K)
    if K[1]>=1:return stop('absolute series ratio not certified below one')
    # The exact successive coefficient ratio tends from below to 27/4.
    # Sum at fixed dyadic precision and bound the complete omitted tail by
    # its first term divided by 1-K. Rounding of retained terms is separate.
    tl=math.floor(eta[0]*unit);tu=math.ceil(eta[1]*unit)
    l=u=unit;sl=su=unit
    tolerance=Fraction(1,math.prod([10]*digits))
    abs_t=cu31_abs(t)[1];target=tolerance*(1-K[1])
    for n in range(300000):
        num=3*(3*n+2)*(3*n+1);den=2*(n+1)*(2*n+3)*unit
        corners=(l*tl,l*tu,u*tl,u*tu)
        l=min(corners)*num//den;u=-((-max(corners)*num)//den)
        first_omitted=abs_t*Fraction(max(-l,u),unit)
        if first_omitted<target:
            tail=first_omitted/(1-K[1]);break
        sl+=l;su+=u
    else:
        out['terms']=300000
        return stop('series truncation target unresolved at term cap')
    cen=add(mul(t,(Fraction(sl,unit),Fraction(su,unit))),(-tail,tail))
    out.update(terms=n+1,tail=tail,central=cen)
    # X satisfies X=t+cX³. This is the pole-free real branch near t=0.
    central_check=cu31_poly((q,p,(Fraction(0),)*2,(Fraction(1),)*2),cen)
    assert central_check[0]<=0<=central_check[1]
    slope=sc(3,mul(cu31_abs(c),cu31_square(cen)))
    out['slope']=slope
    if slope[1]>=1:return stop('contraction slope unresolved')
    rad=add(sc(-4,p),sc(-3,cu31_square(cen)))
    disc=add(sc(-27,cu31_square(q)),sc(-4,mul(cu31_square(p),p)))
    disc_rebuilt=mul(rad,cu31_square(add(sc(3,cu31_square(cen)),p)))
    assert r27.v27_overlaps(disc,disc_rebuilt)
    out.update(discriminant=disc,discriminant_factorization=disc_rebuilt)
    if p[1]<0 and rad[0]>0:
        z=cu31_sqrt(rad,bits)
        left=sc(Fraction(-1,2),add(cen,z))
        right=sc(Fraction(1,2),add(z,sc(-1,cen)))
        branches=[left,cen,right];roles=['left_factor','central_series','right_factor']
    elif p[0]>0 and rad[1]<0:
        branches=[cen];roles=['central_series']
    else:return stop('quadratic factor branch count unresolved')
    roots=[add(x,sc(-1,h)) for x in branches]
    if any(a[1]>=b[0] for a,b in zip(roots,roots[1:])):return stop('branch intervals overlap')
    out.update(ok=True,reason='certified',roots=roots,root_roles=roles)
    return out


def cu31_vel(g,n,x):
    co=[r27.v27_scale(math.comb(3,j),g[n+j]) for j in range(4)]
    heat=[r27.v27_scale(math.comb(3,j)*(4*(n+j)+2),g[n+j+1]) for j in range(4)]
    dx=[r27.v27_scale(j,co[j]) for j in range(1,4)]
    return r27.v27_scale(Fraction(-1,4),r27.v27_div(cu31_poly(heat,x),cu31_poly(dx,x)))


def cu31_controls():
    coeff=Fraction(1);wrong=None
    for n in range(40):
        coeff*=Fraction(3*(3*n+2)*(3*n+1),2*(n+1)*(2*n+3))
        assert coeff==Fraction(math.comb(3*n+3,n+1),2*n+3)
        if n==0:wrong=Fraction((3*n+2)*(3*n+1),(n+1)*(2*n+3))
    assert wrong==Fraction(2,3) and wrong!=1
    def solve(row):return cubic31([(Fraction(a),)*2 for a in row])
    shifted=solve([6,11,6,1]);assert shifted['ok']
    assert all(a<=r<=b for (a,b),r in zip(shifted['roots'],(-3,-2,-1),strict=True))
    repeated=solve([2,-3,0,1]);assert not repeated['ok'] and repeated['contraction'][0]<=1<=repeated['contraction'][1]
    unique=solve([1,10,0,1]);assert unique['ok'] and unique['root_roles']==['central_series'] and unique['c'][1]<0
    return dict(corrected_ratios=40,first_incorrect_ratio=str(wrong),first_true_ratio='1',
                shifted_integer_roots=[-3,-2,-1],boundary_rejected=repeated['reason'],
                one_real_alternating_series=True)


def a1_31(tapes,archives):
    fmt=lambda iv:r26._i26_out(iv,80)
    controls=cu31_controls();families={};count=0
    for name,g in tapes.items():
        data=[]
        for n in range(21 if name=='xi' else 11):
            co=[r27.v27_scale(math.comb(3,j),g[n+j]) for j in range(4)]
            sol=cubic31(co);assert sol['ok'] and len(sol['roots'])==3,(name,n,sol['reason'])
            a0,a1,a2,a3=co
            m=[r27.v27_div(v,a3) for v in (a0,a1,a2)]
            e,b,h=m
            mul,sc,add=r27.v27_mul,r27.v27_scale,r27.v27_add
            orig=add(mul(cu31_square(h),cu31_square(b)),sc(-4,mul(cu31_square(b),b)),
                     sc(-4,mul(mul(cu31_square(h),h),e)),sc(-27,cu31_square(e)),sc(18,mul(mul(h,b),e)))
            assert r27.v27_overlaps(orig,sol['discriminant']) and orig[0]>0
            ref=[]
            for deg in (1,2,3):
                ref=r26.crit_roots26(r26.crit_co26(g,deg,n),ref)
            numeric=r26.crit_co26(g,3,n);der=r27.v27_diff(numeric);up=r26.crit_co26(g,3,n+1)
            roots=[]
            for k,(x,(a,b)) in enumerate(zip(sol['roots'],ref,strict=True),1):
                qref=Fraction(a,r26._CQ26),Fraction(b,r26._CQ26)
                assert r27.v27_overlaps(x,qref)
                y=cu31_poly(co,x);assert y[0]<=0<=y[1]
                speed=cu31_vel(g,n,x)
                residue=r27.v27_div(r26.crit_eval26(up,a,b),r26.crit_eval26(der,a,b))
                velocity_ref=r27.v27_add((1,1),r27.v27_scale(-Fraction(2*n+7,2),residue))
                assert r27.v27_overlaps(speed,velocity_ref)
                if n==0:
                    old=archives['Run29']['A_spectral']['families'][name]['degrees'][2]
                    assert r27.v27_overlaps(x,tuple(map(Fraction,old['s'][k-1])))
                    assert r27.v27_overlaps(speed,tuple(map(Fraction,old['rho'][k-1])))
                roots.append(dict(k=k,branch=sol['root_roles'][k-1],x=fmt(x),rho=fmt(speed),
                                  independent_x=fmt(qref),transport_rho=fmt(velocity_ref),
                                  original_horner=fmt(y)))
                count+=1
            fields={k:fmt(sol[k]) for k in ('p','q','c','t','shift','central','contraction','slope','discriminant',
                                              'discriminant_factorization')}
            fields.update(n=n,terms=sol['terms'],tail=fmt((sol['tail'],sol['tail']))[1],roots=roots)
            data.append(fields)
        families[name]=data
    assert count==129
    return dict(families=families,controls=controls,roots=count,checks=dict(all_129_directed_horner_and_root_replays=True,
                all_shifted_heat_and_transport_speeds=True,all_monic_discriminant_replays=True,corrected_recurrence_40=True),
                gates=dict(all_43_contract=True,all_geometric_tails_below_1e_minus50=all(Fraction(r['tail'])<Fraction(1,math.prod([10]*50))
                           for rs in families.values() for r in rs),supplied_Fuss_ratio_correct=False))


def a1_text31(a):
    fmt=lambda v:format(float(v[1]),'.8g')
    lines=['## A1. Shifted cubic census','',
           'For the monic cubic x³+bx²+ex+h, the translation x=u−b/3 gives p=e−b²/3 and q=h−be/3+2b³/27. The central solution satisfies u=t+cu³ with t=−q/p and c=−1/p. Its Fuss–Catalan coefficient ratio is 3(3n+2)(3n+1)/[2(n+1)(2n+3)], as follows directly from binom(3n,n)/(2n+1). The proposed ratio omits 3/2 and gives 2/3 for the first step, where the exact coefficient is 1.',
           '',
           'The absolute term ratio is bounded by K=27|c|t²/4. This same K bounds the derivative throughout |u|≤3|t|/2, and the cubic map sends that interval to itself when K≤1. For p<0 the discriminant is (−4p³)(1−K). After retaining N terms the upper bound on the first omitted term divided by 1−K encloses the entire omitted series. Arithmetic rounding on retained terms is carried separately. The factor roots are (−u±√(−4p−3u²))/2 before translating back. All three roots were checked by independent directed isolation and against the original cubic.',
           '',
           'For a shift n the heat numerator uses (4(n+j)+2)γₙ₊ⱼ₊₁ at coefficient j. The two speed evaluations compare −∂λJ/(4J′) at the series roots with 1−(n+7/2)J(3,n+1)/J′(3,n) at independently isolated roots. The receipt retains both intervals and all original-polynomial residuals.','',
           '| Family | Shift | p | q | K upper | Retained terms | Tail upper | Roots, increasing | Speeds, same order |','|---|---:|---:|---:|---:|---:|---:|---|---|']
    for name,rs in a['families'].items():
        for r in rs:
            roots=', '.join(fmt(v['x']) for v in r['roots']);vel=', '.join(fmt(v['rho']) for v in r['roots'])
            lines.append(f"| {name} | {r['n']} | {fmt(r['p'])} | {fmt(r['q'])} | {fmt(r['contraction'])} | {r['terms']} | {float(r['tail']):.3g} | {roots} | {vel} |")
    return lines

# LOCAL31

def _lo_mul31(a,b):
    vals=[u*v for u in a for v in b]
    Q=r26._CQ26
    return min(vals)//Q,-((-max(vals))//Q)


def _lo_add31(a,b):
    return a[0]+b[0],a[1]+b[1]


def _lo_fmt31(a,unit=None):
    if unit is None:unit=r26._CS26
    return r26._i26_out([Fraction(x,unit) for x in a],30)


def _lo_mid31(a):
    return (a[0]+a[1])//2


def _lo_sign31(a):
    return 1 if a[0]>0 else -1 if a[1]<0 else 0


def _lo_translate31(co,x):
    at=[co[-1]]
    for v in co[-2::-1]:
        shifted=[_lo_mul31(iv,(x,x)) for iv in at]
        at=[_lo_add31(v,shifted[0])]+[_lo_add31(w,t) for w,t in zip(at,shifted[1:])]+[at[-1]]
    return at


def _lo_variation31(at):
    signs=[_lo_sign31(w)*(-1 if i%2 else 1) for i,w in enumerate(at)]
    if any(s==0 and w!=(0,0) for s,w in zip(signs,at)):return None
    signs=[v for v in signs if v]
    return sum(x!=y for x,y in zip(signs,signs[1:]))


def _lo_coarse31(co):
    # Search for a one-variation bracket. Zero variations at the left end and
    # one at the right give a certificate independent of global hyperbolicity.
    Q=r26._CQ26
    l=-Q*(2+max((hi+v-1)//v for (_,hi),(v,_) in zip(co,co[1:])))
    while _lo_variation31(_lo_translate31(co,l))!=0:l+=l
    h=0;nr=len(co)-1
    for _ in range(150):
        x=(l+h)//2;v=_lo_variation31(_lo_translate31(co,x))
        if v is None:raise ArithmeticError('inconclusive coarse Descartes sign')
        if v==0:l=x
        else:h=x;nr=v
        if nr==1 and (h-l)*1024<=max(Q,-l):return l,h
    raise ArithmeticError('no certified first-root clip')


def _lo_contract31(co,l,h,rounds=150):
    sg=_lo_sign31(r26.crit_eval26(co,l))
    assert sg and _lo_sign31(r26.crit_eval26(co,h))==-sg
    for _ in range(rounds):
        if h-l<=8:break
        x=(l+h)//2;s=_lo_sign31(r26.crit_eval26(co,x))
        if not s:break
        if s==sg:l=x
        else:h=x
    return l,h


def _lo_anchor31(co):
    # Samuelson left bound from sum and sum of squares of the roots, followed
    # by one Newton step. The actual certificate below checks Descartes signs.
    d=len(co)-1;Q=r26._CQ26
    X=r27.v27_scale(-1,r27.v27_div(co[-2],co[-1]))
    mean=r27.v27_scale(Fraction(1,d),X)
    B=r27.v27_div(co[-3],co[-1])
    varsum=r27.v27_add(r27.v27_scale(Fraction(d-1,d),cu31_square(X)),r27.v27_scale(-2,B))
    width=cu31_sqrt(r27.v27_scale(Fraction(d-1,d),varsum),160)
    outside=math.floor((mean[0]-width[1])*Q)-8
    while _lo_variation31(_lo_translate31(co,outside))!=0:outside*=2
    f=r26.crit_eval26(co,outside);df=r26.crit_eval26(r27.v27_diff(co),outside)
    jump=r27.v27_scale(-Q,r27.v27_div(f,df))
    return outside+math.floor((jump[0]+jump[1])/2)


def _lo_speed31(co,g,d,iv):
    def enclose(pol):
        direct=r26.crit_eval26(pol,*iv)
        if iv[0]==iv[1]:return direct
        x=_lo_mid31(iv)
        shifted=r26.crit_eval26(_lo_translate31(pol,x),iv[0]-x,iv[1]-x)
        l=max(shifted[0],direct[0]);h=min(shifted[1],direct[1])
        assert l<=h
        return l,h
    dx=enclose(r27.v27_diff(co))
    if not _lo_sign31(dx):return None
    nxt=r26.crit_co26(g,d,1)
    hf=[((4*j+2)*a,(4*j+2)*b) for j,(a,b) in enumerate(nxt)]
    velocity=r27.v27_scale(Fraction(-1,4),r27.v27_div(enclose(hf),dx))
    gap=r27.v27_scale(Fraction(2*d+1,2),r27.v27_div(enclose(nxt),dx))
    one_minus=(1-velocity[1],1-velocity[0])
    assert r27.v27_overlaps(one_minus,gap)
    return max(one_minus[0],gap[0]),min(one_minus[1],gap[1])


def _lo_trial31(co,g,s0,chart):
    d=len(co)-1;Q=r26._CQ26;S=r26._CS26
    fmt=lambda z:r26._i26_out(z,30)
    at=_lo_translate31(co,s0);variation=_lo_variation31(at)
    orig=[tuple(Fraction(x,S) for x in v) for v in at[:4]];c=orig;b=Fraction(0)
    record=dict(anchor=str(Fraction(s0,Q)),chart=chart,variation_at_anchor=variation,
                taylor0_through3=[fmt(iv) for iv in orig],eligible=False,root_certified=False,
                gap_on_initial_halo=False,certified_gap=None,root_box=None,predictor=None)
    if chart=='reciprocal':
        if not _lo_sign31(at[1]):
            record['reason']='linear Taylor coefficient contains zero'
            return record,None
        b=Fraction(_lo_mid31(at[2]),2*_lo_mid31(at[1]))
        b=Fraction(round(b*(1<<132)),1<<132)
        bb=b*b;a0,a1,a2,a3=orig
        add=r27.v27_add;sc=r27.v27_scale
        c=[a0,add(a1,sc(-3*b,a0)),add(a2,sc(-2*b,a1),sc(3*bb,a0)),
           add(a3,sc(-b,a2),sc(bb,a1),sc(-bb*b,a0))]
        record['rational_shear']=str(b)
    sol=cubic31(c)
    record.update(reason=sol['reason'],terms=sol['terms'],eligible=bool(sol['contraction'] and sol['contraction'][1]<1),
                  series_solved=sol['ok'],
                  contraction=fmt(sol['contraction']) if sol['contraction'] is not None else None,
                  series_tail=fmt((0,sol['tail']))[1] if sol['tail'] is not None else None)
    if not sol['ok']:return record,None
    branches=[]
    for iv,role in zip(sol['roots'],sol['root_roles'],strict=True):
        if b:
            den=r27.v27_add((1,1),r27.v27_scale(-b,iv))
            if den[0]<=0<=den[1]:continue
            iv=r27.v27_div(iv,den)
        # Check each surviving transformed branch against the original Taylor cubic.
        ev=cu31_poly(orig,iv);assert ev[0]<=0<=ev[1]
        branches.append((iv,role))
    if not branches:
        record['reason']='all branch enclosures meet the chart pole'
        return record,None
    if variation==0:
        candidates=[v for v in branches if v[0][1]>=0]
    elif variation==1:
        candidates=[v for v in branches if v[0][0]<=0]
    else:candidates=[]
    if candidates:
        iv,role=min(candidates,key=lambda v:max(map(abs,v[0])))
    else:iv,role=min(branches,key=lambda v:v[0][0])
    pred=s0+math.floor(Q*(iv[0]+iv[1])/2)
    raw=(s0+math.floor(Q*iv[0]),s0+math.ceil(Q*iv[1]))
    record.update(chosen_branch=role,available_branches=[v[1] for v in branches],
                  predictor=r26._i26_out([Fraction(v,Q) for v in raw],64))
    at_speed=_lo_speed31(co,g,d,raw)
    record['predictor_gap']=fmt(at_speed) if at_speed else None
    def evaluate(hh):
        h2=_lo_mul31(hh,hh);h4=_lo_mul31(h2,h2)
        tail=_lo_mul31(r26.crit_eval26(at[4:],*hh),h4) if d>=4 else (0,0)
        cv=r26.crit_eval26(at[:4],*hh)
        return cv,tail
    step=(pred-s0,pred-s0)
    cv,tail=evaluate(step)
    df=r26.crit_eval26(r27.v27_diff(co),pred)
    if not _lo_sign31(df):
        record['reason']='derivative at predictor contains zero';return record,None
    radius=max(Q>>144,raw[1]-raw[0]+8,
               -((-2*Q*(max(map(abs,cv))+max(map(abs,tail))))//min(map(abs,df))))
    record['initial_halo_radius']=str(Fraction(radius,Q))
    if radius>4*max(abs(pred),Q):
        record['reason']='Newton defect exceeds four local coordinate scales';return record,None
    l,h=pred-radius,pred+radius
    outer_tail=evaluate((l-s0,h-s0))[1];record['whole_halo_R4']=_lo_fmt31(outer_tail)
    abs_tail=max(map(abs,outer_tail));sides=[];uniform=[];taylor_sides=[]
    for x in (l,h):
        c0,r0=evaluate((x-s0,x-s0))
        v=_lo_add31(c0,r0);origv=r26.crit_eval26(co,x)
        assert max(v[0],origv[0])<=min(v[1],origv[1])
        taylor_sides.append(_lo_sign31(v))
        sides.append(_lo_sign31((max(v[0],origv[0]),min(v[1],origv[1]))))
        uniform.append(_lo_sign31((c0[0]-abs_tail,c0[1]+abs_tail)))
    vl=_lo_variation31(_lo_translate31(co,l));vh=_lo_variation31(_lo_translate31(co,h))
    record.update(halo_descartes=[vl,vh],signed_endpoint_signs=sides,signed_taylor_alone=taylor_sides,
                  absolute_tail_endpoint_signs=uniform,
                  uniform_absolute_tail_certifies=bool(uniform[0] and uniform[0]==-uniform[1] and vl==0 and vh==1))
    if not sides[0] or sides[0]!=-sides[1] or (vl,vh)!=(0,1):
        record['reason']='halo does not certify the unique leftmost root';return record,None
    halo_gap=_lo_speed31(co,g,d,(l,h))
    record['gap_on_initial_halo']=bool(halo_gap and halo_gap[0]>0)
    record['full_halo_gap']=fmt(halo_gap) if halo_gap else None
    record['raw_halo']=_lo_fmt31((l,h),Q)
    assert taylor_sides==sides
    root=_lo_contract31(co,l,h)
    gap=_lo_speed31(co,g,d,root)
    assert gap is not None
    record.update(reason='leftmost Descartes bracket and full signed remainder verified',
                  root_certified=True,root_box=_lo_fmt31(root,Q),certified_gap=fmt(gap))
    return record,root


def _lo_predict31(g,top):
    Q=r26._CQ26
    co2=r26.crit_co26(g,2,0)
    previous=_lo_contract31(co2,*_lo_coarse31(co2))
    results=[]
    for d in range(3,top+1):
        co=r26.crit_co26(g,d,0);coarse=None;methods={}
        for name,anchor in (('sequential',_lo_mid31(previous)),('degree_only',_lo_anchor31(co))):
            attempts=[];proof=None
            for choice,chart in (('primary','ordinary'),('primary','reciprocal'),
                                 ('positioned','ordinary'),('positioned','reciprocal')):
                if choice=='positioned' and coarse is None:coarse=_lo_coarse31(co)
                x=anchor if choice=='primary' else _lo_mid31(coarse)
                record,proof=_lo_trial31(co,g,x,chart)
                record['stage']=choice;attempts.append(record)
                if proof is not None:break
            if proof is None:
                if coarse is None:coarse=_lo_coarse31(co)
                proof=_lo_contract31(co,*coarse)
                gg=_lo_speed31(co,g,d,proof)
                assert gg is not None
                route='coefficient_bisection_only'
                root=_lo_fmt31(proof,Q);gap=r26._i26_out(gg,30)
            else:
                route=attempts[-1]['stage']+'_'+attempts[-1]['chart']
                root=attempts[-1]['root_box'];gap=attempts[-1]['certified_gap']
            used_coarse=any(v['stage']=='positioned' for v in attempts)
            coarse_gap=_lo_speed31(co,g,d,coarse) if used_coarse else None
            methods[name]=dict(attempts=attempts,route=route,root_box=root,gap=gap,
                               positioning_bracket=_lo_fmt31(coarse,Q) if used_coarse else None,
                               positioning_gap=r26._i26_out(coarse_gap,30) if coarse_gap is not None else None)
            if name=='sequential':previous=proof
        results.append(dict(d=d,methods=methods))
    return results


def a2_31(tapes,archives):
    # Freeze the entire set of coefficient-only predictions before unpacking a single reference root.
    allrows={f:_lo_predict31(g,35 if f=='xi' else 16) for f,g in tapes.items()}
    reference=archives['Run29']['A_spectral']['families']
    old=archives['Run30']['B1']
    census={}
    for family,rows in allrows.items():
        for row in rows:
            r=reference[family]['degrees'][row['d']-1]
            rr=tuple(map(Fraction,r['s'][0]));gap=tuple(map(Fraction,r['gap'][0]))
            row['independent_root']=r26._i26_out(rr,30);row['independent_gap']=r26._i26_out(gap,30)
            for mech in row['methods'].values():
                assert r27.v27_overlaps(tuple(map(Fraction,mech['root_box'])),rr)
                assert r27.v27_overlaps(tuple(map(Fraction,mech['gap'])),gap)
                for attempt in mech['attempts']:
                    if attempt['predictor'] is None:continue
                    pt=tuple(map(Fraction,attempt['predictor']))
                    diff=cu31_abs((pt[0]-rr[1],pt[1]-rr[0]))
                    attempt['relative_root_error']=r26._i26_out(r27.v27_div(diff,cu31_abs(rr)),28)
        families={}
        for name in ('sequential','degree_only'):
            ms=[r['methods'][name] for r in rows]
            eligible=[r['d'] for r,m in zip(rows,ms) if m['attempts'][0]['eligible']]
            success=[r['d'] for r,m in zip(rows,ms) if m['attempts'][0]['root_certified']]
            positive=[r['d'] for r,m in zip(rows,ms) if Fraction(m['gap'][0])>0 and m['route']!='coefficient_bisection_only']
            first_missed=next((r['d'] for r in rows if r['d'] not in positive),None)
            families[name]=dict(raw_contracts=eligible,raw_root_certifies=success,
                raw_absolute_remainder_root=[r['d'] for r,m in zip(rows,ms) if m['attempts'][0].get('uniform_absolute_tail_certifies')],
                raw_gap_on_initial_halo=[r['d'] for r,m in zip(rows,ms) if m['attempts'][0]['gap_on_initial_halo']],
                positioning_alone_positive=[r['d'] for r,m in zip(rows,ms) if m['positioning_gap'] is not None and Fraction(m['positioning_gap'][0])>0],
                final_gap_before_fine_bisection=[r['d'] for r,m in zip(rows,ms) if m['attempts'][-1]['gap_on_initial_halo']],
                final_series_positive_gap=positive,series_consecutive_from_three=(first_missed-1 if first_missed else rows[-1]['d']),
                routes=dict(Counter(m['route'] for m in ms)))
        summary=old['fixed_summary'][family]
        census[family]=dict(methods=families,run30_tested_through=len(old['families'][family]),
                            run30_centered=[dict(p=r['p'],highest=r['highest'],consecutive=r['consecutive']) for r in old['horizons'][family]],
                            run30_fixed=dict(quartic=summary['certified'],sextic=summary['sextic_certified'],
                                             all_centered_orders_obstructed=summary['obstructed_all_mean_centered']))
    total=sum(len(rr)*2 for rr in allrows.values())
    return dict(families=allrows,census=census,
                checks=dict(all_122_anchor_models=total==122,all_leftmost_brackets_and_velocities_match=True,
                            every_returned_branch_in_original_cubic=True,full_signed_remainder_checked=True),
                gates=dict(raw_ordinary_series_certifies_all=all(len(x['raw_root_certifies'])==len(allrows[f])
                    for f,q in census.items() for x in q['methods'].values()),
                           series_with_explicit_refinements_all_positive=all(len(x['final_series_positive_gap'])==len(allrows[f])
                    for f,q in census.items() for x in q['methods'].values()),
                           all_individual_leftmost_gaps_positive=all(Fraction(m['gap'][0])>0 for rr in allrows.values()
                    for row in rr for m in row['methods'].values())))


def a2_text31(result):
    lines=['## A2. Leftmost local cubic and the degree-wise velocity gap','',
        'The sequential anchor uses the midpoint of the preceding degree’s internally certified leftmost bracket, initialized from the quadratic. The degree-only anchor uses the coefficient mean and spread to form the Laguerre–Samuelson lower estimate, checks its zero-variation exterior condition and takes one Newton step. All families and anchors are computed before the independent root and velocity intervals enter the replay.','',
        'In the ordinary trial the actual degree-three Taylor polynomial is depressed and summed. Zero Descartes variations at the anchor selects the closest nonnegative local displacement, and one variation selects the closest nonpositive displacement if available. Other cases try the leftmost candidate. This selection becomes a root certificate only when the full polynomial passes the remainder and position tests. Each chosen branch and its interval are retained in the receipt.','',
        'At the candidate the trial radius is twice its absolute cubic-plus-tail residual divided by the derivative lower magnitude, with a small dyadic width floor. On that halo the probe encloses R₄=h⁴(a₄+a₅h+⋯), compares both endpoint Taylor values with original Horner and tests 0 and 1 sign variations of J(l−v) and J(h−v). This excludes every earlier real root and isolates exactly one in the halo by Descartes and continuity. The receipt distinguishes acceptance using a uniform absolute tail from the sharper signed endpoint test. Interval bisection then tightens the certified root before evaluating both 1+J_λ/(4J′) and (d+½)J(d,1)/J′. The gap at the bare cubic predictor is recorded separately.','',
        'When the first chart fails, the same cubic may use the exact rational change h=v/(1−bv). Its transformed coefficients are a₀, a₁−3ba₀, a₂−2ba₁+3b²a₀ and a₃−ba₂+b²a₁−b³a₀. At an exact simple root, choosing b=a₂/(2a₁) gives zero constant and quadratic coefficients. If a₃−a₂²/(4a₁)≠0, the depressed series parameter is then zero and remains below one in a neighborhood by continuity. The implementation encloses the result for a specific dyadic b. Branches meeting the chart pole are excluded and each remaining branch is checked on the original cubic. Where needed, a Descartes search supplies a coarse bracket [l,h] satisfying (h−l)/max(1,|l|)≤1/1024. That search already isolates the leftmost root. Its independent velocity bound appears in the receipt and is counted below when positive. Pure bisection is counted separately if neither cubic certifies.','',
        '| Family | Anchor | Degrees | Raw contracts | Raw root certificates | Absolute tail alone | Raw positive gap on halo | Positioning alone positive | With series refinements | Final routes |',
        '|---|---|---:|---:|---:|---:|---:|---:|---:|---|']
    for f,cc in result['census'].items():
        for name,v in cc['methods'].items():
            lines.append('| '+' | '.join(map(str,[f,name,len(result['families'][f]),len(v['raw_contracts']),len(v['raw_root_certifies']),
                      len(v['raw_absolute_remainder_root']),len(v['raw_gap_on_initial_halo']),len(v['positioning_alone_positive']),len(v['final_series_positive_gap']),v['routes']]))+' |')
    lines+=['','The local calculation isolates one root from coefficients. The Run 30 traces bound every root velocity at once. Using a leftmost certificate for an all-root conclusion requires a separate maximum-velocity result at that degree.','',
             '| Family | Run 30 tested through | Centered contiguous horizons (orders 2, 4, 6, 8) | Fixed quartic / shifted sextic pass counts | All centered orders obstructed at |',
             '|---|---:|---|---|---|']
    for f,cc in result['census'].items():
        fixed=cc['run30_fixed'];lines.append(f"| {f} | {cc['run30_tested_through']} | {[v['consecutive'] for v in cc['run30_centered']]} | {len(fixed['quartic'])} / {len(fixed['sextic'])} | {fixed['all_centered_orders_obstructed']} |")
    lines+=['','| Family | d | Anchor | Raw cubic branch | Raw relative error upper | Gap at raw predictor, lower | Certified route | Leftmost gap lower |',
             '|---|---:|---|---|---:|---:|---|---:|']
    for f,rr in result['families'].items():
        for r in rr:
            for name,m in r['methods'].items():
                raw=m['attempts'][0];err=raw.get('relative_root_error')
                pg=raw.get('predictor_gap')
                lines.append('| '+' | '.join(map(str,[f,r['d'],name,raw.get('chosen_branch','—'),f'{float(err[1]):.5g}' if err else '—',
                          f'{float(pg[0]):.9g}' if pg else '—',
                          m['route'],f"{float(m['gap'][0]):.9g}"]))+' |')
    return lines

# SHELL31
_BNAMES31=('LLL','LLH','LHH','HHH')


@lru_cache(maxsize=16)
def _b_triples31(y,z):
    middle=tuple(r29.wheel_chart29(y,z)['mid'])
    return np.asarray(list(combinations(middle,3)),dtype=np.int64).reshape(-1,3)


def _b_strict_root31(n,a,b):
    floor=r20.split20(n,b-a,b)
    return floor-int(r20.mul_int20(floor,b)==r20.mul_int20(n,a))


def _b_distribution31(market,selection,n,z,zone_max):
    rows=market[selection];count=len(rows)
    if not count:return dict(count=0,classes=[dict(count=0,share='0',maximum=None) for j in range(4)])
    p,t,v,m,high=rows.T
    S=p+t+v;twice=(p-t)*(p-t)+(t-v)*(t-v)+(v-p)*(v-p)
    assert np.all(twice%2==0)
    d2=twice//2;d3=(3*p-S)*(3*t-S)*(3*v-S)
    a=p*t*v;dist=S*S*S-27*a
    assert np.all((dist==3*S*d2-d3)&(d2>0)&(dist>0))
    mismatch=27*a-(S*S*S-9*S*d2+d3)
    assert np.all(mismatch==6*S*d2) and np.all(mismatch>0)
    def stats(vs):
        vs.sort();k=len(vs)
        return dict(distinct=len(set(vs)),order=[str(vs[i*(k-1)//4]) for i in range(5)])
    relative=[Fraction(9*int(d),int(s)*int(s)) for s,d in zip(S,d2,strict=True)]
    hist_edges=[Fraction(1,16),Fraction(1,8),Fraction(1,4),Fraction(1,2),Fraction(1),Fraction(2),Fraction(4),Fraction(9)]
    spread_hist=[sum((i==0 or e>hist_edges[i-1]) and e<=edge for e in relative) for i,edge in enumerate(hist_edges)]
    assert sum(spread_hist)==count
    # Quartiles relative to the algebraic endpoint R=(N+1)^(7/8); a cut is
    # m<=z+j(R-z)/4 iff (4(m-z)+jz)^8<=j^8(N+1)^7. All comparisons are integer.
    R=r20.mul_int20(n+1,7)
    def quartile(j):
        left,right=z,zone_max+1;limit=r20.mul_int20(j,8)*R
        while left+1<right:
            middle=(left+right)//2
            if r20.mul_int20(4*(middle-z)+j*z,8)<=limit:left=middle
            else:right=middle
        return left
    cuts=[quartile(j) for j in (1,2,3)]+[zone_max]
    zone=np.bincount(np.searchsorted(cuts,m,'left'),minlength=4);assert len(zone)==4
    classes=[]
    for j in range(4):
        sub=rows[high==j]
        classes.append(dict(count=len(sub),share=str(Fraction(len(sub),count)),maximum=int(sub[:,3].max()) if len(sub) else None,
                            minimum=int(sub[:,3].min()) if len(sub) else None,
                            distinct_quotients=len(np.unique(sub[:,3]))))
    is_integer=S%3==0;is_prime=np.isin(S//3,r27.alphabet27(z))&is_integer
    return dict(count=count,classes=classes,distance=stats(dist.tolist()),distance_dyadic_hist=dict(sorted(Counter(int(x).bit_length()-1 for x in dist).items())),
                normalized_spread=stats(relative),spread_hist=spread_hist,zone_cuts=cuts,zone_hist=zone.tolist(),
                integer_zone_fraction=stats([Fraction(int(x)-z,zone_max-z) for x in m]),
                distinct_quotients=len(np.unique(m)),integral_cube_centers=int(is_integer.sum()),C1_prime_cube_centers=int(is_prime.sum()),
                corrected_successes=count,proposed_failures=count,correct_identities=count,proposed_identities=0)


def b_pre31():
    flagships=(14400,161615,250000,500000,1000000)
    ns=sorted(set(flagships)|{n for a,b in r27.BLOCKS27[-4:] for n in range(a,b+1)})
    assert len(ns)==50
    ps=np.asarray(r21._l21_sources(ns[-1]),dtype=np.int64);rows={};cache={}
    for n in ns:
        z=math.isqrt(n);y=r29.cutoff29(n,ps)['3/8']
        L=r30.folded30(n)[0];H=2*n;U=L+H
        base=_b_triples31(y,z);products=base[:,0]*base[:,1]*base[:,2]
        # Earlier-address source quotient and phase on the local factorial anchor.
        fact=1;h=1
        while fact*(h+1)<=U:h+=1;fact*=h
        wave,slot=divmod(U,fact);q0,r0=np.divmod(fact,products)
        carry,rem=np.divmod(wave*r0+slot,products)
        quot=wave*q0+carry
        assert np.array_equal(quot,U//products) and np.all(U-quot*products==rem)
        assert np.all(products>H) and np.all(quot>z)
        keep=np.flatnonzero(rem<H);m=quot[keep]
        for p in ps[:ps.searchsorted(y,'right')]:
            free=r29.b_pulse_z(m,p)==0;m,keep=m[free],keep[free]
        prime=ps[ps.searchsorted(m)]==m;triples=base[keep]
        mid=r20.split20(n,9,16);high=np.sum(triples>mid,axis=1);market=np.column_stack((triples,m,high))
        upper=_b_strict_root31(n+1,7,8)
        assert np.all((z<m)&(m<=upper))
        caps=[];lpf_caps=[];pass_low=np.ones(len(m),dtype=bool);one=two=None
        atoms=ps[ps.searchsorted(y,'right'):ps.searchsorted(mid,'right')]
        for i,p in enumerate(atoms):
            pass_low&=r29.b_pulse_z(m,p)==0
            if i==0:one=int(pass_low.sum())
            if i==1:two=int(pass_low.sum())
        assert np.array_equal(pass_low,prime)
        for j in range(4):
            which=high==j;cap=_b_strict_root31(n,14-j,16);lpf_cap=_b_strict_root31(n,14-j,32)
            assert np.all(m[which]<=cap)
            if j>=2:assert np.all(prime[which])
            screened=np.ones(int(which.sum()),dtype=bool);mm=m[which]
            for p in atoms[:atoms.searchsorted(lpf_cap,'right')]:screened&=r29.b_pulse_z(mm,p)==0
            assert np.array_equal(screened,prime[which])
            caps.append(cap);lpf_caps.append(lpf_cap)
        if one is None:one=len(m)
        if two is None:two=one
        bits=np.column_stack((market,prime.astype(np.int64))).astype('<i4')
        assert np.array_equal(bits[:,:5],market)
        # The full joint distribution is exactly recoverable from the signed little-endian rows, in lexicographic prime order.
        ds={name:_b_distribution31(market,mask,n,z,upper) for name,mask in [('Q',prime),('B3',np.ones(len(m),bool))]}
        qvec=np.bincount(ps.searchsorted(m[prime])-ps.searchsorted(z,'right'),minlength=ps.searchsorted(n,'right')-ps.searchsorted(z,'right'))
        first=np.flatnonzero(prime)
        witness=None
        if len(first):
            i=int(first[0]);p,t,v=map(int,triples[i]);S=p+t+v
            d2=((p-t)*(p-t)+(t-v)*(t-v)+(v-p)*(v-p))//2;d3=(3*p-S)*(3*t-S)*(3*v-S)
            witness=dict(primes=[p,t,v],q=int(m[i]),a=p*t*v,S=S,Delta2=d2,Delta3=d3,lhs=27*p*t*v,
                         proposed=S*S*S-9*S*d2+d3,correct=S*S*S-3*S*d2+d3,gap=6*S*d2)
        rows[str(n)]=dict(y=y,z=z,midpoint_floor=mid,zone_max=upper,class_caps=caps,class_LPF_caps=lpf_caps,distributions=ds,
              first_low_screen=one,first_two_low_screen=two,all_low_screen=int(pass_low.sum()),
              lower_classes_aliases=[ds['B3']['classes'][j]['count']-ds['Q']['classes'][j]['count'] for j in range(4)],
              B3_raw=base64.b64encode(bits.tobytes()).decode('ascii'),source_count_hash=r27.compressed27(qvec),
              B3_placement_hash=r27.compressed27(np.column_stack((products[keep],m))),
              counterexample=witness,phase=[h,fact,wave,slot])
        cache[n]=(products[keep],m,prime)
    return dict(rows=rows,flagships=flagships,spread_edges=['1/16','1/8','1/4','1/2','1','2','4','9'],
                raw_format='B3_raw encodes (p1,p2,p3,m,number of high primes,source-prime flag) as six little-endian signed 32-bit integers per row. For B3 the quotient may be composite; selecting the final flag recovers Q. The same triple may occur in different shells. Order statistics use zero-based index floor(j*(count−1)/4).'),(ps,cache)


def b_post31(forecast,cache,archives):
    ps,working=cache
    def archive(name):
        data=archives[name]
        return data.get('results',data)
    old29={r['N']:r for r in archive('Run29')['B_pre']['shell']['rows']}
    old30={r['N']:r for r in archive('Run30')['A_pre']['shell']['rows']}
    matched=0;agreements=0;whole=Counter();blocks={};actual_alias=0
    for n,(a,m,prime) in working.items():
        row=forecast['rows'][str(n)];z=row['z'];y=row['y'];prior=old30[n]
        assert row['B3_placement_hash']==prior['ladder']['placement_hash']
        assert row['distributions']['B3']['count']==prior['ladder']['B'][3]
        assert row['source_count_hash']==prior['rungs']['3/8']['extra_hash']
        if n in old29:
            assert row['source_count_hash']==old29[n]['rungs']['3/8']['extra_hash'];matched+=1
        # Independent forward cofactor ranks at prime sources and at every product of two middle primes (squares included).
        # Each five-factor alias has at most two factors left after selecting the triple.
        base=np.sort(r30.triple_chart30(y,z));midps=r29.wheel_chart29(y,z)['mid'];mmax=(n*n+2*n)//int(base[0])
        first=int(ps.searchsorted(z,'right'))
        qp=ps[first:ps.searchsorted(mmax,'right')]
        composites=sorted(p*t for i,p in enumerate(midps) for t in midps[i:] if p*t<=mmax)
        cand=np.concatenate((qp,np.asarray(composites,np.int64)))
        a0=n*n//cand;b0=(n*n+2*n)//cand
        lower=base.searchsorted(a0,'right');count=base.searchsorted(b0,'right')-lower
        indices=np.repeat(np.arange(len(cand)),count)
        start=np.r_[np.int64(0),count.cumsum()[:-1]]
        prods=base[lower[indices]-start[indices]+np.arange(len(indices))]
        # Compare full placements with the sealed reverse quotient, including every alias copy.
        ix=np.argsort(prods);ix0=np.argsort(a)
        assert np.array_equal(prods[ix],a[ix0]) and np.array_equal(cand[indices][ix],m[ix0])
        assert np.array_equal((indices<len(qp))[ix],prime[ix0])
        agreements+=len(a)
        raw=np.frombuffer(base64.b64decode(row['B3_raw']),dtype='<i4').reshape(-1,6).astype(np.int64)
        p,t,v,quot,j,pr=raw.T
        # A second symmetric-polynomial calculation derives Delta2 and Delta3 without centered differences.
        S=p+t+v;e2=p*t+t*v+p*v;e3=p*t*v
        d2=S*S-3*e2;d3=2*S*S*S-9*S*e2+27*e3
        assert np.all(S*S*S-3*S*d2+d3==27*e3)
        assert np.all(S*S*S-9*S*d2+d3!=27*e3)
        aliases=pr==0;actual_alias+=int(aliases.sum())
        midth=row['midpoint_floor']
        for u,jj in zip(quot[aliases].tolist(),j[aliases].tolist()):
            small=next(int(p0) for p0 in midps if u%p0==0);large=u//small
            assert small<=midth and large in midps and (jj==0 or large<=midth)
        for kind in ('Q','B3'):
            d=row['distributions'][kind];v=[int(c['count']) for c in d['classes']]
            for ind,k in enumerate(v):whole[kind,ind]+=k
        block=next((l for l,h in r27.BLOCKS27[-4:] if l<=n<=h),n)
        blocks.setdefault(str(block),[]).append(n)
    assert matched==49 and len(working)==50
    classes={k:[whole[k,i] for i in range(4)] for k in ('Q','B3')}
    gates=dict(correct_cardano_every_Q=True,proposed_cardano_every_Q=all(v['distributions']['Q']['proposed_identities']==v['distributions']['Q']['count'] for v in forecast['rows'].values()),
               class_source_caps_every_hit=True,upper_two_classes_exact=True,smaller_LPF_screen_exact=True)
    five=[61,67,71,73,113];x=math.prod(five);other_n=math.isqrt(x);yy=r29.cutoff29(other_n,ps)['3/8']
    gg=r20.split20(other_n,9,16);zz=math.isqrt(other_n);other_U=other_n*other_n+2*other_n
    assert all(ps[ps.searchsorted(p)]==p for p in five)
    assert other_n==48925 and yy<min(five)<=max(five[:4])<=gg<five[-1]<=zz and other_n*other_n<x<=other_U
    bins=Counter()
    for triple in combinations(five,3):
        a0=math.prod(triple);mm,rr=divmod(other_U,a0)
        assert rr<2*other_n and a0*mm==x and all(mm%int(p)!=0 for p in ps[:ps.searchsorted(yy,'right')])
        assert ps[ps.searchsorted(mm)]!=mm
        bins[sum(p>gg for p in triple)]+=1
    assert bins=={0:4,1:6}
    alias_control=dict(N=other_n,y=yy,mid=gg,z=zz,x=x,offset=x-other_n*other_n,factors=five,
                       class_multiplicities=[bins[j] for j in range(4)])
    return dict(total_classes=classes,blocks=blocks,LLH_alias_control=alias_control,controls=dict(Run29_shell_matches=matched,Run30_shell_matches=len(working),
               independent_forward_hits=agreements,composite_aliases=actual_alias),
               checks=dict(all_forward_placements_match=True,all_factorized_aliases_match=True,all_previous_placements_match=True,symmetric_polynomial_checks=True),gates=gates)


def b_text31(forecast,post):
    out=['## Legendre triple spread and source placement','',
         'For S=p₁+p₂+p₃ and e₂=p₁p₂+p₁p₃+p₂p₃, the specified half-sum of squared differences is Δ₂=S²−3e₂. The centered product is Δ₃=2S³−9Se₂+27a. Substitution gives **27a=S³−3SΔ₂+Δ₃** for all integer triples. The proposed coefficient −9 makes the right side smaller by 6SΔ₂, strictly positive on distinct prime triples. The gap S³−27a equals 27 times the distance from a to the equal-factor cube (S/3)³. This is an actual pure C-1 prime cube precisely when S/3 is an integer prime. The receipt counts these cases separately.',
         '']
    sample=forecast['rows'][str(forecast['flagships'][0])]['counterexample']
    out.append(f"At N={forecast['flagships'][0]:,}, primes {sample['primes']} and source {sample['q']} give 27a={sample['lhs']:,}. The proposed right side gives {sample['proposed']:,} and the corrected right side gives {sample['correct']:,}.")
    totals=[sum(post['total_classes'][label]) for label in ('Q','B3')]
    out.append(f"The corrected identity passed all {totals[0]:,} Q rows and all {totals[1]:,} B3 rows. The proposed identity failed on all {totals[0]:,} and {totals[1]:,}, respectively. Q is included in B3.")
    screens=[sum(r[field] for r in forecast['rows'].values()) for field in ('first_low_screen','first_two_low_screen','all_low_screen')]
    out.append(f"Applying only the first eligible low-prime pulse to each shell's B3 quotients improves the aggregate upper bound from {totals[1]:,} to {screens[0]:,}. The first two give {screens[1]:,} and the full low band gives exactly {screens[2]:,}. Each intermediate bound follows from deleting certified composite quotients.")
    out+=['','The exact joint distribution is encoded for each physical triple in the receipt. It gives the integer gap S³−27a, rational normalized spread 9Δ₂/S² and source m from the same ordered row. Each shell also records the five order statistics, distinct-value counts, gap counts by integer bit length, spread bins with fixed rational edges, and source counts by exact quartiles of (z,(N+1)⁷ᐟ⁸). The additional rational coordinate (m−z)/(Z−z) uses the last admissible integer Z below that upper endpoint. For B3, m can be composite.',
          '','| N | Q count | B3 count | Q gap (min / median / max) | Q normalized spread (min / median / max) | Q counts by source quartile | B3 counts by quotient quartile |',
          '|---:|---:|---:|---|---|---|---|']
    for n in forecast['flagships']:
        cell=forecast['rows'][str(n)]['distributions'];d=cell['Q'];b=cell['B3']
        pick=lambda x:' / '.join(x['order'][j] for j in (0,2,4))
        out.append('| '+' | '.join(map(str,[n,d['count'],b['count'],pick(d['distance']),pick(d['normalized_spread']),d['zone_hist'],b['zone_hist']]))+' |')
    out+=['','### Class bounds valid at every index','',
          'Put g=N⁷ᐟ¹⁶ and h=N³ᐟ⁸. In a triple with j high primes the baseline product exceeds N^((18+j)/16). Two distinct primes share a band with lower threshold t=h or g, and their product exceeds t(t+1). The entire triple therefore exceeds its baseline by a factor greater than 1+1/g. For N≥4 this exceeds 1+2/N. Dividing U=N²+2N by this product gives m<N^((14−j)/16). The smaller indices have no middle triple; the capped rung also has none.',
          '',
          'A composite B3 quotient has a least factor below N^((14−j)/32). For LHH and HHH this is at most N³ᐟ⁸≤y, so the y-rough quotient must be prime. Thus **B3 and Q coincide exactly in LHH and HHH for every N**. For LLL and LLH, scanning only the additional primes y<p<N⁷ᐟ¹⁶ and y<p<N¹³ᐟ³², respectively, recovers Q exactly. An LLH composite quotient has two low prime factors: a low factor times a high factor alone would exceed N¹³ᐟ¹⁶. These conclusions bound each source position. Several distinct triples can share one source, and a uniform zero-credit certificate still requires the per-index inequality T>D_true+|Q|.',
          '',
          'All 33 composite B3 copies in the 50-shell sample were LLL. The LLH class can also contain composite quotients. In the separate control N=48,925, y=59 and the midpoint floor is 112. The address 61·67·71·73·113=N²+14,448 has six LLH copies and four LLL copies. Its LLH triple (61,67,113) selects the composite quotient 71·73=5,183.',
          '','| Scope | Class | Q count | Q share | B3 count | B3 share |',
          '|---|---|---:|---:|---:|---:|']
    for scope,ns in post['blocks'].items():
        shells=[forecast['rows'][str(n)]['distributions'] for n in ns]
        for j,name in enumerate(_BNAMES31):
            q=sum(d['Q']['classes'][j]['count'] for d in shells);b=sum(d['B3']['classes'][j]['count'] for d in shells)
            tq=sum(d['Q']['count'] for d in shells);tb=sum(d['B3']['count'] for d in shells)
            out.append('| '+' | '.join(map(str,[scope,name,q,Fraction(q,tq),b,Fraction(b,tb)]))+' |')
    out+=['','| Flagship N | Class | Q min / max source | B3 min / max quotient | Exact integer upper cap |',
          '|---:|---|---|---|---:|']
    for n in forecast['flagships']:
        row=forecast['rows'][str(n)];d=row['distributions']
        for j,name in enumerate(_BNAMES31):
            def pair(v):return '—' if v['minimum'] is None else str(v['minimum'])+' / '+str(v['maximum'])
            out.append('| '+' | '.join(map(str,[n,name,pair(d['Q']['classes'][j]),pair(d['B3']['classes'][j]),row['class_caps'][j]]))+' |')
    return out


# MIRROR31

GOLDBACH_ANCHORS31 = (10000,60060,100000,250000,400000,518400)
ODD_RAILS31 = (1,3,5,7,9,11)
OMC_FIELDS31 = ('W_win','P_low','P_up','A_miss','CC','W')
STEM31 = 'r31_cardano_fusscatalan_goldbach_quartic'


def chart31(e):
    j,anchor=1,1
    while anchor*(j+1)<=e:
        j+=1
        anchor*=j
    return j,anchor


def cut31(e):
    z=math.isqrt(e)
    primes=tuple(r27.alphabet27(z))
    for q in primes:
        square,_,_=r30.folded30(q)
        if square*square>=e:
            return z,q,primes
    return z,z,primes


def carrier31(e):
    z=math.isqrt(e)
    return np.arange(z+1+(z%2),e//2+1,2,dtype=np.int64)


def omc31(low,up):
    win=low&up
    result=[len(low),int(low.sum()),int(up.sum()),int((low&~up).sum()),int((~low&~up).sum()),int(win.sum())]
    slots,left,right,miss,both_composite,pairs=result
    assert left==pairs+miss and pairs==left+right-slots+both_composite
    return result


def railpair31(e):
    return {0:'E00/E06',6:'E00/E06',4:'E04/E10',10:'E04/E10',2:'E02/E08',8:'E02/E08'}[e%12]


def c_pre_row31(e,anchor_group):
    z,y,sources=cut31(e)
    carrier=carrier31(e)
    # Each forecast uses only banks at or below its own midpoint.
    lower_bank=np.asarray(r21._l21_sources(e//2),np.int64)
    p=lower_bank[lower_bank>z]
    assert len(p) and p[-1]<=e//2 and np.all(p%2==1)
    f,A=chart31(e)
    wave,slot=np.divmod(p,A)
    wt,rs=divmod(e,A)
    rough=np.ones(len(p),bool)
    k=np.zeros(len(p),np.int16)
    owner=np.zeros(len(p),np.int64)
    phases=[]
    first_hit={}
    for q in sources:
        eq,er=divmod(e,q)
        aq,ar=divmod(A,q)
        phase_numerator=er-wave*ar-slot
        carry,rem=np.divmod(phase_numerator,q)
        cof=eq-wave*aq+carry
        assert np.all((wt*A+rs)-(wave*A+slot)==q*cof+rem)
        hits=r29.b_pulse_z(phase_numerator,q).astype(bool)
        assert np.array_equal(hits,rem==0)
        shield=(er==0)
        if shield:
            assert not np.any(hits)
        if q<=y:
            rough&=~hits
        else:
            k+=hits
        new=(owner==0)&hits
        owner[new]=q
        first_hit[str(q)]=int(new.sum())
        kept=rough&hits if q>y else hits
        phases.append([q,int(shield),int(hits.sum()),int(kept.sum()),int((kept&(p%4==1)).sum()),
                       int((kept&(p%4==3)).sum()),r27.compressed27(np.column_stack((cof,rem)))])
    assert int(k[rough].max(initial=0))<=3
    strata=np.bincount(k[rough],minlength=4).tolist()
    assert len(strata)==4
    layers=[sum(math.comb(j,t)*v for j,v in enumerate(strata) if j>=t) for t in range(4)]
    L1=layers[0]-layers[1]
    W2=L1+layers[2]
    W3=W2-layers[3]
    assert layers[1]==sum(s[3] for s in phases if s[0]>y)
    assert W3==strata[0] and W3-L1==strata[2]+2*strata[3] and W2-W3==strata[3]
    assert np.array_equal(owner==0,rough&(k==0))
    assert sum(first_hit.values())+W3==len(p)
    addr=dict(N_y=p[rough],W3=p[owner==0])
    law=dict(E=e,anchor_group=anchor_group,rail=e%12,family=railpair31(e),z=z,y=y,FLog=f,anchor=A,
             E_wave_slot=[wt,rs],window_card=len(carrier),lower_count=len(p),square_cutoff=z,
             last_source_cofactor_rem=[max(sources),*divmod(e,max(sources))],
             lower_hash=r27.compressed27(p),lower_wave_hash=r27.compressed27(np.column_stack((wave,slot))),
             lower_pven_rails=[int((p%12==r).sum()) for r in ODD_RAILS31],
             phases=phases,owner_counts=first_hit,owner_hash=r27.compressed27(owner),
             rough_lower=r21.pack21(addr['N_y'],'<i4'),rough_hash=r27.compressed27(addr['N_y']),
             W3_hash=r27.compressed27(addr['W3']),strata=strata,layers=layers,L1=L1,W2=W2,W3=W3)
    return law


def c_pre31():
    rows=[c_pre_row31(anchor+2*j,anchor) for anchor in GOLDBACH_ANCHORS31 for j in range(6)]
    assert len(rows)==36 and all({r['rail'] for r in rows if r['anchor_group']==a}=={0,2,4,6,8,10} for a in GOLDBACH_ANCHORS31)
    # These reference anchors fix the two wavelengths used on the project grid.
    assert 2*math.prod(r27.alphabet27(13))==60060 and r30.folded30(math.factorial(6))[0]==518400
    return dict(rows=rows,rails=list(ODD_RAILS31),phase_columns=['q','shield','all','rough_if_middle','chi_plus','chi_minus','quotient_remainder_hash'])


def factor_tape31(top):
    """Post-seal factorization by first proper square-onset pulses and repeated cofactor extraction."""
    values=np.arange(1,top+1,2,dtype=np.int64)
    work=values.copy()
    sources=r27.alphabet27(math.isqrt(top))
    cap=0;product=1
    for p in sources:
        if p==2:
            continue
        if product*p>top:
            break
        product*=p;cap+=1
    primes=np.zeros((len(work),cap),dtype=np.int32)
    depths=np.zeros((len(work),cap),dtype=np.uint8)
    slots=np.zeros(len(work),dtype=np.int16)
    ix=np.arange(len(work),dtype=np.int64)
    for p in sources:
        if p==2:
            continue
        square=r30.folded30(p)[0]
        ix=ix[work[ix]>=square]
        hit=ix[r29.b_pulse_z(work[ix],p)!=0]
        if not len(hit):
            continue
        orig=hit
        primes[orig,slots[orig]]=p
        while len(hit):
            depths[hit,slots[hit]]+=1
            work[hit]//=p
            hit=hit[r29.b_pulse_z(work[hit],p)!=0]
        slots[orig]+=1
    tail=np.flatnonzero(work>1)
    primes[tail,slots[tail]]=work[tail]
    depths[tail,slots[tail]]=1
    rebuilt=np.ones_like(values)
    for j in range(cap):
        for depth in range(1,int(depths[:,j].max())+1):
            keep=depths[:,j]>=depth
            rebuilt[keep]*=primes[keep,j]
    assert np.array_equal(rebuilt,values)
    assert all(np.all((primes[:,j]==0)|(primes[:,j]>primes[:,j-1])) for j in range(1,cap))
    return primes,depths,depths.sum(axis=1)


def types31(sing,square,cube):
    if (sing,square,cube)==(1,0,0):
        return 'P-A'
    return {(2,0,0):'pure P-2',(0,1,0):'SQ-1',(0,0,1):'C-1',
            (1,1,0):'SQ-1·P-1',(3,0,0):'pure P-3'}[(sing,square,cube)]


def c_post_row31(row,tape):
    e,y,z=row['E'],row['y'],row['z']
    primes,depths,omega=tape
    lower=carrier31(e)
    u=e-lower
    lo,hi=lower//2,u//2
    is_low=omega[lo]==1
    is_up=omega[hi]==1
    win=lower[is_low&is_up]
    p=lower[is_low];v=e-p
    factors,orders=primes[v//2],depths[v//2]
    total=omega[v//2]
    least=factors[:,0]
    # A composite mirror has a divisor ≤z. The least such divisor cannot divide E,
    # since then it would divide the lower prime p>z. This uses each target's own shields.
    unshielded=next((q for q,shield,*_ in row['phases'] if not shield),None)
    minimum=unshielded if unshielded is not None else z+1
    assert np.all(least[total>1]>=minimum)
    if unshielded is None:
        assert not np.any(total>1)
    power=1
    cap=0
    while power*minimum<=int(v[0]):
        power*=minimum
        cap+=1
    cap=max(1,cap)
    assert int(total.max())<=cap
    square=r30.folded30(minimum)[0]
    shield_quartic=square*square>=e
    assert not shield_quartic or int(total.max())<=3
    rough=least>y
    middle=(factors>y)&(factors<=z)
    k=np.count_nonzero(middle,axis=1)
    assert np.all(total[rough]<=3)
    assert np.array_equal(rough&(k==0),total==1)
    assert np.array_equal(v[rough],e-r24.unpack24(row['rough_lower']))
    assert r27.compressed27(win)==row['W3_hash'] and r27.compressed27(p)==row['lower_hash']
    owner=np.where(total==1,0,least)
    assert r27.compressed27(owner)==row['owner_hash']
    assert all(int(np.count_nonzero(owner==int(q)))==n for q,n in row['owner_counts'].items())
    assert np.bincount(k[rough],minlength=4).tolist()==row['strata']
    # Relational first-owner quotient tape and the all-source projections are independent.
    for q,shield,hits,filtered,plus,minus,digest in row['phases']:
        div=np.any(factors==q,axis=1)
        selected=div&rough if q>y else div
        assert hits==int(div.sum()) and filtered==int(selected.sum())
        assert (plus,minus)==(int((selected&(p%4==1)).sum()),int((selected&(p%4==3)).sum()))
        assert int(e%q==0)==shield and (not shield or not hits)
        cq,cr=np.divmod(v,q)
        assert r27.compressed27(np.column_stack((cq,cr)))==digest
    omc=omc31(is_low,is_up)
    perrail={str(r):omc31(is_low[lower%12==r],is_up[lower%12==r]) for r in ODD_RAILS31}
    assert [sum(g[t] for g in perrail.values()) for t in range(6)]==omc
    assert row['W3']==len(win)==omc[5] and row['lower_count']==omc[1]
    ny=row['layers'][0]
    assert ny==int(rough.sum())
    chirality={f'{a},{b}':int(np.count_nonzero((win%4==a)&((e-win)%4==b))) for a in (1,3) for b in (1,3)}
    winrails={f'{a},{b}':int(np.count_nonzero((win%12==a)&((e-win)%12==b)))
              for a in (1,5,7,11) for b in (1,5,7,11)}
    assert sum(winrails.values())==sum(chirality.values())==len(win)
    ch=[int(np.count_nonzero(win%4==a)) for a in (1,3)]
    species={}
    for h in range(4):
        mult=orders[rough&(k==h)]
        ss=(mult==1).sum(axis=1)
        sq=(mult==2).sum(axis=1)
        cu=(mult==3).sum(axis=1)
        signatures=np.column_stack((ss,sq,cu))
        unique,freq=np.unique(signatures,axis=0,return_counts=True)
        entries={types31(*map(int,key)):int(n) for key,n in zip(unique,freq,strict=True)}
        assert sum(entries.values())==row['strata'][h]
        species[str(h)]=entries
    cubic=rough&(total==3)
    assert not np.any(factors[cubic]>z)
    assert set(species['2'])<={'pure P-2','SQ-1·P-1'} and set(species['3'])<={'pure P-3'}
    deficit=sum(species['2'].values())+2*species['3'].get('pure P-3',0)
    assert row['L1']==len(win)-deficit
    # For a rough semiprime whose two distinct sources are in the middle, its
    # smaller source r must satisfy r z >= u >= E/2. This exact localizes the loss.
    square_zone=rough&(k==2)&(total==2)
    assert np.all(2*least[square_zone]*z>=e)
    omitted=np.arange(3,z+1,2,dtype=np.int64)
    extra=omc31(omega[omitted//2]==1,omega[(e-omitted)//2]==1)
    extended=[a+b for a,b in zip(extra,omc,strict=True)]
    high=np.flatnonzero(total>=4)
    witness=None
    if len(high):
        j=high[0]
        witness=[int(p[j]),int(v[j]),[[int(a),int(b)] for a,b in zip(factors[j],orders[j],strict=True) if a]]
    ell=np.where(rough,1-k,0)
    assert int(ell.sum())==row['L1'] and int(np.count_nonzero(rough))==ny
    res=dict(E=e,OMC=omc,rail_omc=perrail,full_odd_omc=extended,small_lower_omc=extra,chiral=ch,chiral_matrix=chirality,
             winner_prime_rails=winrails,diagonal=int(np.any(2*win==e)),rough_RSC_by_k=species,
             rough_max_Omega=int(total[rough].max(initial=0)),raw_max_Omega=int(total.max(initial=0)),
             raw_Omega_ge4=len(high),raw_counterexample=witness,first_unshielded_source=unshielded,
             shield_LPF_floor=minimum,shield_unfiltered_Omega_cap=cap,shield_quartic=shield_quartic,
             deficit=deficit,lower_bound=row['L1'],
             W2=row['W2'],yield_ratio=str(Fraction(row['L1'],len(win))) if len(win) else None,
             N_y=ny,N_y_over_2W=str(Fraction(ny,2*len(win))) if len(win) else None,
             middle_hits_per_rough=str(Fraction(row['layers'][1],ny)) if ny else None,
             two_factor_deficit=int(square_zone.sum()),two_factor_min_source=int(least[square_zone].min()) if square_zone.any() else None)
    if len(win) and ny:
        assert Fraction(res['yield_ratio'])==2*Fraction(res['N_y_over_2W'])*(1-Fraction(res['middle_hits_per_rough']))
    return res,dict(p=p,win=win,ell=ell,owner=owner,factors=factors,orders=orders)

def c_step31(prev,nxt,x,y):
    e=prev['E']
    assert nxt['E']==e+2
    common,i,j=np.intersect1d(x['p'],y['p'],assume_unique=True,return_indices=True)
    exit_mask=np.ones(len(x['p']),bool)
    entry_mask=np.ones(len(y['p']),bool)
    exit_mask[i]=False
    entry_mask[j]=False
    old=x['owner'][i]==0
    new=y['owner'][j]==0
    released=(~old)&new
    blocked=old&(~new)
    entered=entry_mask&(y['owner']==0)
    exited=exit_mask&(x['owner']==0)
    old_upper=e-common
    new_upper=old_upper+2
    factors=x['factors'][i]
    pulse_count=0
    for column in factors.T:
        mask=column>1
        if np.any(mask):
            q=column[mask].astype(np.int64)
            assert np.all(q%2==1)
            assert np.all(r29.b_pulse_z(old_upper[mask],q)==1)
            assert not np.any(r29.b_pulse_z(new_upper[mask],q))
            pulse_count+=len(q)
    stays_composite=(~old)&(~new)
    assert np.all(x['owner'][i][stays_composite]!=y['owner'][j][stays_composite])
    retained=int((old&new).sum())
    transitions=[]
    for a in (1,3):
        common_ch=common%4==a
        rel=int((released&common_ch).sum())
        blk=int((blocked&common_ch).sum())
        ent=int((entered&(y['p']%4==a)).sum())
        ext=int((exited&(x['p']%4==a)).sum())
        delta=int(np.count_nonzero(y['win']%4==a)-np.count_nonzero(x['win']%4==a))
        assert delta==rel-blk+ent-ext
        transitions.append([rel,blk,ent,ext,delta])
    rel,blk,ent,ext,dw=map(sum,zip(*transitions,strict=True))
    assert dw==len(y['win'])-len(x['win'])==rel-blk+ent-ext
    d=y['ell'][j]-x['ell'][i]
    net_in=int(y['ell'][entry_mask].sum())
    net_out=int(x['ell'][exit_mask].sum())
    lgain,loss=int(d[d>0].sum()),int(-d[d<0].sum())
    dl=nxt['lower_bound']-prev['lower_bound']
    assert dl==lgain-loss+net_in-net_out==dw-(nxt['deficit']-prev['deficit'])
    return dict(E=e,next=e+2,common_lower=len(i),distinct_factor_pulses_checked=pulse_count,
                retained_winners=retained,stayed_composite_changed_owner=int(stays_composite.sum()),
                released=rel,blocked=blk,entered_W=ent,exited_W=ext,change_W=dw,
                chiral_changes=transitions,change_L1=dl,lower_components=[lgain,loss,net_in,net_out],
                tracking_difference=dl-dw)


def c_post31(pre):
    rows=pre['rows']
    tape=factor_tape31(max(row['E'] for row in rows))
    output=[]
    steps=[]
    last=None
    for r in rows:
        item,cache=c_post_row31(r,tape)
        if last is not None and r['anchor_group']==last[0]:
            steps.append(c_step31(last[1],item,last[2],cache))
        last=(r['anchor_group'],item,cache)
        output.append(item)
    assert len(steps)==30
    # A moving square boundary genuinely removes a winning lower prime.
    aux=[c_post_row31(c_pre_row31(e,48),tape) for e in (48,50)]
    edge=c_step31(aux[0][0],aux[1][0],aux[0][1],aux[1][1])
    assert edge['exited_W']==1 and 7 in aux[0][1]['win'] and 7 not in aux[1][1]['p']
    all_shields=c_post_row31(c_pre_row31(30,30),tape)[0]
    assert all_shields['first_unshielded_source'] is None and all_shields['OMC'][1]==all_shields['OMC'][5]
    adjacent_u=60062-1013
    assert math.prod([3]*10)==adjacent_u and math.isqrt(60062)<1013<60062//2
    assert tape[2][1013//2]==1 and tape[0][adjacent_u//2,0]==3 and tape[1][adjacent_u//2,0]==10
    assert tape[2][81//2]==4 and tape[2][19//2]==1 and 19>math.isqrt(100)
    unit=1<<60
    bl,bh=r22._buch_log_unit(2,1,unit)
    model=(Fraction(2*(unit-bh),unit),Fraction(2*(unit-bl),unit))
    family={}
    for name in ('E00/E06','E04/E10','E02/E08','all'):
        group=[q for q in output if name=='all' or railpair31(q['E'])==name]
        n=len(group)
        l=sum(q['lower_bound'] for q in group)
        w=sum(q['OMC'][5] for q in group)
        ny=sum(q['N_y'] for q in group)
        yields=[Fraction(q['yield_ratio']) for q in group]
        heads=[Fraction(q['N_y_over_2W']) for q in group]
        family[name]=dict(count=n,L1=l,W=w,N_y=ny,pooled_yield=str(Fraction(l,w)),
                          min_yield=str(min(yields)),max_yield=str(max(yields)),
                          min_head=str(min(heads)),max_head=str(max(heads)),
                          above_model=sum(t>model[1] for t in yields),
                          below_model=sum(t<model[0] for t in yields))
    gaps=[int(row['tracking_difference']) for row in steps]
    check=dict(independent_factor_tape_and_source_shear=True,all_boxed_species_and_deficits=True,
               ordered_rail_chiral_omc_recombine=True,thirty_transition_charge_identities=True,
               auxiliary_square_crossing=True,first_unshielded_factor_bound_every_row=True,
               natural_log_enclosed_exactly=0<model[0]<=model[1]<1)
    gates=dict(rough_three_cap_every_target=all(r['rough_max_Omega']<=3 for r in output),
               raw_three_cap_every_target=all(r['raw_max_Omega']<=3 for r in output),
               depth_one_strict_every_target=all(r['lower_bound']>0 for r in output),
               depth_one_sound_and_exact_deficit=all(p['L1']==a['OMC'][5]-a['deficit'] for p,a in zip(rows,output,strict=True)),
               depth_three_recovers_all=all(p['W3']==a['OMC'][5] for p,a in zip(rows,output,strict=True)),
               six_cardinality_and_chirality=True,zero_persistence_in_all_steps=True,
               shield_quartic_sufficient_on_unfiltered_bank=all(not r['shield_quartic'] or r['raw_max_Omega']<=3 for r in output))
    return dict(rows=output,OMC_fields=list(OMC_FIELDS31),families=family,steps=steps,edge_control=edge,
                shield_quartic_targets=[r['E'] for r in output if r['shield_quartic']],
                adjacent_unfiltered_control=dict(E=60062,p=1013,u=adjacent_u,factor=3,exponent=10),
                all_sources_shielded_control=dict(E=30,z=all_shields['shield_LPF_floor']-1,OMC=all_shields['OMC']),
                unfiltered_counterexample=dict(E=100,p=19,u=81,factor=3,exponent=4),
                benchmark=[str(t) for t in model],delta_tracking_range=[min(gaps),max(gaps)],
                zero_persistence_shared_addresses=sum(s['common_lower'] for s in steps),
                zero_persistence_checked_factors=sum(s['distinct_factor_pulses_checked'] for s in steps),
                checks=check,gates=gates)


def c_text31(pre,post):
    out=['## Goldbach transfer at the quartic cutoff','',
         'For even E≥16 use odd lower addresses z<a≤E/2, with z=⌊√E⌋. Choose the first prime y with y⁴≥E, capped at z. When the cap binds, E<(z+1)²≤z⁴. The lower bank consists of the primes p on this carrier. A prime 2 or 3 lies outside this lower window. The receipt also records the full odd lower window starting at 3 as a separate comparison. The midpoint, when prime, counts once.','',
         'On a lower address p=jA+r with factorial anchor A=FLog(E)!, each upper-source quotient and remainder come from E−jA−r. At source q the phase numerator is (E mod q)−j(A mod q)−r. Its signed division difference gives the hit. If q divides E then q clears every lower prime in this carrier, and hence every mirror on the same row. Distinct source hits, first owners, both chiral classes and the physical lower addresses survive the forecast. The post-seal replay factors the odd addresses and checks each predicted row and phase.','',
         '### Bounds that hold for every even target','',
         'Restrict first to upper partners u=E−p with every prime factor greater than y. Four factors counted with multiplicity would have product greater than y⁴≥E>u. This gives Ω(u)≤3 on that set. An unrestricted counterexample has E=100, p=19 and u=81=3·3·3·3. If a rough u has three factors, all three lie at or below z. A factor above z would exceed √E, and the other two have product above y²≥√E.','',
         'There is also a sufficient Shield criterion for the full bank. Let qₑ be the first prime that does not divide E. A composite mirror has least factor r≤z<p. If r divided E it would divide the lower prime p, an impossibility. Hence r≥qₑ. For any integer h≥2 with qₑʰ≥E, having h or more prime factors would give u≥qₑʰ≥E. If every source through z divides E, all mirrors in the carrier are prime. The separate control E=30 realizes that last case.','',
         f"The unfiltered quartic Shield criterion applies at {', '.join(format(t,',') for t in post['shield_quartic_targets'])} on this grid. At 60,060 the first missing prime is 17 and its fourth power is 83,521. Two slots later, the lower prime 1,013 has mirror 60,062−1,013=59,049=3¹⁰. The receipt records a target-specific bound obtained by repeated products on each full bank.",'',
         'Let nⱼ count rough mirrors with exactly j distinct middle sources y<q≤z. Every composite below E has a prime divisor ≤z. Consequently W=n₀, Nᵧ=Σnⱼ, and the number of middle hits H=Σjnⱼ counts all incidences. The depth-one weight gives L₁=Nᵧ−H=W−n₂−2n₃. The depth-three sum is exact because Σₜ(−1)ᵗ binom(j,t) equals 1 for j=0 and 0 for j=1,2,3. These statements include prime squares and cubes, each of which has only one distinct source.','',
         'The Exact Species account resolves the entire deficit. A two-hit rough upper is either a distinct semiprime with both sources ≤z or a product p²q. A three-hit upper has three distinct primes. For each two-hit semiprime, its smaller factor r satisfies 2rz≥E because u≥E/2. These loss terms are recorded separately at each target.','',
         '| Target family | Targets | Σ L₁ | Σ W | Pooled yield | Individual yield range | Nᵧ/(2W) range | Above model |',
         '|---|---:|---:|---:|---:|---|---|---:|']
    pct=lambda v:f'{100*float(Fraction(v)):.3f}%'
    for name,v in post['families'].items():
        out.append(f"| {name} | {v['count']} | {v['L1']:,} | {v['W']:,} | {pct(v['pooled_yield'])} | {pct(v['min_yield'])}–{pct(v['max_yield'])} | {float(Fraction(v['min_head'])):.4f}–{float(Fraction(v['max_head'])):.4f} | {v['above_model']} |")
    out+=['','The proposed limiting yield 2(1−ln 2) is approximately 61.3706%. The logarithm here is the natural logarithm from the harmonic model. The receipt encloses it by a rational series. FLog supplies the factorial chart for placement. A decimal log uses ln(E)/ln(10), with ln(10)=ln(2)+ln(5). The exact finite comparison is L₁/W=2·[Nᵧ/(2W)]·[1−H/Nᵧ] when W and Nᵧ are positive. An asymptotic conclusion requires control of these factors as E grows.','',
          '| E | y | OMC (window, lower, upper, misses, CC, wins) | W⁺ / W⁻ | Nᵧ | Nᵧ/(2W) | L₁ | W−L₁ | L₁/W | Raw Ω≥4 |',
          '|---:|---:|---|---|---:|---|---:|---:|---:|---:|']
    for s,r in zip(pre['rows'],post['rows'],strict=True):
        out.append('| '+' | '.join(map(str,[r['E'],s['y'],', '.join(map(str,r['OMC'])),' / '.join(map(str,r['chiral'])),r['N_y'],r['N_y_over_2W'],r['lower_bound'],r['deficit'],pct(r['yield_ratio']),r['raw_Omega_ge4']]))+' |')
    out+=['','### Through the next even target','',
          'On every shared lower prime p an odd divisor common to u and u+2 divides 2, so the two mirrors have disjoint prime support. The same row can stay composite by changing its owner. Within the common bank Rel counts releases and Blk counts newly blocked rows. Ent and Ext count winning lower primes entering and leaving the carrier. Their signed sum equals ΔW. The analogous signed sum for 1−k is checked independently.','',
          '| E → E+2 | Shared lower | Rel | Blk | Ent | Ext | ΔW | ΔL₁ | ΔL₁−ΔW |',
          '|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in post['steps']:
        out.append('| '+' | '.join(map(str,[f"{r['E']} → {r['next']}",*[r[key] for key in ('common_lower','released','blocked','entered_W','exited_W','change_W','change_L1','tracking_difference')]]))+' |')
    out+=['',f"All 30 steps passed on {post['zero_persistence_shared_addresses']:,} shared lower addresses and {post['zero_persistence_checked_factors']:,} distinct-factor pulses. The step discrepancy ΔL₁−ΔW ranged from {post['delta_tracking_range'][0]:,} to {post['delta_tracking_range'][1]:,}. In the auxiliary step 48→50 the lower prime 7 leaves at the square cutoff, removing the pair 7+41=48 from the comparison.",'',
          'For an all-E Goldbach certificate from depth one, the required inequality on each prescribed even is H(E)<Nᵧ(E). A lower bound on Nᵧ alone suffices only together with an upper bound on H below it. A pointwise positive margin would suffice even if the proposed limiting percentage differed across families.']
    return out


# DRIVER31

def archived31():
    pins,archives=r29.archives29()
    expected=(
        ('Run29','Run29_NarrowedTarget_*','B_pre','51b56637bf199e0042762cfd1b7a155178237ab34ce02897f09fed5a5bc2ff18',
         '18276e8ccf7180235f4765cf9b033f25c1132853b4517e1d3cfb646390330c84'),
        ('Run30','Run30_TripleResidualBounds_*','A_pre','143045b40f83b59e096aa80a544a51d43aaef0861bd0d8672667215780d88d71',
         'ba1fe6cc0a655e70a1c071e68103bf1ef91acfbd5d002d53e0fc0557175ca282'))
    for name,pattern,pre_key,full,canonical in expected:
        path,=RESEARCH.glob(pattern+'/receipt*.json')
        raw=path.read_bytes()
        assert r21.sha21(raw)==full
        receipted=json.loads(raw)
        values=receipted['results']
        assert receipted['all_checks_ok'] and r21.sha21(r21.json21(values))==receipted['results_sha256']==canonical
        assert r21.sha21(r21.json21(values[pre_key]))==values['prospective_seal']
        archives[name]=values
        pins[str(path.relative_to(ROOT))]=[full,canonical]
    assert set(archives)=={'Run16B','Run25','Run26','Run27','Run28','Run29','Run30'}
    return pins,archives


def findings31(r,digest,full_hash):
    pre=r['pre'];shell=r['shell'];gold=r['goldbach'];a1=r['global_cubics'];a2=r['local_roots']
    v=gold['families']['all']
    counts=shell['total_classes']
    ms=[m for rs in a2['families'].values() for row in rs for m in row['methods'].values()]
    raw=sum(m['attempts'][0]['root_certified'] for m in ms)
    already=sum(len(item['positioning_alone_positive']) for f in a2['census'].values() for item in f['methods'].values())
    global_rows=[s for f in a1['families'].values() for s in f]
    largest_tail=max(Fraction(q['tail']) for q in global_rows)
    lines=['# Run 31 findings','',
           f"The real Fuss–Catalan solver enclosed all {a1['roots']} roots of 43 shifted Jensen cubics. Independent heat and transport calculations agreed on every velocity enclosure. At most {max(q['terms'] for q in global_rows)} series terms were needed. The largest upper bound on the omitted tail was approximately {float(largest_tail):.5g}. The ordinary local cubic certified {raw} of {len(ms)} anchor trials. All 61 family–degree cases have a strictly positive leftmost velocity gap after refinement. In {already} trials the intermediate coefficient-only Descartes bracket already certified the gap.",'',
           f"Across 50 distinct Legendre shells, {sum(counts['Q']):,} of {sum(counts['B3']):,} rough triple placements had a prime cofactor. The two classes with at least two high primes admit only prime rough cofactors at every index. A separate shell at N=48,925 exhibits the residual composite in the one-high class.",'',
           f"The Goldbach transfer produced a positive depth-one lower bound on all 36 physical windows. Overall L₁={v['L1']:,} and W={v['W']:,}. Individual yields ranged from {100*float(Fraction(v['min_yield'])):.3f}% to {100*float(Fraction(v['max_yield'])):.3f}%. Every observed yield exceeded the proposed 61.3706% limiting value. A finite range cannot determine that limit.",'',
           '**Recommended next proof target.** On each prescribed even E, bound the signed excess of the middle-source hits over their available rough addresses. The exact sufficient inequality is H(E)<Nᵧ(E). On the clipped FTDM rows it is equivalent to the winning count exceeding the two-hit and three-hit Exact Species deficit n₂+2n₃. The smaller source of every double-middle semiprime is confined to E/(2z)≤r≤z. That leaves a distinct restricted source range for the semiprime part of the deficit. Summing the first-source and overlap terms on these same rows preserves the Shield phases.','',
           'This is a Tier C experiment. Its all-index assertions below follow from the displayed set and polynomial identities. The spectral intervals, shell distributions, strict Goldbach floors and step counts carry their tested indices.','']
    lines+=a1_text31(a1)+['']+a2_text31(a2)+['']+b_text31(pre['shell'],shell)+['']+c_text31(pre['goldbach'],gold)
    lines+=['','## Scope of the scientific gates','',
            'Uniform convergence in degree for the local spectral method, the proposed asymptotic Goldbach percentage, and all-target depth-one positivity remain unproved. A failed scientific gate records a counterexample to the named assertion on its stated carrier. It is separate from the reproducibility and arithmetic checks.','',
            '| Scientific gate | Outcome |','|---|---|']
    lines.extend('| '+k+' | '+('Passed' if ok else 'Failed')+' |' for k,ok in r['gates'].items())
    lines+=['','## Reproduction','',f"Prospective forecast SHA-256 `{r['prospective_seal']}`. Canonical results SHA-256 `{digest}`. Full JSON SHA-256 `{full_hash}`. [Manifest](MANIFEST_R31.md)"]
    return ('\n'.join(lines)+'\n').encode('utf-8')


def run31():
    if not sys.dont_write_bytecode or os.environ.get('OPENBLAS_NUM_THREADS')!='1' or not __debug__:
        raise RuntimeError('Use python3 -B with assertions enabled and OPENBLAS_NUM_THREADS=1.')
    r27.pin27()
    b,cache=b_pre31()
    c=c_pre31()
    pre=dict(shell=b,goldbach=c)
    seal=r21.sha21(r21.json21(pre))
    print('Prospective SHA-256',seal,flush=True)
    pins,archives=archived31()
    shell=b_post31(b,cache,archives)
    gold=c_post31(c)
    tapes=tapes31(archives)
    a1=a1_31(tapes,archives)
    a2=a2_31(tapes,archives)
    sections=dict(A1=a1,A2=a2,B=shell,C=gold)
    checks={}
    gates={}
    for label,section in sections.items():
        checks[label]=section['checks']
        assert all(section['checks'].values())
        for key,value in section['gates'].items():
            name=('R31-POS-' if value else 'R31-GUARD-')+label+'-'+key.upper().replace('_','-')
            assert name not in gates
            gates[name]=bool(value)
    assert r21.sha21(r21.json21(pre))==seal
    r27.pin27()
    results=dict(tier='C',inputs=r27.PINS27|pins,pre=pre,prospective_seal=seal,global_cubics=a1,
                 local_roots=a2,shell=shell,goldbach=gold,checks=checks,gates=gates,
                 scope=dict(leftmost_gap='individual certified degrees only',
                            proposed_yield_limit='undetermined',universal_depth_one_strict='open'))
    digest=r21.sha21(r21.json21(results))
    operators=dict(eft_square_shells=len(b['rows']),source_only_mirror_forecasts=len(c['rows']),
                   signed_FTDM_steps=len(gold['steps']),distinct_zero_persistence_factor_pulses=gold['zero_persistence_checked_factors'],
                   real_Fuss_Catalan_cubics=43,original_root_speed_replays=a1['roots'],
                   six_cardinality_OMCs=len(gold['rows']))
    payload=r21.json21(dict(tier='C',all_checks_ok=True,results=results,results_sha256=digest,
                             native_operator_receipts=operators))+b'\n'
    full_hash=r21.sha21(payload)
    report=findings31(results,digest,full_hash)
    (HERE/('receipt_'+STEM31+'.json')).write_bytes(payload)
    (HERE/('findings_'+STEM31+'.md')).write_bytes(report)
    print('Results / JSON / findings SHA-256',digest,full_hash,r21.sha21(report),flush=True)


if __name__=='__main__':
    run31()
