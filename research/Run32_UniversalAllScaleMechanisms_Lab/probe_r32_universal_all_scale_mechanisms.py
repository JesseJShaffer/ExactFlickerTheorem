"""Run 32. Exact finite measurements and general spectral, mirror and shell identities."""
import ast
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
HERE=Path(__file__).resolve().parent
RESEARCH=HERE.parent
ROOT=RESEARCH.parent
sys.path.insert(0,str(next(RESEARCH.glob('Run31_CardanoCubicFussCatalan_*'))))
import probe_r31_cardano_fusscatalan_goldbach_quartic as r31

r30,r29,r28,r27,r26,r25,r24,r23,r22,r21,r20=(
    r31.r30,r31.r29,r31.r28,r31.r27,r31.r26,r31.r25,r31.r24,
    r31.r23,r31.r22,r31.r21,r31.r20)

# OPERATOR32

def op32_frac(mid,err):
    return r30.b30_fracbox((int(mid-err),int(mid+err)))


def op32_meet(a,b):
    return max(a[0],b[0])<=min(a[1],b[1])


def op32_decimal(iv,operation):
    # Decimal exp and ln are correctly rounded to nearest. Widen each
    # by a neighbor after directed conversion of its rational argument.
    from decimal import Context,ROUND_FLOOR,ROUND_CEILING
    low=Context(prec=77,rounding=ROUND_FLOOR)
    high=Context(prec=77,rounding=ROUND_CEILING)
    l,h=iv
    a=low.divide(l.numerator,l.denominator);b=high.divide(h.numerator,h.denominator)
    return Fraction(low.next_minus(getattr(low,operation)(a))),Fraction(high.next_plus(getattr(high,operation)(b)))


def op32_i_exp(W,f,d):
    # A dimension schedule fixed in advance. E_6 is the cube of the first
    # matrix exponential E_2, so both traces require a single exponential.
    U=r30._BU30
    def logarithm(x):
        x=Fraction(x)
        return (Fraction(0),Fraction(0)) if x==1 else op32_decimal((x,x),'ln')
    ln=logarithm(d+1)
    k=1;anchor=1
    while anchor*(k+1)<=d+1:
        k+=1;anchor*=k
    mantissa=Fraction(d+1,anchor)
    from_chart=r27.v27_add(logarithm(anchor),logarithm(mantissa))
    ten=(math.factorial(2)//math.factorial(1))*(math.factorial(5)//math.factorial(4))
    assert ten==10 and op32_meet(ln,from_chart)
    ln10=logarithm(ten);base10=r27.v27_div(from_chart,ln10)
    assert op32_meet(ln,r27.v27_mul(base10,ln10))
    beta=r27.v27_scale(2,ln)
    a,r=r30.b30_scalar_times(r30.b30_midrad(r30.b30_box(r27.v27_scale(-f,beta))),W)
    norm=Fraction(int(np.max(np.sum(abs(a)+r,axis=1))),U)
    scale=1;s=0
    while norm*8>scale:scale+=scale;s+=1
    sm,radius=r30.b30_scale_div((a,r),(scale*U,0))
    I=np.eye(d,dtype=object)*U;zero=np.zeros((d,d),dtype=object)
    step=(I,zero);total=(I.copy(),zero.copy())
    n=16
    for j in range(1,n+1):
        prod=r30.b30_matmul(step,(sm,radius))
        step=r30.b30_scale_div(prod,(j*U,0))
        total=total[0]+step[0],total[1]+step[1]
    rate=norm/scale
    tail=math.prod([rate]*(n+1))/math.factorial(n+1)/(1-rate/(n+2))
    total=total[0],total[1]+math.ceil(tail*U)
    for _ in range(s):total=r30.b30_matmul(total,total)
    cube=r30.b30_matmul(r30.b30_matmul(total,total),total)
    def trace(mat):
        return op32_frac(np.trace(mat[0]),np.trace(mat[1]))
    return [trace(total),trace(cube)],dict(squarings=s,taylor_degree=n,scaled_inf_norm_upper=r26.crit_format26(rate,rate)[1],
                                          local_remainder_upper=r26.crit_format26(tail,tail)[1],FLog_rung=k,
                                          factorial_anchor=anchor,mantissa=str(mantissa),base10_log=r26.crit_format26(*base10)),beta


def op32_matrix(coeff,adaptive=True):
    c=[r30.b30_box(x) for x in coeff];d=len(c)//2;U=r30._BU30
    M,E=r30.b30_jacobi_basis(c)
    def flip(x):return x.reshape(d,d,d).transpose(0,2,1).reshape(d,d*d).T
    gm,ge=r30.b30_matmul((M,E),(flip(M),flip(E)))
    W=r30.b30_commutant(c)
    km,ke=r30.b30_matmul((gm,ge),W)
    # Reproduce Run30's exact dyadic subdiagonal scales. The assigned
    # positive scale has no positivity requirement on the signed alpha.
    scale=1
    while scale*U<max(max(-a,b) for a,b in c[1:]):scale+=scale
    v=[(a//scale,-((-b)//scale)) for a,b in c[1:]]
    prod=Fraction(1);scales=[prod];alphas=[];monic=[tuple(map(Fraction,coeff[0]))]
    for j in range(d-1):
        a,b=v[2*j];s,t=v[2*j+1]
        ab=[a*s,a*t,b*s,b*t];l=min(ab)//U;h=-((-max(ab))//U)
        unit=max(1,math.isqrt(abs((l+h)//2)*U))
        prod*=Fraction(scale*unit,U);scales.append(prod)
        alpha=r27.v27_mul(tuple(map(Fraction,coeff[2*j+1])),tuple(map(Fraction,coeff[2*j+2])))
        alphas.append(alpha);monic.append(r27.v27_mul(monic[-1],alpha))
    trace=(Fraction(0),Fraction(0));zeros=0;diag=[]
    for i in range(d):
        for j in range(d):
            box=op32_frac(km[i,j],ke[i,j])
            # Original-monic V_m=A V_s, G_m=A G_s A, W_m=A^{-1} W_s A.
            # Hence G_m W_m=A G_s W_s A and its diagonal is the requested D_i.
            if i==j:
                native=r27.v27_scale(scales[i]*scales[i],box)
                assert op32_meet(native,monic[i])
                diag.append(r26.crit_format26(*native))
            else:
                assert box[0]<=0<=box[1];zeros+=1
            assert op32_meet(box,op32_frac(km[j,i],ke[j,i]))
        gi=r27.v27_scale(scales[i]*scales[i],op32_frac(gm[i,i],ge[i,i]))
        assert gi[0]>0 and monic[i][0]*monic[i][1]>0
        trace=r27.v27_add(trace,r27.v27_div(gi,monic[i]))
    result=dict(d=d,monic_D=[r26.crit_format26(*x) for x in monic],replayed_monic_GW_diagonal=diag,
                eliminated_off_diagonal=zeros,source_coordinate_scale=scale,
                monic_conversion=[str(x) for x in scales],root_free_inverse=r26.crit_format26(*trace),
                all_D_positive=all(a>0 for a,b in monic),
                coefficient_sign_test=c[0][0]>0 and all(a>0 for a,b in alphas))
    assert result['all_D_positive']==result['coefficient_sign_test']
    if adaptive:
        f=Fraction(2*d+1,2);exps,control,beta=op32_i_exp(W,f,d)
        # A diagonal change of polynomial coordinates cancels from the
        # D-normalized Gram. Its maximum absolute row sum bounds its norm.
        square=[]
        for iv,t in zip(monic,scales):
            ds=r30.b30_box(r27.v27_scale(1/(t*t),iv))
            square.append(r30.b30_radical(ds,2))
        row_sums=[]
        for i in range(d):
            l=h=0
            for j in range(d):
                m,e=int(gm[i,j]),int(ge[i,j])
                l+=max(0,abs(m)-e)*U*U//(square[i][1]*square[j][1])
                h+=-((-(abs(m)+e)*U*U)//(square[i][0]*square[j][0]))
            row_sums.append((l,h))
        radius=r27.v27_scale(1/f,r30.b30_fracbox(tuple(max(x[j] for x in row_sums) for j in (0,1))))
        quartic,sextic=r30.b30_fixed_traces(d,W)
        result.update(exp_traces=[r26.crit_format26(*x) for x in exps],exponential_accounting=control,
                      quartic=r30.b30_show(quartic),sextic=r30.b30_show(sextic),
                      normalized_inverse_row_norm=r26.crit_format26(*radius),
                      normalized_inverse=r26.crit_format26(*r27.v27_scale(1/(d*f),trace)))
        return result,trace,exps,beta
    return result,trace


def op32_jensen(mu,d,center,order):
    l,h=mu
    lo=max(Fraction(0),l-center,center-h)/(1-center)
    hi=max(h-center,center-l)/(1-center)
    return d*math.prod([lo]*order),d*math.prod([hi]*order)


def a1_32(archives):
    spectra=archives['Run29']['A_spectral']['families'];old=archives['Run30']['B1']['families']
    out={};cache={};summary={};total=0
    for family,group in spectra.items():
        end=30 if family=='xi' else 16
        cache[family]=[op32_matrix(row['c']) for row in group['degrees'][:end]]
    for family,computed in cache.items():
        rows=[];fprev={};upturns={key:[] for key in ('quartic','sextic')}
        for (row,inv,exps,beta),saved,ref in zip(computed,old[family],spectra[family]['degrees'],strict=False):
            d=row['d'];f=Fraction(2*d+1,2);gaps=[tuple(map(Fraction,v)) for v in ref['gap']]
            root_inverse=r27.v27_add(*(r27.v27_div((f,f),g) for g in gaps))
            assert op32_meet(root_inverse,inv)
            mass=tuple(map(Fraction,ref['c'][0]))
            mu=r27.v27_add((1,1),r27.v27_scale(-f/d,mass))
            assert op32_meet(mu,tuple(map(Fraction,ref['mean'])))
            row['mean_rho']=r26.crit_format26(*mu)
            maximum=max(1/g[1] for g in gaps),max(1/g[0] for g in gaps)
            mean_inv=r27.v27_scale(1/(d*f),inv)
            row['max_inverse_gap']=r26.crit_format26(*maximum)
            assert maximum[0]<=Fraction(row['normalized_inverse_row_norm'][1])
            row['inverse_max_over_mean']=r26.crit_format26(*r27.v27_div(maximum,mean_inv))
            row['root_sum_inverse']=r26.crit_format26(*root_inverse)
            row['fixed_diagnostics']={}
            for key,ctr,k,arch in (('quartic',Fraction(1,2),4,saved['fixed_quartic']),
                                   ('sextic',Fraction(1,3),6,saved['signed_sextic']['trace'])):
                fixed=tuple(map(Fraction,row[key]))
                assert op32_meet(fixed,tuple(map(Fraction,arch)))
                lower=op32_jensen(mu,d,ctr,k);assert lower[0]<=fixed[1]
                if d>1:assert lower[1]<fixed[0]
                benchmark=d*math.prod([ctr/(1-ctr)]*k)
                row['fixed_diagnostics'][key]=dict(actual_mean_Jensen=r26.crit_format26(*lower),asymptotic_reference=str(benchmark),
                    over_asymptotic_reference=r26.crit_format26(*r27.v27_scale(1/benchmark,fixed)))
                if key in fprev and fixed[0]>fprev[key][1]:upturns[key].append(d)
                fprev[key]=fixed
            # Independent roots enter only after all coefficient calculations.
            root_exp=[]
            for idx,m in enumerate((1,3)):
                terms=[op32_decimal(r27.v27_scale(-m,r27.v27_mul(beta,v)),'exp') for v in gaps]
                direct=r27.v27_add(*terms);assert op32_meet(direct,exps[idx])
                assert exps[idx][1]<1 or exps[idx][0]>=1
                root_exp.append(r26.crit_format26(*direct))
            row['root_exp_replay']=root_exp
            rows.append(row);total+=1
        out[family]=rows
        def peak(key):return max(Fraction(row[key][1]) for row in rows)
        def fmt_upper(val):return r26.crit_format26(val,val)[1]
        summary[family]=dict(increases=upturns,
                             fixed_at_least_one={k:[r['d'] for r in rows if Fraction(r[k][0])>=1] for k in fprev},
                             fixed_minima={k:min(rows,key=lambda r:Fraction(r[k][1]))['d'] for k in fprev},
                             exp_certified=[[r['d'] for r in rows if Fraction(r['exp_traces'][j][1])<1] for j in (0,1)],
                             max_normalized_inverse_upper=fmt_upper(peak('normalized_inverse')),
                             max_max_inverse_upper=fmt_upper(peak('max_inverse_gap')))
    # Real simple poles at 1,3, with residues 2,-1. An inverse exists even
    # though its signed trace is negative and its weighted Gram is indefinite.
    control,iv=op32_matrix([(1,1),(-1,-1),(8,8),(-3,-3)],False)
    assert iv[0]<=Fraction(-1,2)<=iv[1] and not control['all_D_positive']
    support,iv=op32_matrix([(1,1),(-1,-1)],False)
    assert support['all_D_positive'] and iv[0]<=1<=iv[1]
    return dict(families=out,summary=summary,degrees=total,
                signed_control=control,negative_support_positive_mass_control=support,
                checks={'all_62_monic_operator_identities':total==62,'all_inverse_root_replays':True,
                        'all_124_direct_exponential_replays':True,'all_fixed_traces_match_run30':True,
                        'signed_and_negative_support_controls':True},
                gates={'all_monic_D_positive_on_baselines':all(r['all_D_positive'] for rs in out.values() for r in rs),
                       'beta_two_log_all_62':all(len(s['exp_certified'][0])==len(out[k]) for k,s in summary.items()),
                       'beta_six_log_all_62':all(len(s['exp_certified'][1])==len(out[k]) for k,s in summary.items()),
                       'constant_sixth_reference_is_finite_degree_lower_bound':all(Fraction(r['sextic'][0])>=Fraction(r['fixed_diagnostics']['sextic']['asymptotic_reference']) for r in out['xi'])})


def a1_text32(section):
    fval=lambda iv:format(float(iv[1]),'.7g')
    lines=['## A1. The residue operator and its trace witnesses','',
           'For a real simple degree-d pole set tₖ in the original u coordinate, write Vᵢₖ=πᵢ(tₖ) for the monic Jacobi polynomials and G=VVᵀ. In **column coefficient coordinates**, multiplication by the interpolant of wₖ gives W=V⁻ᵀ diag(wₖ)Vᵀ. Hence WᵀG=GW=V diag(wₖ)Vᵀ=D. Orthogonality gives D₀=c₁ and Dᵢ=c₁∏_{r=1}^i(c₂ᵣ c₂ᵣ₊₁). The exact rescaling of the Run 30 polynomial basis is recorded for each row; every transformed diagonal intersected the independently computed coefficient product, and every off-diagonal enclosed zero.',
           '',
           'The equivalence is positivity in the G inner product. For a real simple full-rank pole system, GW is positive definite exactly when all residues are positive, equivalently c₁>0 and every displayed off-diagonal product is positive. This allows a pair of negative fraction steps and therefore leaves pole support as a separate question. The one-pole control has residue 1 at −1. A two-pole control with residues 2 and −1 has an indefinite weighted Gram and inverse trace −1/2.',
           '',
           'When every residue is nonzero, W⁻¹=D⁻¹G and tr(W⁻¹)=ΣᵢGᵢᵢ/Dᵢ=Σₖ1/wₖ. All traces were computed in coefficient coordinates and independently replayed using root gaps. The stronger uniform estimate fD ≽ ηG, f=d+1/2, would bound every inverse gap by 1/η when η>0. For positive D, f⁻¹D⁻¹ᐟ²GD⁻¹ᐟ² is symmetric and has eigenvalues 1/(f wₖ). Its maximum absolute row sum gives the coefficient-only upper bound in the last column. A bounded normalized inverse mean alone cannot do this: one gap 1/d and d−1 gaps equal to 1 give mean inverse <2 while the maximum inverse equals d. Signed inverses can additionally cancel.',
           '',
           'For a fixed center c and even order q the exact Jensen lower bound is d |(μ_d−c)/(1−c)|^q. If μ_d→0 along a simple real spectral ladder, the lower bound is asymptotic to d(c/(1−c))^q. It forces eventual failure of the unnormalized fixed-center witness. No assumption about the distribution of individual velocities is needed. The number 64 is the point where the sixth-order asymptotic reference d/64 reaches one; the actual mean determines the finite bound. A spectrum identically equal to c through any prescribed degree and zero thereafter illustrates why the limiting mean alone gives no date of failure.',
           '',
           'The adaptive traces use Eβ=tr(exp(−β f W)) at β=2 log(d+1) and 6 log(d+1). A velocity ≥1 contributes at least 1 to the positive scalar exponential trace. A strict upper bound below 1 thus certifies the upper wall. Matrix scaling reduces the infinity norm to ≤1/8 before a degree-16 Taylor expansion; the exponential-series norm tail is charged before squaring. The second matrix exponential is the cube of the first. The table uses outward upper endpoints. The schedules are fixed before observing the rows. An all-degree application still needs an independent upper bound on the operator trace; choosing β after learning the minimum positive gap would repackage that information.',
           '', '| Family | d | tr Z⁴ | Jensen, order 4 | tr Z⁶ | Jensen, order 6 | d/64 | E₂log | E₆log | Mean inverse gap | Max inverse gap | Row-sum upper |',
           '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for name,rows in section['families'].items():
        for r in rows:
            fixed=r['fixed_diagnostics'];cells=[fval(r['quartic']),fval(fixed['quartic']['actual_mean_Jensen']),
                   fval(r['sextic']),fval(fixed['sextic']['actual_mean_Jensen']),fixed['sextic']['asymptotic_reference'],
                   fval(r['exp_traces'][0]),fval(r['exp_traces'][1]),fval(r['normalized_inverse']),fval(r['max_inverse_gap']),
                   fval(r['normalized_inverse_row_norm'])]
            lines.append('| '+' | '.join([name,str(r['d'])]+cells)+' |')
    lines+=['','| Family | Fourth / sixth minimum degrees | Degrees with a strict increase from previous degree (4th / 6th) | E₂log / E₆log passes |',
            '|---|---|---|---|']
    for name,v in section['summary'].items():
        iz=v['increases'];mn=v['fixed_minima'];ex=v['exp_certified']
        rises=' / '.join(', '.join(map(str,iz[k])) or 'none' for k in ('quartic','sextic'))
        lines.append(f"| {name} | {mn['quartic']} / {mn['sextic']} | {rises} | {len(ex[0])} / {len(ex[1])} |")
    return lines

# CURVATURE32

def _cv32_synthetic(kind,top=14):
    """Native real trapezoid on the positive half-line, half weight at zero."""
    from decimal import Context, ROUND_FLOOR, ROUND_CEILING
    with localcontext() as ctx:
        ctx.prec=158
        l=Context(prec=150,rounding=ROUND_FLOOR);h=Context(prec=150,rounding=ROUND_CEILING)
        lo=[Decimal(0)]*(top+1);hi=lo[:];coarse_lo=lo[:];coarse_hi=lo[:]
        for i in range(1025):
            u=Decimal(i)/128;s=u*u
            if kind=='quartic':a=b=s*s
            else:
                e=ctx.exp(u);f=ctx.exp(-u)
                a=l.divide(l.add(ctx.next_minus(e),ctx.next_minus(f)),2)
                b=h.divide(h.add(ctx.next_plus(e),ctx.next_plus(f)),2)
            x=l.next_minus(l.exp(-b));v=h.next_plus(h.exp(-a))
            if i==0:x=l.divide(x,2);v=h.divide(v,2)
            for j in range(top+1):
                lo[j]=l.add(lo[j],x);hi[j]=h.add(hi[j],v)
                if i%2==0:coarse_lo[j]=l.add(coarse_lo[j],x);coarse_hi[j]=h.add(coarse_hi[j],v)
                x=l.multiply(x,s);v=h.multiply(v,s)
        debit=Decimal('1e-135');raw=[(Fraction(l.subtract(l.divide(x,128),debit)),
                                     Fraction(h.add(h.divide(v,128),debit))) for x,v in zip(lo,hi,strict=True)]
        coarse_debit=Decimal('1e-54')
        coarse=[(Fraction(l.subtract(l.divide(x,64),coarse_debit)),Fraction(h.add(h.divide(v,64),coarse_debit)))
                for x,v in zip(coarse_lo,coarse_hi,strict=True)]
    assert all(x>0 for x,y in raw)
    assert all(r27.v27_overlaps(x,y) for x,y in zip(raw,coarse,strict=True))
    if kind=='quartic':
        assert all(r27.v27_overlaps(raw[j+2],r27.v27_scale(Fraction(2*j+1,4),raw[j])) for j in range(top-1))
    return [r27.v27_scale(Fraction(math.factorial(j),math.factorial(2*j)),v) for j,v in enumerate(raw)],raw


def _cv32_iv(v):
    return tuple(map(Fraction,v))


def _cv32_text(v):
    return r26._i26_out(v,27)


def _cv32_delta(a,b):
    return a[0]-b[1],a[1]-b[0]


def _cv32_sig(a):
    if a[0]>0:return 1
    if a[1]<0:return -1
    if a[0]==a[1]==0:return 0
    raise ArithmeticError('shape sign unresolved')


def _cv32_shapes(g,top):
    one=(Fraction(1),Fraction(1));mul=r27.v27_mul;div=r27.v27_div
    # Positive mass and a change of physical width match the Gaussian first two coefficients.
    f=div(g[1],g[0]);geo=g[0];matched=[]
    for j in range(top+2):
        matched.append(one if j<2 else div(g[j],geo))
        geo=_cv32_iv(r26._i26_out(mul(geo,f),100))
    L=[None]
    for j in range(1,top+1):
        L.append(_cv32_delta(mul(matched[j],matched[j]),mul(matched[j-1],matched[j+1])))
    out=[];hvals=[None]
    for j in range(1,top+1):
        rho=div(mul(g[j-1],g[j+1]),mul(g[j],g[j]))
        h=_cv32_delta(one,rho);hvals.append(h)
        cv=_cv32_delta(r27.v27_scale(Fraction(2*j+1,2*j-1),rho),one)
        # Independent route from unnormalized square moments, including both factorial scales.
        raw=[r27.v27_scale(Fraction(math.factorial(2*k),math.factorial(k)),g[k]) for k in (j-1,j,j+1)]
        vr=_cv32_delta(div(mul(raw[0],raw[2]),mul(raw[1],raw[1])),one)
        assert r27.v27_overlaps(cv,vr) and _cv32_sig(vr)>0
        direct=div(L[j],mul(matched[j],matched[j]))
        assert r27.v27_overlaps(direct,h)
        out.append(dict(j=j,h=_cv32_text(h),tilted_relative_variance=_cv32_text(vr),
                        matched_multiplier=_cv32_text(matched[j]),matched_first_turan=_cv32_text(direct)))
    for j in range(2,top):
        second=_cv32_delta(mul(hvals[j],hvals[j]),mul(mul(_cv32_delta(one,hvals[j]),_cv32_delta(one,hvals[j])),
                                                      mul(hvals[j-1],hvals[j+1])))
        L2=_cv32_delta(mul(L[j],L[j]),mul(L[j-1],L[j+1]))
        m2=mul(matched[j],matched[j]);second_ref=div(L2,mul(m2,m2))
        assert r27.v27_overlaps(second,second_ref)
        out[j-1].update(second_turan_over_m4=_cv32_text(second_ref),
                        second_turan_over_L2=_cv32_text(div(L2,mul(L[j],L[j]))))
    return out,hvals


def _cv32_pivots(g,d):
    """Positive Hankel pivots via directed Schur complements in normalized coordinates."""
    R,p,q=r28._stpoly(g,d)
    s=r28._stlaurent(p,q,d)
    out=[]
    for e in (0,1):
        mat=[[s[i+j+e] for j in range(i+1)] for i in range(d)]
        units=R if e else 1
        piv=[]
        for k in range(d):
            pivot=mat[k][k];assert pivot[0]>0
            piv.append(tuple(Fraction(z*units,r28._STU) for z in pivot))
            for i in range(k+1,d):
                f=r28._stdiv(mat[i][k],pivot)
                for j in range(k+1,i+1):
                    mat[i][j]=r28._stsub(mat[i][j],r28._stmul(f,mat[j][k]))
            units*=R*R
        out.append(piv)
    return out


def _cv32_family(g,coef,depth):
    top=min(len(g)-2,len(coef))
    shape,h=_cv32_shapes(g,top)
    one=(Fraction(1),Fraction(1));mul=r27.v27_mul;div=r27.v27_div
    K=[None];prev=None;rows=[];nf=[0,0];plus=minus=0;first=None;allstep=[]
    for d,data in enumerate(coef,1):
        c=[_cv32_iv(iv) for iv in data]
        assert len(c)==2*d and all(v[0]>0 for v in c)
        if d<=top:
            A=div(g[d-1],g[d])
            Kd=(2,2) if d==1 else _cv32_delta((d+1,d+1),r27.v27_scale(d-1,div(mul(_cv32_delta(one,h[d]),h[d-1]),h[d])))
            K.append(Kd)
            assert r27.v27_overlaps(c[0],r27.v27_scale(d,h[d]))
            assert r27.v27_overlaps(c[1],r27.v27_scale(Fraction(1,2),mul(A,Kd)))
            if d>=2:
                direct=_cv32_delta(c[1],allstep[-1][1])
                test=_cv32_delta(Kd,mul(_cv32_delta(one,h[d-1]),K[-2]))
                assert _cv32_sig(test)==_cv32_sig(direct)
                shape[d-2]['c2_shift_sign_test']=_cv32_text(test)
                if d==2:
                    initial=_cv32_delta(mul(h[2],r27.v27_add(one,r27.v27_scale(3,h[1]))),h[1])
                    assert _cv32_sig(initial)==_cv32_sig(direct)
                    shape[0]['initial_h2_times_1_plus_3h1_minus_h1']=_cv32_text(initial)
        if d>1:
            signs=[]
            for j,(cur,last) in enumerate(zip(c[:2*(d-1)],allstep[-1],strict=True),1):
                sig=_cv32_sig(_cv32_delta(cur,last));plus+=sig>0;minus+=sig<0;signs.append(sig)
                if sig<0 and first is None:first=[d-1,j]
            allstep_sign=signs
        allstep.append(c)
        if d>depth:continue
        pi=_cv32_pivots(g,d)
        # H0 and H1 each have index 0..d−1, weighted by physical pole coordinates.
        reconstructed=[pi[0][0]]
        for i in range(d):
            reconstructed.append(div(pi[1][i],pi[0][i]))
            if i+1<d:reconstructed.append(div(pi[0][i+1],pi[1][i]))
        assert all(r27.v27_overlaps(x,y) for x,y in zip(reconstructed,c,strict=True))
        record=dict(d=d,unshifted_pivots=[_cv32_text(x) for x in pi[0]],shifted_pivots=[_cv32_text(x) for x in pi[1]])
        if prev is not None:
            chain=[one]
            for i in range(d-1):
                for e in (0,1):chain.append(div(pi[e][i],prev[e][i]))
            predicted=[_cv32_sig(_cv32_delta(y,x)) for x,y in zip(chain,chain[1:])]
            assert predicted==allstep_sign
            record.update(pivot_growth_chain=[_cv32_text(x) for x in chain],growth_comparison_signs=predicted)
            nf[0]+=sum(v<0 for v in predicted);nf[1]+=sum(v>0 for v in predicted)
        rows.append(record);prev=pi
    base=g[0];s=div(g[1],base)
    return dict(through=len(coef),independent_pivot_depth=depth,shape_j_through=top,
                gaussian_ratio=_cv32_text(s),shape=shape,independent_pivot_rows=rows,independent_counts=nf,
                all_column_counts=dict(increasing=plus,decreasing=minus),first_decrease=first,
                h_positive=sum(Fraction(x['h'][0])>0 for x in shape),
                second_turan_positive=sum(Fraction(x['second_turan_over_m4'][0])>0 for x in shape if 'second_turan_over_m4' in x))


def _cv32_rational_example():
    # The irrelevant geometric factor 4^(-j) can be removed by scaling u.
    g=[]
    for j in range(6):
        s=j+Fraction(1,2)
        g.append(1+s/4+s*(s+1)/64)
    def h(j):return 1-g[j-1]*g[j+1]/(g[j]*g[j])
    def c2(d):
        A=g[d-1]/g[d]
        return A if d==1 else A*(d+1-(d-1)*(1-h(d))*h(d-1)/h(d))/2
    c11=h(1);c12=c2(1);c21=2*h(2);c22=c2(2)
    # Direct denominator reconstruction in degree 2: beta0=c2,
    # beta1=c3+c4, det=c2*c4. This yields both remaining steps exactly.
    c24=(g[0]/g[2])/c22;c23=2*g[1]/g[2]-c22-c24
    rows=[[c11,c12],[c21,c22,c23,c24]]
    assert all(v>0 for cs in rows for v in cs) and c22<c12 and h(2)*(1+3*h(1))<h(1)
    for d,row in enumerate(rows,1):
        direct=r29._crfrac29([(v,v) for v in g],d)
        assert all(iv[0]<=x*r28._STU<=iv[1] for iv,x in zip(direct,row,strict=True))
    second=h(2)*h(2)-(1-h(2))*(1-h(2))*h(1)*h(3)
    return dict(kernel='exp(−u²)(1+u²/8)²',log_curvature_upper='-3/2',rescaled_g=list(map(str,g)),
                h=list(map(str,[h(i) for i in (1,2,3)])),second_turan_j2=str(second),
                coefficients=[list(map(str,r)) for r in rows],c2_shift=str(c22-c12),
                initial_criterion=str(h(2)*(1+3*h(1))-h(1)))


def a2_32(archives):
    out={};data=archives['Run26']['A1']['gamma'];prior=archives['Run29']['A_spectral']['families']
    for name,bank in data.items():
        cf=[r['c'] for r in prior[name]['degrees']]
        g=list(map(_cv32_iv,bank))
        if name=='xi':
            fresh=r27.v27_heat(r26.crit_heat_raw26(),0,52)
            assert all(r27.v27_overlaps(x,y) for x,y in zip(g,fresh))
            g+=fresh[len(g):]
        out[name]=_cv32_family(g,cf,8)
        neg=archives['Run30']['B2']['families'][name]['negative_positive_counts']
        assert neg['mass_shift_positive'][0]==0
        assert sum(neg[k][0] for k in ('mass_shift_positive','odd_higher_shift_negative','even_shift_positive'))==out[name]['all_column_counts']['decreasing']
    quadrature={}
    # Real Taylor absolute-majorant and Euler--Maclaurin remainder at the two mesh spacings.
    derivative_mass=math.prod([10]*31)
    assert 18*3000*math.prod([Fraction(17,2)]*28)<derivative_mass
    grid_bounds={}
    for invstep,order,precision in ((128,400,135),(64,200,54)):
        err=4*derivative_mass*math.factorial(order)*math.prod([Fraction(50,157*invstep)]*order)
        assert err+Fraction(1,math.prod([10]*500))<Fraction(1,math.prod([10]*precision))
        grid_bounds[str(invstep)]=dict(order=order,upper=str(err))
    for name in ('quartic','double_exponential'):
        g,raw=_cv32_synthetic(name)
        cs=[[r28._stshow(v) for v in r29._crfrac29(g,d)] for d in range(1,11)]
        out[name]=_cv32_family(g,cs,8)
        quadrature[name]=dict(N=1024,h='1/128',max_even_power=28,raw_all=[r26._i26_out(v,138) for v in raw],
                              absolute_debit='1e-135',coarse_h='1/64',coarse_debit='1e-54',coarse_fine_overlaps=len(raw),
                              real_Taylor_radius='1/2',real_derivative_mass_upper='1e31',one_side_mesh_tail_upper='1e-500',
                              real_Euler_Maclaurin_bounds=grid_bounds,
                              quartic_integration_by_parts_checks=len(raw)-2 if name=='quartic' else None)
    counter=_cv32_rational_example()
    return dict(families=out,synthetic_quadrature=quadrature,strongly_logconcave_counterexample=counter,
                checks=dict(all_five_independent_hankel_ladders_match=True,all_five_first_even_criteria_match=True,
                            raw_variance_and_matched_second_turan_replay=True,prior_shift_ledgers_match=True,
                            exact_non_degenerate_counterexample=True),
                gates=dict(strict_logconcavity_alone_forces_monotonicity=False,
                           both_synthetic_columns_monotone_through_10=all(out[n]['first_decrease'] is None for n in quadrature),
                           all_three_arithmetic_families_have_monotone_columns=all(out[n]['first_decrease'] is None for n in data)))


def a2_text32(a):
    lines=['## A2. Moment curvature and the two Hankel growth sequences','',
       'Let Mⱼ=∫u²ʲK(u)du and γⱼ=j!Mⱼ/(2j)!, up to a common constant. Under the probability density proportional to u²⁽ʲ⁻¹⁾K(u), write Vⱼ₋₁=Var(u²)/E(u²)². Then (2j+1)hⱼ=2−(2j−1)Vⱼ₋₁. Dividing γⱼ by the matched Gaussian γ₀(γ₁/γ₀)ʲ gives mⱼ. For Lⱼ=mⱼ²−mⱼ₋₁mⱼ₊₁ the normalized second Turán expression (Lⱼ²−Lⱼ₋₁Lⱼ₊₁)/mⱼ⁴ equals hⱼ²−(1−hⱼ)²hⱼ₋₁hⱼ₊₁. Thus all three proposed curvature measurements are functions of the same h sequence. Matching the Gaussian changes each higher S-step by one positive scale and preserves its degree-shift sign.','',
       'The first even column has an explicit shape test. Set A_d=γ_(d−1)/γ_d, K₁=2 and K_d=d+1−(d−1)(1−h_d)h_(d−1)/h_d. The first two Laurent coefficients of N_d/Q_d give c₁(d)=d h_d and c₂(d)=A_d K_d/2. For positive input moments and positive h at the relevant indices, c₂(d+1)≥c₂(d) is equivalent to K_(d+1)≥(1−h_d)K_d. At d=1 this reduces to h₂(1+3h₁)≥h₁.','',
       'For all columns, form S_m(d) by Laurent division of the coefficient polynomials N_d/Q_d. Let Hᵉ_n(d)=det[S_(i+j+e)(d)] for 0≤i,j<n, Hᵉ₀=1, and bᵉ_i=Hᵉ_(i+1)/Hᵉ_i. On two consecutive positive nondegenerate Stieltjes rows, put rᵉ_i=bᵉ_i(d+1)/bᵉ_i(d). Then every existing column is nondecreasing exactly when 1≤r⁰₀≤r¹₀≤r⁰₁≤r¹₁≤⋯≤r⁰_(d−1)≤r¹_(d−1). This follows because c₁=b⁰₀, c_(2i+2)=b¹_i/b⁰_i and c_(2i+3)=b⁰_(i+1)/b¹_i. Checking this hierarchy for every d is a necessary-and-sufficient condition on the full moment sequence under the stated positivity hypothesis. To use it for a positivity induction, cross-multiply on known positive pivots and also establish the signs of the two new boundary pivots in every next row. The finite rows supply no all-degree proof of those inequalities.','',
       '| Kernel | Through d | Increasing / decreasing column shifts | First decrease (d,j) | h₁ | h₂ | Initial c₂ criterion | Relative variance under K | Normalized second Turán j=2 |',
       '|---|---:|---:|---|---:|---:|---:|---:|---:|']
    for name,v in a['families'].items():
        t=v['shape'];cnt=v['all_column_counts']
        cols=[name,v['through'],f"{cnt['increasing']} / {cnt['decreasing']}",v['first_decrease'] or '—',
              format(float(t[0]['h'][0]),'.9g'),format(float(t[1]['h'][0]),'.9g'),
              format(float(t[0]['initial_h2_times_1_plus_3h1_minus_h1'][0]),'.9g'),
              format(float(t[0]['tilted_relative_variance'][0]),'.9g'),format(float(t[1]['second_turan_over_m4'][0]),'.9g')]
        lines.append('| '+' | '.join(map(str,cols))+' |')
    x=a['strongly_logconcave_counterexample']
    lines+=['',f"An exact counterexample is K(u)=exp(−u²)(1+u²/8)². Its log has second derivative at most −3/2 everywhere. After removing a common amplitude and the Gaussian geometric factor, γⱼ=1+(j+½)/4+(j+½)(j+3/2)/64 by ordinary Gaussian integration. All four degree-two steps and both degree-one steps are strictly positive, but c₂(2)−c₂(1)={x['c2_shift']} in this chosen scale. Its initial shape test is {x['initial_criterion']}. Strong log-concavity therefore fails to force even non-strict monotonicity. The pure Gaussian gives a separate rank-degenerate limit with hⱼ=0.",'',
       f"The counterexample also has strictly positive second Turán curvature at j=2, namely {x['second_turan_j2']}. Its first h values and its exact Stieltjes coefficients appear in the receipt.",'',
       'Both synthetic quadratures use real samples with half weight at zero and include the endpoint 8. Their error certificate is also real. For f(x)=x²ʲK(x), 0≤j≤14, majorize the absolute coefficients in the ordinary Taylor expansion in t of f(x+t). At |t|=r=1/2 and x≥0 the sum of their magnitudes times rⁿ is at most (x+r)²ʲ exp((x+r)⁴−2x⁴) for the quartic kernel. For the double exponential it is at most (x+r)²ʲ exp(−(2−exp(r))cosh x), by the real addition formulas for cosh and sinh. The largest quartic exponent is below 8: its stationary point is x=r/(∛2−1)<2 and the exponent there is x³. On x≥8 both majorants have logarithmic slope below −1. Symmetry and integration bound their total mass by 18·3000·(17/2)²⁸<10³¹. Thus the L¹ norm of f to derivative order m is at most 10³¹·2ᵐm!.','',
       'The real Euler–Maclaurin remainder on the entire line has magnitude at most 2ζ(m)(h/(2π))ᵐ times this derivative norm. This follows from the periodic Bernoulli cosine series at even order m; the derivatives vanish at the endpoints at infinity. With π>157/50 and ζ(m)<2, exact integer products at (h,m)=(1/128,400) and (1/64,200) give bounds below 5.66·10⁻¹⁴² and 7.54·10⁻⁵⁵. The omitted real mesh beyond 8 contributes below 10⁻⁵⁰⁰ on the positive half-line because 8²⁸exp(−1400)<10⁻⁵⁰⁰, the real log slope is at most −1, and h/(exp(h)−1)≤1. These bounds fit the two absolute debits 10⁻¹³⁵ and 10⁻⁵⁴. Directed real arithmetic encloses the mesh sums. All fifteen fine/coarse moment intervals overlap for each kernel. Quartic integration by parts independently checks 4M_(j+2)=(2j+1)M_j in thirteen rows.','',
       'Independent Schur complements of the two coefficient-derived Hankel matrices verify every adjacent-column test through degree eight in all five families. The receipt gives the tilted variance, both second-Turán normalizations and every index tested.']
    return lines

# SELBERG32

@lru_cache(maxsize=64)
def _sel32(alphabet,level):
    # Map subsets to squarefree product, totient, sign. The zero mask is one.
    support={0:(1,1,1)}
    for j,p in enumerate(alphabet):
        support.update({s|(1<<j):(d*p,f*(p-1),-mu) for s,(d,f,mu) in support.items() if d*p<=level})
    B=math.prod(p-1 for p in alphabet); A=sum(B//f for _,f,_ in support.values())
    lam=Counter()
    for r,(_,fr,_) in support.items():
        s=r
        while True:
            d,_,mu=support[s];lam[s]+=mu*d*(B//fr)
            if not s:break
            s=(s-1)&r
    assert lam[0]==A and max(map(abs,lam.values()))<=A
    union=Counter()
    for r,v in lam.items():
        for s,w in lam.items():union[r|s]+=v*w
    def modulus(mask):
        return math.prod(p for i,p in enumerate(alphabet) if mask&(1<<i))
    by_h={modulus(k):v for k,v in union.items() if v}
    assert sum((Fraction(v,h) for h,v in by_h.items()),Fraction())==A*B
    return A,B,{support[s][0]:v for s,v in lam.items()},by_h


def _ec32(primes):
    e=[Fraction(1),Fraction(),Fraction(),Fraction()]
    for p in primes:
        for j in (3,2,1):e[j]+=e[j-1]/int(p)
    return e


def c_pre32():
    ns=(4000,10000,14400,32768,48925,50000,65536,100000,161615,250000,500000,1000000)
    levels=(1,13,19,31,53)
    heads,sources=r24.source_counts24(tuple((n,n) for n in ns))
    ps=np.asarray(sources,dtype=np.int64);rows={};charts={};cache={}
    for head in heads:
        n=head['N'];z=head['z'];y=r29.cutoff29(n,ps)['3/8'];T=head['T'];debit=head['D']
        L=r30.folded30(n)[0];H=n+n;U=L+H
        base=r31._b_triples31(y,z);a=base[:,0]*base[:,1]*base[:,2]
        mid=r20.split20(n,9,16);classes=np.sum(base>mid,axis=1)
        fact=1;t=1
        while fact*(t+1)<=U:t+=1;fact*=t
        wave,slot=divmod(U,fact);u,v=np.divmod(fact,a)
        carry,rem=np.divmod(wave*v+slot,a);quot=wave*u+carry
        hit=rem<H
        assert np.all(a>H) and np.all(quot>z) and np.array_equal(hit,quot>L//a)
        m=quot[hit];which=classes[hit];rough=np.ones(len(m),dtype=bool)
        for p in ps[:ps.searchsorted(y,'right')]:rough&=r29.b_pulse_z(m,p)==0
        prime=ps[ps.searchsorted(m)]==m
        assert np.all(~prime|rough)
        small,pool=r30.stage30(y,z)[3],[]
        lo=_ec32(p for p in small if p<=mid);hi=_ec32(p for p in small if p>mid)
        byj=[lo[3-j]*hi[j] for j in range(4)]
        class_rows=[];mc=[]
        for j in range(4):
            sel=which==j;mm=m[sel];cap=r31._b_strict_root31(n,14-j,16)
            assert np.all(mm<=cap)
            if j>=2:assert np.array_equal(rough[sel],prime[sel])
            addresses,multiplicity=np.unique(mm,return_counts=True)
            pool.append((addresses,multiplicity))
            class_rows.append(dict(j=j,triples=int(np.count_nonzero(classes==j)),hits=len(mm),
                cap=cap,e3=str(byj[j]),B3=int(np.count_nonzero(rough[sel])),Q=int(np.count_nonzero(prime[sel]))))
            mc.append(Counter(dict(zip(addresses.tolist(),multiplicity.tolist(),strict=True))))
        assert sum(byj)==Fraction(r30.stage30(y,z)[1][3],r30.stage30(y,z)[1][0])
        runs={}
        for level in levels:
            alphabet=tuple(int(p) for p in ps[:ps.searchsorted(min(y,level),'right')]);A,B,lam,ch=_sel32(alphabet,level)
            chart=f'{level}/'+','.join(map(str,alphabet));mod=sorted(ch);den=A*A
            if chart not in charts:
                charts[chart]=dict(level=level,primes=list(alphabet),G=str(Fraction(A,B)),den_lambda=A,
                    lambda_num=sorted(lam.items()),union_num=[[k,ch[k]] for k in mod])
            grouped=[];tot_counts=np.zeros(len(mod),dtype=np.int64)
            full_real=Fraction();allE=sum(byj);row_bound=Fraction()
            for j,(addresses,multiplicity) in enumerate(pool):
                # At h, sum_{k<=cap/h} # {L/(kh)<a<=U/(kh)}. Each physical hit contributes at its own k=m/h.
                counts=np.asarray([np.dot(multiplicity,r29.b_pulse_z(addresses,h)) for h in mod],dtype=np.int64)
                tot_counts+=counts
                phys=Fraction(sum(ch[h]*int(c) for h,c in zip(mod,counts,strict=True)),den)
                main=Fraction(H*B,A)*byj[j];diff=phys-main
                bound=sum((abs(Fraction(ch[h],den)*(int(c)-H*byj[j]/h)) for h,c in zip(mod,counts,strict=True)),Fraction())
                assert abs(diff)<=bound and class_rows[j]['B3']<=phys
                full_real+=phys;row_bound+=bound
                grouped.append(dict(counts=counts.tolist(),upper=str(phys),main=str(main),rem=str(diff),group_bound=str(bound)))
            target=Fraction(H*B,A)*allE;rr=full_real-target
            joint=sum((abs(Fraction(ch[h],den)*(int(c)-H*allE/h)) for h,c in zip(mod,tot_counts,strict=True)),Fraction())
            tri=Fraction(len(a)*sum(map(abs,lam.values()))*sum(map(abs,lam.values())),den)
            assert abs(rr)<=joint<=row_bound<=tri
            runs[str(level)]=dict(chart=chart,upper=str(full_real),main=str(target),rem=str(rr),group_bound=str(joint),
                separated_bound=str(row_bound),triangle=str(tri),classes=grouped)
        qclasses=[v['Q'] for v in class_rows]
        rows[str(n)]=dict(z=z,y=y,mid=mid,phase=[t,fact,wave,slot],T=T,D_true=debit,headroom=T-debit,
            B3=sum(v['B3'] for v in class_rows),Q=sum(qclasses),classes=class_rows,levels=runs)
        cache[n]=(a,classes,mc)
    return dict(rows=rows,charts=charts,levels=list(levels),order=['LLL','LLH','LHH','HHH']), (ps,cache)


def c_post32(forecast,cache,archives):
    ps,source=cache;matched30=matched31=replays=squares=0
    old30=archives['Run30'];old30=old30.get('results',old30)
    prior={r['N']:r for r in old30['A_pre']['shell']['rows']}
    old31=archives['Run31'];old31=old31.get('results',old31)
    prev=old31['pre']['shell']['rows']
    for nn,row in forecast['rows'].items():
        n=int(nn);a,classes,mc=source[n]
        if n in prior:
            p=prior[n];assert row['T']==p['T'] and row['D_true']==p['D'] and row['B3']==p['ladder']['B'][3] and row['Q']==p['rungs']['3/8']['excess']
            matched30+=1
        if nn in prev:
            p=prev[nn]['distributions']
            for kind in ('B3','Q'):
                assert [v[kind] for v in row['classes']]==[v['count'] for v in p[kind]['classes']]
            matched31+=1
        if n not in (4000,14400,48925,1000000):continue
        # Independent forward prime-source ranks use open-left, closed-right cofactor cuts.
        L=n*n;U=L+2*n;z=row['z'];q=ps[ps.searchsorted(z,'right'):ps.searchsorted(max(v['cap'] for v in row['classes']),'right')]
        for j in range(4):
            arr=np.sort(a[classes==j]);expected=int((arr.searchsorted(U//q,'right')-arr.searchsorted(L//q,'right')).sum())
            assert expected==row['classes'][j]['Q'];replays+=1
        for d,cell in row['levels'].items():
            chart=forecast['charts'][cell['chart']];A=chart['den_lambda']
            for j,frame in enumerate(cell['classes']):
                direct=sum(f*sum(w for h,w in chart['lambda_num'] if r29.b_pulse_z(m,h))*sum(w for h,w in chart['lambda_num'] if r29.b_pulse_z(m,h)) for m,f in mc[j].items())
                assert Fraction(direct,A*A)==Fraction(frame['upper']);squares+=1
                if n==4000:
                    arr=a[classes==j]
                    literal=[int((U//(arr*h)-L//(arr*h)).sum()) for h,_ in chart['union_num']]
                    assert literal==frame['counts']
    allcells=[(row,cell) for row in forecast['rows'].values() for cell in row['levels'].values()]
    checks=dict(sixty_level_cells=len(allcells)==60,all_class_bins=sum(len(c['classes']) for _,c in allcells)==240,
        independent_source_forward=replays==16,direct_divisor_square=squares==80,archived30=matched30>0,archived31=matched31>0)
    gates=dict(all_weighted_upper_below_measured_headroom=all(Fraction(c['upper'])<r['headroom'] for r,c in allcells),
        all_grouped_absolute_error_below_main=all(Fraction(c['group_bound'])<Fraction(c['main']) for _,c in allcells),
        all_signed_upper_remainders_below_main=all(Fraction(c['rem'])<Fraction(c['main']) for _,c in allcells),
        all_index_remainder_discharged=False)
    return dict(checks=checks,gates=gates,agreement30=matched30,agreement31=matched31,forward_class_replays=replays,
                independent_weighted_class_replays=squares)


def c_text32(forecast,post):
    lines=['## Legendre shell. A reversed Selberg sum on middle-prime triples','',
        'At every index N≥2 put L=N², H=2N, U=L+H, z=⌊√N⌋. Take y to be the first prime with y⁸≥(N+1)³ up to z, capping at z. A consists of products of three distinct primes in (y,z], each in increasing order. Write e₃=Σₐ1/a. For a physical copy L<am≤U the y-rough quotients count B₃, and the prime quotients count Q. Both counts retain multiplicity in the choice of a. The capped branch has A empty. The Run 29 and 31 spacing argument gives a>H on this carrier: in the uncapped nonempty branch the threshold already gives this for N≥256, and the smaller indices have no middle triple. Thus at most one quotient m=⌊U/a⌋ occurs for each a. Its physical test is U−ma<H. Also a≤z³ implies m>z on hits. The factorial phase [order, factor, wave, slot] in the receipt reconstructs this quotient by the #013 wave carry.',
        '',
        'For a level D let S consist of the squarefree d≤D supported on primes ≤y, including 1. Define G=Σ_{d∈S}1/φ(d) and λₛ=μ(s)s/G times Σ_{r∈S:s∣r}1/φ(r). For y-rough m, Σ_{s∣m}λₛ=λ₁=1. Squaring gives a pointwise majorant. The union modulus h is the product of the primes in the union of the two masks. Write cₕ=Σ_{[s,t]=h}λₛλₜ. The divisor identity 1/[s,t]=Σ_{k∣s,k∣t}φ(k)/(st) and Möbius inversion give Σₕ cₕ/h=1/G. In fact the inner sum Σ_{s:k∣s}λₛ/s equals μ(k)/(Gφ(k)) on S. The bound |λₛ|≤1 follows by including in G every u·v with u∣s, (s,v)=1 and sv∈S. Their contributions total (s/φ(s))Σᵥ1/φ(v).',
        '',
        'Define Aⱼ by its number j of factors above N⁷ᐟ¹⁶ and put eⱼ=Σ_{a∈Aⱼ}1/a. At h set Fⱼ(h)=Σₐ∈Aⱼ(⌊U/(ah)⌋−⌊L/(ah)⌋). This equals the sum over positive k≤capⱼ/h of the number of triples in (L/(hk),U/(hk)]. Here capⱼ is the largest integer strictly below N^((14−j)/16). Indeed two factors share a band with lower threshold t≤N⁷ᐟ¹⁶ and their product exceeds t(t+1). This absorbs the factor 1+2/N for N≥4. If j≥2 then √m<N³ᐟ⁸≤y, and a y-rough quotient is prime. Hence B₃=Q on LHH and HHH for every index.',
        '',
        'Reversing these finite sums gives Q≤B₃≤S_D = H e₃/G + R, where R=Σₕ cₕ(ΣⱼFⱼ(h)−H e₃/h). Each shell and level below shows the signed R and four signed class contributions. The exact physical quotient-grouped absolute bound is B=Σₕ |cₕ|·|ΣⱼFⱼ(h)−H e₃/h|. Thus |R|≤B≤ΣⱼBⱼ≤|A|(Σₛ|λₛ|)². The last bound follows from the floor discrepancy of each individual interval being less than one in magnitude. For independent verification the JSON carries every Fⱼ(h) in the order of the chart union moduli, all integer weight numerators, denominators, rational eⱼ and the full exact rational bounds.',
        '',
        'If D>y, including a prime between y and D in λ can make the square less than one on a y-rough quotient. For example y=2, D=3 and m=3 give full-support λ₃=−3/5 and square 4/25. The finite probe keeps the prescribed level and restricts its support. On D≤y this agrees with the full optimal chart.',
        '',
        '| N | y | A by LLL / LLH / LHH / HHH | B₃ by class | Q by class | T−D_true |',
        '|---:|---:|---|---|---|---:|']
    for n,r in forecast['rows'].items():
        fields=[' / '.join(str(x[k]) for x in r['classes']) for k in ('triples','B3','Q')]
        lines.append('| '+' | '.join([f'{int(n):,}',str(r['y']),*fields,f"{r['headroom']:,}"])+' |')
    lines+=['','| N | D | Main M | Signed R | Absolute R / M | Signed R by class, LLL / LLH / LHH / HHH | Grouped B | Naive bound | (M+R)/(T−D_true) |',
            '|---:|---:|---:|---:|---:|---|---:|---:|---:|']
    for n,r in forecast['rows'].items():
        for d,o in r['levels'].items():
            main,rr,b,tri,upper=(Fraction(o[k]) for k in ('main','rem','group_bound','triangle','upper'))
            byclass=' / '.join(f"{float(Fraction(v['rem'])):+.3f}" for v in o['classes'])
            lines.append(f"| {int(n):,} | {d} | {float(main):.3f} | {float(rr):+.3f} | {float(abs(rr)/main):.3f} | {byclass} | {float(b):.3f} | {float(tri):.5g} | {float(upper/r['headroom']):.3%} |")
    rows=forecast['rows'];cells=[(r,v) for r in rows.values() for v in r['levels'].values()]
    sufficient=sum(Fraction(v['main'])+Fraction(v['group_bound'])<r['headroom'] for r,v in cells)
    positives=sum(Fraction(v['rem'])>0 for _,v in cells)
    maxratio,rn,rd=max((Fraction(v['upper'])/r['headroom'],n,d) for n,r in rows.items() for d,v in r['levels'].items())
    lines+=['',f"The signed remainder is positive in {positives}/60 cells. Main plus grouped bound fits the measured headroom in {sufficient}/60. The largest physical weighted upper/headroom is {float(maxratio):.3%} at N={int(rn):,}, D={rd}. The separate N=48,925 control gives six LLH and four LLL aliases. Forward prime-source rank counts matched {post['forward_class_replays']} class replays. Direct divisor squares matched {post['independent_weighted_class_replays']} class/level replays. Run 30 covers {post['agreement30']} overlapping indices and Run 31 covers {post['agreement31']}.",
        '',
        '### What would prove a constant below 0.10','',
        'Choose D(N)=⌊(N+1)³ᐟ⁸⌋ on each uncapped stage. Then D≤y. For all N, G(D)≥Σ_{n≤D}1/n≥log(D+1) on the full chart. This follows by grouping integers by their radical, whose complete fiber has reciprocal mass 1/φ(r). In fact G(D)∼log D: g(n)=μ²(n)/φ(n) is the Dirichlet convolution of n↦1/n with b, where b(p)=1/[p(p−1)], b(p²)=−1/[p(p−1)] and the higher local coefficients vanish. The product for Σ|b(n)| converges and Σb(n)=1; dominated convergence in the harmonic sum proves the asymptotic. Mertens’ reciprocal-prime asymptotic and the prime number theorem for the location of y give Σ_{y<p≤z}1/p→log(4/3). Repeated factors have vanishing reciprocal mass, so e₃→log³(4/3)/6. Hence (H e₃/G)·log(N+1)/N→c₀=0.0211634211…. This replaces 16/3 only in the analytic main term. The five fixed test levels have a different asymptotic.',
        '',
        'For a specific target c=0.099, the sufficient all-index inequality on the signed discrepancy is R(N,D(N))≤0.099 N/log(N+1)−2N e₃/G(D(N)) for every uncapped N. Equivalently one can prove limsup R·log(N+1)/N < 0.099−c₀≈0.07783658, give an effective transition index, and verify earlier indices separately. An asymptotic strict bound below 0.10 requires limsup of this normalized upper remainder below 0.10−c₀≈0.07883658. Negative R is favorable. The exact local zero-credit criterion still uses T−D_true; 0.689 N/log N is a modeled scale. For reference, 0.689/c₀≈32.56 and (16/3)/c₀≈252.0. A uniform lower bound for that actual margin, or a joint per-index comparison, is an additional condition for Legendre.','']
    return lines

# MIRRORS32

GOLD_SCALE32=(*r31.GOLDBACH_ANCHORS31,1000000,2000000)
SHIELDS32=(30,210,2310,30030,60060,510510)
STEM32='r32_universal_all_scale_mechanisms'


def dec_int32(value,places):
    s=str(abs(value)).zfill(places+1)
    return ('-' if value<0 else '')+s[:-places]+'.'+s[-places:]


def bounds32(left,right,places=58):
    scale=math.prod([10]*places)
    return [dec_int32(math.floor(left*scale),places),dec_int32(math.ceil(right*scale),places)]


def log_series32(a,b,terms):
    x=Fraction(a-b,a+b)
    sq=x*x
    term=x
    result=Fraction(0)
    for j in range(terms):
        result+=2*term/(2*j+1)
        term*=sq
    return result,result+2*term/((2*terms+1)*(1-sq))


def simplex32():
    # v=(x-1)/(x+1). On [0,1/3], the coefficients of (2 atanh v)/(1-v) are nonnegative.
    nmax=137
    b=Fraction(1,3)
    odd=Fraction(0);moment=b
    partial=Fraction(0)
    for n in range(1,nmax+1):
        moment*=b
        if n%2:
            odd+=Fraction(1,n)
        partial+=2*odd*moment/(n+1)
    lo,hi=partial,partial+2*moment*b/(1-b)
    # Independent midpoint Taylor quadrature with u=2x-3 and dx/(1+x)=du/(5+u).
    l,h=log_series32(3,2,65)
    a,c=l/5,h/5
    ul,uh=2*a,2*c
    limb=1
    for n in range(1,nmax+1):
        limb*=3
        rhs=Fraction(1 if n%2 else -1,n*limb)
        a,c=(rhs-c)/5,(rhs-a)/5
        if not n%2:
            ul+=2*a/(n+1)
            uh+=2*c/(n+1)
    tail=Fraction(1,limb)
    left=max(lo,ul-tail);right=min(hi,uh+tail)
    assert left<=right and hi-lo<Fraction(1,math.prod([10]*60)) and uh-ul+2*tail<Fraction(1,math.prod([10]*60))
    log3lo,log3hi=log_series32(3,1,127)
    # Asymptotic incidence / rough mass on an average over a dyadic interval of targets.
    # Coordinatewise increasing in log(3) and I3 on 0 < I3 < 1/2.
    def incid(t,f):
        return (t+3*f)/(1+t+f)
    amlo,amhi=incid(log3lo,left),incid(log3hi,right)
    assert amlo>Fraction(13,20) and 0<left<right<Fraction(1,2)
    return dict(I3=bounds32(left,right),yield_limit=bounds32(1-2*right,1-2*left),
                mean_hit_ratio=bounds32(amlo,amhi),log3=bounds32(log3lo,log3hi),
                source_positive=bounds32(lo,hi,63),source_symmetric=bounds32(ul-tail,uh+tail,63),
                positive_terms=nmax,symmetric_degree=nmax)


def gold_phases32(row):
    e,y,z=row['E'],row['y'],row['z'];physical=r24.unpack24(row['rough_lower']).astype(np.int64)
    n=len(physical)
    assert n==row['layers'][0]
    wave,slot=np.divmod(physical,row['anchor'])
    k=np.zeros(n,np.int16);powered=np.zeros(n,bool);first=np.zeros(n,np.int64)
    profiles=[];total=0;major=var_major=0;model=Fraction(0)
    balanced_sources=[];eligible_sources=[]
    for q,shield,_,hits,_,_,_ in row['phases']:
        if q<=y:
            continue
        projected=(wave*(row['anchor']%q)+slot)%q
        freq=np.bincount(projected,minlength=q)
        assert int(freq[0])==0 and freq[e%q]==hits
        if 2*z*q>=e:
            balanced_sources.append(q)
            if not shield:eligible_sources.append(q)
        if shield:
            assert not hits
            continue
        q_square=r30.folded30(q)[0]
        # Compute both square and linear pulses directly from the transmitted lower address.
        squarephase=e%q_square-wave*(row['anchor']%q_square)-slot
        powers=r29.b_pulse_z(squarephase,q_square)!=0
        hit=projected==e%q
        assert not np.any(powers&~hit)
        first[(first==0)&hit]=q
        k+=hit;powered|=powers
        s=q-1
        variance=s*int(np.dot(freq,freq))-n*n
        cap=(n+math.isqrt((s-1)*variance))//s
        mx=int(freq[1:].max())
        assert int((s*freq[1:]-n).sum())==0 and hits<=mx<=cap
        model+=Fraction(1,s)
        total+=hits;major+=mx;var_major+=cap
        profiles.append([q,hits,s*hits-n,mx,cap,variance])
    scores=[int(((k==2)&~powered).sum()),int(((k==2)&powered).sum()),int((k==3).sum())]
    zone=(k==2)&~powered
    assert np.all(2*z*first[zone]>=e)
    assert not np.any((k==3)&powered) and total==row['layers'][1]
    assert scores[0]+scores[1]+2*scores[2]==row['W3']-row['L1']
    imbalance=total-model*n
    assert imbalance==sum((Fraction(d[2],d[0]-1) for d in profiles),Fraction())
    # The 2 and 5 one-slot K-orials form a decimal mark on the factorial chart.
    f,A=row['FLog'],row['anchor']
    unit=(math.factorial(2)//math.factorial(1))*(math.factorial(5)//math.factorial(4))
    assert unit==10 and math.factorial(f)==A
    v2,v5=0,0;rem=A
    for q in (2,5):
        v=0
        while r29.b_pulse_z(rem,q):
            v+=1;rem//=q
        if q==2:v2=v
        else:v5=v
    pairs=min(v2,v5);base=math.prod([unit]*pairs);other=A//base
    assert other*base==A and other%unit and e==row['E_wave_slot'][0]*A+row['E_wave_slot'][1]
    L0,L1=r30.log_ratio30(e,1);tail=r30.log_ratio30(e,A);anchor=r30.log_ratio30(A,1)
    ln=(max(L0,anchor[0]+tail[0]),min(L1,anchor[1]+tail[1]))
    assert ln[0]<=ln[1]
    log10=r30.log_ratio30(10,1);logB=r30.log_ratio30(other,1);unit_ticks=r30.SCALE30
    via=(pairs*unit_ticks+(logB[0]+tail[0])*unit_ticks//log10[1],
         pairs*unit_ticks-(-((logB[1]+tail[1])*unit_ticks)//log10[0]))
    direct=(ln[0]*unit_ticks//log10[1],-(-(ln[1]*unit_ticks)//log10[0]))
    decimal=[max(via[0],direct[0]),min(via[1],direct[1])]
    assert decimal[0]<=decimal[1]
    return dict(species=scores,profiles=profiles,uniform_source_sum=str(model),phase_error=str(imbalance),
                max_bucket_bound=major,variance_bound=var_major,
                balanced_source_band=balanced_sources,active_balanced=eligible_sources,
                band_harmonic=str(sum((Fraction(1,q) for q in balanced_sources),Fraction())),
                balanced_owner_hist={str(int(q)):int(v) for q,v in zip(*np.unique(first[zone],return_counts=True))},
                log_chart=dict(FLog=f,anchor=A,wave_slot=row['E_wave_slot'],matched_decimal_pairs=pairs,
                               remaining_factor=other,ln_ticks=ln,decimal_ticks=decimal,unit=unit_ticks))


def b_pre32():
    blocks={a:[a+2*j for j in range(6)] for a in GOLD_SCALE32}
    shield={a:[a,a+2] for a in SHIELDS32}
    targets={e:a for a,es in shield.items() for e in es}
    targets.update({e:a for a,es in blocks.items() for e in es})
    rows={};phase={}
    for e,anchor in sorted(targets.items()):
        row=r31.c_pre_row31(e,anchor)
        rows[str(e)]=row
        phase[str(e)]=gold_phases32(row)
    return dict(blocks={str(k):v for k,v in blocks.items()},shield_blocks={str(k):v for k,v in shield.items()},
                rows=rows,phase=phase,I3=simplex32())


def b_pool32(items):
    ny=sum(v['OMC_rough'] for v in items)
    w=sum(v['OMC'][5] for v in items)
    l=sum(v['L1'] for v in items)
    s,t,v=(sum(a['species'][i] for a in items) for i in range(3))
    assert w-l==s+t+2*v
    return dict(count=len(items),W=w,L1=l,N_y=ny,H=ny-l,species=[s,t,v],yield_ratio=str(Fraction(l,w)),
                H_ratio=str(Fraction(ny-l,ny)),triple_ratio=str(Fraction(v,w)),
                balanced_ratio=str(Fraction(s,w)),repeated_ratio=str(Fraction(t,w)))


def b_post32(pre,archives):
    rows=pre['rows'];spec=pre['phase']
    old=archives['Run31']
    assert all(rows[str(q['E'])]==q for q in old['pre']['goldbach']['rows'])
    oldrows={r['E']:r for r in old['goldbach']['rows']}
    tape=r31.factor_tape31(max(map(int,rows)))
    physical={};result={};replayed=0
    for key,row in rows.items():
        e=row['E'];v,cache=r31.c_post_row31(row,tape)
        if e in oldrows:
            assert v==oldrows[e]
            replayed+=1
        physical[e]=(v,cache)
        ns=v['rough_RSC_by_k'];fx=spec[key]
        species=[ns['2'].get('pure P-2',0),ns['2'].get('SQ-1·P-1',0),ns['3'].get('pure P-3',0)]
        assert species==fx['species'] and v['two_factor_deficit']==species[0]
        w=v['OMC'][5];ny=v['N_y'];l=v['lower_bound'];hits=ny-l
        assert w-l==species[0]+species[1]+2*species[2] and hits==sum(s[1] for s in fx['profiles'])
        assert Fraction(hits,ny)==Fraction(fx['uniform_source_sum'])+Fraction(fx['phase_error'])/ny
        active=v['first_unshielded_source']
        if active is None:
            # The first missing source lies beyond the square screen. Determine it as a label only.
            qE=next(p for p in r27.alphabet27(2*row['z']+2) if not r29.b_pulse_z(e,p))
            assert qE>row['z'] and v['raw_max_Omega']==1
        else:qE=active
        h=1;mark=qE
        while mark<e:
            mark*=qE;h+=1
        assert v['raw_max_Omega']<h and mark>=e and mark//qE<e
        d=fx['log_chart'];unit=d['unit']
        scaled=[Fraction(species[0]*a,w*unit) for a in d['ln_ticks']]
        result[key]=dict(E=e,family=row['family'],OMC=v['OMC'],chiral=v['chiral'],rail_omc=v['rail_omc'],
                         chiral_matrix=v['chiral_matrix'],winning_rails=v['winner_prime_rails'],
                         OMC_rough=ny,L1=l,H=hits,species=species,rough_RSC_by_k=ns,qE=qE,
                         shield_min_exponent=h,shield_mark=mark,raw_max_Omega=v['raw_max_Omega'],
                         raw_high_count=v['raw_Omega_ge4'],raw_counterexample=v['raw_counterexample'],
                         rough_max_Omega=v['rough_max_Omega'],H_ratio=str(Fraction(hits,ny)),
                         triple_ratio=str(Fraction(species[2],w)),balanced_ratio=str(Fraction(species[0],w)),
                         repeated_ratio=str(Fraction(species[1],w)),balanced_log_scaled=bounds32(*scaled,places=15),
                         L1_ratio=str(Fraction(l,w)),phase_blind_floor=ny-fx['max_bucket_bound'],
                         variance_floor=ny-fx['variance_bound'])
    assert replayed==36
    railnames=('E00/E06','E04/E10','E02/E08')
    groups={}
    for anchor,es in pre['blocks'].items():
        items=[result[str(e)] for e in es]
        groups[anchor]={name:b_pool32([v for v in items if v['family']==name]) for name in railnames}
        groups[anchor]['all']=b_pool32(items)
    ladder=[result[str(e)] for es in pre['blocks'].values() for e in es]
    totals={name:b_pool32([r for r in ladder if r['family']==name]) for name in railnames}
    totals['all']=b_pool32(ladder)
    intervals=pre['I3']
    assert all(q['rough_max_Omega']<=3 for q in result.values())
    transitions=[]
    for target in SHIELDS32:
        left,lcache=physical[target];right,rcache=physical[target+2]
        transitions.append(r31.c_step31(left,right,lcache,rcache))
    qt=result['510510']
    assert qt['qE']==19 and qt['shield_min_exponent']==5 and qt['shield_mark']==2476099
    assert math.prod([19]*4)==130321
    ascending=('balanced_ratio','triple_ratio','H_ratio','yield_ratio')
    ordered=list(pre['blocks'])
    trends={}
    for name in (*railnames,'all'):
        cols={}
        for k in ascending:
            v=[Fraction(groups[a][name][k]) for a in ordered]
            cols[k]=dict(up=sum(t>s for s,t in zip(v,v[1:])),down=sum(t<s for s,t in zip(v,v[1:])),
                         equal=sum(t==s for s,t in zip(v,v[1:])))
        trends[name]=cols
    residues=(1,5,7,11)
    railweights={str(j):sum((p+u)%12==j for p in residues for u in residues) for j in range(0,12,2)}
    for a in residues:
        assert {(a*b)%12 for b in residues}==set(residues)
    assert sum(railweights.values())==16 and min(railweights.values())>0
    checks=dict(all_36_Run31_forecasts_and_replays_equal=True,all_positive_rough_source_square_cutoffs=True,
                all_independent_species_and_six_cardinalities_equal=True,dyadic_simplex_enclosures_intersect=True,
                shield_steps_and_exponent_bound=True,phase_discrepancy_and_bucket_bounds=True,residue_weights_recombine=True)
    gates=dict(finite_ladder_strict_depth_one=all(v['L1']>0 for v in ladder),
               finite_ladder_below_65_percent=all(Fraction(v['H_ratio'])<Fraction(13,20) for v in ladder),
               finite_all_windows_below_65_percent=all(Fraction(v['H_ratio'])<Fraction(13,20) for v in result.values()),
               phase_blind_max_floor_every_ladder=all(v['phase_blind_floor']>0 for v in ladder),
               balanced_semiprime_fraction_monotone_all_families=all(trends[n]['balanced_ratio']['up']==0 for n in railnames),
               triple_fraction_monotone_all_families=all(trends[n]['triple_ratio']['down']==0 for n in railnames),
               all_index_sixtyfive_ceiling_compatible_with_dyadic_average=Fraction(intervals['mean_hit_ratio'][0])<Fraction(13,20))
    return dict(rows=result,groups=groups,totals=totals,trends=trends,shield_transitions=transitions,
                railweights=railweights,checks=checks,gates=gates)


def b_text32(pre,post):
    k=pre['I3']
    rows=post['rows'];families=('E00/E06','E04/E10','E02/E08')
    out=['## B. Goldbach species and reflected prime placement','',
         '### Exact identity on every physical window','',
         'Choose z=⌊√E⌋, use odd lower primes z<p≤E/2, and let y be the square-capped first prime with y⁴≥E. Restrict the upper mirror u=E−p to factors above y. Then Ω(u)≤3. A square or cube has one distinct source. Let S count distinct semiprimes with both factors in (y,z], R count p²q with two distinct factors, and T count products of three distinct primes. All three factors of a rough triprime lie at or below z: one factor above z and the other two above y would give a product greater than E. Thus W−L₁=S+R+2T exactly for every E, including E with W=0. The same physical rows give H=Nᵧ−L₁, where H counts all middle-source hits. The post-seal independent factorization checks each ordered prime rail, chirality and six-cardinality ledger.','',
         'For a balanced semiprime r·s, take r≤s≤z. Then 2rz≥E. With m=⌈z/2⌉, every prime in (m,2m] divides the central binomial coefficient bounded by 4ᵐ. Their reciprocal mass together with the possible endpoint m is at most 1/m+2 ln(2)/ln(m) for m>1. This proves an O(1/ln E) bound on the source harmonic sum. A bound on S/W for a prescribed E additionally needs control of the lower prime E−rs at those particular source phases and a positive lower bound for W.','',
         'For a repeated source r²q, dropping the requirement that E−r²q be prime and summing over r>y gives R≤Σπ(E/r²) for y<r≤√(E/y). The dyadic prime bound from the same binomial coefficient gives π(t)≪t/ln t and Σ_{r>y, prime}r⁻²≪1/(y ln y). Since E/r²≥y in the sum, R≪E/[y(ln y)²]. A denominator estimate W≫E/(ln E)² would consequently imply R/W≪E⁻¹ᐟ⁴. Such an estimate on every prescribed even is an additional input.','',
         '### The three-prime constant','',
         'Integrating first over α<β<(1−α)/2 gives I₃=∫ from 1/4 to 1/3 of ln((1−2α)/α)/[α(1−α)] dα. The upper-factor restriction is automatic off a boundary of area zero. Setting x=1/α−2 then gives I₃=∫₁² ln(x)/(1+x) dx. With v=(x−1)/(x+1), this becomes ∫₀¹ᐟ³ 2 atanh(v)/(1−v) dv. Its coefficient of vⁿ is twice the sum of the reciprocals of the positive odd integers ≤n. After degree n the integrated tail is at most 2(1/3)^(n+2)/(1−1/3). An independent real midpoint expansion uses u=2x−3 on [−1,1] and the integrand ln((3+u)/2)/(5+u). Its coefficients satisfy 5aⱼ+aⱼ₋₁=(−1)^(j+1)/(j3ʲ) with a₀=ln(3/2)/5. The bound |aⱼ|≤3⁻ʲ controls its integrated tail. Both rational enclosures used degree 137.','',
         f"The resulting enclosure for I₃ is [{k['I3'][0]}, {k['I3'][1]}]. This gives 1−2I₃ in [{k['yield_limit'][0]}, {k['yield_limit'][1]}].",'',
         '### An all-scale consequence from averaging over even targets','',
         'The following paper derivation uses the classical prime number theorem. For the rail-specific conclusion the additional input is its standard fixed-modulus form at 12. The numeric producer does not call either theorem or use prime-density approximations for its placements. [Prime number theorem in arithmetic progressions](https://dlmf.nist.gov/27.11)','',
         'Sum the ledgers over all even X≤E≤2X. Each ordered physical pair (p,u) of odd summands is counted once in the region p≤u, X≤p+u≤2X. Discarding p≤√(2X) costs O(X^{3/2}) pairs even with the trivial upper count. In the leading term the lower prime can be summed independently on a macroscopic interval determined by u. The region in normalized coordinates (v,w)=(p/X,u/X) has area 3/4. Integrate v from zero to half of the total t and t from 1 to 2. In particular ΣW∼(3/4)X²/(ln X)².','',
         'For completeness, fix any macroscopic u interval [aX,bX] inside [X/2,2X]. A rough upper semiprime r·s with r≤s contributes (b−a)X/ln X times ∫_{1/4}^{1/2} dα/[α(1−α)]=ln 3 to first order. To see this, fix r=X^α. The counts of s in [aX/r,bX/r] have leading term (b−a)X/[r(1−α)ln X]. Sum 1/r over exponent intervals using partial summation of the prime number theorem. For three distinct primes fix r=X^α, s=X^β in increasing order. The count of the remaining prime similarly contributes (b−a)X/[rs(1−α−β)ln X]. Summing the first two ordered factors supplies dα/α and dβ/β on the simplex. This gives multiplier I₃. Prime upper partners have multiplier 1.','',
         'These limits can be squeezed with fixed exponent boxes followed by shrinking their mesh. On the interior, the remaining prime ranges between positive powers of X, where the relative prime-number-theorem error is uniformly o(1). Boxes meeting an ordering or cutoff boundary have total harmonic mass O(mesh) because all participating exponents stay bounded away from zero. The prime immediately above E¹ᐟ⁴ is (1+o(1))E¹ᐟ⁴ uniformly on the dyadic block by the prime number theorem. The bounded changes of scale in y and z shift exponent boundaries by o(1). Prime squares and other repeated factors are negligible. Balanced two-hit semiprimes have both factors of order √X, hence total upper count O(X/ln²X); repeated two-hit triples have upper count O(X³ᐟ⁴/ln²X). Multiplication by at most π(2X) bounds their respective contributions to the double sum. Relative to ΣW these are O(1/ln X) and O(X⁻¹ᐟ⁴/ln X).','',
         'Partition the normalized (p,u) region into rectangles. The prime and upper-species counts just derived multiply on each rectangle. Boundary rectangles disappear as the mesh shrinks, giving the same area factor for each species. The small-p strip of relative width ε contributes O(εX²/ln²X) by the prime number theorem and the rough upper count just proved. It follows that ΣT/ΣW→I₃, ΣNᵧ/ΣW→1+ln 3+I₃ and ΣL₁/ΣW→1−2I₃. These are ratios of sums. If W>0 at every sufficiently large target and L₁/W converges pointwise, this fixes its limit. Without eventual positivity, constraining a limit taken only on W>0 requires a separate bound on the contribution from targets with W=0.','',
         'For a prescribed even residue e modulo 12, fix unit residues for p and the upper prime factors before summing. Each prime is equidistributed among the four units. A product of uniformly counted units is uniform among those units, since multiplying by a unit is a permutation. Every upper species therefore receives the same positive rail factor #{(b,c) in U₁₂² : b+c=e mod 12}/16. It cancels from the displayed ratios.','',
         f"Consequently ΣH/ΣNᵧ→(ln 3+3I₃)/(1+ln 3+I₃)∈[{k['mean_hit_ratio'][0]}, {k['mean_hit_ratio'][1]}]. This exceeds 0.65. Every sufficiently large dyadic block therefore contains an even with H/Nᵧ>0.65 on each of the six rails. A universal ceiling, if it exists, must be at least this limit. A ceiling strictly between it and 1 could still give a depth-one proof when Nᵧ>0. The mean limit gives no pointwise upper bound.",'',
         '### Physical incidence bounds and scale ladder','',
         'For each active middle source q not dividing E, split the fixed rough lower bank into its q−1 nonzero residues. If n(q,b) is the count in residue b, the actual hit is h_q=n(q,E mod q). Sources dividing E contribute zero. Write M=Σ_{q active}1/(q−1) and δ=Σ_{q active}(h_q−Nᵧ/(q−1)). The exact FTDM phase test is δ<(1−M)Nᵧ. The check uses the factorial wave coordinate and retains each signed source discrepancy. A phase-independent sufficient test is Σ_q max_b n(q,b)<Nᵧ. A second sufficient bound follows from zero-sum deviations within one source: for s=q−1, n(q,b)≤⌊[Nᵧ+√((s−1)(sΣ_b n(q,b)²−Nᵧ²))]/s⌋. Individual ceilings can be too generous if their maximizing residues cannot occur at the same E.','',
         '| Six evens starting at | Family | Pairs W | Balanced S/W | Repeated R/W | Triple T/W | H/Nᵧ | L₁/W |',
         '|---:|---|---:|---:|---:|---:|---:|---:|']
    pct=lambda s:f'{100*float(Fraction(s)):.3f}%'
    for anchor,group in post['groups'].items():
        for fam in (*families,'all'):
            v=group[fam]
            out.append('| '+' | '.join(map(str,[anchor,fam,v['W'],*[pct(v[key]) for key in ('balanced_ratio','repeated_ratio','triple_ratio','H_ratio','yield_ratio')]]))+' |')
    out+=['','| E | OMC (window, lower, upper, misses, CC, wins) | W⁺/W⁻ | S / R / T | S ln(E)/W | H/Nᵧ | Nᵧ−Σ max |',
          '|---:|---|---|---|---:|---:|---:|']
    for es in pre['blocks'].values():
        for e in es:
            r=rows[str(e)]
            out.append('| '+' | '.join(map(str,[e,', '.join(map(str,r['OMC'])),' / '.join(map(str,r['chiral'])),
                       ' / '.join(map(str,r['species'])),f"{float(r['balanced_log_scaled'][1]):.6f}",pct(r['H_ratio']),r['phase_blind_floor']]))+' |')
    out+=['','### Shield exponent and its neighbor','',
          'Let qₑ be the first prime missing from E. The least prime factor of any composite mirror is ≤z<p and cannot divide E. Hence qₑʰ≥E implies Ω(u)<h on the unfiltered bank. The smallest such h can be computed by multiplying qₑ until the physical target is reached. At 510,510=17# the fourth power 19⁴=130,321 falls short and 19⁵=2,476,099 suffices. The exact exponent restriction permits four factors there. The receipt separately gives the largest physical multiplicity observed.','',
          '| E | First missing prime | Least h | qₑʰ | Raw max Ω | Nᵧ | H | H/Nᵧ | W | L₁ |',
          '|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for pair in pre['shield_blocks'].values():
        for e in pair:
            r=rows[str(e)]
            out.append('| '+' | '.join(map(str,[e,r['qE'],r['shield_min_exponent'],r['shield_mark'],r['raw_max_Omega'],
                       r['OMC_rough'],r['H'],pct(r['H_ratio']),r['OMC'][5],r['L1']]))+' |')
    return out

# DRIVER32

def archived32():
    pins,archives=r31.archived31()
    path,=RESEARCH.glob('Run31_CardanoCubicFussCatalan_*/receipt*.json')
    raw=path.read_bytes()
    digest=r21.sha21(raw)
    assert digest=='0190cc2db6be78b3f962d1a734b21e5dec34c9be43a60e89a1557f027cb14852'
    data=json.loads(raw);values=data['results']
    canon=r21.sha21(r21.json21(values))
    assert data['all_checks_ok'] and canon==data['results_sha256']=='bcef2ec908d7f6bd1584773f57cbe44a33d4b3004b50a40ff01b681cdd39ecf2'
    assert r21.sha21(r21.json21(values['pre']))==values['prospective_seal']
    archives['Run31']=values
    pins[str(path.relative_to(ROOT))]=[digest,canon]
    assert set(archives)=={'Run16B','Run25','Run26','Run27','Run28','Run29','Run30','Run31'}
    return pins,archives


def findings32(data,canonical,full):
    pre=data['pre'];a1=data['operator'];a2=data['curvature'];b=data['goldbach'];c=data['selberg']
    v=b['totals']['all']
    g=b['groups'];last=g['2000000']['all']
    grid=[b['rows'][str(e)] for es in pre['goldbach']['blocks'].values() for e in es]
    mx=max(grid,key=lambda r:Fraction(r['H_ratio']))
    xt=a1['summary']['xi']
    xi_late={name:[d for d in xt['increases'][name] if d>15] for name in ('quartic','sextic')}
    min_phase_floor=min(v['phase_blind_floor'] for v in grid)
    shell=pre['shell']['rows']
    last_shell=shell['1000000']['levels']['53']
    tris=a2['families']['zeta_Qi']['all_column_counts']
    lines=['# Run 32. Universal mechanisms on the spectral, Goldbach and Legendre tracks','',
           f"Across the 48 Goldbach ladder targets, L₁ captured {v['L1']:,} of {v['W']:,} prime pairs ({100*float(Fraction(v['yield_ratio'])):.3f}%). The largest observed H/Nᵧ was {float(Fraction(mx['H_ratio'])):.6f} at E={mx['E']:,}. A separate dyadic counting argument below gives limiting ratios of sums of 0.7055586461 for L₁/W and 0.6858365440 for H/Nᵧ on each rail. Thus the proposed universal ceiling of 0.65 fails even though the 48 ladder measurements meet it. The six evens at two million give a pooled L₁/W of {100*float(Fraction(last['yield_ratio'])):.3f}%.",'',
           f"On the same 48 even targets an estimate using the most populated residue at each active source also certified positive depth-one floors. Its smallest floor was {min_phase_floor}. This is a sufficient test that can be evaluated from the fixed head-rough bank before selecting the residue for each middle source.",'',
           f"The coefficient calculation verified the weighted Gram diagonalization and inverse-residue trace on {a1['degrees']} family–degree cases. On ξ the quartic trace rises again at degrees {', '.join(map(str,xi_late['quartic']))}. The sixth-order trace has {len(xi_late['sextic'])} increases after degree 15 on this ladder. The mean-dependent Jensen bound gives eventual breakdown under the stated small-mean hypothesis. The curvature calculation reproduced {tris['decreasing']} decreasing Gaussian-field column steps and supplied an explicit strongly log-concave kernel where the second column decreases.",'',
           f"All 60 shell/level measurements satisfied the weighted upper bound against measured headroom. At N=1,000,000 and D=53 the signed error was {float(Fraction(last_shell['rem'])):+.5f}, with grouped absolute bound {float(Fraction(last_shell['group_bound'])):.5f}. The growing-level main-term coefficient is about 0.02116342. The signed discrepancy still needs an estimate at that growing level.",'',
           '**Recommended all-scale proof target.** For Legendre set D=⌊(N+1)³ᐟ⁸⌋. Prove a one-sided bound on the normalized signed discrepancy R_rev(N,D)·ln(N+1)/N with limsup strictly below 0.10−(16/3)(ln(4/3))³/6 ≈ 0.07883658. Every floor and signed class contribution in that remainder now has a physical quotient formula. This would give the improved eventual bound for |Q(N)|. Legendre survival still needs a pointwise lower estimate for T−D_true and explicit coverage of the remaining finite prefix. On Goldbach the corresponding individual-target requirement is H(E)<Nᵧ(E). On the spectral side the coefficient-only pivot criterion or a uniform positive lower bound for the generalized eigenvalues of ((d+½)D,G) would avoid a fixed-center trace test.','',
           'The original scale ladder, the independent controls and the all-index algebra are distinguished in the sections below. The dyadic proof names its established analytic input. This work adds a Tier C Python lab.','']
    lines+=a1_text32(a1)+['']+a2_text32(a2)+['']+b_text32(pre['goldbach'],b)+['']+c_text32(pre['shell'],c)
    lines+=['','## Scientific gate register','',
            'A passing implementation audit certifies the arithmetic checks and reproducibility. The following entries record the outcomes of the mathematical proposals on their stated domains. An open all-index estimate is tagged separately in the receipt.','',
            '| Tested claim | Outcome |','|---|---|']
    for key,value in data['gates'].items():
        label='Pass' if value else ('Open' if 'ALL-INDEX-REMAINDER-DISCHARGED' in key else 'Fails stated test')
        lines.append('| '+key+' | '+label+' |')
    lines+=['','## Reproduction','',f"Prospective seal `{data['prospective_seal']}`. Canonical results `{canonical}`. Full receipt `{full}`. [Run 32 manifest](MANIFEST_R32.md)"]
    return ('\n'.join(lines)+'\n').encode('utf-8')


def run32():
    if not __debug__ or not sys.dont_write_bytecode or os.environ.get('OPENBLAS_NUM_THREADS')!='1':
        raise RuntimeError('Run python3 -B with assertions and OPENBLAS_NUM_THREADS=1.')
    r27.pin27()
    shell,cache=c_pre32()
    gold=b_pre32()
    forecast=dict(goldbach=gold,shell=shell)
    seal=r21.sha21(r21.json21(forecast))
    print('Prospective SHA-256',seal,flush=True)
    pins,archives=archived32()
    c=c_post32(shell,cache,archives);b=b_post32(gold,archives)
    a1=a1_32(archives);a2=a2_32(archives)
    checks={};gates={}
    for label,section in (('A1',a1),('A2',a2),('B',b),('C',c)):
        checks[label]=section['checks']
        assert all(checks[label].values())
        for tag,ok in section['gates'].items():
            name=('R32-POS-' if ok else 'R32-GUARD-')+label+'-'+tag.upper().replace('_','-')
            assert name not in gates
            gates[name]=bool(ok)
    r27.pin27()
    assert r21.sha21(r21.json21(forecast))==seal
    data=dict(tier='C',inputs=r27.PINS27|pins,pre=forecast,prospective_seal=seal,operator=a1,curvature=a2,
              goldbach=b,selberg=c,checks=checks,gates=gates,
              scope=dict(pointwise_yield='open',dyadic_yield='proved on paper using fixed-modulus PNT',
                         arbitrary_degree_positive_gap='open',growing_level_signed_remainder='open'))
    canonical=r21.sha21(r21.json21(data))
    ops=dict(simplex_enclosures=2,physical_mirror_forecasts=len(gold['rows']),ladder_targets=48,
             FTDM_shield_steps=len(b['shield_transitions']),square_shells=len(shell['rows']),
             weighted_class_cells=240,residue_operator_degrees=a1['degrees'],curvature_families=len(a2['families']))
    payload=r21.json21(dict(tier='C',all_checks_ok=True,results_sha256=canonical,results=data,
                             native_operator_receipts=ops))+b'\n'
    full=r21.sha21(payload)
    report=findings32(data,canonical,full)
    (HERE/('receipt_'+STEM32+'.json')).write_bytes(payload)
    (HERE/('findings_'+STEM32+'.md')).write_bytes(report)
    print('Results / JSON / findings SHA-256',canonical,full,r21.sha21(report),flush=True)


if __name__=='__main__':
    run32()
