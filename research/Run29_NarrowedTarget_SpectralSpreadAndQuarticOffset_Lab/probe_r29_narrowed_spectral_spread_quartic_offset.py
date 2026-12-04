"""Run 29. Real Jensen traces and single square-shell divisor sums."""
import base64
import hashlib
import importlib.util
import itertools
import json
import math
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, groupby
from pathlib import Path

import numpy as np

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
if not sys.dont_write_bytecode:
    raise RuntimeError('Run the lab with -B')
previous,=(ROOT/'research').glob('Run28_DiffOfSquares*/probe_r28*.py')
spec=importlib.util.spec_from_file_location('r28',previous)
r28=importlib.util.module_from_spec(spec)
spec.loader.exec_module(r28)
r27,r26,r25,r24,r23,r22,r21,r20,r19,r18=(r28.r27,r28.r26,r28.r25,r28.r24,r28.r23,r28.r22,r28.r21,r28.r20,r28.r19,r28.r18)
b_pulse_z=r28.b_pulse_z

# SPECTRAL29

def sp29_sum(items):
    value=r28._ST0
    for item in items:
        value=r28._stadd(value,item)
    return value


def sp29_root(iv):
    unit=r28._STU
    assert iv[0]>=0
    low=math.isqrt(iv[0]*unit)
    up=math.isqrt(iv[1]*unit)
    return low,up+int(up*up<iv[1]*unit)


def sp29_trace(g,d,c,R,p,q):
    # Newton sums of the unweighted atoms in t=u/R. Every input to the
    # calculation below comes from polynomial coefficients at zero heat.
    unit=r28._ST1;zero=r28._ST0
    add,sub,mul,div,sc=r28._stadd,r28._stsub,r28._stmul,r28._stdiv,r28._stscale
    pure=[sc(unit,d)]
    for n in range(1,2*d):
        v=sp29_sum(mul(q[j],pure[n-j]) for j in range(1,min(n-1,d)+1))
        if n<=d:v=add(v,sc(q[n],n))
        pure.append(sc(v,-1))
    # P_i are monic polynomials orthogonal under the residue masses. C is
    # their lower triangular change from the monomials. Compute G=C H C^T
    # where H_ij=tr(t^(i+j)) and take the (0,0) inverse entry by reverse LDL.
    even=c[1::2];odd=c[2::2]
    beta=[even[0]]+[add(v,w) for v,w in zip(odd,even[1:])]
    alpha=[mul(v,w) for v,w in zip(even,odd)]
    basis=[[unit]]
    for i in range(d-1):
        v=basis[-1];nxt=[zero]+v.copy()
        for j,t in enumerate(v):nxt[j]=sub(nxt[j],mul(t,beta[i]))
        if i:
            for j,t in enumerate(basis[-2]):nxt[j]=sub(nxt[j],mul(t,alpha[i-1]))
        basis.append(nxt)
    G=[]
    for i,v in enumerate(basis):
        first=[sp29_sum(mul(t,pure[j+k]) for k,t in enumerate(v)) for j in range(i+1)]
        G.append([sp29_sum(mul(a,b) for a,b in zip(first,poly)) for poly in basis[:i+1]])
    for k in range(d-1,0,-1):
        piv=G[k][k]
        assert piv[0]>0,('Gram pivot',d,k)
        for i in range(k):
            coeff=div(G[k][i],piv)
            for j in range(i+1):G[i][j]=sub(G[i][j],mul(coeff,G[k][j]))
    assert G[0][0][0]>0
    w2=div(mul(c[0],c[0]),G[0][0])
    s1=sc(sub(p[1] if d>1 else zero,mul(q[1],c[0])),R)
    r=r27
    v=r.v27_div(g[d+1],g[d])
    w=r.v27_div(r.v27_mul(g[d-1],g[d+2]),r.v27_mul(g[d],g[d]))
    mixed=r28._stbox((d*(v[0]-w[1]),d*(v[1]-w[0])))
    factor=r28._stbox((Fraction(2*d+1,2),)*2)
    sumgap=mul(factor,c[0]);sumgap2=mul(mul(factor,factor),w2)
    sumrho=sub(sc(unit,d),sumgap)
    sumrho2=add(sub(sc(unit,d),sc(sumgap,2)),sumgap2)
    dbox=sc(unit,d);mean=div(sumrho,dbox)
    variance=sub(div(sumrho2,dbox),mul(mean,mean))
    if d==1:assert variance[0]<=0<=variance[1];variance=zero
    assert s1[0]>0 and sumrho2[0]>0 and variance[0]>=0
    # Compact algebraic control of the second-order identity, coefficient by
    # coefficient. The three terms represent heat twice, mixed, and x twice.
    for j in range(d+1):
        c0=math.comb(d,j)
        cplus=math.comb(d,j+1) if j+1<=d else 0
        cplus2=math.comb(d,j+2) if j+2<=d else 0
        value=(4*j+2)*(4*j+6)*c0+8*(j+1)*(4*j+6)*cplus+16*(j+1)*(j+2)*cplus2
        assert value==(4*d+2)*(4*d+6)*c0
    return dict(mass=c[0],weighted_location=s1,squared_mass=w2,squared_gap=sumgap2,
                squared_rho=sumrho2,mean=mean,variance=variance,mixed_shift2=mixed,
                rms=sp29_root(div(sumrho2,dbox)),sqrt_total=sp29_root(sumrho2),
                reverse_schur=G[0][0])


def sp29_family(g,sg,top,trace_top):
    # g supplies the original root convention, sg the sealed root-free coefficient convention.
    r=r26;Q=r._CQ26;U=r28._STU
    box,show,sc=r28._stbox,r28._stshow,r28._stscale
    mul,div,sub,meet=r28._stmul,r28._stdiv,r28._stsub,r28._stmeet
    rows=[];br=[]
    for d in range(1,top+1):
        br,root=r27.v27_degree(g,d,br)
        R,p,q=r28._stpoly(sg,d)
        c=r28._stfrac(p,q,d)
        phys=c[:1]+[sc(iv,R) for iv in c[1:]]
        order=sorted(range(2*d),key=lambda j:phys[j][0])
        assert all(phys[i][1]<phys[j][0] for i,j in zip(order,order[1:]))
        higher=next(i for i in order if i)
        co=r.crit_co26(g,d,0);next_co=r.crit_co26(g,d+1,0)
        dx=r27.v27_diff(co);shift=r.crit_co26(g,d,1)
        sh2=r.crit_co26(g,d,2) if d<=trace_top else None
        vel=[];weights=[];locations=[];mixed=[];amplitude=[];norm_amplitude=[]
        A_scale=Fraction((-1 if d%2 else 1)*(2*d+1)*math.factorial(2*d),math.factorial(d)*r._CS26)
        for idx,(a,b) in enumerate(br):
            # Separate directed power-sum evaluator at the two endpoints.
            # Exact dyadic powers are quantized outwards after each multiplication.
            endpoint=[]
            for t in (a,b):
                mag=box((-Fraction(t,Q),)*2);power=r28._ST1;value=r28._ST0
                for j,iv in enumerate(co):
                    term=mul(power,iv)
                    value=r28._stadd(value,term) if j%2==0 else sub(value,term)
                    power=mul(power,mag)
                assert value[0]>0 or value[1]<0
                endpoint.append(value[0]>0)
            assert endpoint[0]!=endpoint[1]
            X=(a,b);der=r.crit_eval26(dx,*X)
            weight=box(r27.v27_div(r.crit_eval26(shift,*X),der));weights.append(weight)
            locations.append(mul(weight,box((-Fraction(b,Q),-Fraction(a,Q)))))
            if sh2 is not None:mixed.append(box(r27.v27_div(r.crit_eval26(sh2,*X),der)))
            v=box(tuple(map(Fraction,root['rho'][idx])));vel.append(v)
            signed=r27.v27_scale(A_scale,r.crit_eval26(next_co,*X))
            assert signed[0]*signed[1]>0
            assert (signed[0]>0)==(idx%2==0)
            amplitude.append(r.crit_format26(*signed))
            norm_amplitude.append(r.crit_format26(*(s/abs(A_scale*r._CS26) for s in signed)))
        mean=div(sp29_sum(vel),sc(r28._ST1,d));peak=vel[root['kstar']-1]
        dispersion=div(peak,mean)
        squares=[mul(v,v) for v in vel]
        m2=sp29_root(div(sp29_sum(squares),sc(r28._ST1,d)))
        m4=sp29_root(sp29_root(div(sp29_sum(mul(v,v) for v in squares),sc(r28._ST1,d))))
        centered=[sub(v,mean) for v in vel]
        if d==1:var=r28._ST0
        else:var=div(sp29_sum(mul(v,v) for v in centered),sc(r28._ST1,d))
        assert var[0]>=0
        aabs=[min(abs(Fraction(l)),abs(Fraction(h))) for l,h in amplitude]
        aidx=min(range(d),key=lambda k:aabs[k])
        smallest_upper=max(abs(Fraction(v)) for v in amplitude[aidx])
        assert all(j==aidx or smallest_upper<a for j,a in enumerate(aabs))
        row=dict(d=d,s=root['s'],rho=root['rho'],gap=root['gap'],kstar=root['kstar'],max_rho=root['max_rho'],
                 min_gap=root['min_gap'],mean=show(mean),dispersion=show(dispersion),m2=show(m2),m4=show(m4),
                 variance=show(var),cv=show(div(sp29_root(var),mean)),c=[show(v) for v in phys],
                 c_order=[i+1 for i in order],higher_argmin=higher+1,min_even=show(r28._stmin(phys[1::2])),
                 penultimate=show(phys[-2]) if d>=2 else None,
                 penultimate_over_gap=show(div(phys[-2],box(tuple(map(Fraction,root['min_gap']))))) if d>=2 else None,
                 A=amplitude,A_without_factorial=norm_amplitude,min_absolute_A_k=aidx+1)
        if sh2 is not None:
            tr=sp29_trace(sg,d,c,R,p,q)
            signed2=sp29_sum(mul(v,v) for v in weights)
            gap_boxes=[box(tuple(map(Fraction,iv))) for iv in root['gap']]
            reference=dict(mass=sp29_sum(weights),weighted_location=sp29_sum(locations),squared_mass=signed2,
                           squared_gap=sp29_sum(mul(v,v) for v in gap_boxes),
                           squared_rho=sp29_sum(squares),mean=mean,variance=var,mixed_shift2=sp29_sum(mixed),rms=m2)
            for k,v in reference.items():assert meet(v,tr[k]),(d,k,show(v),show(tr[k]))
            row['trace']={k:show(v) for k,v in tr.items()}
            row['max_over_rootfree_rms']=show(div(peak,tr['rms']))
            # Centered extremal bound max ≤ mean+sqrt((d−1)Var).
            upper=r28._stadd(tr['mean'],sp29_root(sc(tr['variance'],d-1)))
            row['centered_max_upper']=show(upper)
            assert peak[0]<=min(upper[1],tr['sqrt_total'][1]) and tr['rms'][0]<=peak[1]
        rows.append(row)
    return rows


def sp29_fits(rows):
    rs=rows[14:50];x=np.asarray([r['d'] for r in rs],float);ln=np.log(x)
    y=np.asarray([float(r['dispersion'][0]) for r in rs]);c=np.asarray([float(r['penultimate'][0]) for r in rs])
    gaps=np.asarray([float(r['min_gap'][0]) for r in rs]);models={}
    for key,axis,response,back,truth in (
            ('disp_constant_plus_inverse_log',1/ln,y,lambda v:v,y),('disp_power',ln,np.log(y),np.exp,y),
            ('penultimate_power',ln,np.log(c),np.exp,c),('penultimate_exponential',x,np.log(c),np.exp,c)):
        X=np.column_stack((np.ones(len(x)),axis));v=np.linalg.lstsq(X,response,rcond=None)[0]
        predictions=back(X@v);residual=predictions-truth;log_residual=np.log(predictions/truth)
        models[key]=dict(intercept=float(v[0]),slope=float(v[1]),rms_original=float(np.sqrt(np.mean(residual*residual))),
                         rms_log=float(np.sqrt(np.mean(log_residual*log_residual))))
    return dict(models=models,range=[15,50],correlation_penultimate_gap=float(np.corrcoef(c,gaps)[0,1]))


def spectral29(archives):
    old25=archives['Run25'];old26=archives['Run26']['A1'];old27=archives['Run27'];old28=archives['Run28']
    gamma=old26['gamma'];fresh=r27.v27_heat(r26.crit_heat_raw26(),0,53)
    assert old25['A2']['extra_xi']==gamma['xi']
    source_sha=r21.sha21(r21.json21(gamma['xi']))
    assert source_sha==old27['A_velocity']['archived_moment_sha256']
    assert r21.sha21(r21.json21(gamma))==old28['A_stieltjes']['original_gamma_sha256']
    for pos,iv in enumerate(gamma['xi']):assert r27.v27_overlaps(fresh[pos],tuple(map(Fraction,iv)))
    families={}
    root_count=step_count=trace_count=0
    for name,data in gamma.items():
        g=[tuple(map(Fraction,v)) for v in data]
        if name=='xi':sg=g+fresh[len(g):];g=fresh
        else:sg=g
        rows=sp29_family(g,sg,50 if name=='xi' else 16,35 if name=='xi' else min(16,len(g)-3))
        old_roots=old27['A_velocity']['families'][name];old_steps=old28['A_stieltjes']['families'][name]
        root_projection=[{k:rr[k] for k in ('d','s','rho')} for rr in old_roots]
        root_rep=[{k:rr[k] for k in ('d','s','rho')} for rr in rows[:len(old_roots)]]
        assert r21.json21(root_projection)==r21.json21(root_rep)
        cf_projection=[rr['c'] for rr in old_steps]
        cf_rep=[rr['c'] for rr in rows[:len(old_steps)]]
        assert r21.json21(cf_projection)==r21.json21(cf_rep)
        root_count+=sum(rr['d'] for rr in rows);step_count+=sum(len(rr['c']) for rr in rows)
        trace_count+=sum('trace' in rr for rr in rows)
        families[name]=dict(degrees=rows,root_intersection_sha256=r21.sha21(r21.json21(root_rep)),
                            fraction_intersection_sha256=r21.sha21(r21.json21(cf_rep)))
    xi=families['xi']['degrees']
    for rec in old28['A_ladder']['rows']:
        computed=tuple(map(Fraction,xi[rec['d']-1]['A'][rec['k']-1]))
        assert r27.v27_overlaps(computed,tuple(map(Fraction,rec['A'])))
    allrows=[row for family in families.values() for row in family['degrees']]
    def rising(key,rs):
        return all(Fraction(a[key][1])<Fraction(b[key][0]) for a,b in zip(rs,rs[1:]))
    breaches=[row['d'] for row in xi if Fraction(row['dispersion'][0])>=Fraction(3,2)]
    assert root_count==1547 and step_count==3094
    return dict(families=families,fits=sp29_fits(xi),first_dispersion_at_least_three_halves=breaches[0] if breaches else None,
                traces=trace_count,checks=dict(all_root_sign_brackets=root_count==1547,all_steps=step_count==3094,
                       pde_and_rootfree_traces=trace_count>=35,prior_projection_digests=True,upper_Hermite_replay=True),
                gates=dict(velocities_inside_unit_interval=all(0<Fraction(lo)<=Fraction(hi)<1 for row in allrows for lo,hi in row['rho']),
                           all_fraction_steps_strict=all(Fraction(lo)>0 for row in allrows for lo,hi in row['c']),
                           xi_leftmost_peak=all(row['kstar']==1 for row in xi),
                           xi_penultimate_is_minimum_higher=all(row['higher_argmin']==2*row['d']-1 for row in xi[1:]),
                           xi_min_even_strictly_grows=rising('min_even',xi),
                           xi_min_velocity_gap_strictly_grows=rising('min_gap',xi),
                           xi_dispersion_below_three_halves=all(Fraction(r['dispersion'][1])<Fraction(3,2) for r in xi)))


def spectral_tables29(data):
    fmt=lambda v:format(float(v[0]),'.7g')
    lines=['## A1. Velocity dispersion and S-fraction ordering','',
           'All reported intervals use the original x coordinate. The receipt gives every negative root, velocity, ordered list of S-fraction indices, and the signed adjacent-polynomial amplitude at all roots. For ξ this is the upper Hermite integral A. Dividing by (2d+1)(2d)!/d! removes its known factorial normalization. Each prior root–velocity and fraction projection was reproduced byte for byte.','',
           '| Family | d | Mean ρ | Max ρ | Min gap | Max/mean | M₂ | M₄ | CV | Penultimate | Min even | Penultimate/gap | A at k=1 |',
           '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for f,group in data['families'].items():
        for r in group['degrees']:
            keys=['mean','max_rho','min_gap','dispersion','m2','m4','cv','penultimate','min_even','penultimate_over_gap','A']
            cells=[fmt(r[k][0] if k=='A' else r[k]) if r[k] else '—' for k in keys]
            lines.append('| '+' | '.join([f,str(r['d'])]+cells)+' |')
    first=data['first_dispersion_at_least_three_halves']
    crossing='The ξ dispersion stays below 1.5 throughout the measured degrees.' if first is None else 'The first measured ξ degree with dispersion at least 1.5 is '+str(first)+'.'
    xi=data['families']['xi']['degrees']
    solved=[r['d'] for r in xi if 'centered_max_upper' in r and Fraction(r['centered_max_upper'][1])<1]
    lines+=['','M₁ equals the mean and M∞ equals the maximum. '+crossing+' The degree-15..50 Pearson correlation between the penultimate step and the minimum velocity gap is '+format(data['fits']['correlation_penultimate_gap'],'.8g')+'. At degree 50 the smallest absolute upper Hermite amplitude occurs at k='+str(xi[-1]['min_absolute_A_k'])+'; at k=1 its factorial-normalized magnitude reaches '+fmt(xi[-1]['A_without_factorial'][0])+'. These fits describe the sampled degrees.','',
            '| Model | Intercept | Slope | RMS in original units | Log RMS |','|---|---:|---:|---:|---:|']
    for k,r in data['fits']['models'].items():
        lines.append('| '+k+' | '+' | '.join(format(r[v],'.7g') for v in ('intercept','slope','rms_original','rms_log'))+' |')
    lines+=['','## A2. Coefficient-only squared-residue traces','',
            'Writing D=∂λ+4∂x and Jₙ=J(d,n), binomial coefficient comparison gives D Jₙ=(4d+4n+2)Jₙ₊₁. Applying the rule twice gives D²J₀=(4d+2)(4d+6)J₂, also checked directly coefficient by coefficient. Thus D² log|J₀|=(4d+2)(4d+6)J₂/J₀−(4d+2)²(J₁/J₀)² away from roots. At a simple moving root sₖ, its double-pole coefficient is both −(4−ṡₖ)² and −(4d+2)²wₖ². This identifies the trace of squared velocity gaps.',
            '',
            'Let tₖ=−sₖ/R and let Pᵢ denote the monic Jacobi polynomials of the residue measure in t. Compute the unweighted Newton sums of the monic denominator. They give Gᵢⱼ=ΣₖPᵢ(tₖ)Pⱼ(tₖ) by polynomial multiplication. Orthogonality gives bᵢ=ΣₖwₖPᵢ(tₖ)=c₁ at i=0 and zero elsewhere. The square evaluation matrix of the Pᵢ is invertible, so bᵀG⁻¹b=Σₖwₖ². Reverse interval elimination gives c₁² divided by the final scalar Schur complement. This calculation uses only coefficient data. It keeps every S-fraction step, including the penultimate step in the last subdiagonal. Entry at Laurent order two of the squared quotient also contains cross-pole terms, so simply squaring the mass would give a different statistic.',
            '',
            'Writing f=d+1/2, the resulting variance is f²[(Σw²)/d−(c₁/d)²]. The first weighted location comes from Laurent division. The residue of J(d,2)/J(d,0) summed over all poles is d[γ(d+1)/γ(d)−γ(d−1)γ(d+2)/γ(d)²], which independently equals ΣwₖJ(d,2)(sₖ)/J(d,1)(sₖ). Every trace was checked against isolated-root evaluations. The root-free centered upper bound is strictly below 1 at ξ degrees '+', '.join(map(str,solved))+'. The table compares the RMS with the actual maximum and gives the two upper bounds.','',
            '| Family | d | Sum w² | Weighted location | Mixed shift-two trace | RMS | Max/RMS | √(sum ρ²) | Mean + √((d−1)Var) |','|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    for f,group in data['families'].items():
        for r in group['degrees']:
            if 'trace' not in r:continue
            t=r['trace'];v=[t['squared_mass'],t['weighted_location'],t['mixed_shift2'],t['rms'],r['max_over_rootfree_rms'],t['sqrt_total'],r['centered_max_upper']]
            lines.append('| '+f+' | '+str(r['d'])+' | '+' | '.join(fmt(a) for a in v)+' |')
    return lines

# CRESCENT29

def _crsign29(iv):
    if iv[0]>0:return 1
    if iv[1]<0:return -1
    raise ArithmeticError('indeterminate sign in crescent certificate')


def _crfrac29(g,d):
    # Signed S-steps, with the mass included as c_1. Neither the injected moments
    # nor the incomplete remainders may be assumed positive.
    norm=[r27.v27_div(v,g[d]) for v in g[:d+2]]
    norm[d]=(Fraction(1),Fraction(1))
    R=1
    while R<max(map(abs,norm[d-1])):R+=R
    one,zero=r28._ST1,r28._ST0
    p=[];q=[one];scale=1
    for j in range(d):
        ev=norm[d-1-j]
        cv=r27.v27_add(norm[d-j],r27.v27_scale(-1,r27.v27_mul(norm[d+1],ev)))
        f=math.comb(d,j+1)*(-1 if j%2 else 1)
        p.append(r28._stbox(r27.v27_scale(Fraction(f,scale),cv)))
        scale*=R
        q.append(r28._stbox(r27.v27_scale(Fraction(-f,scale),ev)))
    def divide(x,y):
        if _crsign29(y)<0:return r28._stdiv(r28._stscale(x,-1),r28._stscale(y,-1))
        return r28._stdiv(x,y)
    c=[p[0]];_crsign29(c[0])
    a=[one]+[divide(x,c[0]) for x in p[1:]];b=q
    for j in range(1,2*d):
        delta=[r28._stsub(a[i] if i<len(a) else zero,b[i] if i<len(b) else zero)
               for i in range(1,max(len(a),len(b)))]
        lead=delta[0];_crsign29(lead);c.append(lead)
        a,b=[one]+[divide(x,lead) for x in delta[1:]],a
    assert a==b==[one]
    num=[one];den=[one]
    for step in reversed(c[1:]):
        nd=list(den)+[zero]*max(0,len(num)+1-len(den))
        for j,x in enumerate(num,1):
            nd[j]=r28._stsub(nd[j],r28._stmul(step,x))
        num,den=den,nd
    assert all(r28._stmeet(x,y) for x,y in zip(q,den,strict=True))
    assert all(r28._stmeet(x,r28._stmul(c[0],y)) for x,y in zip(p,num,strict=True))
    return [c[0]]+[r28._stscale(x,R) for x in c[1:]]


def _crsignroots29(co, previous):
    # Reciprocal polynomial R_d(v)=v^d J_d(1/v) has R'_d=d R_(d-1).
    # Every genuine critical value is enclosed; extrema with equal signs leave
    # an empty interval, even if a preceding polynomial already had nonreal roots.
    Q=r26._CQ26;B=r26._CB26
    mid=[(a+b)//2 for a,b in co];der=[i*a for i,a in enumerate(mid) if i]
    hi=2+max((max(map(abs,iv))+co[-1][0]-1)//co[-1][0] for iv in co[:-1])
    hi=max(hi,2+max((max(abs(a),abs(b))//Q for a,b in previous),default=0))
    edges=[(-hi*Q,-hi*Q)]+previous+[(hi*Q,hi*Q)]
    signs=[_crsign29(r26.crit_eval26(co,a,b)) for a,b in edges]
    assert signs[0]==(-1 if (len(co)-1)%2 else 1) and signs[-1]==1
    nodes=[(a+b)//2 for a,b in edges]
    def val(pol,x):
        a=pol[-1]
        for v in pol[-2::-1]:a=v+((a*x)>>B)
        return a
    roots=[]
    for left,right,sg,sh in zip(nodes,nodes[1:],signs,signs[1:]):
        if sg==sh:continue
        l,h=left,right;x=(l+h)//2
        for j in range(420):
            y=val(mid,x);v=val(der,x)
            if (y>0)==(sg==1):l=x
            else:h=x
            nex=x-y*Q//v if v else (l+h)//2
            if (j>=3 and abs(nex-x)<=2) or h-l<=4:
                center=x if h-l>4 else (l+h)//2
                pad=8
                while pad<(1<<130):
                    a,b=center-pad,center+pad
                    if a<=left or b>=right:break
                    lo=r26.crit_eval26(co,a);up=r26.crit_eval26(co,b)
                    if min(sg*i for i in lo)>0 and min(sh*i for i in up)>0:break
                    pad+=pad
                assert pad<(1<<130) and left<a<b<right and a*b>0
                assert _crsign29(r26.crit_eval26(co,a))==sg and _crsign29(r26.crit_eval26(co,b))==sh
                roots.append((a,b));break
            x=nex if j>=3 and l<nex<h else (l+h)//2
        else:raise ArithmeticError('reciprocal critical-point root isolation failed')
    return roots,signs


def _crcontrol29(g,alpha,beta):
    mod=[]
    for k,iv in enumerate(g):
        v=iv
        if k:v=r27.v27_add(v,r27.v27_scale(alpha*k,g[k-1]))
        if k>1:v=r27.v27_add(v,r27.v27_scale(beta*k*(k-1),g[k-2]))
        mod.append(v)
    rows=[];prev=[];Q=r26._CQ26;S=r26._CS26
    for d in range(1,36):
        def pol(shift,heat=False):
            coef=[]
            for j in range(d+1):
                f=S*math.comb(d,j)*((4*j+2) if heat else 1)
                a,b=mod[j+shift]
                coef.append((math.floor(f*a),math.ceil(f*b)))
            return list(reversed(coef))
        co=pol(0)
        prev,signs=_crsignroots29(co,prev)
        der=r27.v27_diff(co);shift=pol(1);heat=pol(1,True)
        spe=[]
        for a,b in prev:
            iv=Fraction(a,Q),Fraction(b,Q)
            sq=r27.v27_mul(iv,iv)
            dv=r26.crit_eval26(der,a,b)
            denom=r27.v27_mul(sq,dv)
            # R_1/(v²R') gives minus the pole residue, while the heat derivative
            # evaluated in the reciprocal chart gives the independent velocity.
            negw=r27.v27_div(r26.crit_eval26(shift,a,b),denom)
            rho=r27.v27_scale(Fraction(1,4),r27.v27_div(r26.crit_eval26(heat,a,b),denom))
            alt=r27.v27_add((1,1),r27.v27_scale(Fraction(2*d+1,2),negw))
            assert r27.v27_overlaps(rho,alt)
            rho=max(alt[0],rho[0]),min(alt[1],rho[1])
            _crsign29(rho);_crsign29((rho[0]-1,rho[1]-1))
            sx=1/iv[1],1/iv[0]
            spe.append((sx,rho))
        spe.sort()
        c=_crfrac29(mod,d)
        sig=[_crsign29(v) for v in c]
        # Independent exact linear control: s=−g0/g1, c2=−s, c1=1−g0*g2/g1².
        if d==1:
            inverse=r27.v27_div(mod[0],mod[1])
            mass=r27.v27_add((1,1),r27.v27_scale(-1,r27.v27_div(r27.v27_mul(mod[0],mod[2]),r27.v27_mul(mod[1],mod[1]))))
            assert r27.v27_overlaps(spe[0][0],r27.v27_scale(-1,inverse))
            assert r28._stmeet(c[0],r28._stbox(mass)) and r28._stmeet(c[1],r28._stbox(inverse))
        negative=sum(x[1]<0 for x,v in spe);positive=len(spe)-negative
        nr=d-len(spe);assert nr%2==0
        fmt=lambda v:r26._i26_out(v,27)
        rows.append(dict(d=d,negative_real=negative,positive_real=positive,nonreal=nr,
                         root_intervals=[fmt(x) for x,v in spe],rho=[fmt(v) for x,v in spe],
                         reciprocal_critical_signs=signs,
                         negative_velocity_indices=[i for i,(x,v) in enumerate(spe,1) if v[1]<0],
                         upper_alarm_indices=[i for i,(x,v) in enumerate(spe,1) if v[0]>1],
                         c=[r28._stshow(v) for v in c],
                         negative_steps=[i for i,v in enumerate(sig,1) if v<0]))
    def first(pred):
        return next((r['d'] for r in rows if pred(r)),None)
    return dict(alpha=str(alpha),beta=str(beta),degrees=rows,
                first_c=first(lambda r:r['negative_steps']),
                first_rho_above_one=first(lambda r:r['upper_alarm_indices']),
                first_rho_negative=first(lambda r:r['negative_velocity_indices']),
                first_nonnegative_root=first(lambda r:r['positive_real']),
                first_nonreal_root=first(lambda r:r['nonreal']),
                first_velocity_or_location=first(lambda r:r['upper_alarm_indices'] or r['positive_real'] or r['nonreal']),
                negative_velocity_count=sum(len(r['negative_velocity_indices']) for r in rows),
                real_velocity_count=sum(len(r['rho']) for r in rows),
                nonreal_root_count=sum(r['nonreal'] for r in rows),
                negative_c_count=sum(len(r['negative_steps']) for r in rows))


def crescent29(archives):
    bank=[tuple(map(Fraction,v)) for v in archives['Run25']['A2']['extra_xi']]
    assert bank==[tuple(map(Fraction,v)) for v in archives['Run26']['A1']['gamma']['xi']]
    base=bank[:37]
    controls=[('on_seam',2,0),('quartet_1',1,Fraction(1,2)),('quartet_2',2,Fraction(1,2)),
              ('quartet_3',3,1),('real_axis',0,2)]
    results={}
    for tag,t0,delta in controls:
        t2=t0*t0;dd=delta*delta
        if not delta:a,b=Fraction(1,t2),Fraction(0)
        elif not t0:a,b=Fraction(-1,dd),Fraction(0)
        else:
            norm=t2+dd
            a=Fraction(2*(t2-dd),norm*norm);b=Fraction(1,norm*norm)
            assert a*a<4*b
        result=_crcontrol29(base,a,b)
        result.update(t0=str(t0),delta=str(delta))
        results[tag]=result
    on=results['on_seam'];off=[v for k,v in results.items() if k!='on_seam']
    return dict(controls=results,
                checks=dict(all_175_degree_controls=len(results)==5 and all(len(v['degrees'])==35 for v in results.values()),
                            signed_continuants_reconstructed=True,all_real_root_counts_certified=True,
                            all_real_velocities_independently_match_residues=True,
                            five_linear_roots_and_sfrac_closed_form=True),
                gates=dict(on_seam_positive_steps_and_negative_simple_roots=on['first_c'] is None and
                           on['first_nonnegative_root'] is None and on['first_nonreal_root'] is None,
                           on_seam_all_velocities_strictly_between_zero_and_one=on['negative_velocity_count']==0 and on['first_rho_above_one'] is None,
                           all_four_off_seam_controls_detected=all(v['first_c'] and v['first_velocity_or_location'] for v in off),
                           all_first_bad_steps_penultimate=all(
                               v['degrees'][v['first_c']-1]['negative_steps'][0]==2*v['first_c']-1 for v in off if v['first_c'])))


def crescent_tables29(a):
    lines=['## Five real crescent controls', '',
           'For the three quartets, the injected factor in the generating variable x is 1+αx+βx², with α²<4β. The on-seam and real-axis controls use the single quadratic factors 1−t²/4 and 1+t²/4 respectively in the original height variable. Their normalized moments follow by multiplying the entire series coefficient-by-coefficient. Velocities use the heat evolution of that transformed kernel. Holding the injected factor fixed during heat flow would define a different derivative.','',
           'The reciprocal polynomial R_d(v)=vᵈJ(d,0)(1/v) satisfies R′_d=dR_(d−1). All its real critical points come from the preceding finite row. Their certified critical-value signs, together with both Cauchy endpoints, count and isolate every real simple root by monotonicity. The remaining degree counts nonreal roots with multiplicity. Directed Horner brackets certify each real velocity from its heat derivative and independently from its pole residue. This includes positive real roots, using the signed derivative definition. For degrees with nonreal roots, speed statistics refer only to the real roots. Signed S-fraction extraction permits negative divisors and reconstructs both polynomials with backward continuants. All steps were separated from zero, so each first failure below is strictly negative.','',
           '| Control (t₀,δ) | α | β | First c<0 (d,j) | First ρ>1 (d,k) | First nonreal d | First positive-root d | First ρ<0 (d,k) | Negative speeds / real speeds |',
           '|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    def dx(v,key,cell):
        d=v[key]
        return '—' if d is None else f"{d},{v['degrees'][d-1][cell][0]}"
    for name,v in a['controls'].items():
        lines.append('| '+' | '.join(map(str,[f"{name} ({v['t0']},{v['delta']})",v['alpha'],v['beta'],
                     dx(v,'first_c','negative_steps'),dx(v,'first_rho_above_one','upper_alarm_indices'),
                     v['first_nonreal_root'] or '—',v['first_nonnegative_root'] or '—',
                     dx(v,'first_rho_negative','negative_velocity_indices'),
                     f"{v['negative_velocity_count']}/{v['real_velocity_count']}"]))+' |')
    on=a['controls']['on_seam'];lo,hi=on['degrees'][0]['rho'][0]
    lines+=['',f"The on-seam d=1 speed lies in [{lo}, {hi}]. A negative speed leaves the strict upper barrier intact. At d=1 the identity is ρ=1−3c₁/2, so positive c₁ alone gives no positive lower bound on ρ. Across the 35 on-seam degrees the test finds {on['negative_velocity_count']} negative speeds. The receipt encloses each real root, each real velocity and every signed continued-fraction step through degree 35.",'',
            'There is also an all-degree consequence for these modified sequences. A nonreal root of R_d forces at least one nonreal root of every higher R_m, because differentiation preserves real-rootedness and repeated differentiation of R_m recovers R_d up to a positive scalar. Thus each quartet persists beyond its first certified nonreal degree. For the real-axis pair the transformed γ₀ is positive and γ₁ is negative, so the coefficient dγ₁ of x in every J(d,0) is negative. A polynomial with positive constant and all roots strictly negative has all coefficients positive. This excludes all-negative support in every degree of that control. These implications do not fix the velocity of each remaining real root at higher untested degrees.', '']
    return lines

# SPECIES29
@lru_cache(maxsize=None)
def _product_chart29(y,D):
    primes=tuple(p for p in r27.alphabet27(y) if p>19)
    ds=[(0,1,1)]
    for j,p in enumerate(primes):
        ds.extend([(m|(1<<j),v*p,f*(p-1)) for m,v,f in ds if v<=D//p])
    # All squarefree support totients divide B. No shared-factor computations are needed.
    B=math.prod(p-1 for p in primes); A=sum(B//f for m,v,f in ds)
    lam={};vals={0:1}
    for m,v,f in ds:
        num=sum(B//(f*g) for h,w,g in ds if not m&h and w<=D//v)
        lam[m]=(-1 if m.bit_count()%2 else 1)*v*num
        vals[m]=v
    assert lam[0]==A
    coeff={}
    for i,(m,v,_) in enumerate(ds):
        for h,w,_ in ds[:i+1]:
            key=m|h
            if key not in vals:
                vals[key]=math.prod(p for j,p in enumerate(primes) if (1<<j)&key)
            coeff[key]=coeff.get(key,0)+(1 if m==h else 2)*lam[m]*lam[h]
    square={vals[m]:v for m,v in coeff.items() if v}
    W=math.prod(primes);den=A*A
    assert Fraction(sum(c*(W//v) for v,c in square.items()),W*den)==Fraction(B,A)
    return A,lam,square


def _product_carrier29(n,ps):
    q,a,b=r28._sb_clip28(n,ps)
    starts=np.r_[np.int64(0),(b-a).cumsum()[:-1]]
    owner=np.repeat(np.arange(len(q),dtype=np.int32),b-a)
    u=a[owner]-starts[owner]+np.arange(1,len(owner)+1,dtype=np.int64)
    for p in (2,3,5,7,11,13,17,19):
        keep=b_pulse_z(u,p)==0
        owner,u=owner[keep],u[keep]
    return q,a,b,owner,u


def _product_pre_row29(row,ps):
    n=row['N'];z=row['z'];q,a,b,oi,u=_product_carrier29(n,ps)
    ys=sorted({d['y'] for d in row['rungs'].values()});alphabet=[int(p) for p in ps if 19<p<=z]
    mask=np.zeros(len(u),np.uint32);total=np.zeros(len(u),np.int16);rungdata={}
    assert sum(p<=ys[-1] for p in alphabet)<=32
    for i,p in enumerate(alphabet):
        hit=np.asarray(b_pulse_z(u,p),dtype=np.int16)
        if p<=ys[-1]:mask|=hit.astype(np.uint32)<<i
        total+=hit
        if p in ys:rungdata[p]=mask.copy(),total.copy()
    obs=np.bincount(oi[total==0],minlength=len(q))
    assert int(obs.sum())==row['D']
    result={};saved={}
    for tag,rung in row['rungs'].items():
        y=rung['y'];head,k0=rungdata[y]
        last=alphabet.index(y)
        top_hit=(head&(1<<last))!=0
        assert last<32 and np.array_equal(top_hit,(u//y)*y==u)
        if y==139:assert last==25 and np.any(top_hit)
        k=total-k0
        beta=(k-1)*(k-2)//2
        assert np.all(beta>=0)
        direct=np.bincount(oi,(beta*(head==0)).astype(np.int64),minlength=len(q)).astype(np.int64)
        assert np.all(direct>=obs) and int(direct.sum())==rung['upper'] and r27.compressed27(direct)==rung['source_hash']
        assert rung['true']==int(obs.sum()) and int((direct-obs).sum())==rung['excess']
        choose=(head!=0)&(beta>0)
        cells=head[choose];order=oi[choose].tolist();depth=beta[choose].tolist()
        ids,reverse=np.unique(cells,return_inverse=True);where=reverse.tolist()
        models={};vects={}
        for D in (300,1000):
            A,lam,square=_product_chart29(y,D);den=A*A
            lookup=[]
            for h in ids.tolist():
                hit=sum(v for m,v in lam.items() if (m&h)==m)
                lookup.append(hit*hit)
            extra=[0]*len(q)
            for j,m,kval in zip(order,where,depth,strict=True):extra[j]+=lookup[m]*kval
            assert min(extra)>=0
            v=[den*int(h)+e for h,e in zip(direct,extra,strict=True)]
            numer=sum(v);upper=Fraction(numer,den);excess=Fraction(sum(extra),den)
            assert upper==excess+rung['upper']
            unit=max(1,(max(v).bit_length()+7)//8)
            sha=hashlib.sha256(b''.join(x.to_bytes(unit,'little') for x in v)).hexdigest()
            models[str(D)]=dict(upper=str(upper),excess_over_O1=str(excess),source_count=len(q),positive_excess_sources=sum(x>0 for x in extra),
                maximum_source_excess=str(Fraction(max(extra),den)),source_hash=sha,numerator_bytes=unit,denominator=den,
                zero_credit_floor=row['T']-math.floor(upper),rational_credit_floor=row['T']+row['credit']-math.floor(upper),
                exact_credit_floor=row['T']+row['C']-math.floor(upper),allowed_divisors=len(lam),union_divisors=len(square))
            if n in (14400,161615,250000,500000):vects[str(D)]=v
        result[tag]=dict(y=y,ell=rung['ell'],highest_tail_bit=last,highest_tail_hits=int(top_hit.sum()),true=int(obs.sum()),
                         O1=rung['upper'],source_hash=r27.compressed27(direct),models=models)
        if n in (14400,161615,250000,500000):saved[tag]=(direct,obs,vects)
    return result,saved


def product_pre29(rows,ps):
    public={};temp={}
    for row in rows:
        n=row['N']
        if n<100000 and n!=14400:continue
        info,saved=_product_pre_row29(row,ps);public[str(n)]=info
        if saved:temp[n]=saved
    assert len(public)==49 and len(temp)==4
    return dict(rows=public),temp


def _product_factors29(values,y,ps):
    # Full independent LPF-ordered trial division through the square of the remaining cofactor.
    u,index=np.unique(values,return_inverse=True)
    work=u.copy();fac=np.ones((len(u),4),np.int64);nfac=np.zeros(len(u),np.int8)
    history=np.arange(len(u))
    for p0 in ps[ps.searchsorted(y,'right'):ps.searchsorted(math.isqrt(int(u.max())),'right')]:
        p=int(p0);history=history[work[history]>=p*p]
        if not len(history):break
        hits=history[b_pulse_z(work[history],p)!=0]
        while len(hits):
            assert np.all(nfac[hits]<4)
            fac[hits,nfac[hits]]=p;nfac[hits]+=1;work[hits]//=p
            hits=hits[b_pulse_z(work[hits],p)!=0]
    remaining=np.flatnonzero(work>1)
    assert np.all(nfac[remaining]<4)
    fac[remaining,nfac[remaining]]=work[remaining]
    assert np.array_equal(np.prod(fac,axis=1),u) and np.all((fac[:,1:]==1)|(fac[:,1:]>=fac[:,:-1]))
    return fac[index]


def _species_key29(c):
    def decode(h):
        return [j for j in range(1,5) for _ in range((h//(1,5,25,125)[j-1])%5)]
    inner=decode(c%625);outer=decode(c//625);total=inner+outer
    if sum(total)==1:name='prime'
    elif sum(total)==2:name='P-2' if len(total)==2 else 'SQ-1'
    elif sum(total)==3:name={1:'C-1',2:'SQ-1·P-1',3:'P-3'}[len(total)]
    else:name='Ω=4'
    return dict(species=name,middle=inner,outer=outer,RSC=dict(k=total.count(1),j=total.count(2)+total.count(4),
        j0=total.count(2)+total.count(4),ell=total.count(3),c0=total.count(3),shared=0,B=total.count(2)+2*total.count(4)))


def _product_species29(row,ps,saved):
    n=row['N'];z=row['z'];q,a,b=r28._sb_clip28(n,ps)
    # Rebuild every clip independently from the first and last quotients, retaining copies once per q.
    end=(b-a).cumsum();pos=np.arange(int(end[-1]),dtype=np.int64)
    own=end.searchsorted(pos,side='right');u=b[own]-(end[own]-1-pos)
    y0=min(v['y'] for v in row['rungs'].values())
    for p in ps[:ps.searchsorted(y0,'right')]:
        clear=(u//p)*p!=u;u,own=u[clear],own[clear]
    factors=_product_factors29(u,y0,ps);out={}
    for tag,rung in row['rungs'].items():
        y=rung['y'];ell=rung['ell'];keep=factors[:,0]>y;f=factors[keep];src=own[keep];physical=u[keep]
        multiplicity=(f!=1).sum(axis=1)
        mid=np.zeros(len(f),np.int16);outer=mid.copy();count=mid.copy()
        R=np.ones(len(f),dtype=np.int64);S=R.copy();C=R.copy()
        for j in range(4):
            p=f[:,j];start=p>1
            if j:start&=f[:,j-1]!=p
            degree=(f==p[:,None]).sum(axis=1)
            weight=np.asarray((0,1,5,25,125))[degree]*start
            inside=p<=z
            mid+=weight*inside;outer+=weight*~inside;count+=start*inside
            for v,op in ((1,R),(2,S),(3,C),(4,S)):
                mask=start&(degree==v);op[mask]*=p[mask]
                if v==4:op[mask]*=p[mask]
        assert np.array_equal(R*S*S*C*C*C,physical)
        keys=mid.astype(np.int32)+625*outer.astype(np.int32)
        true=np.bincount(src[count==0],minlength=len(q))
        assert np.array_equal(true,saved[tag][1])
        three=np.bincount(src[count==3],minlength=len(q));four=np.bincount(src[count==4],minlength=len(q))
        assert np.array_equal(three+3*four,saved[tag][0]-true)
        if tag=='3/8':
            assert np.all(multiplicity<=3)
            assert np.array_equal(count==3,(multiplicity==3)&(mid==3)&(outer==0))
        else:assert np.all(multiplicity<=4)
        upper=n*n+2*n;cutoff=upper//(ell*ell*ell)
        assert np.all(q[src[count>=3]]<=cutoff)
        if np.any(multiplicity==4):assert np.all(q[src[multiplicity==4]]<=upper//(ell*ell*ell*ell))
        ids,indexes,masses=np.unique(keys,return_index=True,return_counts=True);groups=[]
        for code,j,mass in zip(ids.tolist(),indexes.tolist(),masses.tolist(),strict=True):
            v=_species_key29(code);v.update(count=mass,code=code,witness=[int(q[src[j]]),int(physical[j]),[int(x) for x in f[j] if x>1]],
                RSC_value=[int(R[j]),int(S[j]),int(C[j])])
            groups.append(v)
        assert sum(g['count'] for g in groups)==len(f)
        out[tag]=dict(groups=groups,rough_addresses=len(f),composite_addresses=int((multiplicity>=2).sum()),
            z_rough_composites=int(np.sum((multiplicity>=2)&(count==0))),pure_middle_triples=int(np.sum((mid==3)&(outer==0))),
            three_middle=int(three.sum()),four_middle=int(four.sum()),omega_four=int(np.sum(multiplicity==4)),
            pure_three_max_q=cutoff,four_max_q=upper//(ell*ell*ell*ell),sources=len(q),
            O1_hash=r27.compressed27(true+three+3*four),zero_source_residuals=len(q))
    return out


def _product_floor29(row,ps,saved):
    n=row['N'];q,a,b=r28._sb_clip28(n,ps);L=r24._macro_fold(n);U=L+2*n
    out={};core=19
    for tag,rung in row['rungs'].items():
        y=rung['y'];mid=[int(p) for p in ps[ps.searchsorted(y,'right'):ps.searchsorted(row['z'],'right')]]
        rs=[(1,1)]+[(p,-1) for p in mid]+[(p*t,1) for p,t in combinations(mid,2)]
        rs.sort();rv=np.array([v for v,sgn in rs]);sg=np.array([sgn for v,sgn in rs])
        aux=n==14400
        chosen=list(range(len(q))) if aux else sorted({0,len(q)//2,len(q)-1})
        for D in (300,1000):
            A,lam,square=_product_chart29(y,D);scores=saved[tag][2][str(D)]
            if aux:
                # Every nonzero physical term in M=q times core divisor times union times middle divisor.
                # Count physical floors, retaining q; discard a modulus only when its upper floor is zero.
                coreterms=[(1,1)]
                for p in r27.alphabet27(core):coreterms += [(v*p,-s) for v,s in coreterms]
                by_div={}
                for h,w in square.items():
                    for c,s in coreterms:
                        scale=h*c;limit=int(rv.searchsorted(int(b[0])//scale,'right'))
                        for t,sign in rs[:limit]:
                            v=scale*t;by_div[v]=by_div.get(v,0)+w*s*sign
                got=np.zeros(len(q),dtype=object)
                for v,w in sorted(by_div.items()):
                    stop=int(q.searchsorted(U//v,'right'));M=q[:stop]*v
                    raw=U//M-L//M;hits=np.flatnonzero(raw)
                    got[hits]+=w*raw[hits].astype(object)
                assert got.tolist()==scores
                pairs=sum(int(q.searchsorted(U//v,'right')) for v in by_div)
                out[tag+'_'+str(D)]=dict(q_count=len(q),divisors=len(by_div),active_q_divisor_terms=pairs,all_core_subsets=True)
            else:
                selected=[]
                for idx in chosen:
                    source=int(q[idx]);vmax=int(b[idx]);value=0;terms=0
                    for h,w in square.items():
                        stop=int(rv.searchsorted(vmax//h,'right'))
                        if not stop:continue
                        M=source*h*rv[:stop]
                        spans=r26.floor_rank26(19,U//M)-r26.floor_rank26(19,L//M)
                        value+=w*int(np.dot(spans,sg[:stop]));terms+=stop
                    assert value==scores[idx]
                    selected.append([source,terms,str(Fraction(value,A*A))])
                out[tag+'_'+str(D)]=dict(q_count=len(selected),selected=selected,all_core_subsets=True)
    return out


def product_post29(pre,rows,ps,transient):
    controls={}
    for row in rows:
        n=row['N']
        if n in transient:
            controls[str(n)]=dict(species=_product_species29(row,ps,transient[n]),floor=_product_floor29(row,ps,transient[n]))
    gates={}
    for tag in ('7/20','3/8'):
        for level in ('300','1000'):
            high=[v[tag]['models'][level] for n,v in pre['rows'].items() if n!='14400']
            for code,name in [('ZERO','zero_credit_floor'),('RATIONAL','rational_credit_floor'),('EXACT','exact_credit_floor')]:
                gates[f'{tag}_{level}_{code}_ALL_48']=all(v[name]>0 for v in high)
    return dict(controls=controls,gates=gates,checks={'every_flagship_factorized':len(controls)==4,
         'sourcewise_majorants':len(pre['rows'])==49,'full_auxiliary_literal_floor_sums':len(controls['14400']['floor'])==4,
         'all_flagship_species_reconstruct_sources':all(g['sources']==g['zero_source_residuals'] for v in controls.values() for g in v['species'].values())})


def product_tables29(pre,post):
    out=['### Anchored Selberg product and credit floors','',
         'The exact 19# core and the two prime alphabets (19,y] and (y,z] act on the same earlier cofactor. The optimal divisors on the first alphabet have the d/φ(d) normalization. On a y-rough address their sum is one. On every other core-clear address the excess over O1 is the nonnegative Selberg square times (k−1)(k−2)/2. Exact numerators were accumulated separately for every q and verified against the source-level O1 and z-rough counts. Integer floors round T+credit−U upward.',
         '','| Rung | Level | Zero-credit wins / 48 | Rational wins / 48 | Exact wins / 48 | Minimum floors (zero / rational / exact) | Largest O2−O1 |',
         '|---|---:|---:|---:|---:|---|---:|']
    for tag in ('7/20','3/8'):
        for D in ('300','1000'):
            v=[r[tag]['models'][D] for n,r in pre['rows'].items() if n!='14400']
            ks=('zero_credit_floor','rational_credit_floor','exact_credit_floor')
            wins=[str(sum(t[k]>0 for t in v)) for k in ks];floors=[str(min(t[k] for t in v)) for k in ks]
            gap=max(Fraction(t['excess_over_O1']) for t in v)
            out.append('| '+' | '.join([tag,D]+wins+[' / '.join(floors),format(float(gap),'.8f')])+' |')
    out+=['','### Indexed RSC factorization on the four control shells','',
          'Middle exponents belong to primes in (y,z] and outer exponents to primes above z. For example M=[2], O=[1] records a squared middle prime and one outer prime. M=[1], O=[2] has the repeated prime on the other side. Each entry counts physical (q,u) copies. Independent division through the square cutoff reconstructed R·S²·C³ at each address. The receipt records each observed exponent partition, its indexed RSC record, an explicit factorization witness, and the per-source reconstruction digest. The tables include prime cofactors and true z-rough composites. The residual column sums the weights at k=3 and k=4.',
          '','| N | Rung | y-rough copies | Composites | True z-rough composites | Pure middle triples | All k=3 | All k=4 | Ω=4 | Residual |',
          '|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    for n,v in post['controls'].items():
        for tag,r in v['species'].items():
            out.append('| '+' | '.join(map(str,[n,tag,r['rough_addresses'],r['composite_addresses'],r['z_rough_composites'],r['pure_middle_triples'],r['three_middle'],r['four_middle'],r['omega_four'],r['three_middle']+3*r['four_middle']]))+' |')
    pairs=sorted({(tuple(g['middle']),tuple(g['outer']),g['species']) for v in post['controls'].values() for r in v['species'].values() for g in r['groups']})
    order=[(n,tag) for n,v in post['controls'].items() for tag in v['species']]
    out+=['','| Species | Middle exponents | Outer exponents | '+' | '.join(f'{n} {tag}' for n,tag in order)+' |',
          '|---|---|---|'+'---:|'*len(order)]
    for m,o,name in pairs:
        x=[next((g['count'] for g in post['controls'][n]['species'][t]['groups'] if tuple(g['middle'])==m and tuple(g['outer'])==o),0) for n,t in order]
        out.append('| '+' | '.join(map(str,[name,list(m),list(o)]+x))+' |')
    return out


# SHELL29

RUNG29=('3/8','7/20')
TARGET29=(14400,161615,250000,500000)


def cutoff29(n,ps):
    """Select the actual stage prime, including the capped small-index branch."""
    z=math.isqrt(n)
    cap=r20.mul_int20(n+1,3)
    for p in ps:
        p=int(p)
        if p>z:
            y=z
            break
        if r20.mul_int20(p,8)>=cap:
            y=p
            break
    return {'3/8':y,'7/20':r27.y27(n)}


@lru_cache(maxsize=30)
def wheel_chart29(y,z):
    primes=r27.alphabet27(z)
    W=math.prod(primes)
    mid=tuple(p for p in primes if p>y)
    # Elementary symmetric sums of reciprocals of distinct middle primes.
    first=second=Fraction(0);rho=Fraction(1);steps=[]
    for p in primes:
        if p<=y:
            T=p*(p-1)//2;Q=T+T+p;F=(T+T+p-1)*p//2
            rho*=Fraction(F+F,Q*(p+1))
            steps.append([p,str(rho)])
        else:
            second+=first/p
            first+=Fraction(1,p)
    mass=rho*(1-first+second)
    assert mass>0 and W%mass.denominator==0
    return dict(primes=primes,mid=mid,period=W,mass=mass,numerator=(W//mass.denominator)*mass.numerator,
                y_density=str(rho),linear=str(first),quadratic=str(second),Euler=steps)


def catalogs29(y,z,cap,ps):
    """Independent product placement for exactly three/four distinct middle sources."""
    mid=wheel_chart29(y,z)['mid']
    triple=[];other=[];quad=[]
    for i,p in enumerate(mid):
        for j in range(i+1,len(mid)):
            s=mid[j];ps2=p*s
            if ps2*s>cap:break
            for k in range(j+1,len(mid)):
                t=mid[k];base=ps2*t
                if base>cap:break
                triple.append(base)
                top=cap//base
                if top<p and top<=z:continue
                other.extend(base*r for r in (p,s,t) if r<=top)
                if top>z:
                    other.extend(base*int(r) for r in ps[ps.searchsorted(z,'right'):ps.searchsorted(top,'right')])
                for r in mid[k+1:]:
                    if r>top:break
                    quad.append(base*r)
    vectors=[np.sort(np.asarray(c,np.int64)) for c in (triple,other,quad)]
    assert all(np.all(np.diff(c)>0) for c in vectors)
    return vectors


def block_groups29(start,end,raw,ps):
    units,_=r21._l21_slots()
    q=ps[raw[0]['q_slice'][0]:raw[-1]['q_slice'][1]]
    configs={ (y,r['z']) for r in raw for y in cutoff29(r['N'],ps).values()}
    core=min(19,min(y for y,z in configs))
    pool=r27.core_pool27(start,end,q,core,units)
    maxb=(r24._macro_fold(end)+2*end)//int(q[0])
    out={}
    for y,z in sorted(configs):
        ch=wheel_chart29(y,z)
        rough=pool
        for p in ch['primes']:
            if core<p<=y:rough=rough[b_pulse_z(rough,p)==0]
        k=np.zeros(len(rough),np.uint8)
        for p in ch['mid']:
            k+=np.asarray(b_pulse_z(rough,p),np.uint8)
        assert int(k.max(initial=0))<=4
        out[y,z]=([rough[k==i] for i in range(5)],catalogs29(y,z,maxb,ps))
    return out


def dense29(n,q,z):
    """On the dense support there cannot be three middle factors on either rung."""
    L=r24._macro_fold(n);H=2*n;U=L+H
    primes=r27.alphabet27(z);W=math.prod(primes)
    ds=r28.divisors28(primes,H//int(q[0]))
    signed=np.zeros_like(q); pairs=np.zeros_like(q);weights=[0];divs=[]
    for d,sg in ds:
        cut=int(q.searchsorted(H//d,'right'))
        M=q[:cut]*d
        lo,rem1=np.divmod(L,M);hi,rem2=np.divmod(U,M)
        jump=hi-lo
        assert np.all(jump>=1) and np.array_equal(rem1-rem2,M*jump-H)
        pairs[:cut]+=1;signed[:cut]+=sg*jump
        weights.append(weights[-1]+sg*(W//d))
        divs.append(d)
    matched=np.searchsorted(np.asarray(divs),H//q,'right')
    assert np.array_equal(matched,pairs)
    return int(signed.sum()),int(pairs.sum()),r27.compressed27(signed),matched,weights


def keyed_basis29(ledger,i,j,index,weights):
    P,S=ledger.basis(i,j)
    key=f'{ledger.primes[i]}-{ledger.primes[j-1]}'
    if key not in ledger.bases:ledger.bases[key]=[r28.blob28(P),r28.blob28(S)]
    num=ledger.weighted(i,j,index,weights)
    if num not in ledger.ids:
        ident=str(len(ledger.ids));ledger.ids[num]=ident;ledger.coefficients[ident]=r28.blob28(num)
    return P,S,num,[key,ledger.ids[num]]


def shellrow29(row,sp,ps,credit,pools,ledger):
    n=row['N'];z=row['z'];T=row['T'];C=sp['C']
    i,j=row['q_slice'];q=ps[i:j]
    L=r24._macro_fold(n);H=2*n;U=L+H
    assert U==r24._macro_fold(n+1)-1 and math.isqrt(U)==n
    q1,a,b=r28._sb_clip28(n,ps);assert np.array_equal(q1,q)
    fac=1;f=1
    while fac*(f+1)<=L:f+=1;fac*=f
    phase=r27.compressed27(np.column_stack((q,a,b,L-q*a,U-q*b)))
    dv,pairs,commit,index,weights=dense29(n,q,z)
    P,S,F,refs=keyed_basis29(ledger,i,j,index,weights)
    known=row['obs']
    assert int(known.sum())==row['D']==T+C-sp['P']
    out=dict(N=n,z=z,block=row['block'],T=T,C=C,credit=credit,P=sp['P'],D=row['D'],rails=sp['rail'],
             source_count=len(q),dense=dv,dense_pairs=pairs,dense_hash=commit,basis=refs,
             source_shear=phase,factorial=[f,fac],ends=[list(divmod(x,fac)) for x in (L,U)],rungs={})
    for name,y in cutoff29(n,ps).items():
        ch=wheel_chart29(y,z); W,rho_num=ch['period'],ch['numerator']
        ell=int(ps[ps.searchsorted(y,'right')])
        assert int(q[0])*ell*ell*ell>H
        if name=='3/8':
            assert y==z or r20.mul_int20(y,8)>=r20.mul_int20(n+1,3)
            assert int(b.max())<r20.mul_int20(ell,4)
        else:assert int(b.max())<r20.mul_int20(ell,5)
        leaves,catalogs=pools[y,z]
        fib=[x.searchsorted(b,'right')-x.searchsorted(a,'right') for x in leaves]
        three,mixed,four=[x.searchsorted(b,'right')-x.searchsorted(a,'right') for x in catalogs]
        assert np.array_equal(fib[0],known)
        assert np.array_equal(three+mixed,fib[3]) and np.array_equal(four,fib[4])
        if name=='3/8':assert np.all(mixed==0) and np.all(four==0)
        # Sum the actual subsets of sizes 0, 1, 2 on these physical addresses.
        layers=[sum(math.comb(k,t)*x for k,x in enumerate(fib) if k>=t) for t in range(3)]
        upper=layers[0]-layers[1]+layers[2]
        residual=three+mixed+3*four
        assert np.array_equal(upper-known,residual)
        assert np.all((residual==0)|(q<=U//r20.mul_int20(ell,3)))
        vv=int(upper.sum());v0=row['D'];ex=vv-v0
        den=W*P
        ed=den*dv-H*F
        es=den*(vv-dv)-H*(rho_num*S-F)
        mean=H*rho_num*S;B=T*den-mean;Br=B+credit*den
        assert B-ed-es==den*(T-vv) and Br-ed-es==den*(T+credit-vv)
        vals={'dense':ed,'sparse':es,'total':ed+es,'mean_debit':mean,'budget':B,'rational_budget':Br}
        totals=[int(x.sum()) for x in fib]
        out['rungs'][name]=dict(y=y,ell=ell,source_cutoff3=U//r20.mul_int20(ell,3),
              source_cutoff4=U//r20.mul_int20(ell,4),mean_weight=str(ch['mass']),wheel_numerator=rho_num,
              upper=vv,true=v0,excess=ex,slack=str(Fraction(ex,v0)),per_k=totals,
              layers=list(map(lambda x:int(x.sum()),layers)),true_hash=r27.compressed27(known),source_hash=r27.compressed27(upper),
              extra_hash=r27.compressed27(residual),pure_internal_P3=int(three.sum()),
              omega4_three_middle=int(mixed.sum()),omega4_four_middle=int(four.sum()),
              floors=[T-vv,T+credit-vv,T+C-vv],sparse=vv-dv,
              ticks={k:r28.ticks28(v,den) for k,v in vals.items()},
              ratio={k:r28.ticks28(abs(ed)+abs(es),v) if v>0 else None for k,v in [('zero',B),('rational',Br)]},
              triangle_zero=(abs(ed)+abs(es)<B),triangle_rational=(abs(ed)+abs(es)<Br))
    return out


def shell_pre29():
    blocks=tuple(sorted((*r27.BLOCKS27,(14400,14400))))
    raw,sources=r24.source_counts24(blocks)
    ps,sp=r24.species_batch24(raw,sources)
    rational=r23._b23_rat_prefix(ps,1<<48)
    ledger=r28.RationalLedger28(ps)
    rows=[];start=0
    for left,right in blocks:
        size=right-left+1;part=raw[start:start+size]
        groups=block_groups29(left,right,part,ps)
        for rr,species in zip(part,sp[start:start+size],strict=True):
            n,z=rr['N'],rr['z'];i,j=rr['q_slice']
            _,_,cr,_,_,_=r24._r24_chart(n,z,ps,*rational,i,j)
            rows.append(shellrow29(rr,species,ps,3*cr[0]//(4*(1<<24)),groups,ledger))
        start+=size
    assert len(rows)==441
    stages={}
    for row in rows:
        for ry in row['rungs'].values():
            y=ry['y'];z=row['z']; key=f'{y}/{z}'
            if key in stages:continue
            ch=wheel_chart29(y,z)
            stages[key]={k:ch[k] for k in ('period','numerator','Euler','linear','quadratic','y_density','mid')}
    clipped29(rows,raw,ps,ledger)
    return dict(rows=rows,blocks=blocks,stages=stages,source_reciprocals=ledger.bases,
                dense_weighted_reciprocals=ledger.coefficients,tick_bits=60),raw,ps


def active_moduli29(y,z,cap):
    """Encode each admissible d by 2*d plus one if its signed coefficient is negative."""
    assert 2*cap+1<1<<31
    ch=wheel_chart29(y,z)
    core=r28.divisors28(r27.alphabet27(y),cap)
    d=np.fromiter((x for x,m in core),np.int32,len(core))
    neg=np.fromiter((m<0 for x,m in core),np.int32,len(core))
    mid=ch['mid'];outer=[(1,0)]+[(p,1) for p in mid]
    outer.extend((p*v,0) for j,p in enumerate(mid) for v in mid[j+1:] if p*v<=cap)
    sizes=[int(d.searchsorted(cap//r,'right')) for r,par in outer]
    codes=np.empty(sum(sizes),dtype=np.int32)
    start=0
    for (r,par),count in zip(outer,sizes,strict=True):
        codes[start:start+count]=(2*r)*d[:count]+(neg[:count]^par)
        start+=count
    codes.sort()
    assert int(codes[0])==2 and np.all((codes[1:]>>1)>(codes[:-1]>>1))
    return codes


def active_prefix29(codes,bounds,W):
    """Compute exact reciprocal prefix numerators only at requested quotient endpoints."""
    indices=codes.searchsorted(bounds*2+1,'right')
    unique,inverse=np.unique(indices,return_inverse=True)
    sums=[];start=0;total=0
    for end in unique:
        end=int(end)
        # Total and every prefix are exact base-W numerators. List conversion keeps
        # the inner divisions in arbitrary-precision integer arithmetic.
        for a in range(start,end,65536):
            terms=codes[a:min(a+65536,end)].tolist()
            total+=sum(-(W//(v>>1)) if v&1 else W//(v>>1) for v in terms)
        sums.append(total);start=end
    return sums,inverse,indices


def clipped29(rows,raw,ps,ledger):
    groups={}
    for row,rr in zip(rows,raw,strict=True):
        for nm,rg in row['rungs'].items():
            groups.setdefault((rg['y'],row['z']),[]).append((row,rr,nm))
    for (y,z),items in groups.items():
        W=wheel_chart29(y,z)['period']
        cuts=[]
        for row,rr,nm in items:
            i,j=rr['q_slice'];n=row['N']
            cuts.append((r24._macro_fold(n)+2*n)//ps[i:j])
        bounds=np.unique(np.concatenate(cuts))
        codes=active_moduli29(y,z,int(bounds[-1]))
        weights,idx,counts=active_prefix29(codes,bounds,W)
        for (row,rr,nm),b in zip(items,cuts,strict=True):
            rg=row['rungs'][nm];i,j=rr['q_slice'];n=row['N'];H=2*n
            lookup=bounds.searchsorted(b)
            P,S,num,refs=keyed_basis29(ledger,i,j,idx[lookup],weights)
            assert refs[0]==row['basis'][0]
            # Fd shares its period-W denominator with the active reciprocal sum.
            Fd=r28.unblob28(ledger.coefficients[row['basis'][1]])
            den=W*P
            ed=den*row['dense']-H*Fd
            es=den*rg['sparse']-H*(num-Fd)
            budget=row['T']*den-H*num
            ratbudget=budget+row['credit']*den
            assert budget-ed-es==rg['floors'][0]*den
            assert ratbudget-ed-es==rg['floors'][1]*den
            correction=H*(num-rg['wheel_numerator']*S)
            rg['active']=dict(reciprocal_reference=refs[1],moduli=int(counts[lookup].sum()),
                     ticks={key:r28.ticks28(t,den) for key,t in
                            [('mean_debit',H*num),('dense',ed),('sparse',es),('total',ed+es),('budget',budget),
                             ('rational_budget',ratbudget),('full_minus_active_error',correction)]},
                     ratio={k:r28.ticks28(abs(ed)+abs(es),v) if v>0 else None for k,v in
                            [('zero',budget),('rational',ratbudget)]},
                     triangle_zero=abs(ed)+abs(es)<budget,triangle_rational=abs(ed)+abs(es)<ratbudget)

# DRIVER29

def set_laws29(ps):
    """Universal finite-set identities plus an exact stage cover of the short initial range."""
    for k in range(9):
        hits=frozenset(range(k))
        sub=[frozenset(v) for j in range(3) for v in combinations(hits,j)]
        assert len(sub)==len(set(sub))
        w=sum((-1 if len(v)==1 else 1) for v in sub)
        assert 2*w==(k-1)*(k-2) and w>=int(k==0)
    # In a labelled k-set, a point is in k and an unordered pair is in k(k-1)/2.
    # These are the polynomial coefficients after multiplying W2 by two.
    polynomial=[0,0,0]
    for i,a in enumerate((-1,1)):
        for j,b in enumerate((-2,1)):polynomial[i+j]+=a*b
    assert list(a+b for a,b in zip((2,-2,0),(0,-1,1)))==polynomial
    huge=(1<<400)+39
    assert 2*(1-huge+math.comb(huge,2))==(huge-1)*(huge-2)
    # A full cover of every N in [8,2^20), sorted by its first unabsorbed prime.
    # For ell fixed the least triple is fixed, so check only the last integer.
    boundary=1<<20;left=8;plateaus=[]
    for i,p0 in enumerate(ps):
        p=int(p0)
        if p<3:continue
        a,b=0,boundary;threshold=r20.mul_int20(p,20)
        while a+1<b:
            m=(a+b)//2
            if r20.mul_int20(m,7)<threshold:a=m
            else:b=m
        last=b-1
        if last<left:continue
        triple=list(map(int,ps[i:i+3]));v=math.prod(triple)
        assert r20.mul_int20(int(ps[i-1]),20)<=r20.mul_int20(left,7)
        assert r20.mul_int20(last,7)<threshold and v>2*last
        plateaus.append(dict(first=left,last=last,primes=triple,least_product=v,
                             end_margin=v-2*last))
        left=last+1
        if left==boundary:break
    assert left==boundary and all(a['last']+1==b['first'] for a,b in zip(plateaus,plateaus[1:]))
    # At and above the boundary, N^(21/20)>=2N. The first eligible prime
    # is strictly above N^(7/20), hence every internal triple is longer than the shell.
    assert r20.mul_int20(2,20)==boundary
    for n in range(1,8):
        assert len(ps[(ps>1)&(ps<=math.isqrt(n))])<3
    # Logical controls on what uniform counts alone imply.
    for d in (2,13,1000,huge):
        mean=Fraction(3*d-1,d*d)
        assert mean== (2+Fraction(d-1,d))/d and mean<3*Fraction(1,d)
        t=Fraction(1,2*d);m=Fraction(1,2)
        high=m+(d-1)*t;low=m-t
        var=((high-m)*(high-m)+(d-1)*(low-m)*(low-m))/d
        assert var==(d-1)*t*t and (high-m)*(high-m)==(d-1)*var
    example=dict(N=394,z=19,y=11,a=[13,17,19],q=37)
    n=example['N'];a=math.prod(example['a']);L=r24._macro_fold(n);U=L+2*n
    assert cutoff29(n,ps)['3/8']==example['y'] and U//a==37 and L<37*a<=U
    assert all(p in ps for p in [*example['a'],37])
    example.update(physical_offset=37*a-L,upper_remainder=U%a)
    return dict(plateaus=plateaus,first_analytic_tail=boundary,arbitrary_set_control_bits=huge.bit_length(),
                nuclear_example=example,weakest_relative_stage=min(plateaus,key=lambda p:Fraction(p['least_product'],2*p['last'])),
                checks=dict(polynomial_subset_identity=True,plateau_cover_closed=True,
                            small_rung2_vacuity=True,known_positive_residual=True,mean_only_countermodel=True),
                gates=dict(triple_modulus_exceeds_shell_width_all_indices=True,pure_middle_residual_always_zero=False))


def reverse_triples29(rows,ps):
    """Invert the single-sum factors by starting with a triple, then locating its sole multiple."""
    groups={}
    for r in rows:
        for tag,sy in r['rungs'].items():
            groups.setdefault((sy['y'],r['z']),[]).append((r,tag))
    output={}
    for (y,z),cells in groups.items():
        mid=wheel_chart29(y,z)['mid']
        candidates=[(p*s*t,t) for p,s,t in combinations(mid,3)]
        aval=np.fromiter((v for v,t in candidates),np.int64,len(candidates))
        largest=np.fromiter((t for v,t in candidates),np.int64,len(candidates))
        for r,tag in cells:
            n=r['N'];L=r24._macro_fold(n);H=2*n;U=L+H
            i,j=map(int,ps.searchsorted([z,n],'right'))
            assert bool(np.all(aval>H))
            m=U//aval
            take=(L//aval<m)&(m>z)
            a,t,m=aval[take],largest[take],m[take]
            assert np.all(m<=(n+1)//2) and np.all((a*m>L)&(a*m<=U))
            source_parts=[];addr_parts=[];debits=[];four=repeat=pure=0
            def is_source(values):
                pos=ps.searchsorted(values)
                return (values>z)&(values<=n)&(ps[np.minimum(pos,len(ps)-1)]==values)
            prime=is_source(m)
            if np.any(prime):
                source_parts.append(m[prime]);addr_parts.append(a[prime]*m[prime]);pure=int(prime.sum())
            if tag=='7/20':
                for h in mid:
                    keep=(b_pulse_z(m,h)!=0)&is_source(m//h)
                    if not np.any(keep):continue
                    aa,mm,tt=a[keep],m[keep],t[keep];q=mm//h
                    source_parts.append(q);addr_parts.append(aa*mm)
                    repeated=b_pulse_z(aa,h)!=0;repeat+=int(repeated.sum())
                    canonical=(~repeated)&(tt<h)
                    if np.any(canonical):debits.append(q[canonical]);four+=int(canonical.sum())
            qq=np.concatenate(source_parts) if source_parts else np.empty(0,np.int64)
            xx=np.concatenate(addr_parts) if addr_parts else np.empty(0,np.int64)
            remove=np.concatenate(debits) if debits else np.empty(0,np.int64)
            def sources(v):return np.bincount(ps.searchsorted(v)-i,minlength=j-i)
            signed=sources(qq)-sources(remove)
            o=r['rungs'][tag]
            assert r27.compressed27(signed)==o['extra_hash']
            assert (pure,repeat,four)==(o['pure_internal_P3'],o['omega4_three_middle'],o['omega4_four_middle'])
            assert len(qq)==pure+repeat+4*four
            assert len(np.unique(xx))==pure+repeat+four
            if tag=='3/8':assert np.array_equal(np.unique(xx,return_counts=True)[1],np.ones(len(xx),np.int64))
            cutoff=U//int(aval.min()) if len(aval) else 0
            maxq=int(qq.max(initial=0));assert maxq<=cutoff
            if tag=='3/8' and maxq:assert r20.mul_int20(maxq,8)<r20.mul_int20(n+1,7)
            ex=None if not len(qq) else [int(xx[0]),int(qq[0]),int(xx[0]//qq[0])]
            output.setdefault(str(n),{})[tag]=dict(candidate_triples=len(aval),multiple_in_shell_with_m_above_z=len(m),
                 pure=pure,repeat=repeat,quartet=four,distinct_physical_addresses=len(np.unique(xx)),signed_debit=int(signed.sum()),
                 source_checksum=r27.compressed27(signed),max_source_from_first_three=cutoff,maximum_observed_source=maxq,
                 example_x_q_u=ex)
    return output


def direct_floor29(row,raw,ps):
    n=row['N'];H=2*n;L=r24._macro_fold(n);U=L+H;i,j=raw['q_slice'];q=ps[i:j]
    out={}
    for tag,v in row['rungs'].items():
        codes=active_moduli29(v['y'],row['z'],U//int(q[0]))
        sources=range(len(q)) if n==14400 else sorted({0,len(q)//2,len(q)-1})
        total=[];dense=[];sparse_nonzero=0;pair_count=0
        rcap=v['source_cutoff3']
        tri,mix,quad=catalogs29(v['y'],row['z'],U//int(q[0]),ps)
        for ix in sources:
            p=int(q[ix]);upper=U//p
            stop=int(codes.searchsorted(2*upper+1,'right'))
            sums=[0,0]
            for left in range(0,stop,65536):
                decoded=codes[left:min(left+65536,stop)].astype(np.int64)
                M=p*(decoded>>1);mu=1-2*(decoded&1)
                lo,ra=np.divmod(L,M);hi,rb=np.divmod(U,M);jump=hi-lo
                assert np.array_equal(ra-rb,M*jump-H)
                small=M<=H;s=~small
                assert np.all((jump[s]==0)|(jump[s]==1)) and np.all(hi[s]<=(n+1)//2)
                sums[0]+=int(mu@jump);sums[1]+=int(mu[small]@jump[small])
                sparse_nonzero+=int(jump[s].sum());pair_count+=len(M)
            lo=L//p
            pred=sum(w*(int(c.searchsorted(upper,'right'))-int(c.searchsorted(lo,'right')))
                     for w,c in [(1,tri),(1,mix),(3,quad)])
            assert sums[0]==int(raw['obs'][ix])+pred and (not pred or p<=rcap)
            total.append(sums[0]);dense.append(sums[1])
        if n==14400:
            assert (sum(total),sum(dense))==(v['upper'],row['dense'])
            assert r27.compressed27(total)==v['source_hash'] and r27.compressed27(dense)==row['dense_hash']
            assert pair_count==v['active']['moduli']
        out[tag]=dict(source_count=len(total),source_indices=list(sources) if n!=14400 else 'all',active_moduli=pair_count,
                      sparse_hits=sparse_nonzero,physical=sum(total),dense=sum(dense),sparse=sum(total)-sum(dense))
    return out


def shell_stats29(rows):
    study=[r for r in rows if r['N']!=14400]
    grids={str(l):[r for r in study if l<=r['N']<=h] for l,h in r27.BLOCKS27}
    grids.update(target440=study,high48=[r for r in study if r['N']>=100000])
    out={}
    for key,group in grids.items():
        cells={}
        for label in RUNG29:
            pairs=[(r['N'],r['rungs'][label]) for r in group]
            slack=max((Fraction(v['slack']),n) for n,v in pairs)
            stats=dict(n=len(group),sources=sum(r['source_count'] for r in group),
                  positive=[sum(v['floors'][i]>0 for n,v in pairs) for i in range(3)],
                  min_floor=[min((v['floors'][i],n) for n,v in pairs) for i in range(3)],
                  slack_below_point_four=sum(Fraction(v['slack'])<Fraction(1,250) for n,v in pairs),
                  max_slack=[str(slack[0]),slack[1]],maximum_excess=max((v['excess'],n) for n,v in pairs),
                  total_charged_omega4_addresses=sum(v['omega4_three_middle']+v['omega4_four_middle'] for n,v in pairs))
            for name in ('full','active'):
                frame=[(n,v if name=='full' else v['active']) for n,v in pairs]
                measures={}
                for budget,check in [('zero','triangle_zero'),('rational','triangle_rational')]:
                    rts=[(v['ratio'][budget],n) for n,v in frame if v['ratio'][budget] is not None]
                    high=[max(t[i] for t,n in rts) for i in (0,1)] if rts else None
                    measures[budget]=dict(positive_budgets=len(rts),wins=sum(v[check] for n,v in frame),
                          max_triangle=high,max_indices=[n for t,n in rts if t[1]>=high[0]])
                stats[name]=measures
            cells[label]=stats
        out[key]=cells
    return out


def shell_post29(shell,raw,ps,old28):
    rows=shell['rows'];old=old28['B_pre']['shell']['rows']
    assert len(old)==len(rows)==len(raw)==441
    phys=r22.post_shells([dict(N=v['N'],z=v['z'],T=v['T'],q_slice=v['q_slice'],block_start=v['block'],
                  counts={'50':v['obs']},D={'50':v['D']},head_owner_counts=v['head']) for v in raw],ps)
    for r,a,b in zip(rows,phys,old,strict=True):
        assert (r['N'],r['P'],r['C'],r['T'],r['D'])==(a['N'],a['prime'],a['excess3'],a['T'],a['D'])
        assert (r['P'],r['C'],r['credit'],r['rails'])==(b['P'],b['C'],b['credit'],b['rails'])
        assert r['source_shear']==b['phase_hash'] and r['rungs']['7/20']['layers'][0]==b['bounds']['0']['exact']
        assert r['P']==r['T']-r['D']+r['C'] and 0<=r['credit']<=r['C']
        for v in r['rungs'].values():assert v['floors'][0]<=v['floors'][1]<=v['floors'][2]<=r['P']
    inv=reverse_triples29(rows,ps)
    direct={str(r['N']):direct_floor29(r,rr,ps) for r,rr in zip(rows,raw,strict=True) if r['N'] in TARGET29}
    stats=shell_stats29(rows)
    gates={}
    for tag,v in stats['target440'].items():
        gates[tag+'_O1_zero_credit_all_440']=v['positive'][0]==440
        gates[tag+'_O1_rational_credit_all_440']=v['positive'][1]==440
        gates[tag+'_relative_slack_below_0.40_percent_all_440']=v['slack_below_point_four']==440
        for k in ('full','active'):
            for b in ('zero','rational'):gates[tag+'_'+k+'_'+b+'_triangle_all_440']=v[k][b]['wins']==440
    gates['R2_no_four_factors']=all(r['rungs']['3/8']['omega4_three_middle']==r['rungs']['3/8']['omega4_four_middle']==0 for r in rows)
    return dict(summary=stats,physical=phys,reverse=inv,literal_O1=direct,gates=gates,
         checks=dict(frozen_441_credit_phase_and_rough_counts=True,all_physical_shells_441=len(phys)==441,
              all_reverse_placements_per_q=len(inv)==441,all_literal_controls=len(direct)==4,
              full_and_clipped_mean_conservation=True,all_credit_orderings_checked=True))


def shell_tables29(pre,post,laws):
    stats=post['summary']
    records=pre['rows']
    out=['## B1. One divisor sum on three roughness thresholds','',
         'Let L=N², H=2N and U=L+H. The source-labelled set consists of (q,u) with q prime, z=⌊√N⌋<q≤N and L<qu≤U. The square cutoff is ⌊√U⌋=N. Each row stores the factorial anchor and both factors of the endpoint division in its phase commitment. Earlier cofactor addresses and their contributor labels determine the forecast before the target tile opens. The additive triangular-fold evaluator supplies the square endpoints and the Euler steps.','',
         'For an integer u let K(u) be the set of distinct primes in (y,z] dividing u and k=|K(u)|. The signed set of subsets of K(u) of sizes 0, 1 and 2 has weight W₂=1−k+binom(k,2). At k=0 this is one. At k≥1 it equals binom(k−1,2) with the usual zero for k=1,2. Thus the O1 row weight 1_{y-rough}W₂ majorizes the z-rough indicator on every finite carrier. Expanding the lower exact wheel gives M=qdr, with d squarefree on primes ≤y and r=1, p or p₁p₂ on (y,z]. Every coefficient is the product of its subset signs. The unique prime factor q>z ensures that M determines its source. Its multiplicity is Δ_M=⌊U/M⌋−⌊L/M⌋. A fixed M>H has at most one multiple, with dual multiplier ≤⌈N/2⌉.','',
         'At the first rung four factors each ≥z+1 would give qu≥(z+1)⁴≥(N+1)². Hence a z-rough u has at most two factors. At the second rung choose the least prime y whose eighth power reaches (N+1)³, capped at z. In the uncapped case q²≥N+1 implies qy⁴≥(N+1)² and u<y⁴. When the cap binds the middle set is empty and the first-rung proof applies. On the third rung, y is the last prime through N⁷ᐟ²⁰. For N≥8, u<N³ᐟ²(1+2/N)<N⁷ᐟ⁴. Five factors strictly above N⁷ᐟ²⁰ cannot fit. Multiplicities are included throughout. A direct bound u<z³ with the rounded integer z is too strong, for instance N=15, z=3, q=5, u=47 is inside the shell.','',
         'Consequently the excess over the true wide debit D is entirely the pure three-distinct-middle-prime population at the second rung. At the third rung it is exactly |k=3|+3|k=4|. A semiprime cofactor with both factors ≤z would give u≤z²≤N, outside the earlier clip. A genuine z-rough semiprime cofactor with both factors above z contributes to D. The factorization table below includes these rows and each observed repeated-factor configuration.','',
         '## Set-theoretic reverse placement for every eligible index','',
         'Take a triple A of distinct middle primes, with product a. On the 7/20 rung every such a exceeds 2N for all N≥8. For N≥2²⁰, a>N²¹ᐟ²⁰≥2N. Before that threshold, the set of three least eligible primes is constant between consecutive prime births. The certificate partitions the entire interval [8,2²⁰) into '+str(len(laws['plateaus']))+' adjacent integer intervals and checks the right endpoint of each. This applies to the 3/8 rung as well, since its eligible middle primes form a subset. For 1≤N<8 the 3/8 middle set has fewer than three primes.','',
         'Each triple therefore supplies at most one candidate physical address. Set m=⌊U/a⌋ and x=am. It hits exactly when U−am<2N. In a valid residual, m≤⌈N/2⌉<(z+1)², so x has a unique source prime above z and this prime occurs once. On the 3/8 rung one simply checks whether m is a source prime. This bijects the accepted triples with the physical residual addresses. If p₁<p₂<p₃ are the first three available middle primes, every source carrying residual weight obeys q≤⌊U/(p₁p₂p₃)⌋. In the uncapped 3/8 case q<(N+1)⁷ᐟ⁸ follows from p₁p₂p₃>(N+1)⁹ᐟ⁸. All higher source rows on this rung have exactly the true debit.','',
         'On the 7/20 rung m can additionally equal q times one eligible middle prime. With three distinct middle primes at the address, its unique triple contributes once. With four distinct middle primes it appears for each of four triples. Subtract its unique four-set once to obtain the required weight three. The implementation removes the copy for which the omitted prime is the largest. Both reverse constructions reproduce every signed source count independently. Several different triples can lead to the same q. The bijection in the 3/8 case is with physical addresses.','',
         'An off-grid witness occurs at N=394. The middle triple {13,17,19} has product 4,199 and selects the source q=37. Their product is 394²+127. This disproves a uniform zero-residual hypothesis. A pointwise contributor cap alone also allows an abstract h-slot carrier with one distinct true owner at each of the h slots and zero overlap credit. It satisfies the local incidence and multiplicity identities with T=D=h. A positive shell margin uses arithmetic information about placement.','',
         '## Physical and centered shell counts','',
         'Put P=∏q, S=Σ P/q, W=∏_{p≤z}p and c(e)=μ(e) for squarefree e supported on primes ≤z with at most two primes in (y,z]. Other e have coefficient zero. The full-period weight is ρ=∏_{p≤y}(1−1/p)·(1−Σ1/p+Σ_{p<t}1/(pt)), using middle primes in the two sums. The exact debit mean is HρS/P. With physical cutoff M≤U, replace ρS by F_U/W, where F_b=Σ_q(P/q)Σ_{qe≤b}c(e)W/e. F_H supplies the dense numerator in either convention. Terms with M>U have zero physical count and can have a nonzero centered contribution. Each change of convention shifts the error and its available budget equally. For all tested rows both conventions reconstruct the same certified integer floors.','',
         'To decode the exact values, unpack signed big-endian base64 integers. In a shell row, basis references (P,S) and F_H in source_reciprocals and dense_weighted_reciprocals. Each rung’s active.reciprocal_reference references F_U in the same integer pool. With common denominator WP the dense error numerator is WP·V_dense−H·F_H. The sparse numerator is WP·V_sparse−H(WρS−F_H) for the full convention or WP·V_sparse−H(F_U−F_H) for the physically clipped convention. Compare against T·WP minus the appropriate mean numerator for zero credit, adding credit·WP for the rational budget. The 60-bit outward displays are derived from these rational integers.','',
         '| Block | Rung | Shells | Zero-credit wins | Minimum floor (zero / rational / exact) | Slack <0.40% | Max slack | Max triangle, zero (full / clipped) | Max triangle, rational (full / clipped) |',
         '|---|---|---:|---:|---|---:|---:|---:|---:|']
    for key in [str(a) for a,b in r27.BLOCKS27]+['high48','target440']:
        for tag,s in stats[key].items():
            def peak(b):
                vals=[s[v][b]['max_triangle'] for v in ('full','active')]
                return ' / '.join(format(t[1]/(1<<60),'.6f') if t else 'undefined' for t in vals)
            floors=' / '.join(str(t[0]) for t in s['min_floor'])
            out.append(f"| {key} | {tag} | {s['n']} | {s['positive'][0]} | {floors} | {s['slack_below_point_four']} | {float(Fraction(s['max_slack'][0])):.5%} | {peak('zero')} | {peak('rational')} |")
    out+=['','At the following targets, D is the true wide debit and P is the independently replayed physical prime count. Adding the rational credit or exact overlap credit to the zero-credit floor gives the other two floors. The receipt records both the raw and the corrected comparison at every tested target.','',
          '| N | Rung | Source clips | T | D | O1 | Residual | Zero-credit floor | Rational-credit floor | Exact-credit floor | P |',
          '|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for r in records:
        if r['N'] not in TARGET29:continue
        for tag,v in r['rungs'].items():
            out.append('| '+' | '.join(map(str,[r['N'],tag,r['source_count'],r['T'],r['D'],v['upper'],v['excess'],*v['floors'],r['P']]))+' |')
    return out


def archives29():
    pins,old=r28.archives28()
    p,=(ROOT/'research').glob('Run28_DiffOfSquares*/receipt*.json')
    content=p.read_bytes();full=r21.sha21(content);data=json.loads(content)
    can=r21.sha21(r21.json21(data['results']))
    assert full=='6e7505ca0d2b4fd7fd4f78b7be8a10e5864ac651cc7fd77dae3ac59457ca5e5e'
    assert data['all_checks_ok'] and can==data['results_sha256']=='ebd1bf546349fbcdae95960c0d4eefabbd9f685f56c360825d056c922ac648af'
    assert r21.sha21(r21.json21(data['results']['B_pre']))==data['results']['prospective_seal']
    old['Run28']=data['results'];pins[str(p.relative_to(ROOT))]=[full,can]
    return pins,old


def findings29(results,canonical,filehash):
    pre=results['B_pre'];shell=pre['shell'];product=pre['product']
    post=results['B_post'];so=post['shell'];stats=so['summary']['target440'];laws=results['set_laws']
    A=results['A_spectral'];cres=results['A_crescent'];xi=A['families']['xi']['degrees']
    last=xi[-1];two=stats['3/8'];rows=shell['rows'];h=product['rows'];samples=[v for n,v in h.items() if n!='14400']
    mins=[min(v['3/8']['models'][str(level)]['zero_credit_floor'] for v in samples) for level in (300,1000)]
    val=lambda iv:float(iv[0])
    text=['# Run 29 findings','',
          f"The 3/8 majorant gives a positive prime floor with zero overlap credit on {two['positive'][0]}/440 target shells. The lowest floor is {two['min_floor'][0][0]:,} at N={two['min_floor'][0][1]:,}. A separate calculation from the three middle primes reproduces every residual source count. Its one-candidate rule holds at all eligible indices.",'',
          f"On ξ, the degree-50 mean velocity ratio is {val(last['mean']):.8f}, the maximum is {val(last['max_rho']):.8f}, and their ratio is {val(last['dispersion']):.8f}. The smallest step after the mass remains c₉₉={val(last['penultimate']):.8f}. All 3,094 baseline continued-fraction steps are positive. All three injected quartets and the real-axis pair trigger alarms. The on-seam single factor keeps positive steps but has a negative velocity already at degree one.",'',
          '| Question | Outcome |','|---|---|',
          f"| Can zero credit clear both exact-wheel rungs? | The minima on 3/8 and 7/20 are {two['min_floor'][0][0]:,} and {stats['7/20']['min_floor'][0][0]:,}. Both physically clipped triangle bounds clear all 440. Their greatest budget fractions are {two['active']['zero']['max_triangle'][1]/(1<<60):.6f} and {stats['7/20']['active']['zero']['max_triangle'][1]/(1<<60):.6f}. |",
          f"| Does the quantitative 0.40% conjecture hold on 3/8? | {two['slack_below_point_four']}/440 fall strictly below the proposed cutoff. The largest relative excess is {float(Fraction(two['max_slack'][0])):.5%} at N={two['max_slack'][1]:,}. |",
          f"| What do the two anchored levels retain on 3/8? | Over the 48 high shells the minimum zero-credit floors at D=300 and D=1,000 are {mins[0]:,} and {mins[1]:,}. |",
          f"| Does the squared-residue trace suffice at every tested degree? | It gives the exact variance by coefficient arithmetic. The centered upper bound lies below one at ξ degrees {', '.join(str(i['d']) for i in xi if 'centered_max_upper' in i and Fraction(i['centered_max_upper'][1])<1)}. |",'',
          '## Next proof targets','',
          '1. **Legendre.** On the 3/8 rung let Q be the set of middle triples whose unique candidate m=⌊U/a⌋ hits the shell and is a source prime. Prove the per-index inequality T>D_true+|Q|, or equivalently bound the corresponding signed O1 discrepancy by the zero-credit mean headroom. The exact bijection below removes higher multiplicity from the residual. It also bounds the source range by the first three distinct eligible primes. A proof of this stronger zero-credit condition would imply shell survival. The exact-credit receiver remains available if a target requires it.','',
          '2. **RH and the two quadratic-field families.** Establish an all-degree lower bound for individual residues or an upper bound on the maximum velocity using the theta moments. The successive Stieltjes coefficients provide a candidate ordering. Among finite spectra with a fixed mean and variance, the upper bound μ+√((d−1)Var) is attained by one entry μ+(d−1)t and d−1 entries μ−t for t≥0. Sharpening that estimate needs constraints on this particular spectrum. A positive bound for the S-fraction steps may depend on degree.','',
          'A decaying mean alone gives no bound tending to zero on the maximum. For every d≥2 the family with one entry 2 and d−1 entries 1/d has mean (3d−1)/d² and maximum 2. This is a countermodel to the implication from a mean alone. It makes no claim about the actual ξ spectra. The measured dispersion and its fitted parameters are reported below.','',
          'These are Tier (C) results. The set identities and arithmetic inequalities have their quantified derivations here. Extending the observed shell margins or the baseline residue signs to every index remains open.']
    text+=['']+spectral_tables29(A)+['']+crescent_tables29(cres)+['']+shell_tables29(shell,so,laws)+['']+product_tables29(product,post['product'])
    text+=['','## Receipt and scientific gates','',
           f"Prospective forecast SHA-256 `{results['prospective_seal']}`. Canonical results SHA-256 `{canonical}`. Complete receipt SHA-256 `{filehash}`. [Reproduction manifest](MANIFEST_R29.md)",'',
           '| Scientific claim | Outcome |','|---|---|']
    text+=['| '+name+' | '+('Met' if ok else 'Failed')+' |' for name,ok in results['gates'].items()]
    (HERE/'findings_r29_narrowed_spectral_spread_quartic_offset.md').write_text('\n'.join(text)+'\n',encoding='utf-8')


def run29():
    r27.pin27()
    shell,raw,ps=shell_pre29()
    prod,cache=product_pre29(shell['rows'],ps)
    forecast=dict(shell=shell,product=prod)
    seal=r21.sha21(r21.json21(forecast))
    print('Prospective forecast SHA-256',seal,flush=True)
    pins,old=archives29()
    laws=set_laws29(ps)
    post=shell_post29(shell,raw,ps,old['Run28'])
    pp=product_post29(prod,shell['rows'],ps,cache)
    spec=spectral29(old);cr=crescent29(old)
    checks={};gates={}
    for label,obj in (('SPECTRAL',spec),('CRESCENT',cr),('SETS',laws),('SHELL',post),('PRODUCT',pp)):
        assert all(obj['checks'].values()),(label,obj['checks'])
        checks[label]=obj['checks']
        for name,value in obj['gates'].items():
            key=('R29-POS-' if value else 'R29-GUARD-')+label+'-'+name.upper().replace('_','-').replace('/','-OVER-')
            assert key not in gates
            gates[key]=bool(value)
    result=dict(tier='C',inputs=r27.PINS27|pins,prospective_seal=seal,B_pre=forecast,
               B_post=dict(shell=post,product=pp),A_spectral=spec,A_crescent=cr,set_laws=laws,checks=checks,gates=gates)
    assert r21.sha21(r21.json21(forecast))==seal
    r27.pin27()
    canonical=r21.sha21(r21.json21(result))
    operators=dict(physical_shells=len(shell['rows']),source_clips=sum(r['source_count'] for r in shell['rows']),
          chart_floor_comparisons=2*len(shell['rows']),compressed_prefix_intervals=len(laws['plateaus']),
          baseline_root_brackets=sum(v['d'] for fam in spec['families'].values() for v in fam['degrees']),
          baseline_fraction_steps=sum(len(v['c']) for fam in spec['families'].values() for v in fam['degrees']),
          squared_residue_traces=spec['traces'],adversarial_degrees=sum(len(v['degrees']) for v in cr['controls'].values()),
          complete_factorization_cells=sum(len(v['species']) for v in pp['controls'].values()))
    content=r21.json21(dict(tier='C',all_checks_ok=True,results_sha256=canonical,results=result,native_operator_receipts=operators))+b'\n'
    filehash=r21.sha21(content)
    (HERE/'receipt_r29_narrowed_spectral_spread_quartic_offset.json').write_bytes(content)
    findings29(result,canonical,filehash)
    print('Canonical and full receipt SHA-256',canonical,filehash,flush=True)


if __name__=='__main__':
    run29()
