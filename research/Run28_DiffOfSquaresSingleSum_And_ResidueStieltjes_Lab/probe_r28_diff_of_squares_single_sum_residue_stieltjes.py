"""Run 28. Root-free residue moments and physical square-shell divisor sums."""
import hashlib
import importlib.util
import json
import math
import sys
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, groupby
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if not sys.dont_write_bytecode:
    raise RuntimeError('Run with -B')
previous, = (ROOT/'research').glob('Run27_HeatVelocity*/probe*.py')
spec = importlib.util.spec_from_file_location('r27',previous)
r27 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r27)
r26,r25,r24,r23,r22,r21,r20,r19,r18=r27.r26,r27.r25,r27.r24,r27.r23,r27.r22,r27.r21,r27.r20,r27.r19,r27.r18
b_pulse_z = r27.b_pulse_z

# STIELTJES28

# Directed integer boxes in a power-of-two unit. The variable u/R has poles
# comparable to one. Original-variable scaling is restored at the public boundary.
_STU=1<<816
_ST1=(_STU,_STU)
_ST0=(0,0)


def _stbox(x):
    a,b=x
    return math.floor(a*_STU),math.ceil(b*_STU)


def _stadd(a,b):
    return a[0]+b[0],a[1]+b[1]


def _stsub(a,b):
    return a[0]-b[1],a[1]-b[0]


def _stmul(a,b):
    if a[0]>=0 and b[0]>=0:
        l,h=a[0]*b[0],a[1]*b[1]
    else:
        v=[i*j for i in a for j in b];l,h=min(v),max(v)
    return l//_STU,-((-h)//_STU)


def _stdiv(a,b):
    assert b[0]>0,(a,b)
    l=a[0]*_STU//(b[1] if a[0]>=0 else b[0])
    h=-((-a[1]*_STU)//(b[0] if a[1]>=0 else b[1]))
    return l,h


def _stscale(a,n):
    return (a[0]*n,a[1]*n) if n>=0 else (a[1]*n,a[0]*n)


def _stmeet(a,b):
    return max(a[0],b[0])<=min(a[1],b[1])


def _stshow(a,n=1):
    return r26.crit_format26(Fraction(a[0]*n,_STU),Fraction(a[1]*n,_STU))


def _stmin(series):
    return (min(v[0] for v in series),min(v[1] for v in series))


def _stpoly(g,d):
    # Reversed, monic denominator and proper numerator of R N(R t)/Q(R t).
    lead=g[d]
    R=1
    while R<g[d-1][1]/lead[0]:
        R+=R
    norm=lambda j:(g[j][0]/lead[1],g[j][1]/lead[0]) if j!=d else (Fraction(1),Fraction(1))
    lead_ratio=norm(d+1)
    q=[_ST1];p=[];scale=1
    for j in range(d):
        v,w=norm(d-j);a,b=norm(d-1-j)
        difference=(v-lead_ratio[1]*b,w-lead_ratio[0]*a)
        sg=1 if j%2==0 else -1
        coeff=math.comb(d,j+1)
        p.append(_stscale(_stbox((difference[0]*coeff/scale,difference[1]*coeff/scale)),sg))
        scale*=R
        q.append(_stscale(_stbox((a*coeff/scale,b*coeff/scale)),-sg))
    return R,p,q


def _stfrac(p,q,d):
    # At a normalized step P/Q=1/(1-z c_next P_next/Q_next).
    # Consequently c_next P_next=(P-Q)/z, Q_next=P. All constant
    # coefficients forced by the normalization are set to exactly one.
    c=[p[0]]
    assert c[0][0]>0 and q[0]==_ST1
    P=[_ST1]+[_stdiv(v,c[0]) for v in p[1:]]
    Q=q
    for _ in range(1,2*d):
        assert P[0]==Q[0]==_ST1
        diff=[_stsub(P[j] if j<len(P) else _ST0,Q[j] if j<len(Q) else _ST0)
              for j in range(1,max(len(P),len(Q)))]
        nxt=diff[0]
        assert nxt[0]>0,('continued fraction',d,len(c)+1,_stshow(nxt))
        c.append(nxt)
        Q,P=P,[_ST1]+[_stdiv(v,nxt) for v in diff[1:]]
    assert P==Q==[_ST1]
    return c


def _stlaurent(p,q,d):
    s=[]
    for n in range(2*d):
        x=p[n] if n<len(p) else _ST0
        for j in range(1,min(d,n)+1):
            x=_stsub(x,_stmul(q[j],s[n-j]))
        assert x[0]>0
        s.append(x)
    return s


def _stjacobi(c,p,q,s):
    # Index conventions: c[0] is the total mass. The even-numbered c's
    # are the successive Cholesky coordinates for the shifted Hankel form.
    d=len(c)//2
    even=c[1::2];odd=c[2::2]
    beta=[even[0]]+[_stadd(a,b) for a,b in zip(odd,even[1:])]
    alpha=[_stmul(a,b) for a,b in zip(even,odd)]
    # Backward continuants reconstruct both polynomials, independently of
    # forward division. The leading principal trailing minor is p / mass.
    tail=[_ST1];later=[]
    for i in range(d-1,-1,-1):
        result=tail.copy()+[_ST0]
        for j,t in enumerate(tail):
            result[j+1]=_stsub(result[j+1],_stmul(beta[i],t))
        if i<len(alpha):
            for j,t in enumerate(later):
                result[j+2]=_stsub(result[j+2],_stmul(alpha[i],t))
        later,tail=tail,result
    assert all(_stmeet(a,b) for a,b in zip(q,tail,strict=True))
    assert all(_stmeet(a,_stmul(c[0],b)) for a,b in zip(p,later,strict=True))
    # Rows of L are monomial expansions in monic Jacobi polynomials.
    # H0=L diag(h) L^T. H1=(L C) diag(even*h) (L C)^T, C unit
    # lower bidiagonal with subdiagonal odd. All operations here are positive.
    hp=[c[0]]
    for a in alpha:
        hp.append(_stmul(hp[-1],a))
    hq=[_stmul(a,b) for a,b in zip(even,hp)]
    rows=[[_ST1]]
    for i in range(1,d):
        old=rows[-1]
        v=[_ST0]*(i+1)
        for j,t in enumerate(old):
            v[j]=_stadd(v[j],_stmul(t,beta[j]))
            v[j+1]=_stadd(v[j+1],t)
            if j:v[j-1]=_stadd(v[j-1],_stmul(t,alpha[j-1]))
        rows.append(v)
    for shift,h in ((0,hp),(1,hq)):
        factors=rows if shift==0 else [[_stadd(a,_stmul(v[j+1],odd[j])) if j+1<len(v) else a
                                       for j,a in enumerate(v)] for v in rows]
        for i,v in enumerate(factors):
            assert v[-1]==_ST1
            weighted=[_stmul(x,y) for x,y in zip(v,h)]
            for j in range(i+1):
                total=_ST0
                for x,y in zip(weighted,factors[j]):
                    total=_stadd(total,_stmul(x,y))
                assert _stmeet(total,s[i+j+shift])
    piv=[[ _stdiv(t,s[2*i+shift]) for i,t in enumerate(h)] for shift,h in ((0,hp),(1,hq))]
    return beta,alpha,hp,hq,piv


def _stdegree(g,d,full=True):
    R,p,q=_stpoly(g,d)
    c=_stfrac(p,q,d)
    physical=[c[0]]+[_stscale(v,R) for v in c[1:]]
    high=_stmin(physical[1:])
    owners=[j+1 for j,v in enumerate(physical) if j and v[0]<=high[1]]
    assert len(owners)==1
    allmin=_stmin(physical)
    allowners=[j+1 for j,v in enumerate(physical) if v[0]<=allmin[1]]
    assert len(allowners)==1
    even=_stmin(physical[1::2]);odd=_stmin(physical[::2])
    row=dict(d=d,R=R,c=[_stshow(v) for v in physical],higher_min=_stshow(high),higher_argmin=owners[0],
             global_min=_stshow(allmin),global_argmin=allowners[0],
             even_min=_stshow(even),odd_min_including_mass=_stshow(odd),
             odd_min_excluding_mass=_stshow(_stmin(physical[2::2])) if d>1 else None)
    if not full:return row,None
    s=_stlaurent(p,q,d)
    beta,alpha,hp,hq,piv=_stjacobi(c,p,q,s)
    scale=1;laurent=[]
    for v in s:
        laurent.append(_stshow(v,scale));scale*=R
    dets=[];hrows=[]
    for shift,h in ((0,hp),(1,hq)):
        # Multiplication of positive boxes is performed in unscaled rational
        # units here since small determinants can fall below one fixed-point tick.
        detl=deth=Fraction(1);dr=[];pr=[]
        scale=R if shift else 1
        for v in h:
            l=Fraction(v[0]*scale,_STU);u=Fraction(v[1]*scale,_STU)
            assert l>0
            detl*=l;deth*=u
            dr.append(r26.crit_format26(detl,deth));pr.append(r26.crit_format26(l,u))
            scale*=R*R
        dets.append(dr);hrows.append(pr)
    row.update(S=laurent,beta=[_stshow(v,R) for v in beta],alpha=[_stshow(v,R*R) for v in alpha],
               H_pivots=hrows,H_determinants=dets,equilibrated_pivots=[[_stshow(v) for v in h] for h in piv],
               min_equilibrated=[_stshow(_stmin(h)) for h in piv])
    if d>1:
        last=_stdiv(hp[-1],hq[-2])
        assert _stmeet(last,c[-2])
    return row,s


def _stroot_check(row,s,oldrow,weights):
    R=row['R']
    totals=[_ST0]*len(s)
    for (a,b),iv in zip(oldrow['s'],weights,strict=True):
        node=_stbox((-Fraction(b)/R,-Fraction(a)/R))
        term=_stbox(tuple(map(Fraction,iv)))
        assert node[0]>0 and term[0]>0
        for j in range(len(totals)):
            totals[j]=_stadd(totals[j],term)
            term=_stmul(term,node)
    assert all(_stmeet(a,b) for a,b in zip(s,totals,strict=True))
    return len(s)


def _stfit(rows):
    out={}
    for lo in (2,10):
        chosen=rows[lo-1:]
        d=np.array([r['d'] for r in chosen],float)
        for field in ('global_min','higher_min','even_min','odd_min_excluding_mass'):
            y=np.log([float(row[field][0]) for row in chosen])
            for key,x in (('algebraic',np.log(d)),('exponential',d)):
                X=np.column_stack([np.ones(len(x)),x])
                f=np.linalg.lstsq(X,y,rcond=None)[0];e=y-X@f
                out[f'{field}/{lo}/{key}']=dict(intercept=float(f[0]),slope=float(f[1]),
                                                rms_log=float(np.sqrt(np.mean(e*e))))
    return out


def stieltjes28(old16,old25,old26,old27):
    archived=old26['A1']['gamma']
    assert archived['xi']==old25['A2']['extra_xi']
    independent={r['family']:r for r in old16['A']['families']}
    families={};rootfree={}
    for name,data in archived.items():
        g=[tuple(map(Fraction,v)) for v in data]
        if name!='xi':
            raw=independent[name]['true_moment_certificate']['raw_even_moment_intervals']
            for j,(lo,hi) in enumerate(g):
                f=Fraction(math.factorial(j),math.factorial(2*j))
                assert [lo,hi]==[f*Fraction(v) for v in raw[j]]
        rows=[];ss=[]
        for d in range(1,36 if name=='xi' else 17):
            row,s=_stdegree(g,d)
            mass=(d*(1-g[d-1][1]*g[d+1][1]/(g[d][0]*g[d][0])),
                  d*(1-g[d-1][0]*g[d+1][0]/(g[d][1]*g[d][1])))
            assert _stmeet(_stbox(mass),s[0])
            rows.append(row);ss.append(s)
        families[name]=rows;rootfree[name]=ss
    old_velocity=old27['A_velocity']
    assert old_velocity['archived_moment_sha256']==r21.sha21(r21.json21(archived['xi']))
    originals=old27['A_transport']['families']
    count=0
    for name,rows in families.items():
        for row,s,coord,res in zip(rows,rootfree[name],old_velocity['families'][name],originals[name]):
            assert row['d']==coord['d']==res['d']
            count+=_stroot_check(row,s,coord,res['residues'])
    assert count==1804
    raw=r26.crit_heat_raw26()
    heat={};trend={}
    for label in ('-1','-1/2','-1/10','0','1/10'):
        c=Fraction(label)
        if c:
            g=r27.v27_heat(raw,c,23)
            rs=[_stdegree(g,d,False)[0] for d in range(2,21)]
        else:
            rs=families['xi'][1:20]
        heat[label]=[dict(d=r['d'],c=r['c'],higher_argmin=r['higher_argmin'],higher_min=r['higher_min']) for r in rs]
    for label in ('-1','-1/2','-1/10','1/10'):
        rs=[]
        for a,b in zip(heat[label],heat['0']):
            absolute=[];relative=[]
            for av,bv in zip(a['c'],b['c'],strict=True):
                al,au=map(Fraction,av);bl,bu=map(Fraction,bv)
                l,h=al-bu,au-bl
                distance=(max(Fraction(0),l,-h),max(-l,h))
                absolute.append(tuple(v/abs(Fraction(label)) for v in distance))
                relative.append((absolute[-1][0]/bu,absolute[-1][1]/bl))
            r={'d':a['d']}
            for k,series in (('absolute',absolute),('relative',relative)):
                peak=max(x for x,y in series),max(y for x,y in series)
                r[k]=r26.crit_format26(*peak)
                r[k+'_indices']=[i+1 for i,(x,y) in enumerate(series) if y>=peak[0]]
            rs.append(r)
        trend[label]=rs
    return dict(families=families,heat=heat,sensitivity=trend,fits={n:_stfit(rs) for n,rs in families.items()},
                root_free_laurent_count=count,root_archive_sha256=r21.sha21(r21.json21(old27['A_transport'])),
                original_gamma_sha256=r21.sha21(r21.json21(archived)),
                checks=dict(original_c_and_laurent_count=count==1804,all_root_sums_overlap=True,
                            both_polynomial_continuants=True,all_hankel_entries_reconstructed=True,
                            archived_moment_normalization=True),
                gates=dict(all_1804_strict_positive=count==1804,all_hankel_pairs_positive=True,
                           xi_mass_is_global_min=all(r['global_argmin']==1 for r in families['xi']),
                           xi_penultimate_step_is_higher_min=all(r['higher_argmin']==2*r['d']-1 for r in families['xi'][1:]),
                           xi_degree20_peak_c18_absolute_and_relative=all(rs[-1]['absolute_indices']==rs[-1]['relative_indices']==[18] for rs in trend.values()),
                           all_2090_heat_coefficients_positive=sum(2*r['d'] for rows in heat.values() for r in rows)==2090))


def stieltjes_tables28(a):
    out=['## A1. Root-free residue fractions','',
         'Set z=1/u. The generating function of the residue moments has the terminating expansion c₁/(1−c₂z/(1−c₃z/(…))). The coefficient c₁ is the mass d h_d. The first Jacobi diagonal is c₂. Subsequent diagonals are c₃+c₄, c₅+c₆ and so on. The squared off-diagonals are c₂c₃, c₄c₅ and so on. All listed coefficients are in the original u coordinate.',
         '',
         'Directed coefficient subtraction in the normalized polynomials supplies every fraction without pole data. Reversed Jacobi continuants reproduce both polynomials. Laurent division gives the first 2d moments independently. Both unit-lower Hankel factorizations reconstruct every entry from the Jacobi steps. The equilibrated pivot is the unscaled pivot divided by its original diagonal moment. All 1,804 Laurent boxes overlap the sums from the archived root and residue intervals. The receipt retains both determinant sequences, all pivots, both Jacobi vectors and every S-fraction coefficient.',
         '','| Family | d | Mass | Global min index | Minimum higher step | Higher index | Minimum even | Minimum odd (mass included) | Min pivot H₀ | Min pivot H₁ |',
         '|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    fmt=lambda v:format(float(v[0]),'.8g')
    for n,rs in a['families'].items():
        for r in rs:
            v=[fmt(r['c'][0]),str(r['global_argmin']),fmt(r['higher_min']),str(r['higher_argmin']),fmt(r['even_min']),
               fmt(r['odd_min_including_mass']),fmt(r['min_equilibrated'][0]),fmt(r['min_equilibrated'][1])]
            out.append('| '+n+' | '+str(r['d'])+' | '+' | '.join(v)+' |')
    out+=['','With Dⁱⱼ denoting the order-j leading determinant of Hᵢ and Dⁱ₀=1, the penultimate step at degree d≥2 is D⁰_d D¹_(d−2)/(D⁰_(d−1) D¹_(d−1)). This follows by dividing the final unshifted pivot by the preceding shifted pivot. It is the smallest higher step in all tested ξ degrees from 2 through 35. Positivity of the earlier steps at the same degree is a separate requirement.',
          '','Fits use ordinary least squares on log of the minimum higher step. The algebraic slope multiplies log d, the exponential slope multiplies d. The averaging range and residual are given in log units. The receipt adds the even-only and odd-only fits with mass excluded.','',
          '| Family | d range | Model | Intercept | Slope | RMS log error |','|---|---|---|---:|---:|---:|']
    for n,fits in a['fits'].items():
        for key,v in fits.items():
            field,lo,model=key.split('/')
            if field=='higher_min':
                out.append(f"| {n} | {lo}–{len(a['families'][n])} | {model} | {v['intercept']:.7g} | {v['slope']:.7g} | {v['rms_log']:.7g} |")
    xi=a['families']['xi']
    fit=a['fits']['xi']['higher_min/10/algebraic'];other=a['fits']['xi']['higher_min/10/exponential']
    out+=['',f"On ξ the mass c₁=d h_d rises from {fmt(xi[0]['c'][0])} to {fmt(xi[-1]['c'][0])}. The minimum higher step falls from {fmt(xi[1]['higher_min'])} at d=2 to {fmt(xi[-1]['higher_min'])} at d=35. For d=10–35 its fitted algebraic exponent is {fit['slope']:.6f}. The log RMS error is {fit['rms_log']:.6f} for the algebraic fit and {other['rms_log']:.6f} for the exponential fit. These are finite-range fits. The determinant quotient above is the exact relation available at every admissible degree.",
          '','All 2,090 directed heat intervals are positive over the five sampled parameter values. At degree 20, c₁₈ has the greatest absolute and relative sensitivity in all four comparisons with zero heat. Heat sensitivity is the magnitude of the finite difference from zero heat divided by |λ|. Relative sensitivity also divides by the corresponding zero-heat coefficient. Each cell gives absolute and relative maximizing one-based indices in that order. Signed changes can be recovered from every heat-specific coefficient in the receipt.','',
          '| d | λ=−1 | λ=−1/2 | λ=−1/10 | λ=1/10 |','|---:|---|---|---|---|']
    for i in range(19):
        fields=[]
        for lab in ('-1','-1/2','-1/10','1/10'):
            r=a['sensitivity'][lab][i]
            fields.append(', '.join('/'.join(map(str,r[k+'_indices'])) for k in ('absolute','relative')))
        out.append('| '+str(i+2)+' | '+' | '.join(fields)+' |')
    return out

# HERMITE28

def _offset_prime28(values, ps):
    """Prime cofactors by the native source prefix and square-cutoff pulses above it."""
    if not len(values):
        return np.empty(0, dtype=bool)
    i = ps.searchsorted(values)
    known = i < len(ps)
    prime = np.zeros(len(values), dtype=bool)
    prime[known] = ps[i[known]] == values[known]
    remaining = np.flatnonzero(~known)
    if len(remaining):
        assert ps[-1] >= math.isqrt(int(values[remaining].max()))
        for p in ps[:ps.searchsorted(math.isqrt(int(values[remaining].max())), 'right')]:
            hit = (values[remaining] >= p * p) & (b_pulse_z(values[remaining], p) != 0)
            remaining = remaining[~hit]
        prime[remaining] = True
    return prime


def _offset_witness28(n, q, u, ps):
    remaining = u
    factors = []
    for p0 in ps:
        p = int(p0)
        if p * p > remaining:
            break
        while b_pulse_z(remaining, p):
            factors.append(p)
            remaining //= p
    if remaining > 1:
        factors.append(remaining)
    assert all(a <= b for a, b in zip(factors, factors[1:])) and math.prod(factors) == u
    L = r24._macro_fold(n)
    h = q * u - L
    assert 1 <= h <= 2 * n
    data = dict(q=q, earlier_cofactor=u, factors=factors, LPF=factors[0], GPF=factors[-1],
                source_clip=[L // q, (L + 2 * n) // q], physical_offset=h, physical_address=L+h)
    if len(factors) == 2:
        p, r = factors
        c = (p + r) // 2
        g = (r - p) // 2
        assert c * c - g * g == u and u - (p+r) == (p-1)*(r-1)-1
        data.update(associated_even=p+r,semiprime_minus_even=u-p-r,center=c,half_gap=g)
    return data


def offsets28(rows, ps, selpre):
    targets = (14400, 161615, 250000, 500000)
    output = {}
    slots, _ = r21._l21_slots()
    for row in rows:
        n = row['N']
        if n not in targets:
            continue
        z, y = row['z'], row['y']
        q, a, b = _sb_clip28(n, ps)
        assert z == math.isqrt(n) and int(b.max()) < r24._macro_fold(n)
        pool, _ = r21._l21_prefix_pools(n, n, q, [y,z], ps, slots)
        exact = pool[y].searchsorted(b,'right') - pool[y].searchsorted(a,'right')
        true = pool[z].searchsorted(b,'right') - pool[z].searchsorted(a,'right')
        width = b-a
        end = width.cumsum()
        idx = np.arange(int(end[-1]), dtype=np.int64)
        owner = end.searchsorted(idx,'right')
        u = b[owner] - (end[owner]-1-idx)
        assert int(u.min()) > n and z*z <= n
        for p in ps[:ps.searchsorted(y,'right')]:
            free = b_pulse_z(u,p)==0
            owner,u = owner[free],u[free]
        assert np.array_equal(np.bincount(owner,minlength=len(q)),exact)
        o_list=[];u_list=[];p_list=[]
        for p0 in ps[ps.searchsorted(y,'right'):ps.searchsorted(z,'right')]:
            p = int(p0)
            fired = b_pulse_z(u,p)!=0
            if np.any(fired):
                o_list.append(owner[fired]);u_list.append(u[fired]);p_list.append(np.full(fired.sum(),p,np.int64))
                u,owner = u[~fired],owner[~fired]
        assert np.array_equal(np.bincount(owner,minlength=len(q)),true)
        owners = np.concatenate(o_list)
        uv = np.concatenate(u_list)
        pmin = np.concatenate(p_list)
        r = uv // pmin
        assert np.all(pmin * r == uv) and np.all(r >= pmin)
        unique, inverse = np.unique(r, return_inverse=True)
        semis = _offset_prime28(unique, ps)[inverse]
        one = semis & (r > z)
        two = semis & (r <= z)
        higher = ~semis
        counts = [np.bincount(owners[h],minlength=len(q)) for h in (one,two,higher)]
        assert not np.any(two) and np.array_equal(sum(counts),exact-true)
        # Four repeated or distinct factors require u >= LPF(u)^4.
        # The general fifth-factor exclusion is derived in the findings.
        first=int(ps[ps.searchsorted(y,'right')])
        assert r20.mul_int20(first,20)>r20.mul_int20(n,7)
        assert r20.mul_int20(first,5)>int(b.max())
        cap=(r24._macro_fold(n)+2*n)//r20.mul_int20(first,4)
        four=np.zeros(len(uv),dtype=bool)
        four_witnesses=[]
        for k in np.flatnonzero(higher & (r>=pmin*pmin*pmin)):
            witness=_offset_witness28(n,int(q[owners[k]]),int(uv[k]),ps)
            multiplicity=len(witness['factors'])
            assert 3<=multiplicity<=4
            if multiplicity==4:
                four[k]=True
                assert witness['q']<=cap
                four_witnesses.append(witness)
        omega4=np.bincount(owners[four],minlength=len(q))
        omega3=counts[2]-omega4
        assert np.all(omega3>=0)
        source_columns = np.column_stack((q,exact,true,*counts,omega3,omega4))
        per = {}
        for band in ('0','1/4'):
            bnd = row['bounds'][band]
            stop = bnd['q']
            e,t,c1,c1b,c2 = [int(v[:stop].sum()) for v in (exact,true,*counts)]
            assert e==bnd['exact'] and t==bnd['true'] and e-t==c1+c1b+c2
            samples = {}
            valid = owners < stop
            for label, mask in (('class1a',one),('class2',higher)):
                loc = np.flatnonzero(mask & valid)
                if not len(loc):continue
                k=int(loc[0]);sample=_offset_witness28(n,int(q[owners[k]]),int(uv[k]),ps)
                assert sample['LPF']==pmin[k] and (len(sample['factors'])==2)==bool(semis[k])
                samples[label]=sample
            # Two earlier semiprimes in a common source clip give a physical offset difference.
            loc = np.flatnonzero(one & valid)
            order = np.lexsort((uv[loc],owners[loc]))
            loc=loc[order]
            near=np.flatnonzero(owners[loc[:-1]]==owners[loc[1:]])
            pair=None
            if len(near):
                j = int(near[0]);i1,i2=loc[j:j+2]
                p = int(q[owners[i1]])
                w1,w2 = [_offset_witness28(n,p,int(uv[i]),ps) for i in (i1,i2)]
                c,g=w1['center'],w1['half_gap'];cc,gg=w2['center'],w2['half_gap']
                delta = (cc-c)*(cc+c)-(gg-g)*(gg+g)
                assert delta==w2['earlier_cofactor']-w1['earlier_cofactor'] and p*delta==w2['physical_offset']-w1['physical_offset']
                pair=dict(lower=w1,upper=w2,cofactor_difference=delta,physical_difference=p*delta)
            budgets = (row['T']+row['C']-bnd['narrow'],row['T']+row['credit']-bnd['narrow'])
            def floors(debit):
                return [int(math.ceil(v-debit)) for v in budgets]
            variants={}
            for key,sv in selpre['rows'][str(n)][band].items():
                if not key.startswith('S2_'):
                    continue
                debit=Fraction(sv['upper'])
                excess=debit-e
                assert excess>=0 and debit-t==c1+c1b+c2+excess
                corrected=floors(debit-c1-c1b)
                assert corrected==[v+c1+c1b for v in floors(debit)]
                variants[key]=dict(upper=str(debit),selberg_minus_true=str(debit-t),
                    nonrough_weight=str(excess),class1_percent=str(100*Fraction(c1+c1b,debit-t)) if debit!=t else None,
                    base_floors=floors(debit),after_class1_floors=corrected,
                    after_all_rough_offsets_floors=floors(debit-e+t),
                    after_nonrough_and_rough_floors=floors(t))
            assert len(variants)==6
            per[band]=dict(q_count=stop,source_columns=['q','y_rough','z_rough','class1a','class1b','class2','omega3','omega4'],
                source_rows=r21.pack21(source_columns[:stop],'<i8'),exact_y=e,true_z=t,offset=e-t,
                class1a=c1,class1b=c1b,class2=c2,
                omega3=int(omega3[:stop].sum()),omega4=int(omega4[:stop].sum()),
                first_eligible_prime=first,max_source_for_omega4=cap,
                omega4_witnesses=[v for v in four_witnesses if v['q']<=q[stop-1]],
                class1_percent=str(Fraction(100*(c1+c1b),e-t)) if e!=t else None,
                base_floors=floors(e),after_class1_floors=floors(e-c1-c1b),
                after_all_rough_offsets_floors=floors(t),witnesses=samples,semiprime_pair=pair,S2=variants)
        output[str(n)]=per
    assert set(map(int,output))==set(targets)
    cases=[b for v in output.values() for b in v.values()]
    return dict(rows=output,
        checks=dict(every_source_matches_both_independent_prefix_ranks=True,
                    all_four_shells_both_bands=len(cases)==8,
                    exact_four_factor_placement=all(v['omega3']+v['omega4']==v['class2'] and len(v['omega4_witnesses'])==v['omega4'] for v in cases),
                    all_48_selberg_excesses_split_exactly=sum(len(x['S2']) for x in cases)==48,
                    physical_differences_validated=all(v['semiprime_pair'] is not None for v in cases)),
        gates=dict(class1b_is_empty_in_all_offset_clips=all(v['class1b']==0 for v in cases),
                   four_factor_cofactor_bound_attained=any(v['omega4']>0 for v in cases),
                   class1_exhausts_exact_rough_slack=all(v['class2']==0 for v in cases)))


def offsets_tables28(data):
    lines=['## Earlier-cofactor offset species and recovered prime margins','',
           'Each earlier clip (a_q,b_q] was counted independently by prefix ranks at y and z. A direct replay of physical cofactor addresses in the same clips assigned each excess to its least prime p in (y,z]. The remaining integer r=u/p was tested separately for primality. Source labels (q,u) are counted with multiplicity across q. Each u>N≥z² since q≤N and N²<qu. Thus a prime cofactor is already z-rough, and a semiprime excess must have r>z. This excludes class 1b at every such shell. Full factorization witnesses and packed counts for each q are in the receipt.','',
           'Floor pairs give the exact-credit and rational-credit lower bounds, in that order. On every y-rough cofactor an anchored Selberg square equals one. Consequently its excess above the true z-rough count consists of the integer semiprime and higher offsets plus its separate rational weight on non-y-rough cofactors. Deducting the certified semiprime count increases each floor by that same integer. Percentages below are rounded for display and are exact rationals in the receipt.','',
           '| N | Band | Exact − true | Class 1a | Class 1b | Higher | Class 1 share | Base floors | After class 1 | After all offsets |',
           '|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    sel=[]
    for n,per in data['rows'].items():
        for band,v in per.items():
            pct=f"{float(Fraction(v['class1_percent'])):.5f}%"
            lines.append('| '+' | '.join(map(str,[n,band,v['offset'],v['class1a'],v['class1b'],v['class2'],pct,
                v['base_floors'],v['after_class1_floors'],v['after_all_rough_offsets_floors']]))+' |')
            for key,s in v['S2'].items():
                sel.append('| '+' | '.join(map(str,[n,band,key,f"{float(Fraction(s['nonrough_weight'])):.5f}",
                    f"{float(Fraction(s['class1_percent'])):.5f}%",s['base_floors'],s['after_class1_floors'],
                    s['after_all_rough_offsets_floors']]))+' |')
    lines+=['','**An all-index cap on the higher offset.** For N≥8 let ℓ be the first prime above the growing stage y. Then ℓ>N⁷ᐟ²⁰. Each earlier cofactor obeys u≤(N²+2N)/q<N³ᐟ²(1+2/N), since q>⌊√N⌋ is an integer. For N≥8 we have 1+2/N≤5/4<N¹ᐟ⁴. Thus u<N⁷ᐟ⁴<ℓ⁵. Five factors counting multiplicity are impossible on a y-rough cofactor at any such index. Class 2 consists exactly of Ω=3 and Ω=4. A four-factor cofactor requires q≤⌊(N²+2N)/ℓ⁴⌋. This gives a source cutoff before inspection of the shell. For a z-rough cofactor even three factors would give qu≥(z+1)⁴≥(N+1)², outside the shell.','',
            '| N | δ | First prime above y | Largest possible q for Ω=4 | Ω=3 offsets | Ω=4 offsets |','|---:|---|---:|---:|---:|---:|']
    for n,per in data['rows'].items():
        for band,v in per.items():
            lines.append(f"| {n} | {band} | {v['first_eligible_prime']} | {v['max_source_for_omega4']} | {v['omega3']} | {v['omega4']} |")
    witnesses=[(n,w['q'],w['factors']) for n,per in data['rows'].items() for w in per['0']['omega4_witnesses']]
    if witnesses:
        lines+=['','Physical four-factor witnesses (δ=0) are '+', '.join(f"N={int(n):,} with q={q} and u="+'·'.join(map(str,f)) for n,q,f in witnesses)+'.']
    e=data['rows']['14400']['0']['semiprime_pair']
    a,b=e['lower'],e['upper']
    lines+=['',f"At N=14,400 the source q={a['q']} places semiprimes {a['earlier_cofactor']}={a['LPF']}·{a['GPF']} and {b['earlier_cofactor']}={b['LPF']}·{b['GPF']} in one earlier clip. Their difference is ({b['center']}−{a['center']})({b['center']}+{a['center']})−({b['half_gap']}−{a['half_gap']})({b['half_gap']}+{a['half_gap']})={e['cofactor_difference']}. Multiplication by q gives the physical offset difference {e['physical_difference']}. The first semiprime minus its associated even {a['associated_even']} is {a['semiprime_minus_even']}=(p−1)(r−1)−1.",'',
           '| N | Band | S2 level and weight | Nonrough weight | Class 1 share of all excess | Base floors | After class 1 | After both rough classes |',
           '|---:|---:|---|---:|---:|---:|---:|---:|']+sel
    return lines

def _odd_ladder28(top):
    # P_n(v) = H_n(v/2); the recurrence always introduces just one new leading coefficient.
    polys = [[1], [0, 1]]
    for n in range(1, top):
        new = [0] + polys[n][:]
        for j, coeff in enumerate(polys[n - 1]):
            new[j] -= 2 * n * coeff
        deriv = [j * a for j, a in enumerate(polys[n]) if j]
        assert deriv == [n * a for a in polys[n - 1]]
        polys.append(new)
    return polys


def ladder28(old25, old26, old27):
    historic = old27['A_Hermite']
    gamma = old25['A2']['extra_xi']
    assert gamma == old26['A1']['gamma']['xi']
    roots26 = old26['A1']['families']['xi']['degrees']
    scale = r27._HQ27
    box, mul, sc, sub, poly, out = (r27._hbox27, r27._hmul27, r27._hsc27, r27._hsub27, r27._hpoly27, r27._hshow27)
    def iv(pair):
        return box(*map(Fraction, pair))
    def add(a, b):
        return a[0] + b[0], a[1] + b[1]
    def meet(a, b):
        c = max(a[0], b[0]), min(a[1], b[1])
        assert c[0] <= c[1]
        return c
    def sign(a):
        return 1 if a[0] > 0 else -1 if a[1] < 0 else 0
    I = [iv(v) for v in historic['evidence']['raw_phi']]
    assert len(I) == 22
    for j, pair in enumerate(gamma[:22]):
        factor = Fraction(math.factorial(2 * j), 2 * math.factorial(j))
        meet(I[j], box(*(factor * Fraction(x) for x in pair)))
    first = [sc(v, -(2 * j + 1)) for j, v in enumerate(I)]
    P = _odd_ladder28(42)
    def odd_halves(d, t):
        # H_odd(sqrt(t)u/2)/sqrt(t) = u times a polynomial in t*u*u.
        half = t[0] // 2, -(-t[1] // 2)
        def weighted(n):
            jet = [add(first[j], mul(half, I[j + 1])) for j in range((n + 1) // 2)]
            return poly([sc(v, c) for v, c in zip(jet, P[n][1::2], strict=True)], t)
        return sc(weighted(2 * d + 1), -2), sc(weighted(2 * d - 1), -16 * d)
    def raised(n, t):
        return poly([sc(I[j], c) for j, c in enumerate(P[n][::2])], t)
    def jensen(n, t):
        terms = [sc(iv(gamma[j]), math.comb(n, j) * (-1 if j % 2 else 1)) for j in range(n + 1)]
        return poly(terms, t)
    def jensen_mass(n, t):
        signed = Fraction((-1 if n % 2 else 1) * math.factorial(2 * n), 2 * math.factorial(n))
        return mul(box(signed, signed), jensen(n, t))
    # Positive t away from every sampled root tests the lower ladder where it contributes.
    anti_controls = []
    for d in range(1, 21):
        for v in (1, 2):
            t = (scale * v, scale * v)
            a, b = odd_halves(d, t)
            meet(a, sc(raised(2 * d + 2, t), -1))
            meet(a, sc(jensen_mass(d + 1, t), -1))
            meet(b, sc(raised(2 * d, t), -8 * d))
            meet(b, sc(jensen_mass(d, t), -8 * d))
            assert sign(b)
            anti_controls.append(dict(d=d, t=v, A=out(a), B=out(b)))
    rows = []
    for row in historic['rows']:
        d, k = row['d'], row['k']
        left, right = map(Fraction, row['s'])
        l2, h2 = map(Fraction, roots26[d - 1]['s'][k - 1])
        assert max(left, l2) <= min(right, h2) < 0
        t = box(-right, -left)
        a, b = odd_halves(d, t)
        raised_a = sc(raised(2 * d + 2, t), -1)
        raised_b = sc(raised(2 * d, t), -8 * d)
        meet(a, raised_a)
        meet(b, raised_b)
        ja = sc(jensen_mass(d + 1, t), -1)
        jb = sc(jensen_mass(d, t), -8 * d)
        a_cert = meet(meet(a, raised_a), ja)
        meet(meet(b, raised_b), jb)
        assert all(lo <= 0 <= hi for lo, hi in (b, raised_b, jb))
        ab = add(a, b)
        for key in ('W_integral', 'c_minus_two_factor_integral'):
            a_cert = meet(a_cert, iv(row[key]))
            meet(ab, iv(row[key]))
        a_sign = sign(a)
        assert a_sign and a_sign == sign(a_cert) == row['denominator_sign']
        numeric_ratio = r27._hdiv27(b, a)
        assert numeric_ratio[0] <= 0 <= numeric_ratio[1]
        rows.append(dict(d=d, k=k, t=r26._i26_out([-right, -left], 36),
                         direct_A=out(a), direct_B=out(b), direct_sum=out(ab),
                         A=out(a_cert), B=['0', '0'], sum_sign=a_sign,
                         direct_B_over_A=out(numeric_ratio), B_over_A='0',
                         signed_fraction_of_absolute_sum=str(a_sign)))
    assert len(rows) == 210 and len(anti_controls) == 40
    return dict(rows=rows, off_root_controls=anti_controls, total=len(rows),
                positive_A=sum(r['sum_sign'] == 1 for r in rows),
                negative_A=sum(r['sum_sign'] == -1 for r in rows),
                checks={'direct_odd_moment_sum_matches_both_prior_integrals': True,
                        'independent_even_ladder_and_jensen_match': True,
                        'all_root_adjoint_B_enclosures_contain_zero': True,
                        'all_nonroot_controls_have_nonzero_B': True,
                        'old26_root_intersections': True},
                gates={'lower_ladder_vanishes_at_every_certified_root': True,
                       'both_terms_strictly_reinforce': False,
                       'both_terms_strictly_oppose': False,
                       'upper_ladder_has_required_sign_on_all_210_nodes': True})


def ladder_tables28(result):
    lines = [
        '## A2. Hermite ladder at the 210 certified ξ roots', '',
        'Write t=−s>0, y=√t u/2, and ψ=Φ′+tuΦ/2. For every odd n, Hₙ(0)=0 and the theta decay removes the boundary term at infinity. Integration by parts and 2yHₙ−Hₙ′=Hₙ₊₁ give ∫ψHₙ(y)=(√t/2)∫ΦHₙ₊₁(y) on the positive half-line. Consequently A=−∫ΦH₂d₊₂ and B=−8d∫ΦH₂d. These identities hold at every t>0 for each kernel satisfying the same integration and boundary conditions.', '',
        'In the Run 25 normalization, ∫ΦH₂d=(−1)ᵈ(2d)! J(d,0)(−t)/(2·d!). Thus B=0 exactly at every Jensen root at every degree. A=(−1)ᵈ(2d+1)(2d)! J(d+1,0)(−t)/d!. A shared root of successive degrees would give A=B=0 and both ratios would be undefined. All 210 tested A intervals exclude zero. The strict sign of A at all degrees is the next-degree interlacing question.', '',
        'The direct arithmetic uses Hₙ(v/2) from its integer polynomial recurrence and ∫u²ʲ⁺¹Φ′=−(2j+1)∫u²ʲΦ. This cancels the square root before evaluation. Each directly computed A+B overlaps both Run 27 signed operator integrals. Separate evaluations use the even raising identity and the normalized Jensen polynomial from Run 25. Off-root controls at t=1,2 certify B≠0 in 40 cases. All 20 leftmost nodes have A>0, B/A=0, and signed fraction +1. The JSON records the numerical B interval before the exact root identity is applied.', '',
        '| d | k (1 = leftmost s) | A, outward enclosure (8 digits) | B | B/A | Signed fraction of absolute sum |',
        '|---:|---:|---:|---:|---:|---:|']
    for row in result['rows']:
        a = r26._i26_out(row['A'], 8)
        lines.append(f"| {row['d']} | {row['k']} | [{a[0]}, {a[1]}] | 0 | 0 | {row['sum_sign']} |")
    return lines

# SELBERG28
def _sb_chart28(y):
    alphabet=r27.alphabet27(y)
    W=math.prod(alphabet)
    full=(1<<len(alphabet))-1
    core=sum(1<<i for i,p in enumerate(alphabet) if p<=19)
    inner=sum(1<<i for i,p in enumerate(alphabet) if p<=37)
    @lru_cache(maxsize=None)
    def product(mask):
        if mask==0:return 1
        bit=mask&-mask
        return alphabet[bit.bit_length()-1]*product(mask^bit)
    models={};pub={}
    for family,levels in [('S1',(500,1000,2000)),('S2',(100,300,1000))]:
        fixed=0 if family=='S1' else core
        P=[(1<<i,p) for i,p in enumerate(alphabet) if not ((1<<i)&fixed)]
        # Every squarefree divisor's totient divides this common denominator.
        B=math.prod(p-1 for bit,p in P)
        rho_core=math.prod(Fraction(p-1,p) for i,p in enumerate(alphabet) if (1<<i)&fixed)
        for D in levels:
            ds=[(0,1,1)]
            for bit,p in P:
                ds+= [(m|bit,d*p,f*(p-1)) for m,d,f in ds if d*p<=D]
            ds.sort(key=lambda v:v[1])
            A=sum(B//f for m,d,f in ds)
            pair=[]
            for m,d,f in ds:
                val=sum(B//g for h,t,g in ds if not (m&h) and t<=D//d)
                sign=-1 if m.bit_count()%2 else 1
                assert d*val%f==0
                pair.append([sign*val,sign*(d*val//f)])
            for i,mode in enumerate(('supplied','optimal')):
                key=f'{family}_{D}_{mode}'
                lam={v[0]:x[i] for v,x in zip(ds,pair,strict=True)}
                assert lam[0]==A
                unions={}
                for j,(m,d,f) in enumerate(ds):
                    s=lam[m]
                    for h,t,g in ds[:j+1]:
                        k=m|h
                        unions[k]=unions.get(k,0)+(s*lam[h])*(1 if m==h else 2)
                # Probability of a union = reciprocal of its squarefree product.
                num=sum(v*(W//product(m)) for m,v in unions.items())
                den=A*A
                density=rho_core*Fraction(num,W*den)
                optimum=rho_core*Fraction(B,A)
                assert density>=optimum and (mode!='optimal' or density==optimum)
                reduced={k:v for k,v in unions.items() if v}
                models[key]=(fixed,A,den,lam,reduced,density)
                pub[key]=dict(core_density=str(rho_core),G=str(Fraction(A,B)),denominator=A,
                              squarefree_divisors=len(ds),union_moduli=len(reduced),rho=str(density),
                              minimum_rho=str(optimum),full_wheel_density=str(r27.schema27(y)['dens'][-1]),
                              weights=[[mask,d,lam[mask]] for mask,d,f in ds],
                              union_numerators_sha256=r21.sha21(r21.json21(sorted(reduced.items()))))
    return dict(alphabet=alphabet,core=core,inner=inner,full=full,models=models,pub=pub,product=product,cache={})


def _sb_clip28(n,ps):
    z=math.isqrt(n);first=int(ps.searchsorted(z,'right'));stop=int(ps.searchsorted(n,'right'))
    q=ps[first:stop];L=r24._macro_fold(n);U=L+2*n
    a=L//q;b=U//q
    anchor=1;h=1
    while anchor*(h+1)<=L:
        h+=1;anchor*=h
    quotient0,remainder0=np.divmod(anchor,q)
    for endpoint,cofactor in ((L,a),(U,b)):
        wave,slot=divmod(endpoint,anchor)
        carry,rem=np.divmod(wave*remainder0+slot,q)
        assert np.array_equal(wave*quotient0+carry,cofactor)
        assert np.all((endpoint==q*cofactor+rem)&(rem>=0)&(rem<q))
    assert int(b[0])<L and int(q[-1])<=math.isqrt(U)
    return q,a,b


def _sb_masks28(q,a,b,alpha):
    width=b-a;stops=width.cumsum();base=np.r_[np.int64(0),stops[:-1]]
    u=np.repeat(a-base,width)+np.arange(1,int(stops[-1])+1,dtype=np.int64)
    mask=np.zeros(len(u),np.uint32)
    for j,p in enumerate(alpha):
        mask|=np.asarray(b_pulse_z(u,p),dtype=np.uint32)<<j
    return stops,mask


def _sb_scores28(chart,mask):
    cached=chart['cache'].get(mask)
    if cached is not None:return cached
    sq=[];sub=[0];t=mask
    while t:
        sub.append(t);t=(t-1)&mask
    for fixed,A,den,lam,coef,dens in chart['models'].values():
        if mask&fixed:sq.append(0);continue
        # Group the single q*d difference-of-floors by the physical cofactor's
        # prime mask. Each union contributes exactly once if its primes hit.
        grouped=sum(coef.get(t,0) for t in sub)
        direct=sum(lam.get(t,0) for t in sub)
        assert grouped==direct*direct and grouped>=(den if mask==0 else 0)
        sq.append(grouped)
    nh=(mask&~chart['inner']).bit_count()
    dual=(1-nh+nh*(nh-1)//2) if not mask&chart['inner'] else 0
    cached=sq,dual;chart['cache'][mask]=cached
    return cached


def _sb_continuous28(n,q):
    # Rigorous continuous reciprocal centering on a common dyadic grid.
    S=1<<56
    unit=(2*n)*S
    lo=sum(unit//int(v) for v in q)
    hi=sum(-((-unit)//int(v)) for v in q)
    return Fraction(lo,S),Fraction(hi,S)


def selberg_pre28(rows,ps):
    charts={};data={}
    for row in rows:
        n=row['N']
        if n!=14400 and n<100000:continue
        y=row['y']
        if y not in charts:charts[y]=_sb_chart28(y)
        ch=charts[y];q,a,b=_sb_clip28(n,ps)
        stops,mask=_sb_masks28(q,a,b,ch['alphabet'])
        per={}
        for tag in ('0','1/4'):
            bound=row['bounds'][tag];qn=bound['q']
            assert qn==(len(q) if tag=='0' else int(q.searchsorted(r20.split20(n,1,4),'right')))
            width=int(stops[qn-1]);assert width==bound['width']
            labels,counts=np.unique(mask[:width],return_counts=True);exact=int(counts[0])
            assert int(labels[0])==0 and exact==bound['exact']
            totals=[0]*len(ch['models']);dual=0
            for k,v in zip(labels.tolist(),counts.tolist(),strict=True):
                vals,d=_sb_scores28(ch,k);dual+=v*d
                for i,x in enumerate(vals):totals[i]+=v*x
            if 'dual' in bound:assert dual==bound['dual']
            out={};narrow=bound['narrow'];credit=row['credit'];T=row['T'];C=row['C']
            cl,cu=_sb_continuous28(n,q[:qn])
            for (key,model),total in zip(ch['models'].items(),totals,strict=True):
                fixed,A,den,lam,coeff,rho=model
                physical=Fraction(total,den)
                assert physical>=exact
                err=physical-rho*width
                mean=T+C-narrow-rho*width
                lower=T+C-narrow-physical;rlower=T+credit-narrow-physical
                out[key]=dict(upper=str(physical),exact=exact,dual=dual,excess=str(physical-exact),
                              excess_over_dual=str(physical-dual),integer_center_error=str(err),B_mean=str(mean),
                              absolute_ratio=str(abs(err)/mean) if mean>0 else None,
                              continuous_error=r26.crit_format26(physical-rho*cu,physical-rho*cl),
                              floor_exact_credit=math.ceil(lower),floor_rational_credit=math.ceil(rlower),
                              lower_exact=str(lower),lower_rational=str(rlower))
            per[tag]=out
        data[str(n)]=per
    public={str(y):v['pub'] for y,v in charts.items()}
    assert len(data)==49
    pre=dict(rows=data,charts=public,convention='For either rational debit upper, the certified integer prime floor is ceil(T+C−D_narrow−upper), equivalently T+C−D_narrow−floor(upper). The physical integer centering uses the full density times sum of integer widths. Continuous error uses the full density times sum of 2N/q, with outward dyadic reciprocal bounds.')
    return pre,charts


def selberg_post28(pre,rows,ps,transient):
    controls=[]
    for row in rows:
        n=row['N']
        if n not in (14400,161615,500000):continue
        ch=transient[row['y']];q,a,b=_sb_clip28(n,ps);alpha=ch['alphabet']
        qcut=row['bounds']['1/4']['q']
        # Construct each physical copy by positions between successive quotient cuts.
        lengths=b-a;ends=lengths.cumsum();indices=np.arange(int(ends[-1]),dtype=np.int64)
        owner=np.searchsorted(ends,indices,side='right')
        u=b[owner]-(ends[owner]-1-indices);del indices
        mask=np.zeros(len(u),np.uint32)
        for i,p in enumerate(alpha):
            # Independent integer quotient reconstruction of every pulse on this control.
            hit=(u//p)*p==u
            assert np.array_equal(hit,b_pulse_z(u,p)==1)
            mask+=np.asarray(hit,dtype=np.uint32)<<i
        per={}
        for tag,count in [('0',len(q)),('1/4',qcut)]:
            active=int(ends[count-1]);lab,freq=np.unique(mask[:active],return_counts=True)
            pairs=list(zip(lab.tolist(),freq.tolist(),strict=True));out={}
            for key,(fixed,A,den,lam,coef,rho) in ch['models'].items():
                vals=[];normalized=0
                for k,v in pairs:
                    if k&fixed:score=0
                    else:
                        # The post-seal route selects only the active divisor weights on the physical address.
                        score=sum(w for h,w in lam.items() if h&k==h)
                    sq=score*score
                    assert sq>=(den if k==0 else 0)
                    if k==0:normalized+=v
                    vals.append(v*sq)
                amount=Fraction(sum(vals),den)
                assert str(amount)==pre['rows'][str(n)][tag][key]['upper'] and normalized==row['bounds'][tag]['exact']
                out[key]=dict(addresses=active,distinct_profiles=len(pairs),rough=normalized,upper=str(amount))
            # Independent q*d integer floor contractions, stratified across the
            # finite union alphabet of the largest pure chart, including endpoints.
            coef=ch['models']['S1_2000_optimal'][4]
            ordered=sorted((ch['product'](k),k) for k in coef)
            selected=[ordered[i] for i in sorted({j*(len(ordered)-1)//32 for j in range(33)})]
            for t,k in selected:
                moduli=q[:count]*t
                truth=int(((n*n+2*n)//moduli-(n*n)//moduli).sum())
                assert truth==sum(v for m,v in pairs if m&k==k)
            full={}
            if n==14400:
                # Full independent literal floor sum at the auxiliary anchor.
                # Expand every core subset exactly for the anchored S2 models.
                hits={}
                for key,(fixed,A,den,lam,coef,rho) in ch['models'].items():
                    subs=[0];s=fixed
                    while s:
                        subs.append(s);s=(s-1)&fixed
                    total=0
                    for k,c in coef.items():
                        for s in subs:
                            w=k|s
                            if w not in hits:
                                t=ch['product'](w);moduli=q[:count]*t
                                hits[w]=int(((n*n+2*n)//moduli-(n*n)//moduli).sum())
                            total+=c*hits[w]*(-1 if s.bit_count()%2 else 1)
                    v=Fraction(total,den)
                    assert str(v)==out[key]['upper']
                    full[key]=str(v)
            per[tag]=dict(models=out,union_floor_controls=len(selected),complete_literal_single_sums=full)
        controls.append(dict(N=n,bands=per))
    checks=dict(independent_physical_controls=len(controls)==3,
                raw_density_repaired=all(v['rho']==v['minimum_rho'] for ch in pre['charts'].values() for k,v in ch.items() if k.endswith('optimal')),
                exact_obstruction_upper=True)
    gates={}
    for key in next(iter(pre['charts'].values())):
        for tag,band in [('0','zero'),('1/4','quarter')]:
            re=[r[tag][key] for n,r in pre['rows'].items() if n!='14400']
            for label,k in [('exact','floor_exact_credit'),('rational','floor_rational_credit')]:
                gates[key+'_'+band+'_'+label+'_48']=all(v[k]>0 for v in re)
    return dict(controls=controls,checks=checks,gates=gates)


def selberg_tables28(pre,post):
    out=['## B2. Selberg weights on the physical cofactor window','',
         'For a squarefree divisor d put φ(d)=∏(p−1). With λ₁=1, the full-cycle quadratic density is ∑ᵣφ(r)[∑_{d:r∣d}λ_d/d]². Möbius inversion gives ∑ᵣμ(r)∑_{d:r∣d}λ_d/d=1. Cauchy–Schwarz gives density ≥1/G. Equality requires the inner sums to equal μ(r)/(φ(r)G), giving the extra d/φ(d) factor in the minimizing weights. Both supplied and minimizing weights yield a pointwise majorant. For the single-prime alphabet and D=p the supplied weight is −(p−1)/p, giving density 1−1/p+1/p³, while the minimizer has weight −1 and density 1−1/p. For an anchored chart each density includes the exact core factor.',
         '',
         'The numerator of each quadratic coefficient is grouped by the bitwise union of its prime subsets. Expanding it against the physical divisibility mask contracts exactly the single floor sum on M=q·d, with the anchored core retained on S2. The receipt includes every level divisor, signed weight numerator, common denominator and expanded union digest. A second control reconstructs the quotient addresses and sums active weights directly, validates every physical majorant, and checks 33 selected union moduli against literal q·d floor sums per control and band. At N=14,400 the literal floor sum replays every modulus for all twelve models and both bands, including every anchored core subset.',
         '',
         'For fixed D the weight alphabet freezes once y≥max(D,19). At fixed 0≤δ<1/2 the debit divided by N tends to 2ρ log(2(1−δ)). Indeed each earlier clip contributes O(1) periodic error with constant depending on the frozen period, there are o(N) prime sources, and the reciprocal-prime sum from √N to the wide cutoff tends to log(2(1−δ)). The periodic square is bounded and has positive mean. The head T is o(N) by comparison with every fixed primorial, and C≤2T by the three-owner cap. Thus the fixed-level upper debit eventually exceeds even the exact-credit head. An all-index use of the rational credit would separately require its safety at each index.',
         '','| y | Chart | D | Weights | Divisors | Union moduli | Density | 1/G with core | Exact density |',
         '|---:|---|---:|---|---:|---:|---:|---:|---:|']
    def dec(x):return format(float(Fraction(x)),'.8g')
    for y,dic in sorted(pre['charts'].items(),key=lambda v:int(v[0])):
        for name,v in dic.items():
            f,d,kind=name.split('_')
            out.append('| '+' | '.join(map(str,[y,f,d,kind,v['squarefree_divisors'],v['union_moduli'],dec(v['rho']),dec(v['minimum_rho']),dec(v['full_wheel_density'])]))+' |')
    out+=['','Counts below concern 48 high shells. Both bands use the cataloged exact and rational credits. The last two columns give minimum and maximum physical excess over the exact growing wheel.',
          '','| Chart | D | Weights | Band δ | Positive exact-credit floors | Positive rational-credit floors | Minimum integer floor, rational | Minimum excess | Maximum excess |',
          '|---|---:|---|---|---:|---:|---:|---:|---:|']
    for key in next(iter(pre['charts'].values())):
        for tag in ('0','1/4'):
            rows=[v[tag][key] for n,v in pre['rows'].items() if n!='14400']
            f,d,mode=key.split('_')
            out.append('| '+' | '.join(map(str,[f,d,mode,tag,sum(v['floor_exact_credit']>0 for v in rows),
                          sum(v['floor_rational_credit']>0 for v in rows),min(v['floor_rational_credit'] for v in rows),
                          dec(min(Fraction(v['excess']) for v in rows)),dec(max(Fraction(v['excess']) for v in rows))]))+' |')
    example=pre['rows']['500000']['0']['S2_1000_optimal']
    out+=['',f"For a target-by-target comparison, upper, excess and excess_over_dual in B_pre.selberg.rows give the exact rational debit and its differences from the adaptive growing wheel and dualCore_37_b2_35. At N=500,000 and δ=0 the exact debit is {example['exact']:,} and the dual-core debit is {example['dual']:,}. The anchored minimizing D=1,000 debit is about {float(Fraction(example['upper'])):,.6f}. Its excess over the two references is {float(Fraction(example['excess'])):,.6f} and {float(Fraction(example['excess_over_dual'])):,.6f} respectively."]
    return out


# SHELL28

import base64
from bisect import bisect_right


def blob28(n):
    n=int(n);m=abs(n)
    return ('-' if n<0 else '')+base64.b64encode(m.to_bytes(max(1,(m.bit_length()+7)//8),'big')).decode('ascii')


def unblob28(s):
    n=int.from_bytes(base64.b64decode(s.lstrip('-')),'big')
    return -n if s.startswith('-') else n


def ticks28(n,d):
    k=1<<60
    assert d>0
    return [(n*k)//d,-((-n*k)//d)]


@lru_cache(maxsize=12)
def divisors28(primes,limit):
    """The signed squarefree products that can be physically present below limit."""
    values=[(1,1)]
    for p in primes:
        values+= [(v*p,-s) for v,s in values if v<=limit//p]
    values.sort()
    return values


class RationalLedger28:
    """Exact common denominators for source-prime reciprocal sums, shared across shells."""
    def __init__(self,ps):
        self.primes=tuple(map(int,ps))
        self.bases={}
        self.coefficients={}
        self.ids={}

    @lru_cache(maxsize=64000)
    def basis(self,a,b):
        if b-a<=16:
            qs=self.primes[a:b];P=math.prod(qs)
            return P,sum(P//v for v in qs)
        m=(a+b)//2
        l,s=self.basis(a,m);h,t=self.basis(m,b)
        return l*h,s*h+t*l

    def weighted(self,i,j,idx,weights):
        """Return Σ F(q)P/q by binary summation, without reducing huge fractions."""
        def fold(a,b):
            P,S=self.basis(i+a,i+b)
            if idx[a]==idx[b-1]:return P,S*weights[idx[a]]
            if b-a<=16:
                return P,sum(weights[idx[t]]*(P//self.primes[i+t]) for t in range(a,b))
            m=(a+b)//2
            l,s=fold(a,m);h,t=fold(m,b)
            return P,s*h+t*l
        return fold(0,j-i)[1]

    def record(self,i,j,dense,active,run_weights):
        P,S=self.basis(i,j)
        key=f'{self.primes[i]}-{self.primes[j-1]}'
        if key not in self.bases:self.bases[key]=[blob28(P),blob28(S)]
        vals=[self.weighted(i,j,r,run_weights) for r in (dense,active)]
        names=[]
        for x in vals:
            if x not in self.ids:
                s=str(len(self.ids));self.ids[x]=s;self.coefficients[s]=blob28(x)
            names.append(self.ids[x])
        return P,S,vals[0],vals[1],[key,*names]


def floor_total28(n,q,stage,core_table):
    """Collapse M=q*d explicitly. The core's signed divisor floors are evaluated by period."""
    L=r24._macro_fold(n);U=L+2*n
    W,phi=stage['base']
    out=np.zeros(q.size,np.int64)
    for d,sign in stage['outer']:
        if d>U//int(q[0]):break
        cut=int(q.searchsorted(U//d,'right'));M=q[:cut]*d
        lo=L//M;hi=U//M
        if hi[0]<W:values=core_table[hi]-core_table[lo]
        else:values=(hi//W-lo//W)*phi+core_table[hi%W]-core_table[lo%W]
        out[:cut]+=sign*values
    return out


def stage28(y,maxb):
    alphabet=r27.alphabet27(y);c=min(y,19);W=math.prod(alphabet);phi=math.prod(p-1 for p in alphabet)
    ds=divisors28(alphabet,maxb);divarr=np.array([d for d,_ in ds],np.int64)
    weights=[0]
    for d,sign in ds:weights.append(weights[-1]+sign*(W//d))
    return dict(W=W,phi=phi,base=r26.wheel26(c),core=c,div=divarr,mu=ds,inverse=weights,
                outer=divisors28(tuple(p for p in alphabet if p>c),maxb))


def row28(row,old,ps,stage,core_table,ledger):
    n=row['N'];L=r24._macro_fold(n);H=2*n;U=L+H
    i,j=row['q_slice'];q=ps[i:j]
    a=L//q;b=U//q
    assert np.all(q>row['z']) and int(q[-1])<=math.isqrt(U)==n
    total=floor_total28(n,q,stage,core_table)
    assert r27.compressed27(total)==old['source_counts_sha256']['adaptive_Kb_35']
    dense=np.zeros_like(q);pair_count=np.zeros_like(q)
    W,phi=stage['W'],stage['phi'];divs=stage['div']
    dense_idx=divs.searchsorted(H//q,'right');active_idx=divs.searchsorted(b,'right')
    for d,sgn in stage['mu']:
        if d>H//int(q[0]):break
        stop=int(q.searchsorted(H//d,'right'));M=q[:stop]*d
        lo,rem_l=np.divmod(L,M);hi,rem_u=np.divmod(U,M)
        v=hi-lo
        assert np.all(v>=1) and np.array_equal(rem_l-rem_u,M*v-H)
        dense[:stop]+=sgn*v;pair_count[:stop]+=1
    assert np.array_equal(dense_idx,pair_count)
    assert U//(H+1)==(n+1)//2
    boundary=[]
    for M in range(H+1,H+(2 if n%2 else 5)):
        for q0 in q[b_pulse_z(M,q)==1]:
            prime=int(q0);d=M//prime;idx=int(divs.searchsorted(d))
            if idx<len(divs) and divs[idx]==d:
                m=U//M
                if 2*m>=n and L<m*M<=U:boundary.append([M,prime,d,m])
    f,F=old['factorial'];ends=old['ends'];rems=[]
    for X,(t,r),quot in zip((L,U),ends,(a,b),strict=True):
        s,o=np.divmod(F,q);carry,rem=np.divmod(t*o+r,q)
        assert F*t+r==X and np.array_equal(t*s+carry,quot) and np.all(q*quot+rem==X)
        rems.append(rem)
    assert r27.compressed27(np.column_stack([q,a,b,*rems]))==old['source_shear_sha256']
    out=dict(N=n,z=row['z'],y=old['y'],block=row['block'],T=row['T'],C=old['C'],P=old['P'],credit=old['credit'],
             rails=old['head'],primorial_cap_onsets=old['onsets'],factorial=[f,F],ends=ends,phase_hash=old['source_shear_sha256'],
             boundary_dual_multipliers=boundary,physical_commit=r27.compressed27(total),
             dense_commit=r27.compressed27(dense),bounds={})
    for label in ('0','1/4'):
        prior=old['bounds'][label];stop=prior['sources'];width=int((b[:stop]-a[:stop]).sum())
        vtot=int(total[:stop].sum());vden=int(dense[:stop].sum());vs=vtot-vden
        assert (vtot,width)==(prior['exact'],prior['width'])
        P,S,Fd,Fa,refs=ledger.record(i,i+stop,dense_idx,active_idx,stage['inverse'])
        denom=P*W
        # Exact numerators on the common unreduced denominator P·W.
        ed=denom*vden-H*Fd
        es=denom*vs-H*(phi*S-Fd)
        ea=denom*vtot-H*Fa
        omitted=H*(Fa-phi*S)
        phase=phi*(width*P-H*S)
        e=ed+es
        assert ea+omitted==e
        physical_center=Fraction(vtot)-Fraction(phi*width,W)
        assert (e-phase)*physical_center.denominator==denom*physical_center.numerator
        assert str(physical_center)==prior['methods']['adaptive_Kb_35']['centered']
        budget=old['T']+old['C']-prior['narrow'];ratbudget=budget-old['C']+old['credit']
        mean=denom*budget-H*phi*S
        ratmean=denom*ratbudget-H*phi*S
        assert mean>0 and ratmean>0 and mean-e==(budget-vtot)*denom
        ptr=int(active_idx[:stop].sum())
        esc=ea-ed
        cm=mean-omitted
        rcm=ratmean-omitted
        inherited=mean-phase
        assert min(cm,rcm,inherited)>0 and cm-ea==mean-e
        nums={'dense':ed,'sparse':es,'total':e,'mean':mean,'clipped':ea,'clipped_sparse':esc,
              'clipped_mean':cm,'omitted':omitted,'q_rounding':phase}
        def measures(sparse,center):
            return {k:ticks28(abs(v),center) for k,v in
                    (('dense',ed),('sparse',sparse),('total',ed+sparse),('triangle',abs(ed)+abs(sparse)))}
        out['bounds'][label]=dict(q=stop,width=width,narrow=prior['narrow'],true=prior['truth'],exact=vtot,
              dual=prior['methods']['dualCore_37_b2_35']['upper'],dense=vden,sparse=vs,
              dense_pairs=int(dense_idx[:stop].sum()),active_pairs=ptr,sparse_pairs=ptr-int(dense_idx[:stop].sum()),
              rational_basis=refs,ticks={k:ticks28(v,denom) for k,v in nums.items()},physical_center=str(physical_center),
              ratios=measures(es,mean),clipped_ratios=measures(esc,cm),ratios_on_run27_budget=measures(es,inherited),
              rational_triangle_ratios={'full':ticks28(abs(ed)+abs(es),ratmean),'clipped':ticks28(abs(ed)+abs(esc),rcm)},
              clipped_triangle_ok=abs(ed)+abs(esc)<cm,clipped_rational_triangle_ok=abs(ed)+abs(esc)<rcm,
              signed_cancellation=(ed<0<es or es<0<ed),dominates='dense' if abs(ed)>abs(es) else ('sparse' if abs(es)>abs(ed) else 'equal'),
              clipped_opposing=(ed<0<esc or esc<0<ed),
              clipped_dominates='dense' if abs(ed)>abs(esc) else ('sparse' if abs(esc)>abs(ed) else 'equal'),
              triangle_ok=abs(ed)+abs(es)<mean,rational_triangle_ok=abs(ed)+abs(es)<ratmean,
              exact_margin=budget-vtot,rational_margin=ratbudget-vtot)
    return out


def shell_pre28():
    baseline,data,ps=r27.forecast27()
    baseline_sha=r21.sha21(r21.json21(baseline))
    ledger=RationalLedger28(ps);out=[]
    stage_max={}
    for r,o in zip(data,baseline['rows'],strict=True):
        n=r['N'];first=int(ps[r['q_slice'][0]])
        stage_max[o['y']]=max(stage_max.get(o['y'],0),(n*n+2*n)//first)
    tables={}
    for y in stage_max:
        core=min(y,19)
        if core in tables:continue
        W,_=r26.wheel26(core);table=np.empty(W,np.int32)
        for start in range(0,W,250000):
            stop=min(start+250000,W);table[start:stop]=r26.floor_rank26(core,np.arange(start,stop,dtype=np.int64))
        tables[core]=table
    for y,gr in groupby(zip(data,baseline['rows'],strict=True),key=lambda x:x[1]['y']):
        stage=stage28(y,stage_max[y])
        for r,o in gr:out.append(row28(r,o,ps,stage,tables[stage['core']],ledger))
    density={str(y):[math.prod(r27.alphabet27(y)),math.prod(z-1 for z in r27.alphabet27(y))] for y in stage_max}
    assert len(out)==441
    return dict(rows=out,legacy_pre_sha256=baseline_sha,stages=baseline['stages'],
                absolute_primorial_births=baseline['absolute_primorial_births'],
                odd_primorial_births=baseline['odd_primorial_births'],source_reciprocals=ledger.bases,
                weighted_reciprocals=ledger.coefficients,stage_period_and_mass=density,tick_bits=60),data,ps

# DRIVER28

def physical_split28(row,ps):
    """Independently enumerate every positive floor jump from physical cofactor addresses."""
    n=row['N'];H=2*n
    qs,low,high=_sb_clip28(n,ps)
    widths=high-low
    ends=widths.cumsum()
    starts=np.r_[np.int64(0),ends[:-1]]
    assert np.all(widths>=1)
    addresses=np.repeat(low-starts,widths)+np.arange(1,int(ends[-1])+1,dtype=np.int64)
    qprime=np.repeat(qs,widths)
    alphabet=r27.alphabet27(row['y'])
    masks=np.zeros(len(addresses),np.uint32)
    for i,p in enumerate(alphabet):
        masks|=np.asarray(b_pulse_z(addresses,p),np.uint32)<<i
    rough=(masks==0).astype(np.int64)
    travel=np.argsort(masks,kind='stable')
    labels,indices=np.unique(masks[travel],return_index=True)
    dense=np.empty_like(addresses);sparse=np.empty_like(addresses)
    sparse_hits=np.empty_like(addresses)
    for mask,left,right in zip(labels,indices,list(indices[1:])+[len(travel)],strict=True):
        pos=travel[left:right]
        q=qprime[pos]
        assert np.all(q[1:]>=q[:-1])
        products=[(1,1)]
        for j,p in enumerate(alphabet):
            if (int(mask)>>j)&1:
                products += [(d*p,-sgn) for d,sgn in products]
        # All products in this list divide every member of this profile.
        # As q increases a product crosses q*d=H once.
        diff=np.zeros(len(pos)+1,np.int64)
        impulses=np.zeros(len(pos)+1,np.int64)
        overall=sum(s for _,s in products)
        assert overall==(mask==0)
        for d,sgn in products:
            cut=int(q.searchsorted(H//d,'right'))
            diff[cut]+=sgn
            impulses[cut]+=1
        part=np.cumsum(diff[:-1]);sparse[pos]=part;dense[pos]=overall-part
        sparse_hits[pos]=np.cumsum(impulses[:-1])
    assert np.array_equal(dense+sparse,rough)
    by_source=[np.add.reduceat(v,starts) for v in (rough,dense,sparse,sparse_hits)]
    assert [r27.compressed27(v) for v in by_source[:2]]==[row['physical_commit'],row['dense_commit']]
    out={}
    for band,b in row['bounds'].items():
        qstop=b['q'];size=int(ends[qstop-1]);values=[int(v[:qstop].sum()) for v in by_source]
        assert values[:3]==[b['exact'],b['dense'],b['sparse']]
        assert 0<=values[3]<=b['sparse_pairs']
        out[band]=dict(addresses=size,rough=values[0],dense=values[1],sparse=values[2],
                       sparse_moduli_with_a_hit=values[3],sparse_moduli_with_no_hit=b['sparse_pairs']-values[3])
    # Independent literal fractional parts on complete active-divisor catalogs
    # at three physical source indices, including the longest cofactor clip.
    W=math.prod(alphabet);phi=math.prod(p-1 for p in alphabet)
    L=r24._macro_fold(n);U=L+H;literal=[]
    for idx in sorted({0,len(qs)//2,len(qs)-1}):
        q=int(qs[idx]);tot=den=act=ed=0;inv=idense=0
        for d,sign in divisors28(alphabet,int(high[idx])):
            M=q*d;l,r=divmod(L,M);u,s=divmod(U,M)
            weight=sign*(W//d)
            assert r-s==(u-l)*M-H and (M<=H or 0<=u-l<=1)
            tot+=sign*(u-l);act+=weight*(r-s);inv+=weight
            if M<=H:
                den+=sign*(u-l);ed+=weight*(r-s);idense+=weight
        assert tot==by_source[0][idx] and den==by_source[1][idx]
        assert act==q*W*tot-H*inv and ed==q*W*den-H*idense
        literal.append(dict(q=q,dense_error=str(Fraction(ed,q*W)),active_error=str(Fraction(act,q*W)),
                            full_error=str(Fraction(act+H*(inv-phi),q*W))))
    return dict(N=n,bands=out,all_remainders_at_selected_sources=literal)


def shell_summary28(rows):
    main=[r for r in rows if r['N']!=14400]
    grids={'target440':main,'high48':[r for r in main if r['N']>=100000]}
    grids.update({str(a):[r for r in main if a<=r['N']<=b] for a,b in r27.BLOCKS27})
    summary={}
    unit=1<<60
    def midpoint(t):return (t[0]+t[1])/(2*unit)
    for key,group in grids.items():
        per={}
        for band in ('0','1/4'):
            bs=[r['bounds'][band] for r in group]
            def bounds(field):
                v=[(b[field],r['N']) for r,b in zip(group,bs)]
                return [min(v),max(v)]
            stats=dict(count=len(group),active_dense_pairs=bounds('dense_pairs'),active_sparse_pairs=bounds('sparse_pairs'),
                       exact_margin=bounds('exact_margin'),rational_margin=bounds('rational_margin'))
            for scheme,sparse,loc,dom,tri,rt in (
                ('full','sparse','ratios','dominates','triangle_ok','rational_triangle_ok'),
                ('clipped','clipped_sparse','clipped_ratios','clipped_dominates','clipped_triangle_ok','clipped_rational_triangle_ok')):
                xs=np.array([midpoint(b['ticks']['dense']) for b in bs])
                ys=np.array([midpoint(b['ticks'][sparse]) for b in bs])
                cx=xs-xs.mean();cy=ys-ys.mean()
                correlation=float((cx@cy)/np.sqrt((cx@cx)*(cy@cy)))
                extrema={}
                for name in ('dense','sparse','total','triangle'):
                    # Both endpoints enclose the true extremum even if intervals touch.
                    sequence=[(b[loc][name],r['N']) for b,r in zip(bs,group)]
                    maximum=[max(v[j] for v,n in sequence) for j in (0,1)]
                    candidates=[n for v,n in sequence if v[1]>=maximum[0]]
                    extrema[name]={'ticks':maximum,'targets':candidates}
                sequence=[(b['rational_triangle_ratios'][scheme],r['N']) for b,r in zip(bs,group)]
                maximum=[max(v[j] for v,n in sequence) for j in (0,1)]
                extrema['rational_triangle']={'ticks':maximum,'targets':[n for v,n in sequence if v[1]>=maximum[0]]}
                def span(name):
                    seq=[b['ticks'][name] for b in bs]
                    return [[min(x[0] for x in seq),min(x[1] for x in seq)],
                            [max(x[0] for x in seq),max(x[1] for x in seq)]]
                stats[scheme]=dict(dense_dominates=sum(b[dom]=='dense' for b in bs),
                      sparse_dominates=sum(b[dom]=='sparse' for b in bs),correlation=correlation,
                      opposing_signs=sum(b['signed_cancellation' if scheme=='full' else 'clipped_opposing'] for b in bs),
                      triangle_pass=sum(b[tri] for b in bs),
                      rational_triangle_pass=sum(b[rt] for b in bs),max_ratio=extrema,
                      signed_dense_range=span('dense'),signed_sparse_range=span(sparse))
            per[band]=stats
        summary[key]=per
    return summary


def single_post28(shell,data,ps,archive):
    assert shell['legacy_pre_sha256']==archive['prospective_seal']
    rows=shell['rows'];prior=archive['B_pre']['rows']
    assert len(rows)==len(prior)==441
    phys=r22.post_shells([dict(N=v['N'],z=v['z'],T=v['T'],q_slice=v['q_slice'],block_start=v['block'],
             counts={'50':v['obs']},D={'50':v['D']},head_owner_counts=v['head']) for v in data],ps)
    for r,o,a in zip(rows,prior,phys,strict=True):
        assert r['N']==o['N']==a['N'] and r['physical_commit']==o['source_counts_sha256']['adaptive_Kb_35']
        assert [a['T'],a['prime'],a['excess3'],a['rail_lpf']]==[r['T'],r['P'],r['C'],list(map(sum,r['rails']))]
        m=list(map(sum,zip(*r['rails'],strict=True)))
        assert [a['N2'],*a['trip_m_hist']]==[m[0],m[1],m[2]+m[3],m[4]]
        for k,b in r['bounds'].items():
            old=o['bounds'][k]
            assert r['P']==r['T']+r['C']-b['true']-b['narrow']
            assert (b['exact'],b['physical_center'],b['rational_margin'])==(old['exact'],old['methods']['adaptive_Kb_35']['centered'],old['methods']['adaptive_Kb_35']['rational_margin'])
            assert b['rational_margin']<=b['exact_margin']<=r['P']
    controls=[physical_split28(r,ps) for r in rows if r['N'] in (14400,161615,500000)]
    summary=shell_summary28(rows)
    boundary=[[r['N'],*w] for r in rows for w in r['boundary_dual_multipliers']]
    gates={'single_sum_matches_440_both_widths':True,
           'every_sparse_floor_zero_or_one':True,
           'every_hit_obeys_strict_dual_m_less_than_half':len(boundary)==0}
    for tag,s in summary['target440'].items():
        for mode in ('full','clipped'):
            a=s[mode]
            for var in ('triangle_pass','rational_triangle_pass','dense_dominates','sparse_dominates'):
                gates[mode+'_'+tag+'_'+var+'_440']=a[var]==440
    return dict(controls=controls,summary=summary,physical=phys,boundary_witnesses=boundary,
                checks=dict(sealed_Run27_forecast_reproduced=True,per_source_signed_floor_matches_prefix=True,
                            physical_head_ledger_441=len(phys)==441,dense_sparse_address_replays=len(controls)==3,
                            dense_endpoint_identity_and_sparse_simple_steps=True,three_centerings_same_margin=True),
                gates=gates)


def single_tables28(shell,post):
    allstats=post['summary']
    unit=1<<60
    def display(box):
        return format((box[0]+box[1])/(2*unit),'.6f')
    lines=['## B1. One physical divisor sum on each open square shell','',
           'Take L=N², H=2N, U=L+H, z=⌊√N⌋, and y the greatest prime with y²⁰≤N⁷. The source primes satisfy z<q≤N for δ=0 and z<q≤⌊N³ᐟ⁴⌋ for δ=1/4. The higher q rows in the latter case are debited exactly as the narrow band. Each source sees earlier cofactors L/q<u≤U/q. Since all prime factors of W=∏_{p≤y}p are below q, M=qd specifies (q,d) uniquely for d∣W. The divisibility pulse is the difference of adjacent integer quotients. The witness labels retain the factorial wave and phase, the source, the endpoint quotient and its remainder.','',
           'At modulus M the count is Δ=⌊U/M⌋−⌊L/M⌋. Its signed fractional error is μ(d)(Δ−H/M). Summing μ(d)Δ gives precisely the adaptive prefix count, including at a prime-power onset. The computation collapses q and the outer divisor into one physical modulus. A complete signed core divisor sum is evaluated by its exact period. Independent division-difference replays use actual earlier cofactor addresses. At each control the receipt also lists the number of occupied and empty sparse moduli and literal fractional-part checks over all active divisors at the first, middle, and final q.','',
           '**Two summation limits matter.** The physical debit is the same when we sum over all d∣W or stop at qd≤U. For qd>U the floor jump is zero and the centered term is −μ(d)H/(qd). We report the full Euler mean, the physically clipped mean, and the earlier integer-width mean. The dense side is identical for both divisor ranges. Changing the mean by an endpoint correction also changes the available mean headroom by the same amount, so the certified prime floor is invariant.','',
           'The exact rationals for every shell are encoded in B_pre.shell. Decode the signed big-endian base64 integers referenced by rational_basis as (P,S), Fd and Fa. Here P=∏q, S=∑P/q and, for X=H,U respectively, FX=∑(P/q)∑_{d∣W, d≤X/q} μ(d)W/d. Write φ=∏(p−1), Vd and Vs for the two signed physical sums, and K=T+C−D_narrow. The common denominator is WP. The dense numerator is WP·Vd−H·Fd. The sparse numerator is WP·Vs−H(φS−Fd) for the full Euler mean, or WP·Vs−H(Fa−Fd) for the clipped mean. The corresponding budget numerators are WP·K−HφS and WP·K−HFa. Replacing C by its lower credit gives the rational-credit budget. Dyadic display intervals enclose these exact quantities with 60 fractional bits.','',
           'Run 27 used ρ∑w_q with ρ=φ/W and w_q=⌊U/q⌋−⌊L/q⌋. Its centered discrepancy is recorded exactly as physical_center. To convert it to the full single-sum error, add ρ(∑w_q−H∑1/q). The receipt also gives ratios on Run 27’s original mean budget.','',
           '| Block | δ | Targets | Dense moduli, min–max | Max abs(Ed)/budget | Max abs(Es)/budget | Max triangle ratio | Sparse dominates | Opposing signs | Correlation | Triangle passes exact / rational |',
           '|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|']
    for key in [str(a) for a,b in r27.BLOCKS27]+['high48','target440']:
        for band,t in allstats[key].items():
            g=t['full'];m=g['max_ratio'];active=t['active_dense_pairs']
            lines.append('| '+' | '.join(map(str,(key,band,t['count'],f'{active[0][0]:,}–{active[1][0]:,}',
                       display(m['dense']['ticks']),display(m['sparse']['ticks']),display(m['triangle']['ticks']),
                       g['sparse_dominates'],g['opposing_signs'],f"{g['correlation']:.5f}",
                       f"{g['triangle_pass']}/{g['rational_triangle_pass']}")))+' |')
    lines+=['','The table above uses the complete Euler mean. The Pearson coefficient describes signed discrepancies along the listed consecutive or pooled shell samples. The following table gives the physically clipped convention for the same blocks. Exact signed ranges, extremizing indices, and the separate contribution of omitted fractional parts are retained in the receipt.','',
            '| Block | δ | Signed Ed range | Signed Es range | Max triangle ratio | Correlation | Triangle passes exact / rational |',
            '|---|---|---:|---:|---:|---:|---:|']
    for key in [str(a) for a,b in r27.BLOCKS27]+['target440']:
        for band,t in allstats[key].items():
            g=t['clipped']
            def rng(k):return ' to '.join(display(v) for v in g[k])
            lines.append(f"| {key} | {band} | {rng('signed_dense_range')} | {rng('signed_sparse_range')} | {display(g['max_ratio']['triangle']['ticks'])} | {g['correlation']:.5f} | {g['triangle_pass']}/{g['rational_triangle_pass']} |")
    example=next(r for r in shell['rows'] if r['N']==500000)
    lines+=['','| N=500,000 | Physical dense | Physical sparse | Signed dense error | Full sparse error | Clipped sparse error | Euler headroom |',
            '|---|---:|---:|---:|---:|---:|---:|']
    for band,b in example['bounds'].items():
        t=b['ticks']
        lines.append(f"| δ={band} | {b['dense']:,} | {b['sparse']:,} | {display(t['dense'])} | {display(t['sparse'])} | {display(t['clipped_sparse'])} | {display(t['mean'])} |")
    cases=post['boundary_witnesses']
    for parity in (0,1):
        n,M,q,d,m=next(v for v in cases if v[0]%2==parity)
        lines+=['',f'At N={n:,}, the sparse modulus M={M:,}={q:,}·{d} has exactly one physical hit with multiplier m={m:,}.']
    lines+=['','At every N, two distinct multiples of M>2N cannot fit in the shell. A hit satisfies m≤⌊U/(2N+1)⌋=⌈N/2⌉. For even N, equality can occur at M from 2N+1 through 2N+4. For odd N≥3, equality requires M=2N+1. The examples meet the actual prime-source and wheel-divisor constraints.']
    return lines


SEALED28={name:r27.SEALED27[name] for name in ('Run16B','Run25','Run26')}
SEALED28['Run27']='01eb0782db5829dd0c2389d8f8b8cfa5f9d9af9b49cb63677c63f49552a00463'


def archives28():
    pins={};archives={}
    for tag,digest in SEALED28.items():
        path,=(ROOT/'research').glob(tag+'_*/receipt*.json')
        content=path.read_bytes()
        assert r21.sha21(content)==digest
        doc=json.loads(content)
        can=r21.sha21(r21.json21(doc['results']))
        assert doc['all_checks_ok'] and can==doc['results_sha256']
        pins[str(path.relative_to(ROOT))]=[digest,can]
        archives[tag]=doc['results']
    return pins,archives


def findings28(result,digest,full):
    pre=result['B_pre'];shell=pre['shell'];offset=pre['offsets'];post=result['B_post']['single']
    a=result['A_stieltjes'];h=result['A_ladder'];s=post['summary']['target440']
    case=pre['selberg']['rows']['500000']['0']['S2_1000_optimal']
    compact=lambda x:format(float(Fraction(x)),'.6f')
    lines=['# Run 28 findings','',
           'All 1,804 zero-heat Stieltjes coefficients have certified positive lower endpoints. For ξ the smallest step after the mass is the penultimate coefficient at every tested degree from 2 to 35. The Hermite ladder yields an identity at arbitrary degree. At a Jensen root the lower term vanishes, so the entire sign test belongs to the upper term.','',
           'The flattened physical divisor sum equals the adaptive count source by source on all 440 target shells and the separate 14,400 control. The cutoff M=2N splits this debit exactly. Exact centered errors depend on whether the reciprocal main term includes wheel divisors whose physical count is zero.','',
           '| Question | Result |','|---|---|']
    for band,detail in s.items():
        t=detail['full'];m=t['max_ratio']['triangle']
        lines.append(f"| Does the triangle bound need cancellation at δ={band}? | It clears {t['triangle_pass']}/440 with exact credit and {t['rational_triangle_pass']}/440 with rational credit. The largest ratios are {m['ticks'][1]/(1<<60):.6f} with exact credit (N={m['targets'][0]:,}) and {t['max_ratio']['rational_triangle']['ticks'][1]/(1<<60):.6f} with rational credit. Sparse error dominates on {t['sparse_dominates']}/440 shells. |")
    s2=[v['0']['S2_1000_optimal'] for k,v in pre['selberg']['rows'].items() if k!='14400']
    floor=min(v['floor_rational_credit'] for v in s2)
    lines+=[f"| Does anchored Selberg give a positive finite floor? | At δ=0 the minimizing D=1,000 weights clear {sum(v['floor_exact_credit']>0 for v in s2)}/48 with exact credit and {sum(v['floor_rational_credit']>0 for v in s2)}/48 with rational credit. The least rational-credit floor is {floor:,}. At N=500,000 this upper debit exceeds the exact wheel debit by {compact(case['excess'])}. |",
            f"| How much of the exact cofactor excess is a semiprime? | At N=500,000 and δ=0, {offset['rows']['500000']['0']['class1a']:,} of {offset['rows']['500000']['0']['offset']:,} excess rows have a semiprime cofactor. Deducting these rows raises both integer lower bounds by that count. |",'',
            '## Recommended proof targets','',
            '1. **RH and the two quadratic families.** Derive positive leading Hankel determinant ratios at every degree from the theta moments. On ξ the final unshifted pivot divided by the preceding shifted pivot isolates the observed smallest higher coefficient. A useful intermediate theorem would order the other higher coefficients above this one and give its sign for all d. The mass c₁ is controlled separately. The lower Hermite ladder contributes exactly zero at a root. The remaining upper term is the adjacent Jensen polynomial, so its alternating signs would give another way to prove the same interlacing step. A small positive margin can depend on d. [Jensen polynomials and the Riemann hypothesis](https://arxiv.org/abs/1902.07321)','',
            '2. **Legendre.** Write V for the y-rough wide debit, μ for its chosen mean, E=V−μ, and C₂ for the number of y-rough semiprime cofactors with a factor in (y,z]. With a proved lower overlap credit c, put B=T+c−D_narrow−μ. The prime count is at least B−E+C₂, since the remaining corrections count disjoint three- and four-factor cofactors. Prove E−C₂<B at each growing shell. The four-factor part has the explicit source cutoff below. The uncorrected triangle bound in the table is a stronger sufficient condition.','',
            'This is a Tier (C) laboratory. The integration-by-parts, divisor identities and sparse multiplier bound have explicit derivations below. The degree and shell censuses certify their finite ranges. All-degree and all-shell positivity remain open.']
    lines+=['']+stieltjes_tables28(a)+['',
         'The contracted Jacobi matrix has a lower bidiagonal Cholesky factor with diagonal √c₂, √c₄, …, and subdiagonal √c₃, √c₅, …. Strict positivity of these entries gives positive eigenvalues and nonzero off-diagonals. The three-term recurrence forces each eigenvector to have nonzero first coordinate and the spectrum to be simple. The weights in the resolvent are c₁ times the squared first coordinates, so the poles and residues are positive. This argument supplies the root-free implication underlying the coefficient census.']+['']+ladder_tables28(h)+['']+single_tables28(shell,post)+['']+selberg_tables28(pre['selberg'],result['B_post']['selberg'])+['']+offsets_tables28(offset)
    lines+=['','## Scientific checks and reproducibility','',
            f"Prospective forecast SHA-256 `{result['prospective_seal']}`. Canonical results SHA-256 `{digest}`. Full receipt SHA-256 `{full}`. [Reproduction manifest](MANIFEST_R28.md)",'',
            '| Scientific claim | Outcome |','|---|---|']
    lines.extend('| '+k+' | '+('Met' if v else 'Failed')+' |' for k,v in result['gates'].items())
    (HERE/'findings_r28_diff_of_squares_single_sum_residue_stieltjes.md').write_text('\n'.join(lines)+'\n',encoding='utf-8')


def run28():
    r27.pin27()
    shell,raw,ps=shell_pre28()
    sel,charts=selberg_pre28(shell['rows'],ps)
    offset=offsets28(shell['rows'],ps,sel)
    forecast={'shell':shell,'selberg':sel,'offsets':offset}
    seal=r21.sha21(r21.json21(forecast))
    print('Prospective forecast SHA-256',seal,flush=True)
    pins,old=archives28()
    post=single_post28(shell,raw,ps,old['Run27'])
    sp=selberg_post28(sel,shell['rows'],ps,charts)
    a=stieltjes28(old['Run16B'],old['Run25'],old['Run26'],old['Run27'])
    h=ladder28(old['Run25'],old['Run26'],old['Run27'])
    checks={};gates={}
    for name,v in (('STIELTJES',a),('HERMITE',h),('SINGLE',post),('SELBERG',sp),('OFFSET',offset)):
        assert all(v['checks'].values()),(name,v['checks'])
        checks[name]=v['checks']
        for key,outcome in v['gates'].items():
            k=('R28-POS-' if outcome else 'R28-GUARD-')+name+'-'+key.upper().replace('_','-').replace('/','-OVER-')
            assert k not in gates
            gates[k]=bool(outcome)
    result=dict(tier='C',inputs=r27.PINS27|pins,prospective_seal=seal,B_pre=forecast,
                B_post=dict(single=post,selberg=sp),A_stieltjes=a,A_ladder=h,checks=checks,gates=gates)
    assert r21.sha21(r21.json21(result['B_pre']))==seal
    r27.pin27()
    digest=r21.sha21(r21.json21(result))
    native=dict(physical_shells=len(post['physical']),cofactor_rows=sum(r['bounds']['0']['q'] for r in shell['rows']),
                physical_control_addresses=sum(r['bands']['0']['addresses'] for r in post['controls']),
                two_band_floor_comparisons=2*len(shell['rows']),positive_residue_coefficients=a['root_free_laurent_count'],
                heat_coefficients=sum(2*v['d'] for rs in a['heat'].values() for v in rs),hermite_root_checks=len(h['rows']))
    content=r21.json21(dict(tier='C',results_sha256=digest,all_checks_ok=True,results=result,native_operator_receipts=native))+b'\n'
    full=r21.sha21(content)
    (HERE/'receipt_r28_diff_of_squares_single_sum_residue_stieltjes.json').write_bytes(content)
    findings28(result,digest,full)
    print('Canonical and full receipt SHA-256',digest,full,flush=True)


if __name__=='__main__':
    run28()
